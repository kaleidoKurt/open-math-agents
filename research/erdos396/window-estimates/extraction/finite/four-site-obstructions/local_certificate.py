"""Full Kummer-image certificate for three roots over Q(sqrt(-6)). No dependencies."""

from functools import cache


ROOTS = ((36, 0), (-37, 0), (78, -12))
GLOBAL = ((-1, 0), (2, 0), (0, 1), (7, -2), (7, 2), (13, 2))
# The global coordinates are (first, second) and the third is their product.
# The five first-coordinate bits, then four independent second-coordinate
# bits (sign, 2, omega, pi), then the second coordinate's rho.
COORDINATES = (
    (1, 0), (2, 0), (4, 0), (8, 0), (16, 16),
    (0, 1), (0, 2), (0, 4), (0, 8), (0, 32),
)
PLACES = ((2, 0), (3, 0), (73, 33), (73, 40), (193, 90), (193, 103))


def multiply(u, v):
    a, b = u
    c, d = v
    return a*c-6*b*d, a*d+b*c


def square_unit_signature(u):
    a, b = u
    # The two square residues modulo omega**5 are 1 and 3+2*omega.
    c, d = multiply((a, b), (3, 2))
    return min((a % 8, b % 4), (c % 8, d % 4))


def dyadic_unit_bits():
    representatives = [(1, 0)]
    for generator in ((-1, 0), (5, 0), (1, 1)):
        representatives += [multiply(u, generator) for u in representatives]
    result = {square_unit_signature(u): 2*i for i, u in enumerate(representatives)}
    assert len(result) == 8
    return result


DYADIC_UNITS = dyadic_unit_bits()


def valuation(a, p):
    if not a:
        return float("inf")
    v = 0
    while a % p == 0:
        a //= p
        v += 1
    return v


@cache
def signature(z, place):
    """Binary layout at odd places: uniformizer, nonsquare unit. At 2: omega,-1,5,1+omega."""
    a, b = z
    p, r = place
    assert a or b
    if r:
        candidate = (7, 2) if p == 73 else (13, 2)
        c, d = candidate
        if (c+d*r) % p:
            d = -d
        assert (c+d*r) % p == 0 and c*c+6*d*d == p
        order = 0
        while (a+b*r) % p == 0:
            a, b = multiply((a, b), (c, -d))
            assert a % p == b % p == 0
            a, b = a//p, b//p
            order += 1
        unit = (a+b*r) % p
        return order % 2 + 2*(pow(unit, (p-1)//2, p) != 1)

    order = min(2*valuation(a, p), 2*valuation(b, p)+1)
    h, odd = divmod(order, 2)
    assert a % p**h == b % p**h == 0
    a, b = a//p**h, b//p**h
    c, d = a, b
    if odd:
        assert a % p == 0
        c, d = b, a//p
    coprime_part = -6//p
    if p == 3:
        unit = c*pow(coprime_part, -h, 3) % 3
        return odd + 2*(unit == 2)
    unit = (c*pow(coprime_part, -h, 8), d*pow(coprime_part, -h-odd, 4))
    return odd + DYADIC_UNITS[square_unit_signature(unit)]


def combinations_of(basis):
    values = [0]
    for g in basis:
        values += [v^g for v in values]
    return values


def point_image(x, place):
    """Kummer pair for an integral x, with the leading value substituted at torsion."""
    a, b = x
    coordinates = tuple((a-c, b-t) for c, t in ROOTS)
    if (0, 0) in coordinates:
        i = coordinates.index((0, 0))
        u, v = coordinates[(i+1) % 3], coordinates[(i+2) % 3]
        coordinates = tuple(multiply(u, v) if j == i else z for j, z in enumerate(coordinates))
    image = [signature(z, place) for z in coordinates]
    assert image[0]^image[1]^image[2] == 0, (place, x)
    return image[0]+16*image[1]


def local_generators(place):
    if place[0] == 2:
        points = [ROOTS[0], ROOTS[1], (1, 0), (-2, -1)]
    elif place[0] == 3:
        points = [ROOTS[1], (0, -1)]
    else:
        points = list(ROOTS[:2])
    values = [point_image(x, place) for x in points]
    assert len(set(combinations_of(values))) == (16 if place[0] == 2 else 4)
    return points, values


def rref(masks):
    rows = []
    for n in masks:
        for pivot, row in rows:
            if n >> pivot & 1:
                n ^= row
        if n:
            new_pivot = (n & -n).bit_length()-1
            rows = [(pivot, row^n if row >> new_pivot & 1 else row) for pivot, row in rows]
            rows.append((new_pivot, n))
            rows.sort()
    return [row for _, row in rows]


def run():
    candidate_masks = set(range(1 << 10))
    expected_counts = (128, 64, 32, 16, 16, 16)
    all_checks = []
    for place, count in zip(PLACES, expected_counts):
        samples, local_basis = local_generators(place)
        allowed = set(combinations_of(local_basis))
        local_global = combinations_of([signature(z, place) for z in GLOBAL])
        coordinates = [local_global[a]+16*local_global[b] for a, b in COORDINATES]
        all_images = combinations_of(coordinates)
        local_kernel = {i for i, image in enumerate(all_images) if image in allowed}
        # Round-trip the global-to-local map through explicit orthogonal equations.
        annihilator = rref(row for row in range(1, 1024)
                           if all((row&n).bit_count() % 2 == 0 for n in local_kernel))
        assert all((i in local_kernel) == all((row&i).bit_count() % 2 == 0 for row in annihilator)
                   for i in range(1024))
        candidate_masks &= local_kernel
        all_checks.extend(annihilator)
        assert len(candidate_masks) == count
        print(place, "x (a,b)", samples, "local vectors", local_basis,
              "global parity checks", [f"{row:03x}" for row in annihilator],
              "remaining", len(candidate_masks))

    assert rref(all_checks) == [0x241, 0x004, 0x208, 0x310, 0x060, 0x080]
    # T1=(barpi,pi*barpi), T2=(-pi*barpi,barpi*rho).
    # These masks also test that the last two classes survive independently of torsion.
    generators = (16+256, 1+8+16+512, 2, 1+2+32+64)
    assert set(combinations_of(generators)) == candidate_masks
    print("Entire 2-Selmer space generated by T1,T2,(2,1),(-2,-2).")


if __name__ == "__main__":
    run()
