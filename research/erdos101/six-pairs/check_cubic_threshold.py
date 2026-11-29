"""Check both of the proposed rarity statement's marked crossings over Q."""
def point(t):
    return t, t**3


def line(first, second):
    # On the cubic graph, two distinct parameters give a nonvertical line.
    x, y = first
    u, v = second
    assert x != u
    slope, remainder = divmod(y - v, x - u)
    assert remainder == 0
    return slope, y - slope * x


def cross(u, v, z):
    a, b = u
    p, q = v
    if a == p or b == q or z in (a, b, p, q):
        return False
    first, second = line(a, p), line(b, q)
    return first != second and all(z[1] == slope * z[0] + intercept for slope, intercept in (first, second))


def check(m):
    assert m >= 3
    marks = {point(t) for t in range(-4*m-1, 4*m+2)}
    y, w = point(0), point(1)
    rich = set()
    checked = 0
    for i in range(2, m+2):
        p, q = point(i), point(i+1)
        neighbors = set()
        for j in range(3*m+1, 4*m+1):
            a, b, z, s = map(point, (j, j-i, -j, -j-1))
            assert {a, b, z, s, y, w, p, q} <= marks
            assert w != q and cross((a, b), (y, p), z) and cross((a, b), (w, q), s)
            neighbors.add((a, b))
        assert len(neighbors) == m
        rich.add(p)
        checked += len(neighbors)
    assert len(rich) == m and len(marks) == 8*m+3
    return len(marks), len(rich), checked


if __name__ == "__main__":
    for size in (3, 8, 25, 100, 300):
        print(size, *check(size))
