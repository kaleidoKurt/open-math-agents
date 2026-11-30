"""Check projective Gram rigidity including zero products and the trine exception."""

from itertools import combinations, permutations, product


def determinant_terms(n):
    terms = []
    for pi in permutations(range(n)):
        inversions = sum(pi[i] > pi[j] for i, j in combinations(range(n), 2))
        terms.append((pi, -1 if inversions % 2 else 1))
    return terms


terms = {n: determinant_terms(n) for n in range(1, 5)}


def principal_minor(matrix, vertices):
    total = 0
    for pi, sign in terms[len(vertices)]:
        value = sign
        for i, j in enumerate(pi):
            value *= matrix[vertices[i]][vertices[j]]
        total += value
    return total


def gram_case(marks):
    size = len(marks)
    pairs = tuple(combinations(range(size), 2))
    diagonal = tuple(x*x+y*y for x, y in marks)
    base = tuple(marks[i][0]*marks[j][0]+marks[i][1]*marks[j][1] for i, j in pairs)
    from_one_isometry = {
        tuple(v*signs[i]*signs[j] for v, (i, j) in zip(base, pairs))
        for signs in product((1, -1), repeat=size)
    }
    positive = set()
    tests = 0
    for signs in product((1, -1), repeat=len(pairs)):
        values = tuple(v*s for v, s in zip(base, signs))
        matrix = [[diagonal[i] if i == j else 0 for j in range(size)]
                  for i in range(size)]
        for v, (i, j) in zip(values, pairs):
            matrix[i][j] = matrix[j][i] = v
        # One- and two-row minors are unchanged by signing individual products.
        if all(principal_minor(matrix, subset) >= 0
               for level in range(3, size+1)
               for subset in combinations(range(size), level)):
            positive.add(values)
        tests += 1
    assert positive == from_one_isometry
    return tests, 0 in base


if __name__ == "__main__":
    rays = ((1, 0), (0, 1), (1, 1), (1, -1), (1, 2), (2, -1),
            (1, -2), (2, 1), (1, 3), (3, 1))
    quartets = tests = with_orthogonal = 0
    for marks in combinations(rays, 4):
        count, has_orthogonal = gram_case(marks)
        quartets += 1
        tests += count
        with_orthogonal += has_orthogonal
    flat = ((2, 1, -1), (1, 2, 1), (-1, 1, 2))
    spatial = tuple(tuple(2 if i == j else 1 for j in range(3)) for i in range(3))
    assert principal_minor(flat, (0, 1, 2)) == 0
    assert principal_minor(spatial, (0, 1, 2)) == 4
    assert all(principal_minor(spatial, s) > 0 for k in range(1, 4)
               for s in combinations(range(3), k))
    assert all(abs(flat[i][j]) == spatial[i][j] for i, j in product(range(3), repeat=2))
    print(f"{quartets} four-ray sets, {tests:,} Gram signings, "
          f"{with_orthogonal} sets with an orthogonal pair. "
          "Exactly the common projective isometries are possible; three-ray exception verified.")
