"""Recount the two certified Lean tables and compare them with the earlier list."""
from math import isqrt
from pathlib import Path
import re


def recount(source):
    def entries(name):
        block = re.search(
            rf"^def {name} : Finset ℕ := (.*?)(?=^def |^theorem )",
            source, re.MULTILINE | re.DOTALL,
        ).group(1)
        numbers = [int(value) for value in re.findall(r"\d+", block)]
        assert len(numbers) == len(set(numbers))
        return set(numbers)

    first, second, earlier = (entries(k) for k in ("table1", "table2", "original"))
    assert first.isdisjoint(second)
    classes = first | second
    assert all(x % 8 == 0 and x // 8 >= 7 for x in classes)
    prime = lambda n: n >= 2 and all(n % i for i in range(2, isqrt(n) + 1))
    indices = {x // 8 for x in classes if prime(x // 8)}
    assert all(prime(q) for q in earlier)
    return (len(first), len(second), len(classes), len(indices), len(earlier),
            len(indices - earlier), len(indices | earlier), max(indices))


if __name__ == "__main__":
    answer = recount(Path(__file__).with_name("TowerVisitSieve.lean").read_text())
    assert answer == (247, 222, 469, 447, 42, 409, 451, 11831)
    print("Classes in each table, distinct classes, prime indices, earlier primes,"
          " additional primes, union, largest prime:", *answer)
