"""Directed integer bounds for the e=1 generic affine-divisor density."""

from itertools import groupby


def generic_constant(grid, precision=48):
    """Enclose E product_i (1 - 2**-floor(1/Y_i)), scaled by 2**precision."""
    assert grid >= precision + 2
    scale = 1 << precision

    def weight(index, lower):
        if index == 0:
            return scale
        exponent = grid // index
        if exponent > precision:
            return scale - int(lower)
        return scale - (1 << (precision - exponent))

    def runs(indices, lower):
        intervals = []
        for value, group in groupby(indices, lambda i: weight(i, lower)):
            first = next(group)
            last = first
            for last in group:
                pass
            intervals.append((first, last, value))
        return intervals

    lower_runs = runs(range(2, grid + 1), True)
    upper_runs = [(i + 1, j + 1, weight_value)
                  for i, j, weight_value in runs(range(grid), False)]

    def dot(segments, prefix, j, offset):
        total = 0
        for first, last, value in segments:
            if first > j:
                break
            last = min(last, j)
            total += value * (prefix[j + offset - first + 1]
                              - prefix[j + offset - last])
        return total

    low_prefix, high_prefix = [0, scale], [0, scale]
    for j in range(1, grid + 1):
        low = (scale - 1 if j == 1 else
               dot(lower_runs, low_prefix, j, 1) // (j * scale - weight(1, True)))
        high = (dot(upper_runs, high_prefix, j, 0) + j * scale - 1) // (j * scale)
        assert 0 <= low <= high <= scale
        low_prefix.append(low_prefix[-1] + low)
        high_prefix.append(high_prefix[-1] + high)
    return low, high, scale


if __name__ == "__main__":
    low, high, scale = generic_constant(1 << 16)
    print(f"{low}/{scale} <= d1 <= {high}/{scale}")
