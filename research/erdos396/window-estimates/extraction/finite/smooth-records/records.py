"""Erick Bryce Wong's entries as printed in Louis Marmet (2012), section 2.3."""

WONG = {
    19: 31_310_794_237_768_728_712,
    20: 148_372_453_443_663_297_638_331,
    21: 321_362_101_382_225_854_472,
    22: 213_922_449_434_979_698_424_416,
    23: 687_445_369_966_391_012_821_156_868,
    24: 28_548_715_276_566_524_078_226_797_585_011,
}

# Complete width-19 windows containing Eldar's published 17-term smooth run.
ELDAR_START = 38_882_519_234
ELDAR_LENGTH = 17


def source_intervals():
    for length, start in WONG.items():
        yield f"Wong-{length}", start, length
    yield "Eldar-17", ELDAR_START-2, ELDAR_LENGTH+4
