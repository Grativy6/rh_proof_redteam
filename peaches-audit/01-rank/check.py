"""Replay the scalar audit. Optionally run the six original CLEAN route checks."""

import argparse
from collections import defaultdict
from fractions import Fraction
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import sys


HERE = Path(__file__).resolve().parent
CLEAN_SHA256 = "0e36d0fc204a209169a090670cb479e83beeac616fd9f75567c8164746064a6b"
EXAMPLES = {(56, 49): Fraction(391, 7), (56, 48): 57, (55, 48): 56}


def require(ok, detail):
    if not ok:
        raise ValueError(detail)


def ceiling(N, n, M):
    """Equality in the comparison at E = 1, I = 45/2."""
    return 1 + Fraction(48 * N - (N - n) * M, n)


def check_scalars():
    count = 0
    for N in range(1, 513):
        for n in range(1, N + 1):
            weak = ceiling(N, n, 0)
            require(-3 * N == n * (1 - weak) + 45 * N, ("equality", N, n))
            require((weak <= 56) == (55 * n >= 48 * N), ("threshold", N, n))
            require(8 * n < 7 * N or weak <= 56, ("seven eighths", N, n))
            require(ceiling(N, n, 48) == 49, ("boundary", N, n))
            require(ceiling(N, n, 49) <= 49, ("stronger main amount", N, n))
            count += 1
    for (N, n), expected in EXAMPLES.items():
        require(ceiling(N, n, 0) == expected, ("example", N, n))
    require(ceiling(56, 48, 6) == 56, "one unit recovered")
    print(count, "rank pairs checked with exact arithmetic")


def yes(value):
    return "yes" if value else "no"


def check_boards():
    for name, expected_width in (("half", 2), ("threshold", 1)):
        board = json.loads((HERE / (name + ".json")).read_text(encoding="utf-8"))
        require(board["questions"] == ["half", "seven-eighths", "within-56"], name)
        groups = defaultdict(set)
        rows = board["states"]
        require(len(rows) == len(EXAMPLES), name)
        for row, ((N, n), bound) in zip(rows, EXAMPLES.items()):
            reading = ("half=" + yes(2 * n >= N) if name == "half"
                       else "55n>=48N=" + yes(55 * n >= 48 * N))
            answers = {"half": yes(2 * n >= N), "seven-eighths": yes(8 * n >= 7 * N),
                       "within-56": yes(bound <= 56)}
            require(row == {"id": f"N{N}-n{n}", "reading": reading,
                            "answers": answers}, (name, row))
            groups[reading].add(answers["within-56"])
        width = max(map(len, groups.values()))
        require(width == expected_width, (name, width))
        print(name, "maximum distinct answers for one reading:", width)


def check_family_swap():
    # An abstract pair of scalar records. The second column is already doubled.
    M, T = 56**396, 57
    floor = M - 3
    cap = M - T + 1
    rows = [(cap, 53), (M - 48, 45)]
    require(all(c + twice_index == floor for c, twice_index in rows), "separate sums")
    require([(c <= cap, d <= 45) for c, d in rows] == [(True, False), (False, True)],
            "each family must supply just one upper bound")
    mixed = rows[0][0] + rows[1][1]
    require(floor - mixed == 8, "spliced sum should fail by eight")
    print("mixed-family control rejected, shortfall:", floor - mixed)


def check_clean(path):
    reader = path.read_bytes()
    require(sha256(reader).hexdigest() == CLEAN_SHA256, "gaps.py differs from pinned reader")
    base = json.loads((HERE / "routes.json").read_text(encoding="utf-8"))
    rank, budget, shared = "at least seven eighths", "double error fits", "same family"
    for extra in ([], [rank], [budget]):
        for linked in (True, False):
            known = [x for x in base["known"] + extra if linked or x != shared]
            data = dict(base, known=known)
            # Execute the verified bytes in isolation. The reader takes JSON on stdin.
            result = json.loads(subprocess.check_output(
                [sys.executable, "-I", "-B", "-c", reader.decode("utf-8"), "-", "--json"],
                input=json.dumps(data).encode("utf-8"), timeout=15))
            missing = {frozenset(r) for r in result["missing_alternatives"]}
            wanted = [set()] if extra else [{rank}, {budget}]
            if not linked:
                for route in wanted:
                    route.add(shared)
            state = "covered" if linked and extra else "open"
            require(result["state"] == state and missing == set(map(frozenset, wanted)),
                    (extra, linked, result))
            print("CLEAN", state, "linked" if linked else "unlinked", extra)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--clean", type=Path, help="path to the pinned CLEAN gaps.py")
    args = parser.parse_args()
    check_scalars()
    check_boards()
    check_family_swap()
    if args.clean is not None:
        check_clean(args.clean)
    else:
        print("CLEAN checks skipped. Supply --clean PATH_TO_GAPS_PY to run them.")
