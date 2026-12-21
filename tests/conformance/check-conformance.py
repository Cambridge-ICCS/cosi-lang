#!/usr/bin/env -S uv run --script
# /// script
# requires-python = ">=3.12"
# dependencies = [
#     "purepy-conformance @ https://github.com/purepy-org/purepy-spec/releases/download/v0.27.13/purepy_conformance-0.27.13-py3-none-any.whl",
# ]
# ///
import argparse
import pathlib
import shlex
import sys

import purepy_conformance

EXPECTED_FAILURES = pathlib.Path(__file__).with_name("expected-failures.txt")


def report(heading: str, tests: set[str]) -> None:
    if len(tests) > 0:
        print(f"{heading}:")
        for test in sorted(tests):
            print(f"  {test}")


def main() -> None:
    parser = argparse.ArgumentParser(
        description="Type-check the PurePy conformance suite with cosi, against the expected failures"
    )
    parser.add_argument("cosi", type=pathlib.Path, help="cosi executable")
    parser.add_argument(
        "--update", action="store_true", help="record the failing tests as the expected failures"
    )
    args = parser.parse_args()
    type_checker = shlex.join([str(args.cosi.resolve()), "--check"])
    failed = set(purepy_conformance.check_conformance(["--type-checker", type_checker, "--no-run"]).failed)
    if args.update:
        EXPECTED_FAILURES.write_text("".join(f"{test}\n" for test in sorted(failed)))
        return
    expected = set(EXPECTED_FAILURES.read_text().splitlines())
    print()
    report("Failed, expected to pass", failed - expected)
    report("Passed, expected to fail", expected - failed)
    if failed != expected:
        sys.exit(1)
    print(f"{len(expected)} expected failures, no others")


if __name__ == "__main__":
    main()
