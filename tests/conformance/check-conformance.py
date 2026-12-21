#!/usr/bin/env -S uv run --script
# /// script
# requires-python = ">=3.12"
# dependencies = [
#     "purepy-conformance @ https://github.com/purepy-org/purepy-spec/releases/download/v0.27.13/purepy_conformance-0.27.13-py3-none-any.whl",
# ]
# ///
import argparse
import importlib.metadata
import json
import pathlib
import shlex
import sys

import purepy_conformance

EXPECTED_FAILURES = pathlib.Path(__file__).with_name("expected-failures.txt")
COMPLIANCE = pathlib.Path(__file__).with_name("compliance.json")


def badge(failed: int, total: int) -> str:
    """Badge data in endpoint format of shields.io"""
    data = {
        "schemaVersion": 1,
        "label": f"PurePy v{importlib.metadata.version('purepy-conformance')}",
        "message": f"{failed}/{total} gaps",
        "color": "brightgreen" if failed == 0 else "orange",
    }
    return f"{json.dumps(data)}\n"


def report(heading: str, tests: set[str]) -> None:
    if len(tests) > 0:
        print(f"{heading}:")
        for test in sorted(tests):
            print(f"  {test}")


def main() -> None:
    parser = argparse.ArgumentParser(
        description="Type-check PurePy conformance suite with cosi against expected failures"
    )
    parser.add_argument("cosi", type=pathlib.Path, help="cosi executable")
    parser.add_argument(
        "--update", action="store_true", help="record failing tests as expected failures and rewrite badge"
    )
    args = parser.parse_args()
    type_checker = shlex.join([str(args.cosi.resolve()), "--check"])
    runner = purepy_conformance.check_conformance(["--type-checker", type_checker, "--no-run"])
    failed = set(runner.failed)
    compliance = badge(len(failed), runner.passed + len(failed))
    if args.update:
        EXPECTED_FAILURES.write_text("".join(f"{test}\n" for test in sorted(failed)))
        COMPLIANCE.write_text(compliance)
        return
    expected = set(EXPECTED_FAILURES.read_text().splitlines())
    print()
    report("Unexpected failures", failed - expected)
    report("Unexpected passes", expected - failed)
    stale = COMPLIANCE.read_text() != compliance
    if stale:
        print(f"Badge out of date ({COMPLIANCE.name})")
    if failed != expected or stale:
        sys.exit(1)
    print(f"All {len(expected)} failures expected")


if __name__ == "__main__":
    main()
