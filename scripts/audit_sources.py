#!/usr/bin/env python3
"""Reject unchecked placeholders in the delivered project sources.

This textual check supplements tests/AxiomAudit.lean, which inspects actual
transitive kernel dependencies. Comments and strings are ignored here.
"""
from pathlib import Path
import re
import sys

ROOT = Path(__file__).resolve().parents[1]


def without_comments_and_strings(source: str) -> str:
    output = []
    i = depth = 0
    in_string = False
    while i < len(source):
        pair = source[i:i + 2]
        if depth:
            if pair == '/-':
                depth += 1
                i += 2
            elif pair == '-/':
                depth -= 1
                i += 2
            else:
                output.append('\n' if source[i] == '\n' else ' ')
                i += 1
        elif in_string:
            if source[i] == '\\':
                i += 2
            elif source[i] == '"':
                in_string = False
                i += 1
            else:
                output.append('\n' if source[i] == '\n' else ' ')
                i += 1
        elif pair == '/-':
            depth = 1
            i += 2
        elif pair == '--':
            end = source.find('\n', i)
            i = len(source) if end == -1 else end
        elif source[i] == '"':
            in_string = True
            i += 1
        else:
            output.append(source[i])
            i += 1
    return ''.join(output)


def main() -> int:
    files = [ROOT / 'Arratia.lean', *sorted((ROOT / 'Arratia').glob('*.lean'))]
    imports = set(re.findall(r'^(?:public )?import Arratia\.(\w+)\s*$', files[0].read_text(encoding="utf-8"), re.M))
    expected = {p.stem for p in files[1:]}
    if imports != expected:
        print(f'Root import list differs from project sources: {sorted(imports ^ expected)}', file=sys.stderr)
        return 1
    forbidden = re.compile(r'\b(sorry|admit|axiom|native_decide|implemented_by)\b')
    failures = []
    checks = [ROOT / 'tests/Statement.lean', ROOT / 'ArratiaEquivalence.lean',
              ROOT / 'ArratiaStatementCheck.lean']
    # The Mathlib-only translation must be exactly the one applied in the
    # project. Compare from the shared namespace up to the first axiom print.
    standalone, application = (p.read_text(encoding='utf-8') for p in checks[1:])
    start = 'namespace ArratiaStatementCheck\n'
    shared, sep, _ = standalone.partition('\n#print axioms ')
    body = shared.partition(start)[2].rstrip()
    if not sep or 'theorem equivalent ' not in body or start + body + '\n' not in application:
        failures.append('The statement checks must share their definitions and equivalence proof.')
    if re.search(r'^(?:public )?import (?!Mathlib(?:\.|$))', standalone, re.M):
        failures.append('ArratiaEquivalence.lean must use only Mathlib imports.')
    # This catches accidental statement drift before the expensive build.
    # Palomar separately compares the elaborated declarations.
    challenge, solution, original = (
        without_comments_and_strings((ROOT / name).read_text(encoding='utf-8'))
        for name in ('Challenge.lean', 'Solution.lean', 'Arratia/OnePrime.lean')
    )

    def signature(source, name):
        _, found, body = source.partition('theorem ' + name + ' ')
        header, marker, _ = body.partition(':= by')
        if not found or not marker:
            failures.append(f'Cannot find statement of {name}.')
        return header.split()

    target = 'ArratiaSubmission.main_result'
    if not (signature(challenge, target) == signature(solution, target)
            == signature(original, 'arratia_one_prime')):
        failures.append('The challenge, solution and original theorem signatures differ.')
    if re.search(r'^(?:public )?import (?!Mathlib\.)', challenge, re.M):
        failures.append('Challenge.lean must use only Mathlib imports.')
    if re.findall(r'^(?:public )?import (\S+)', solution, re.M) != ['Arratia.OnePrime']:
        failures.append('Solution.lean must import only Arratia.OnePrime.')
    if forbidden.findall(challenge) != ['sorry']:
        failures.append('Expected just the single placeholder in Challenge.lean.')
    for path in files + checks + [ROOT / 'Solution.lean']:
        stripped = without_comments_and_strings(path.read_text(encoding="utf-8"))
        for match in forbidden.finditer(stripped):
            line = stripped.count('\n', 0, match.start()) + 1
            failures.append(f'{path.relative_to(ROOT)}:{line}: {match.group()}')
    if failures:
        print('\n'.join(failures), file=sys.stderr)
        return 1
    print(f'PASS: scanned {len(files)} project modules, the solution and {len(checks)} statement checks. '
          'Root imports and theorem signatures match. Only the challenge has a placeholder.')
    return 0


if __name__ == '__main__':
    raise SystemExit(main())
