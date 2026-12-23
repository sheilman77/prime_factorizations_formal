#!/usr/bin/env python3
"""Compare local Lake sources to the stored dependency source inventory."""
import argparse
from hashlib import sha256
import json
import os
from pathlib import Path

project = Path(__file__).resolve().parents[1]
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("packages", nargs="?", type=Path, default=project / ".lake/packages")
args = parser.parse_args()
pinned = json.loads((project / "lake-manifest.json").read_text(encoding="utf-8"))
commits = {pkg['name']: pkg['rev'] for pkg in pinned["packages"]}
inventory = json.loads((project / "docs/DependencyProvenance.json").read_text(encoding="utf-8"))
files = lean = links = 0
failures = []
for package in inventory['packages']:
    name = package['package']
    root = args.packages / name
    if commits.get(name) != package['requested_commit']:
        failures.append(f"{name} revision differs")
    seen = set()
    for item in package['files']:
        rel = item['path']
        seen.add(rel)
        path = root / rel
        if path.is_symlink():
            links += 1
            data = os.readlink(path).encode()
        elif path.is_file():
            files += 1
            lean += int(rel.endswith('.lean'))
            data = path.read_bytes()
        else:
            failures.append(f"{name}/{rel} missing")
            continue
        if sha256(data).hexdigest() != item['official_sha256']:
            failures.append(f"{name}/{rel} digest differs")
    for item in package['summary'].get('nonregular_archive_members', []):
        rel = item['path']
        path = root / rel
        if item['type'] == 'symbolic_link' and path.is_symlink() and os.readlink(path) == item['official_target']:
            links += 1
        else:
            failures.append(f"{name}/{rel} nonregular member differs")
    for folder, dirs, entries in os.walk(root):
        dirs[:] = [d for d in dirs if d not in (".git", ".lake")]
        for entry in entries:
            rel = (Path(folder) / entry).relative_to(root).as_posix()
            if entry.endswith(".lean") and rel not in seen:
                failures.append(f"{name}/{rel} unexpected Lean file")
if {p['package'] for p in inventory['packages']} != set(commits):
    failures.append("Different sets of packages")
if failures:
    raise SystemExit("\n".join(failures))
print(f"PASS: {len(commits)} pinned revisions, {files} regular files including {lean} Lean sources, {links} symbolic links.")
print("Inputs were compared against stored source digests. Compiled artifacts and the toolchain are outside this comparison.")
