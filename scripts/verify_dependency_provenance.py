#!/usr/bin/env python3
"""Compare an installed dependency tree with a pinned official source archive.

The archive is read without extracting files. Dependencies are never modified.
The exit status is zero only if every official regular file matches, there are
no missing files, all symbolic-link targets agree, and there are no additional
local Lean sources. A supplied project manifest must pin the requested commit.
"""

import argparse
import datetime
import hashlib
import json
import os
from pathlib import Path, PurePosixPath
import tarfile


def sha256(data):
    return hashlib.sha256(data).hexdigest()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--archive", required=True, type=Path)
    parser.add_argument("--installed", required=True, type=Path)
    parser.add_argument("--commit", required=True)
    parser.add_argument("--repository", default="leanprover-community/mathlib4")
    parser.add_argument("--package", default="mathlib")
    parser.add_argument("--project-manifest", type=Path)
    parser.add_argument("--output", required=True, type=Path)
    args = parser.parse_args()
    repository_parts = PurePosixPath(args.repository).parts
    if len(repository_parts) != 2 or ".." in repository_parts:
        raise ValueError("Expected a GitHub repository in owner/name form")
    prefix = repository_parts[1] + "-" + args.commit
    entries = []
    paths = set()
    nonregular = []
    with tarfile.open(args.archive, "r:gz") as source:
        for member in source:
            path = PurePosixPath(member.name)
            if path.is_absolute() or ".." in path.parts or path.parts[0] != prefix:
                raise ValueError("Unexpected archive path: " + member.name)
            if member.isdir():
                continue
            relative = path.relative_to(prefix).as_posix()
            if relative in paths:
                raise ValueError("Duplicate archive path: " + relative)
            paths.add(relative)
            if not member.isfile():
                item = {"path": relative, "type": repr(member.type)}
                local = args.installed / relative
                if member.issym():
                    item["type"] = "symbolic_link"
                    item["official_target"] = member.linkname
                    if local.is_symlink():
                        item["installed_target"] = os.readlink(local)
                        item["status"] = "equal" if os.readlink(local) == member.linkname else "different"
                    else:
                        item["status"] = "missing" if not local.exists() else "different"
                else:
                    item["status"] = "unsupported"
                nonregular.append(item)
                continue
            with source.extractfile(member) as handle:
                expected = handle.read()
            item = {
                "path": relative,
                "size_bytes": len(expected),
                "official_sha256": sha256(expected),
            }
            local = args.installed / relative
            if not local.is_file():
                item["status"] = "missing"
            else:
                actual = local.read_bytes()
                item["status"] = "equal" if expected == actual else "different"
                if expected != actual:
                    item["installed_sha256"] = sha256(actual)
                    item["installed_size_bytes"] = len(actual)
                if local.is_symlink():
                    item["installed_symlink_target"] = str(local.resolve())
            entries.append(item)
    entries.sort(key=lambda item: item["path"])
    installed_paths = set()
    for base, directories, files in os.walk(args.installed, followlinks=False):
        if Path(base) == args.installed:
            directories[:] = [name for name in directories if name not in {".lake", ".git"}]
        for name in files:
            installed_paths.add((Path(base) / name).relative_to(args.installed).as_posix())
    extra = sorted(installed_paths - paths)
    missing = [item["path"] for item in entries if item["status"] == "missing"]
    different = [item["path"] for item in entries if item["status"] == "different"]
    lean = [item for item in entries if item["path"].endswith(".lean")]
    mathlib = [item for item in lean if item["path"].startswith("Mathlib/")]
    manifest_bytes = "".join(
        item["official_sha256"] + "  " + item["path"] + "\n" for item in entries
    ).encode("utf-8")
    summary = {
        "official_regular_files": len(entries),
        "equal_regular_files": sum(item["status"] == "equal" for item in entries),
        "official_lean_sources": len(lean),
        "equal_lean_sources": sum(item["status"] == "equal" for item in lean),
        "official_mathlib_directory_lean_sources": len(mathlib),
        "equal_mathlib_directory_lean_sources": sum(item["status"] == "equal" for item in mathlib),
        "different_files": different,
        "missing_files": missing,
        "extra_local_files_outside_build_and_git": extra,
        "extra_local_lean_sources": [path for path in extra if path.endswith(".lean")],
        "official_symbolic_links": sum(item["type"] == "symbolic_link" for item in nonregular),
        "equal_symbolic_links": sum(item["type"] == "symbolic_link" and item["status"] == "equal" for item in nonregular),
        "nonregular_archive_members": nonregular,
    }
    report = {
        "schema": "arratia.dependency-source-provenance.v1",
        "checked_at_utc": datetime.datetime.now(datetime.timezone.utc).isoformat(),
        "source_url": "https://codeload.github.com/" + args.repository + "/tar.gz/" + args.commit,
        "package": args.package,
        "requested_commit": args.commit,
        "archive_sha256": sha256(args.archive.read_bytes()),
        "archive_size_bytes": args.archive.stat().st_size,
        "archive_root": prefix,
        "installed_source_root": str(args.installed.resolve()),
        "method": "Direct byte equality; SHA-256 digests recorded as evidence. No extraction or dependency writes.",
        "excluded_local_inventory_roots": [".lake", ".git"],
        "official_file_digest_manifest_sha256": sha256(manifest_bytes),
        "summary": summary,
        "files": entries,
    }
    pin_mismatch = False
    if args.project_manifest:
        project_bytes = args.project_manifest.read_bytes()
        project = json.loads(project_bytes)
        package_entries = [entry for entry in project["packages"] if entry["name"] == args.package]
        report["project_manifest"] = {
            "path": str(args.project_manifest.resolve()),
            "sha256": sha256(project_bytes),
            "package_entries": package_entries,
            "pins_requested_commit": len(package_entries) == 1 and package_entries[0].get("rev") == args.commit,
        }
        pin_mismatch = not report["project_manifest"]["pins_requested_commit"]
    args.output.parent.mkdir(parents=True, exist_ok=True)
    args.output.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8", newline="\n")
    print(json.dumps(summary, indent=2))
    return int(bool(pin_mismatch or missing or different or summary["extra_local_lean_sources"]
                    or any(item["status"] != "equal" for item in nonregular)))


if __name__ == "__main__":
    raise SystemExit(main())
