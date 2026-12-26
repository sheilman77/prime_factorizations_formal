#!/usr/bin/env python3
"""Check the Buchstab sieve and mesh literals. Use --write to regenerate.

This helper only proposes integers for the Lean files. Each certificate
is checked by Lean independently of this script and of Python's sieve.
Run from any directory with Python 3.10 or later. Allow 200 MB of RAM.
"""

from argparse import ArgumentParser
from pathlib import Path
from textwrap import wrap
from lean_header import module_header

ROOT = Path(__file__).resolve().parents[1] / "Arratia"
END = 100_000_000
D = 10**12
SCALE = 10**9
INITIAL = (48828213561, 48828222090, 10921279834, 97922 * SCALE, 100000 * SCALE)
OPTIONS = "set_option maxRecDepth 50000\n"
DIGITS = 16


def prime_table():
    ds = []
    for n in range(2, 10_001):
        if all(n % q for q in ds):
            ds.append(n)
    assert len(ds) == 1229
    # The table for the one-bit rough sieve also removes each sieving prime.
    survivors = bytearray([1]) * (END + 1)
    survivors[0] = 0
    for q in ds:
        survivors[q::q] = bytes(END // q)
    return ds, survivors


def join(xs, depth=0, multiline=False):
    if len(xs) == 1:
        return xs[0]
    mid = len(xs) // 2
    left = join(xs[:mid], depth + 1, multiline)
    right = join(xs[mid:], depth + 1, multiline)
    space = "\n" + "  " * (depth + 2) if multiline and len(xs) > 2 else " "
    return f"(join {left}{space}{right})"


def count_sources(ds, bits):
    namespace = "Arratia.Buchstab.Bits"
    literal = "\n  ".join(wrap(str(ds), 95))
    yield "BuchstabTable", (
        f"{module_header('Arratia.BuchstabBits')}\n\n"
        "/-! A fixed table used by the segmented kernel checks.\n"
        "Its exact membership and length are proved in BuchstabMembership. -/\n"
        f"namespace {namespace}\n\n"
        "set_option maxRecDepth 50000 in\n"
        f"def ds : List ℕ :=\n  {literal}\n\nend {namespace}\n"
    )
    counts = [bits.count(1, s, s + 10**6) for s in range(1, END, 10**6)]
    assert sum(counts) == 5_760_227
    for group in range(10):
        body = (
            f"{module_header('Arratia.BuchstabTable')}\n\n"
            "/-! Ten consecutive blocks of one million positions. -/\n"
            f"namespace {namespace}\n\n{OPTIONS}"
            "set_option maxHeartbeats 20000000\n\n"
        )
        for i in range(10 * group, 10 * group + 10):
            body += (
                f"theorem block_{i:02d} : batches ds 250000 {1+10**6*i} 4 = "
                f"{counts[i]} := by decide +kernel\n\n"
            )
        yield f"BuchstabBlocks{group}", body + f"end {namespace}\n"

    # Only the middle portion of the checkpoint consists of generated joins.
    template = (ROOT / "BuchstabCheckpoint.lean").read_text(encoding="utf-8")
    prefix, rest = template.split("theorem tenMillion_0", 1)
    _, suffix = rest.split("theorem rough_checkpoint", 1)
    body = prefix
    for i in range(10):
        total = sum(counts[10*i:10*i+10])
        nodes = [
            f"(span (s:={j*10**6+1}) (by decide) block_{j:02d})"
            for j in range(10*i, 10*i + 10)
        ]
        body += (
            f"theorem tenMillion_{i} : Span {i*10**7+1} {(i+1)*10**7+1} {total} :=\n"
            f"  {join(nodes, multiline=True)}\n\n"
        )
    nodes = [f"tenMillion_{i}" for i in range(10)]
    body += (
        "theorem checkedBlocks : Span 1 100000001 5760227 :=\n"
        f"  {join(nodes, multiline=True)}\n\n\ntheorem rough_checkpoint"
    )
    yield "BuchstabCheckpoint", body + suffix


def lower_log(q):
    k = q.bit_length() - 1
    a, b = q - 2**k, q + 2**k
    return 693147180*k + 2*SCALE*a*(3*b*b+a*a) // (3*b**3)


def upper_log(q):
    return lower_log(q) + 2_000_000 + q.bit_length()


def make_panels(bits):
    # This whole region lies above every sieving prime, so the bits here
    # are exactly the prime indicator.
    s = 98304
    a, b, l, t, u = INITIAL
    blocks = []
    panel_count = 0
    while s < END:
        w = 32 << (s.bit_length() - 17)
        width = min(262144, s & -s, w * 512, END - s)
        w = min(w, width)
        k = width // w
        assert k > 0 and w // DIGITS + 1 < 65535
        start = (s, w, k, a, b, l, t, u)
        for _ in range(k):
            e = s + w
            c = bits.count(1, s, e)
            a = a * (s - c) // s
            b = b * e // (e + c) + 1
            l += lower_log(s) * c // e
            t += lower_log(s) * c
            u += upper_log(e) * c
            assert e <= 216000 or 1000*u <= 1017*SCALE*s
            assert 561000000*D <= a*lower_log(s)
            s = e
        panel_count += k
        blocks.append(start + (a, b, l, t, u))
    return blocks, panel_count


def mesh_sources(blocks):
    namespace = "Arratia.Buchstab.Mesh"
    groups = [(i, min(i + 40, len(blocks))) for i in range(0, len(blocks), 40)]
    for group, (i, j) in enumerate(groups):
        body = (
            f"{module_header('Arratia.BuchstabMesh')}\n\n"
            "/-! Grouped panel certificates for consecutive half-open intervals. -/\n"
            f"namespace {namespace}\n\n{OPTIONS}"
            "set_option maxHeartbeats 30000000\n\n"
        )
        for r in range(i, j):
            values = " ".join(map(str, blocks[r]))
            body += f"theorem certificate{r} : check {values} = true := by\n  decide +kernel\n\n"
        yield f"BuchstabMeshBlocks{group}", body + f"end {namespace}\n"

    def interval(i, j):
        s, w, k = blocks[j-1][:3]
        values = (blocks[i][0], s+w*k) + blocks[i][3:8] + blocks[j-1][-5:]
        return "Span " + " ".join(map(str, values))

    imports = [f"Arratia.BuchstabMeshBlocks{group}" for group in range(len(groups))]
    body = module_header("Arratia.BuchstabMeshProof", *imports) + "\n"
    body += (
        "\n/-! Concatenate all grouped panel certificates. -/\n"
        f"namespace {namespace}\n\n{OPTIONS}"
        "set_option maxHeartbeats 10000000\n\n"
    )
    for group, (i, j) in enumerate(groups):
        nodes = [
            f"(checked (by decide) (by decide) (by decide) (by decide) certificate{r})"
            for r in range(i, j)
        ]
        tree = join(nodes).replace(" (join ", "\n    (join ")
        body += f"theorem interval{group} : {interval(i,j)} :=\n  {tree}\n\n"
    tree = join([f"interval{i}" for i in range(len(groups))])
    body += f"theorem intervals : {interval(0,len(blocks))} :=\n  {tree}\n\nend {namespace}\n"
    yield "BuchstabMeshIntervals", body


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true", help="write changed source files")
    args = parser.parse_args()
    ds, bits = prime_table()
    blocks, panels = make_panels(bits)
    sources = [*count_sources(ds, bits), *mesh_sources(blocks)]
    print(f"{len(ds)} sieve primes, {len(blocks)} mesh blocks, {panels} panels.")
    failures = []
    for module, body in sources:
        path = ROOT / (module + ".lean")
        if path.exists() and path.read_bytes() == body.encode("utf-8"):
            continue
        if args.write:
            path.write_bytes(body.encode("utf-8"))
            print("Updated", path)
        else:
            failures.append(path.name)
    if failures:
        raise SystemExit("Mismatch in " + ", ".join(failures))
    print(f"Checked {len(sources)} files.")


if __name__ == "__main__":
    main()
