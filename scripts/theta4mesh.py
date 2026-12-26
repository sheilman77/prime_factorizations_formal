#!/usr/bin/env python3
"""Check the directed theta and prime-count certificates, or regenerate with --write.

Lean rechecks all proposed values by kernel reduction. This script reuses
the panel boundaries and directed logarithms from the Buchstab certificates.
"""

from argparse import ArgumentParser
from lean_header import module_header

from make_buchstab import (ROOT, SCALE, INITIAL, OPTIONS, prime_table, make_panels,
                           lower_log, upper_log, join)


def data():
    _, bits = prime_table()
    blocks, _ = make_panels(bits)
    r, t, u = 9439, *INITIAL[-2:]
    result = []
    for s, w, k, _, _, _, t0, u0, *rest in blocks:
        assert (t, u) == (t0, u0)
        start = s, w, k, r, t, u
        for _ in range(k):
            e = s + w
            c = bits.count(1, s, e)
            lo, hi = lower_log(s), upper_log(e)
            u += c * hi
            if e > 216000:
                assert 996*SCALE*e <= 1000*t
                assert 1000*u <= 1009*SCALE*s
                assert e*(996*SCALE*hi + 1190*SCALE**2) <= 1000*r*lo**2
                assert 1000*(r+c)*hi**2 <= s*(1009*SCALE*lo + 1100*SCALE**2)
            t += c * lo
            r += c
            s = e
        assert (t, u) == tuple(rest[-2:])
        result.append(start + (r, t, u))
    assert r == 5761455
    return result


def sources(blocks):
    namespace = "Arratia.Theta4.Mesh"
    groups = [(i, min(i+40, len(blocks))) for i in range(0, len(blocks), 40)]
    for group, (i, j) in enumerate(groups):
        body = (
            f"{module_header('Arratia.Theta4Mesh')}\n\n"
            "/-! Directed theta and prime-count bounds on consecutive panels. -/\n"
            f"namespace {namespace}\n\n{OPTIONS}"
            "set_option maxHeartbeats 30000000\n\n"
        )
        for r in range(i, j):
            values = " ".join(map(str, blocks[r]))
            body += f"theorem certificate{r} : check {values} = true := by\n  decide +kernel\n\n"
        yield f"Theta4Blocks{group}", body + f"end {namespace}\n"

    def interval(i, j):
        s, w, k = blocks[j-1][:3]
        values = (blocks[i][0], s+w*k) + blocks[i][3:6] + blocks[j-1][-3:]
        return "Span " + " ".join(map(str, values))

    imports = [f"Arratia.Theta4Blocks{group}" for group in range(len(groups))]
    body = module_header("Arratia.Theta4MeshProof", *imports) + "\n"
    body += (
        "\n/-! Concatenate all grouped panel certificates. -/\n"
        f"namespace {namespace}\n\n{OPTIONS}"
        "set_option maxHeartbeats 10000000\n\n"
    )
    for group, (i, j) in enumerate(groups):
        nodes = [
            f"(checked (by decide) (by decide) (by decide) certificate{r})"
            for r in range(i, j)
        ]
        tree = join(nodes).replace(" (join ", "\n    (join ")
        body += f"theorem interval{group} : {interval(i,j)} :=\n  {tree}\n\n"
    tree = join([f"interval{i}" for i in range(len(groups))])
    body += f"theorem intervals : {interval(0,len(blocks))} :=\n  {tree}\n\nend {namespace}\n"
    yield "Theta4Intervals", body


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    blocks = data()
    for stem, body in sources(blocks):
        path = ROOT / (stem + ".lean")
        if args.write:
            path.write_text(body, encoding="utf-8", newline="\n")
        elif path.read_text(encoding="utf-8") != body:
            raise SystemExit("Different file " + str(path))
    print(f"Checked {len(blocks)} groups of panels.")


if __name__ == "__main__":
    main()
