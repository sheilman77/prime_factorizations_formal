"""Render the shared Lean module header for generated certificates."""


def module_header(*imports: str, declarations: bool = True) -> str:
    lines = ["module", ""]
    lines.extend(f"public import {name}" for name in imports)
    if declarations:
        lines.extend(["", "@[expose] public section"])
    return "\n".join(lines)
