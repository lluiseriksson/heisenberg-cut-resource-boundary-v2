"""AST Zero-Float Audit for exact verification scripts and pytest suites.

Enforces that zero-float exact verification modules contain:
  - ZERO floating-point numeric literals (`ast.Constant` with `isinstance(v, float)`)
  - ZERO calls to `float(...)`
  - ZERO imports of floating-point numerical libraries (`numpy`, `scipy`, `math`, `cmath`, `mpmath`)
"""
from __future__ import annotations

import ast
import pathlib
import sys

FORBIDDEN_IMPORTS = {"numpy", "scipy", "math", "cmath", "mpmath"}
TARGET_FILES = [
    pathlib.Path("src/exact_verify.py"),
    pathlib.Path("tests/test_heisenberg_cut.py"),
]


def audit_file(path: pathlib.Path) -> list[str]:
    source = path.read_text(encoding="utf-8")
    tree = ast.parse(source, filename=str(path))
    violations: list[str] = []

    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, float):
            violations.append(f"{path}:{node.lineno}: forbidden float literal {node.value!r}")
        elif isinstance(node, ast.Call) and isinstance(node.func, ast.Name) and node.func.id == "float":
            violations.append(f"{path}:{node.lineno}: forbidden call to float()")
        elif isinstance(node, ast.Import):
            for alias in node.names:
                root = alias.name.split(".")[0]
                if root in FORBIDDEN_IMPORTS:
                    violations.append(f"{path}:{node.lineno}: forbidden import {alias.name!r}")
        elif isinstance(node, ast.ImportFrom) and node.module:
            root = node.module.split(".")[0]
            if root in FORBIDDEN_IMPORTS:
                violations.append(f"{path}:{node.lineno}: forbidden from-import {node.module!r}")
    return violations


def run_audit(repo_root: pathlib.Path | None = None) -> list[str]:
    root = repo_root or pathlib.Path(__file__).resolve().parent.parent
    all_violations: list[str] = []
    for rel in TARGET_FILES:
        fpath = root / rel
        if not fpath.is_file():
            all_violations.append(f"Missing required exact file: {fpath}")
        else:
            all_violations.extend(audit_file(fpath))
    return all_violations


def main() -> int:
    violations = run_audit()
    if violations:
        for v in violations:
            print(f"ZERO-FLOAT AUDIT FAIL: {v}", file=sys.stderr)
        return 1
    print(f"AST ZERO-FLOAT AUDIT PASSED: {len(TARGET_FILES)} files, 0 float literals, 0 float() calls, 0 float-lib imports.")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
