"""Check the standalone A57 project after lake build Witness.

Run python3 -I check_imports.py. Uses only the Python 3.9+ standard library.
The separate Lean proof check is ./verify.sh.
"""
import json
import os
import re
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent


def check(ok, message):
    if not ok:
        raise SystemExit(message)


def run(*command):
    return subprocess.run(command, text=True, stdout=subprocess.PIPE, check=True).stdout.strip()


def local(p):
    return Path(p).resolve().relative_to(ROOT)


def verify():
    # An inherited path cannot supply missing sources.
    cfg = (ROOT / "lakefile.toml").read_text(encoding="utf-8")
    manifest = json.loads((ROOT / "lake-manifest.json").read_text(encoding="utf-8"))
    check(cfg.count("[[require]]") == 1 and
          '[[require]]\nname = "mathlib"\ngit = "https://github.com/leanprover-community/mathlib4.git"' in cfg,
          "Expected Mathlib as the only direct package")
    check(manifest["packagesDir"] == ".lake/packages", "External package directory")
    revisions = {p["name"]: p for p in manifest["packages"]}
    check(len(revisions) == len(manifest["packages"]) == 9, "Unexpected package set")
    check([p["name"] for p in revisions.values() if not p["inherited"]] == ["mathlib"],
          "Unexpected direct dependency")
    for name, package in sorted(revisions.items()):
        check(package["type"] == "git" and re.fullmatch(r"[A-Za-z0-9_-]+", name)
              and re.fullmatch(r"https://github\.com/leanprover(?:-community)?/[\w.-]+", package["url"])
              and re.fullmatch("[a-f0-9]{40}", package["rev"]), f"Unexpected package {name}")
        package_dir = Path(".lake/packages") / name
        check(local(package_dir) == package_dir, f"External package path for {name}")
        check(run("git", "-C", str(package_dir), "rev-parse", "HEAD") == package["rev"],
              f"Different revision for {name}")
        print("Pinned", name, package["rev"])

    srcs = [Path("A57.lean"), Path("Witness.lean")]
    for folder in ("math", "A57", "Witness"):
        srcs.extend(sorted(Path(folder).rglob("*.lean")))
    modules = {str(p.with_suffix("")).replace(os.sep, "."): p for p in srcs}
    check(len(modules) == len(srcs) == 582, "Expected 582 project modules")
    tools = [Path(p) for p in ("Audit.lean", "DependencyAudit.lean", "Demo.lean",
                              "research/structure/Demo.lean", "examples/Checks.lean",
                              "examples/Calc.lean", "examples/Paper.lean")]
    for path in srcs + tools:
        check(local(path) == path and path.is_file(), f"Missing or external {path}")

    lean = (Path(run("lean", "--print-prefix")) / "lib/lean").resolve().parent.parent
    built = ROOT / ".lake/build/lib/lean"
    pkg_dirs = {ROOT / ".lake/packages" / p for p in revisions}
    expected = {lean / "lib/lean", built} | {p / ".lake/build/lib/lean" for p in pkg_dirs}
    observed = [Path(p).resolve() for p in os.environ["LEAN_PATH"].split(os.pathsep)]
    check(set(observed) == expected, f"Unexpected Lean search paths {set(observed) ^ expected}")
    for p in os.environ.get("LEAN_SRC_PATH", "").split(os.pathsep):
        source = Path(p).resolve()
        check(source in pkg_dirs or source == ROOT or source.is_relative_to(lean / "src/lean"),
              f"External source path {source}")
    print("Lean paths confined to this checkout, its pinned packages and the toolchain.")

    graph = {}
    edges = 0
    for path in srcs + tools:
        name = str(path.with_suffix("")).replace(os.sep, ".")
        imports = re.findall(r"^import\s+([\w.]+)\s*$", path.read_text(encoding="utf-8"), re.MULTILINE)
        check(imports, f"No imports in {path}")
        graph[name] = set(imports).intersection(modules)
        # Ask the compiler to resolve the imports. Some versions report Init twice.
        entries = {Path(p).resolve() for p in run("lean", "--deps", str(path)).splitlines()}
        init = lean / "lib/lean/Init.olean"
        entries.discard(init)
        needed = set()
        for target in imports:
            if target == "Init":
                check(init.is_file(), "Missing prelude")
                continue
            if target in modules:
                src = modules[target]
                parent = built
            elif target == "Lean":
                src = Path("Lean.lean")
                parent = lean / "lib/lean"
            elif target.startswith("Mathlib."):
                src = Path(*target.split(".")).with_suffix(".lean")
                parent = ROOT / ".lake/packages/mathlib/.lake/build/lib/lean"
            else:
                raise SystemExit(f"Unresolved import {target} in {path}")
            needed.add(parent / src.with_suffix(".olean"))
        check(entries == needed and all(q.is_file() for q in needed),
              f"Unexpected import resolution at {path} {entries ^ needed}")
        edges += len(graph[name])
    todo, seen = ["Witness"], set()
    while todo:
        top = todo.pop()
        if top not in seen:
            seen.add(top)
            todo.extend(graph[top])
    check(seen == set(modules), f"Unreachable project files {set(modules) - seen}")
    print(f"All {len(seen)} proof modules reachable from Witness and present as local source.")
    print(f"Checked compiler import resolution for {len(graph)} files, including {edges} local imports.")
    print("Standalone A57 import check passed.")


if __name__ == "__main__":
    os.chdir(ROOT)
    if sys.argv[1:] == ["--lake"]:
        verify()
    elif not sys.argv[1:]:
        for key in ("LEAN_PATH", "LEAN_SRC_PATH", "LAKE_PACKAGES_DIR"):
            os.environ.pop(key, None)
        os.execvp("lake", ["lake", "env", sys.executable, "-I", "check_imports.py", "--lake"])
    else:
        sys.exit("Run python3 -I check_imports.py.")
