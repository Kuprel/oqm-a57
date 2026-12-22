"""Verify the release manifest and build both source archives, without using Git.

Run python3 package_boundary.py. Maintainers can update the checksums of the
same file list with --refresh after rebuilding and checking all outputs.
"""

import argparse
import hashlib
import re
from pathlib import Path, PurePosixPath
from zipfile import ZIP_DEFLATED, ZipFile, ZipInfo

ROOT = Path(__file__).resolve().parent
MANIFEST = "SHA256SUMS"
OUTPUT = ROOT / "output"


def digest(data):
    return hashlib.sha256(data).hexdigest()


def check(condition, message):
    if not condition:
        raise SystemExit(message)


def read(name):
    path = ROOT / name
    check(path.resolve() == path and path.is_file(), f"Missing or nonlocal file {name}")
    return path.read_bytes()


def release(refresh):
    original = read(MANIFEST)
    files = {}
    for line in original.decode("ascii").splitlines():
        match = re.fullmatch(r"[0-9a-f]{64}  ([A-Za-z0-9._/-]+)", line)
        check(match, f"Malformed manifest entry {line!r}")
        name = match[1]
        raw = PurePosixPath(name)
        check(
            not raw.is_absolute()
            and name == raw.as_posix()
            and not {"..", ".lake", ".git", ".venv", "tmp", "__pycache__"}.intersection(
                raw.parts
            )
            and raw.suffix != ".zip"
            and name != MANIFEST
            and name not in files,
            f"Unexpected release path {name}",
        )
        files[name] = read(name)
    check(list(files) == sorted(files), "Manifest out of order")
    proof_files = {
        path.relative_to(ROOT).as_posix()
        for folder in ("math", "A57", "Witness")
        for path in (ROOT / folder).rglob("*.lean")
    } | {"A57.lean", "Witness.lean"}
    check(
        len(proof_files) == 582 and proof_files <= files.keys(),
        "Incomplete proof source",
    )
    check(
        {
            "A57/Questions.lean",
            "A57/Walk.lean",
            "A57/Spin/Translate.lean",
            "verify-questions.sh",
            "A57/TwoLayer/Actual.lean",
            "A57/TwoLayer/Finish.lean",
            "A57/TwoLayer/Fold.lean",
            "A57/TwoLayer/Orders.lean",
            "A57/Twenty.lean",
            "A57/Sixteen.lean",
            "A57/PrimeOrders.lean",
            "A57/Equal.lean",
            "A57/Equal/Table.lean",
            "A57/Equal/Planes.lean",
            "A57/Twenty/Table04.lean",
            "A57/Growth.lean",
            "examples/jepa-Twenty.tex",
            "examples/jepa-Sixteen.tex",
            "examples/jepa-twenty.py",
            "output/questions-verification.txt",
            "Questions.tex",
            "render_questions.py",
            "output/pdf/Questions.pdf",
            "examples/jepa-witness.py",
            "examples/jepa-extend.cpp",
            "examples/jepa-orders.py",
            "examples/jepa-orders.md",
            "output/jepa-order12.g6",
            "output/jepa-order13.g6",
            "output/jepa-orders.txt",
            "A57/Boundary.lean",
            "A57/Hankel.lean",
            "A57/Signs.lean",
            "A57/Gap.lean",
            "A57/Sizes.lean",
            "A57/Parity.lean",
            "A57/Peak.lean",
            "A57/Triple.lean",
            "A57/Spin.lean",
            "A57/Parts.lean",
            "A57/Lift.lean",
            "A57/Powers.lean",
            "A57/Twelve.lean",
            "examples/jepa-Twelve.tex",
            "examples/jepa-twelve.py",
            "examples/jepa-Powers.tex",
            "examples/jepa-powers.py",
            "examples/jepa-Lift.tex",
            "examples/jepa-lift.py",
            "examples/jepa-Parts.tex",
            "examples/jepa-parts.py",
            "examples/jepa-Spin.tex",
            "examples/jepa-spin.py",
            "examples/jepa-Triple.tex",
            "examples/jepa-triple.py",
            "examples/jepa-Peak.tex",
            "A57/Parity/Cases.lean",
            "examples/jepa-Parity.tex",
            "examples/jepa-parity.py",
            "A57/Sizes/Orders.lean",
            "examples/Sizes.tex",
            "examples/sizes.py",
            "A57/Gap/Discounts.lean",
            "examples/Gap.tex",
            "examples/gap.py",
            "A57/Signs/LocalBound.lean",
            "examples/Symmetry.tex",
            "A57/Hankel/Search.lean",
            "examples/Calc.lean",
            "examples/Hankel.tex",
            "A57/Boundary/Unmarked.lean",
            "A57/Boundary/Forgetting.lean",
            "boundary_tables.py",
            "examples/Witness.tex",
            "examples/Hadamard.tex",
            "examples/hadamard.py",
            "examples/cyclic.py",
            "Witness/Orders.lean",
            "Witness/ShortBase.lean",
            "Witness/Exchange.lean",
            "Witness/Compact.lean",
            "examples/Quartic.tex",
            "Witness/Infinite.lean",
            "Witness/Regular.lean",
            "Witness/DenseOrders.lean",
            "Witness/Sublinear.lean",
            "examples/Joint.tex",
            "Witness/Exponents.lean",
            "examples/Many.tex",
            "examples/many.py",
            "examples/joint.py",
            "Witness/Pulses.lean",
            "Witness/Slots.lean",
            "examples/Repeated.tex",
            "examples/repeated.py",
            "Witness/Assembly.lean",
            "examples/large.py",
            "Witness/Example.lean",
            "verify.sh",
            "verify-boundary.sh",
            "README.md",
            "BOUNDARY.md",
            "Boundary.tex",
            "examples/Paper.lean",
            "render.py",
            "output/remaining.md",
            "output/boundary-updates.txt",
            "package_boundary.py",
        }
        <= files.keys(),
        "Missing release component",
    )
    check(
        [name for name in files if name.lower().endswith(".pdf")]
        == ["output/pdf/Questions.pdf"],
        "The release must contain exactly one paper PDF",
    )
    for name, final in [
        ("output/jepa-orders.txt", "Order 12 and 13 survivor checks passed."),
        ("output/questions-verification.txt", "A57 short proof replay passed."),
        ("output/boundary-verification.txt", "A57 verification passed."),
        ("output/boundary-imports.txt", "Standalone A57 import check passed."),
        ("output/boundary-examples.txt", "A57 boundary examples passed."),
    ]:
        check(
            name in files and files[name].rstrip().endswith(final.encode()),
            f"Check {name}",
        )
    checksums = "".join(
        f"{digest(data)}  {name}\n" for name, data in files.items()
    ).encode()
    if refresh:
        (ROOT / MANIFEST).write_bytes(checksums)
    else:
        check(checksums == original, "Checksums differ from the release manifest")
    files[MANIFEST] = checksums
    write_zip(OUTPUT / "A57-boundary.zip", "oqm-a57/", files)
    short = questions(files)
    short[MANIFEST] = "".join(
        f"{digest(data)}  {name}\n" for name, data in sorted(short.items())
    ).encode()
    write_zip(OUTPUT / "A57-questions.zip", "oqm-a57-questions/", short)


def questions(files):
    """The transitive local imports of the main statements."""
    short = {
        name: files[name]
        for name in (
            "lean-toolchain",
            "lake-manifest.json",
            "Questions.tex",
            "output/pdf/Questions.pdf",
            "render_questions.py",
            "render.py",
            "verify-questions.sh",
            "DependencyAudit.lean",
            "examples/jepa-witness.py",
            "Boundary.tex",
            "examples/jepa-twenty.py",
            "output/questions-verification.txt",
        )
    }
    for name in re.findall(
        r"\\input\{(examples/[^}]+\.tex)\}", files["Boundary.tex"].decode()
    ):
        short[name] = files[name]
    todo = ["A57.Questions"]
    seen = set()
    while todo:
        module = todo.pop()
        if module in seen:
            continue
        seen.add(module)
        name = module.replace(".", "/") + ".lean"
        short[name] = files[name]
        todo.extend(
            re.findall(
                r"^import ((?:A57|Witness|math)(?:\.[\w]+)*)$",
                files[name].decode(),
                re.MULTILINE,
            )
        )
    check(len(seen) == 162, "Unexpected number of short-proof modules")
    config = files["lakefile.toml"].split(b"[[lean_lib]]", 1)[0]
    config = config.replace(b'["A57", "Witness"]', b'["A57"]')
    short["lakefile.toml"] = (
        config
        + b"""[[lean_lib]]
name = "math"
globs = ["math.+"]

[[lean_lib]]
name = "Witness"
globs = ["Witness.+"]

[[lean_lib]]
name = "A57"
globs = ["A57.+"]
"""
    )
    short["README.md"] = b"""# Four questions about rank-two average mixing

Brett Kuprel. See [the paper](output/pdf/Questions.pdf) and the
[main statements](A57/Questions.lean). This is partial progress on A57.
The possible orders still have no known simple description.

With Git, Elan and Python 3.11 or later, run the following commands here.

```sh
lake exe cache get
./verify-questions.sh
```

The script checks the five masks and the order-20 tables with Python, builds the 162
local modules needed for A57.Questions, checks the main theorem references
in the 11-page overview and replays their proofs in an empty Lean kernel. See the
[verification record](output/questions-verification.txt).

This archive includes the complete paper and its TeX sources. With Tectonic
installed, run `uv run render_questions.py` to rebuild it.
The [full repository](https://github.com/Kuprel/oqm-a57) also includes
the Lean proofs of the spectral restrictions on pages 132-136, the other
proof modules, the explicit statement checks in examples/Paper.lean and
the full audit. Only that audit checks the thirteen additional theorem
references on pages 10 and 11 and the proof references on pages 12-19
and 26-136.
"""
    return short


def write_zip(dest, prefix, files):
    with ZipFile(dest, "w") as archive:
        for name, data in sorted(files.items()):
            entry = ZipInfo(prefix + name, date_time=(2026, 12, 22, 0, 0, 0))
            entry.create_system = 3
            entry.external_attr = (0o100755 if name.endswith(".sh") else 0o100644) << 16
            archive.writestr(entry, data, compress_type=ZIP_DEFLATED, compresslevel=9)
    with ZipFile(dest) as archive:
        check(archive.testzip() is None, "ZIP integrity failure")
        check(
            archive.namelist() == [prefix + name for name in sorted(files)],
            "Wrong ZIP entries",
        )
        for name, data in files.items():
            check(archive.read(prefix + name) == data, f"Archive mismatch at {name}")
    print(f"{len(files)} files, {dest.name}, SHA-256 {digest(dest.read_bytes())}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--refresh", action="store_true", help="refresh the fixed roster's hashes"
    )
    release(parser.parse_args().refresh)
