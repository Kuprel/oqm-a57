# /// script
# requires-python = ">=3.11"
# dependencies = ["pypdf==7.4.1", "reportlab==5.1.3"]
# ///
"""Build the complete paper. Run uv run render_questions.py with Tectonic on PATH."""

import re
import subprocess
from io import BytesIO
from pathlib import Path
from tempfile import TemporaryDirectory

from pypdf import PdfReader, PdfWriter
from pypdf.annotations import Link

from render import ROOT, marks

SECTIONS = {
    "The four questions": "Main results and proof guide",
    "Two marked vertices": "Theorems A and B",
    "Exact computation": "Algorithms and examples",
    "A symmetry restriction": "Theorem S    /    Symmetries",
    "Four distinct rows": "Theorem Q    /    Quartic family",
    "A graph checked in Lean": "Theorem Q5    /    Verified example",
    "Orders with any odd part": "Theorem H    /    Orders",
    "Repeated eigenvalues": "Theorem R    /    Repeated roots",
    "Executable counting": "Theorem C    /    Rational counting",
    "A gap above the cycle": "Theorem G    /    The lower bound",
    "Shorter column codes": "Theorem J    /    Improved bounds",
    "Many distinct orders": "Theorem M    /    Counting orders",
    "An order formula": "Theorem U    /    An order formula",
    "Reduction modulo two": "Theorem P    /    Reduction modulo two",
    "The degree bound at odd orders": "Theorem E    /    The degree bound",
    "Odd orders need four states": "Theorem T    /    Odd orders",
    "Unboundedly many states": "Theorem D    /    Unbounded states",
    "A spanning permutation": "Theorem F    /    Spanning permutations",
    "A stronger test at odd orders": "Theorem L    /    A stronger test at odd orders",
    "All powers of two": "Theorem W    /    All powers of two",
    "The odd part three": "Theorem V    /    The odd part three",
    "One more bit": "Theorem X    /    The odd part five",
    "Equal state classes": "Theorem Y    /    Equal state classes",
    "Two states without integer roots": "Theorem Z    /    Two states",
    "Two states at four times a prime": "Theorem N    /    Two states",
    "Two states up to order 128": "Theorem K    /    Equal classes",
    "Scope of verification": "Verification and references",
}


def paper_pages():
    """Expand just the page-bearing inputs, preserving each source proof record."""
    overview = (ROOT / "Questions.tex").read_text(encoding="utf-8")
    if overview.count(r"\input{Boundary.tex}") != 1:
        raise ValueError("Expected one set of detailed proofs")
    proofs = re.sub(
        r"\\input\{(examples/[^}]+\.tex)\}",
        lambda m: (ROOT / m[1]).read_text(encoding="utf-8"),
        (ROOT / "Boundary.tex").read_text(encoding="utf-8"),
    )
    start, end = overview.split(r"\newpage"), proofs.split(r"\newpage")
    if (len(start), len(end)) != (11, 127):
        raise ValueError("Check the overview and detailed page counts")
    pages = start + end
    titles, targets = [], []
    for i, page in enumerate(pages, 1):
        (title,) = re.findall(r"^% page \| (.*)$", page, re.MULTILINE)
        titles.append(title)
        proof = re.search(r"^% proof (\S+)", page, re.MULTILINE)
        if bool(proof) != (i <= 19 or 26 <= i <= 136):
            raise ValueError(f"Unexpected proof map on page {i}")
        targets.append(proof[1] if proof else None)
    if [title for title in titles if title in SECTIONS] != list(SECTIONS):
        raise ValueError("Check the order of the bookmarked sections")
    return titles, targets


def render():
    titles, targets = paper_pages()
    folder = ROOT / "tmp/pdfs"
    folder.mkdir(parents=True, exist_ok=True)
    with TemporaryDirectory(prefix="jepa-", dir=folder) as temp:
        subprocess.run(
            ["tectonic", "--outdir", temp, "--keep-logs", "Questions.tex"],
            cwd=ROOT,
            check=True,
        )
        log = (Path(temp) / "Questions.log").read_text(encoding="utf-8")
        if re.search(
            r"Overfull \\[hv]box|undefined references|Missing character|multiply defined",
            log,
        ):
            raise ValueError("Unresolved TeX layout error")
        src = PdfReader(BytesIO((Path(temp) / "Questions.pdf").read_bytes()))
    if len(src.pages) != len(titles):
        raise ValueError(f"Expected {len(titles)} pages, got {len(src.pages)}")
    writer = PdfWriter()
    writer.clone_document_from_reader(src)
    guide = titles.index("Guide to the proofs")
    for i, (page, title, proof) in enumerate(
        zip(writer.pages, titles, targets, strict=True)
    ):
        if title in SECTIONS:
            section = SECTIONS[title]
            parent = writer.add_outline_item(
                title=section, page_number=i, is_open=False
            )
        page.merge_page(marks(i + 1, titles, proof, caption=section, guide=i != guide))
        writer.add_annotation(
            page_number=i,
            annotation=Link(
                rect=(70, 747, 92, 760), url="https://openquantumproblems.com/p/A57"
            ),
        )
        if i != guide:
            writer.add_annotation(
                page_number=i,
                annotation=Link(rect=(422, 37, 475, 54), target_page_index=guide),
            )
        writer.add_outline_item(title=title, page_number=i, parent=parent)
    writer.add_metadata(
        {
            "/Author": "Brett Kuprel",
            "/Title": "Four questions about rank-two average mixing",
            "/Subject": "Open Quantum Problems A57, states, spectra and graph orders",
        }
    )
    output = ROOT / "output/pdf/Questions.pdf"
    output.parent.mkdir(parents=True, exist_ok=True)
    writer.write(output)
    print(f"Wrote {output.relative_to(ROOT)} with {len(titles)} pages.")


if __name__ == "__main__":
    render()
