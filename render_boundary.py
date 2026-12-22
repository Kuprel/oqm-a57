# /// script
# requires-python = ">=3.11"
# dependencies = ["pypdf==7.4.1", "reportlab==5.1.3"]
# ///
"""Render the A57 follow-up. Run uv run render_boundary.py with Tectonic on PATH."""

import re
import subprocess
from io import BytesIO
from pathlib import Path
from tempfile import TemporaryDirectory

from pypdf import PdfReader, PdfWriter

from render import ROOT, marks

SOURCES = ["Symmetry", "Quartic", "Witness", "Hadamard", "Repeated", "Hankel", "Gap", "Joint", "Many", "Sizes", "jepa-Parity", "jepa-Peak", "jepa-Triple", "jepa-Spin", "jepa-Parts", "jepa-Lift", "jepa-Powers", "jepa-Twelve", "jepa-Twenty", "jepa-Sixteen"]
SECTIONS = {
    "Main results": "Theorems A and B",
    "Exact computation": "Algorithms and examples",
    "A symmetry restriction": "Theorem S    /    Symmetries",
    "Four distinct rows": "Theorem Q    /    Quartic family",
    "A graph checked in Lean": "Theorem Q5    /    Verified example",
    "Repeated eigenvalues": "Theorem R    /    Repeated roots",
    "Orders with any odd part": "Theorem H    /    Orders",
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
    "Scope of verification": "Verification and references",
}


def render():
    source = (ROOT / "Boundary.tex").read_text()
    for name in SOURCES:
        part = Path("examples") / (name + ".tex")
        source = source.replace(r"\input{" + str(part) + "}", (ROOT / part).read_text())
    pages = source.split(r"\newpage")
    titles = []
    for i, page in enumerate(pages, 1):
        (title,) = re.findall(r"^% page \| (.*)$", page, re.MULTILINE)
        titles.append(title)
        mapped = i <= 8 or title in {
            "A symmetry restriction", "Balanced signs", "Eliminating fixed points",
            "A gap above the cycle", "Paying for a plane", "The discount bounds",
            "Four distinct rows", "The cross connections", "Computing the average",
            "Information in the roots", "The exchange of two magnitudes",
            "The internal connection set", "Distinct quartic blocks",
            "A graph checked in Lean", "Checking the certificate", "Orders with any odd part",
            "Choosing the extra edges", "The order bound", "A shift on fifteen coordinates",
            "Multiplying the order", "Complementary sequences", "Anticommuting matrices",
            "Turning the entries into signs", "Repeated eigenvalues", "Two signed integers",
            "The trace of each block", "Placing the active sets", "Computing the two signs",
            "Decoding the discriminant", "The scalar blocks",
            "Executable counting", "Projecting away unequal energies",
            "Shorter column codes",
            "Selecting the points",
            "Changing the cross connections",
            "Reading all three words",
            "Counting the coordinates",
            "Longer complementary pairs",
            "Removing low bits",
            "The asymptotic exponent",
            "Many distinct orders",
            "Sizing the factors",
            "Partial column matrices",
            "Reading one index at a time",
            "The two modified signs",
            "The common internal shift",
            "Putting the three lists together",
            "Independent prime choices",
            "Every sufficiently large cutoff",
            "An order formula",
            "Six determinants",
            "The meaning of the ranks",
            "Counting zeros",
            "The selected digit",
            "Arithmetic and bit costs",
            "Reduction modulo two",
            "Reducing the columns",
            "Roots and multiplicities",
            "The two-step walk",
            "The degree bound at odd orders",
            "A projection of rank s",
            "Divisors and equal masses",
            "The gap between sizes",
            "Odd orders need four states",
            "A cut of the three classes",
            "Aligning two quadratic pairs",
            "Centers and radii",
            "A packing bound for pairs",
            "The exceptional pair",
            "The final inequality",
            "Unboundedly many states",
            "Independent radicals",
            "Distinct state parameters",
            "A cube with two coordinates",
            "Eigenvectors and average states",
            "The label requirements",
            "Walsh masks for the matchings",
            "Separation of all the blocks",
            "A supply of disjoint masks",
            "Walsh frequency recovery",
            "Recovering a Hadamard column",
            "Nonzero channel responses",
            "The binary matrices",
            "All sufficiently large exponents",
            "Counting the orders",
            "A spanning permutation",
            "The exterior state",
            "Degrees on an independent set",
            "No shortage is possible",
            "A stronger test at odd orders",
            "Comparing two columns",
            "All but one eigenvalue",
            "The eight residues",
            "Back to integer coefficients",
            "All powers of two",
            "Checking the two layers",
            "Two starting sign tables",
            "Recovering a frequency",
            "The odd part three",
            "Twelve sign columns",
            "The starting triples",
            "Three times every large power of two",
            "One more bit",
            "The odd part five",
            "Equal state classes",
            "Two states without integer roots",
            "Counting the quadratic planes",
            "Selecting the residues", "Correctness of the algorithm",
        }
        if mapped != ("\n% proof " in page):
            raise ValueError(f"Unexpected proof map on page {i}")
    if set(SECTIONS).difference(titles):
        raise ValueError("Section markers changed")
    with TemporaryDirectory(prefix="jepa-") as temp:
        subprocess.run(
            ["tectonic", "--outdir", temp, "--keep-logs", "Boundary.tex"], cwd=ROOT, check=True
        )
        log = (Path(temp) / "Boundary.log").read_text()
        if re.search(r"Overfull \\[hv]box|undefined references|Missing character", log):
            raise ValueError("Unresolved TeX layout error")
        src = PdfReader(BytesIO((Path(temp) / "Boundary.pdf").read_bytes()))
    if len(src.pages) != len(pages):
        raise ValueError(f"Expected {len(pages)} pages, got {len(src.pages)}")
    writer = PdfWriter()
    writer.clone_document_from_reader(src)
    for i, (page, title, part) in enumerate(zip(writer.pages, titles, pages), 1):
        if title in SECTIONS:
            section = SECTIONS[title]
            parent = writer.add_outline_item(title=section, page_number=i - 1)
        proof = next((s.split()[2] for s in part.splitlines() if s.startswith("% proof ")), None)
        page.merge_page(marks(i, titles, proof, caption=section))
        writer.add_outline_item(title=title, page_number=i - 1, parent=parent)
    writer.add_metadata(
        {
            "/Author": "Brett Kuprel",
            "/Title": "Rank-two average mixing from two marks",
            "/Subject": "Open Quantum Problems A57, moment data and graph families",
        }
    )
    output = ROOT / "output/pdf/Boundary.pdf"
    output.parent.mkdir(parents=True, exist_ok=True)
    writer.write(output)
    print(f"Wrote {output.relative_to(ROOT)} with {len(pages)} pages.")


if __name__ == "__main__":
    render()
