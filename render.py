# /// script
# requires-python = ">=3.11"
# dependencies = ["pypdf==7.4.1", "reportlab==5.1.3"]
# ///
"""Shared page decorations. Run directly to reproduce historical papers in tmp/pdfs/historical."""
from io import BytesIO
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess

from pypdf import PdfReader, PdfWriter
from reportlab.pdfgen.canvas import Canvas
from reportlab.lib.colors import HexColor

ROOT = Path(__file__).resolve().parent
INK, GREEN, RUST = "#152938", "#006A68", "#A44218"
ORIGINAL = ["Recognition theorem", "Proof of the two tests", "Consequences for graphs",
          "Distance-regular graphs", "The full-rank proof", "Verification and sources"]


CONSTRUCTION = [
    "Classification theorem", "Integer layers", "A four-vertex example",
    "Time average and states", "Split eigenspaces", "The exclusion test",
    "Proof of exactness", "Rational linear rules", "Inverse and isomorphism",
    "Signed patterns", "Finite calculation", "Verification and sources",
]

RESEARCH = [
    "Research supplement", "An alternative algorithm", "Two classes", "Signs and parity",
    "Small orders", "Unequal classes", "Equal classes", "Exact computations",
    "A 16-vertex family", "Families of unbounded size",
]


def graph(c, vertices, edges, colors=None):
    c.setLineWidth(1.35)
    c.setStrokeColor(HexColor("#758E98"))
    for i, j in edges:
        c.line(*vertices[i], *vertices[j])
    for i, (x, y) in enumerate(vertices):
        c.setFillColor(HexColor(colors[i] if colors else (GREEN if i % 2 == 0 else RUST)))
        c.circle(x, y, 9.6, stroke=0, fill=1)
        c.setFillColor(HexColor("#FFFFFF"))
        c.setFont("Helvetica-Bold", 9.6)
        c.drawCentredString(x, y - 3.2, chr(ord("A") + i))


def marks(page_no, titles, theorem, *, show_bits=False, caption=None, guide=False):
    buf = BytesIO()
    c = Canvas(buf, pagesize=(612, 792))
    c.setFillColor(HexColor(GREEN))
    c.setFont("Helvetica-Bold", 9.2)
    c.drawString(72, 750, "A57     /     CONTINUOUS-TIME QUANTUM WALKS")
    c.setFont("Helvetica", 9.2)
    c.setFillColor(HexColor("#435E6A"))
    c.drawRightString(540, 750, titles[page_no-1])
    c.setLineWidth(0.65)
    c.setStrokeColor(HexColor("#A5BBB9"))
    for y in (740, 59):
        c.line(72, y, 540, y)
    if theorem:
        c.setFont("Helvetica-Bold", 9.0)
        c.setFillColor(HexColor(GREEN))
        c.drawString(72, 42, "Lean")
        c.setFillColor(HexColor("#435E6A"))
        c.setFont("Courier", 9.0)
        c.drawString(104, 42, theorem)
        c.setFont("Helvetica", 9.2)
    else:
        c.drawString(72, 42, caption or "Research supplement    /    Outside the formal proof")
    c.drawRightString(540, 42, f"{page_no}   /   {len(titles)}")
    if guide:
        c.setFillColor(HexColor(GREEN))
        c.setFont("Helvetica-Bold", 9.0)
        c.drawCentredString(448, 42, "Proof guide")
    if (titles is CONSTRUCTION or show_bits) and page_no == 3:
        bit_examples(c)
    if titles is ORIGINAL and page_no == 1:
        c.setFillColor(HexColor("#EFF5F5"))
        c.roundRect(72, 81, 468, 134, 6, stroke=0, fill=1)
        c.setFillColor(HexColor(INK))
        c.setFont("Helvetica-Bold", 10.5)
        c.drawString(88, 191, "Path on three vertices")
        c.drawString(323, 191, "Cycle on four vertices")
        c.line(305, 95, 305, 201)
        graph(c, [(120, 149), (184, 149), (248, 149)], [(0, 1), (1, 2)])
        graph(c, [(385, 171), (456, 171), (456, 128), (385, 128)],
              [(0, 1), (1, 2), (2, 3), (3, 0)])
        c.setFillColor(HexColor(INK))
        c.setFont("Helvetica", 9.6)
        c.drawString(88, 100, "The endpoints have identical averages.")
        c.drawString(323, 100, "Opposite vertices have identical averages.")
    if titles is ORIGINAL and page_no in (4, 5):
        c.setFillColor(HexColor("#EFF5F5"))
        c.roundRect(72, 81, 468, 94, 6, stroke=0, fill=1)
        pts = [(139, 160), (174, 135), (161, 97), (117, 97), (104, 135)]
        if page_no == 4:
            graph(c, pts, [(i, (i+1)%5) for i in range(5)],
                  [INK, GREEN, RUST, RUST, GREEN])
            title = "The five-cycle, centered at A"
            lines = ["B and E are one step away. C and D are two steps away.",
                     "Each of the two boundaries has two crossing edges.",
                     "The edge from C to D stays within the outer sphere."]
        else:
            graph(c, pts, [(i, (i+2)%5) for i in range(5)], [GREEN]*5)
            title = "Join the pairs at distance two"
            lines = ["The new edges form the cycle A, C, E, B, D, A.",
                     "Changing sign five times sends the value at A to its negative.",
                     "That forces every value to be zero, so the rank is five."]
        c.setFillColor(HexColor(INK))
        c.setFont("Helvetica-Bold", 10.7)
        c.drawString(212, 150, title)
        c.setFont("Helvetica", 9.7)
        for i, line in enumerate(lines):
            c.drawString(212, 131 - 14 * i, line)
    c.save()
    return PdfReader(buf).pages[0]


def bit_examples(c):
    """Show all four words of the same integer table on page three."""
    for number, (word, caption) in enumerate([
        ("00", "No edges"), ("01", "Four-cycle"), ("10", "Two edges"), ("11", "Complete"),
    ]):
        valid = word == "01"
        left = 72 + 119 * number
        center = left + 55.5
        c.setFillColor(HexColor("#DCF1EB" if valid else "#F0F4F5"))
        c.roundRect(left, 80, 111, 139, 6, stroke=0, fill=1)
        c.setFillColor(HexColor(GREEN if valid else INK))
        c.setFont("Helvetica-Bold", 11)
        c.drawCentredString(center, 201, word)
        pts = [(center-24, 177), (center+24, 177),
               (center+24, 137), (center-24, 137)]
        if valid:  # Draw the four-cycle without a crossing.
            pts[1], pts[2] = pts[2], pts[1]
        edges = ([(0, 1), (2, 3)] if word[0] == "1" else [])
        if word[1] == "1":
            edges += [(0, 2), (0, 3), (1, 2), (1, 3)]
        c.setStrokeColor(HexColor("#65838C"))
        c.setLineWidth(1.2)
        for i, j in edges:
            c.line(*pts[i], *pts[j])
        for i, (x, y) in enumerate(pts):
            c.setFillColor(HexColor(GREEN if i < 2 else RUST))
            c.circle(x, y, 8.3, stroke=0, fill=1)
            c.setFillColor(HexColor("#FFFFFF"))
            c.setFont("Helvetica-Bold", 9)
            c.drawCentredString(x, y-3.1, str(i+1))
        c.setFillColor(HexColor(INK))
        c.setFont("Helvetica", 10.3)
        c.drawCentredString(center, 109, caption)
        c.setFillColor(HexColor(GREEN if valid else "#5E6871"))
        c.setFont("Helvetica-Bold", 8.8)
        c.drawCentredString(center, 94, "ACCEPT" if valid else "REJECT")


def render(stem, titles, title, subject, *, show_bits=False):
    folder = ROOT / "tmp/pdfs"
    folder.mkdir(parents=True, exist_ok=True)
    with TemporaryDirectory(dir=folder) as scratch:
        subprocess.run(["tectonic", "--outdir", scratch, stem + ".tex"], cwd=ROOT, check=True)
        src = PdfReader(BytesIO((Path(scratch) / (stem + ".pdf")).read_bytes()))
    if len(src.pages) != len(titles):
        raise ValueError(f"Expected {len(titles)} pages, got {len(src.pages)}")
    pages = (ROOT / (stem + ".tex")).read_text(encoding="utf-8").split(r"\newpage")
    if len(pages) != len(titles):
        raise ValueError("Please put one section on each page.")
    writer = PdfWriter()
    for i, page in enumerate(src.pages, 1):
        proof = next((s.split()[2] for s in pages[i-1].splitlines()
                      if s.startswith("% proof ")), None)
        if titles is not RESEARCH and not proof:
            raise ValueError(f"No proof reference for {stem} page {i}")
        writer.add_page(page).merge_page(marks(i, titles, proof, show_bits=show_bits))
        writer.add_outline_item(title=titles[i-1], page_number=i-1)
    writer.add_metadata({"/Author": "Brett Kuprel", "/Title": title,
                         "/Subject": "Open Quantum Problems A57, " + subject})
    output = folder / "historical" / (stem + ".pdf")
    output.parent.mkdir(parents=True, exist_ok=True)
    writer.write(output)


if __name__ == "__main__":
    render("A57", ORIGINAL, "Rank two and full rank in quantum walks",
           "rank-two criterion and primitive distance-regular graphs")
    render("Construction", CONSTRUCTION, "A construction for rank-two average mixing",
           "integer layers, inverse and classification up to isomorphism")
    if (ROOT / "Supplement.tex").is_file():
        render("Supplement", RESEARCH, "Experiments and bounds for rank-two mixing",
               "exploratory supplement outside the formal proof")
