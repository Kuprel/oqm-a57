# /// script
# requires-python = ">=3.11"
# dependencies = ["pypdf", "reportlab"]
# ///
"""Build the six-page paper. Run uv run render.py with Tectonic on PATH."""
from io import BytesIO
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess

from pypdf import PdfReader, PdfWriter
from reportlab.pdfgen.canvas import Canvas
from reportlab.lib.colors import HexColor

ROOT = Path(__file__).resolve().parent
INK, GREEN, RUST = "#152938", "#006A68", "#A44218"
TITLES = ["Recognition theorem", "Proof of the two tests", "Consequences for graphs",
          "Distance-regular graphs", "The full-rank proof", "Verification and sources"]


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


def marks(page_no):
    buf = BytesIO()
    c = Canvas(buf, pagesize=(612, 792))
    c.setFillColor(HexColor(GREEN))
    c.setFont("Helvetica-Bold", 9.2)
    c.drawString(72, 750, "A57     /     CONTINUOUS-TIME QUANTUM WALKS")
    c.setFont("Helvetica", 9.2)
    c.setFillColor(HexColor("#435E6A"))
    c.drawRightString(540, 750, TITLES[page_no-1])
    c.setLineWidth(0.65)
    c.setStrokeColor(HexColor("#A5BBB9"))
    for y in (740, 59):
        c.line(72, y, 540, y)
    c.drawString(72, 42, "Average mixing in quantum walks    /    Research note")
    c.drawRightString(540, 42, f"{page_no}   /   {len(TITLES)}")
    if page_no == 1:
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
    if page_no in (4, 5):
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


def main():
    folder = ROOT / "tmp/pdfs"
    folder.mkdir(parents=True, exist_ok=True)
    with TemporaryDirectory(dir=folder) as scratch:
        subprocess.run(["tectonic", "--outdir", scratch, "A57.tex"], cwd=ROOT, check=True)
        src = PdfReader(BytesIO((Path(scratch) / "A57.pdf").read_bytes()))
    if len(src.pages) != len(TITLES):
        raise ValueError(f"Expected {len(TITLES)} pages, got {len(src.pages)}")
    writer = PdfWriter()
    for i, page in enumerate(src.pages, 1):
        writer.add_page(page).merge_page(marks(i))
        writer.add_outline_item(title=TITLES[i-1], page_number=i-1)
    writer.add_metadata({"/Author": "Brett Kuprel",
                         "/Title": "Rank two and full rank in quantum walks",
                         "/Subject": "Open Quantum Problems A57, rank-two classification and primitive distance-regular graphs"})
    output = ROOT / "output/pdf/A57.pdf"
    output.parent.mkdir(parents=True, exist_ok=True)
    writer.write(output)


if __name__ == "__main__":
    main()
