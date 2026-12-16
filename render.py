# /// script
# requires-python = ">=3.11"
# dependencies = ["pypdf", "reportlab"]
# ///
"""Build a four-page note. Run uv run render.py with Tectonic on PATH."""
from io import BytesIO
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess

from pypdf import PdfReader, PdfWriter
from reportlab.pdfgen.canvas import Canvas
from reportlab.lib.colors import HexColor

ROOT = Path(__file__).resolve().parent
INK, GREEN, RUST = "#152938", "#006A68", "#A44218"
TITLES = ["Recognition theorem", "Proof of the two tests", "Consequences for graphs", "Verification and sources"]


def graph(c, vertices, edges):
    c.setLineWidth(1.35)
    c.setStrokeColor(HexColor("#758E98"))
    for i, j in edges:
        c.line(*vertices[i], *vertices[j])
    for i, (x, y) in enumerate(vertices):
        c.setFillColor(HexColor(GREEN if i % 2 == 0 else RUST))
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
    c.drawString(72, 42, "Rank-two average mixing    /    Research draft")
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
    c.save()
    return PdfReader(buf).pages[0]


def main():
    folder = ROOT / "tmp/pdfs"
    folder.mkdir(parents=True, exist_ok=True)
    with TemporaryDirectory(dir=folder) as scratch:
        subprocess.run(["tectonic", "--outdir", scratch, "A57.tex"], cwd=ROOT, check=True)
        src = PdfReader(BytesIO((Path(scratch) / "A57.pdf").read_bytes()))
    if len(src.pages) != len(TITLES):
        raise ValueError(f"Expected four pages, got {len(src.pages)}")
    writer = PdfWriter()
    for i, page in enumerate(src.pages, 1):
        writer.add_page(page).merge_page(marks(i))
        writer.add_outline_item(title=TITLES[i-1], page_number=i-1)
    writer.add_metadata({"/Author": "Brett Kuprel",
                         "/Title": "Recognizing rank-two average mixing in quantum walks",
                         "/Subject": "Open Quantum Problems A57, rank-two characterization"})
    output = ROOT / "output/pdf/A57.pdf"
    output.parent.mkdir(parents=True, exist_ok=True)
    writer.write(output)


if __name__ == "__main__":
    main()
