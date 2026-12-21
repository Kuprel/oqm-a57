# /// script
# requires-python = ">=3.11"
# dependencies = ["pypdf==7.4.1", "reportlab==5.1.3"]
# ///
"""Build the short paper. Run uv run render_questions.py with Tectonic on PATH."""

import re
import subprocess
from io import BytesIO
from pathlib import Path
from tempfile import TemporaryDirectory

from pypdf import PdfReader, PdfWriter

from render import ROOT, marks


def render():
    source = (ROOT / "Questions.tex").read_text()
    pages = source.split(r"\newpage")
    titles = re.findall(r"^% page \| (.*)$", source, re.MULTILINE)
    if len(pages) != len(titles) or len(pages) != 11:
        raise ValueError("Unexpected number of sections or pages")
    with TemporaryDirectory(prefix="jepa-") as temp:
        subprocess.run(
            ["tectonic", "--outdir", temp, "--keep-logs", "Questions.tex"],
            cwd=ROOT,
            check=True,
        )
        log = (Path(temp) / "Questions.log").read_text()
        if re.search(r"Overfull \\[hv]box|undefined references|Missing character", log):
            raise ValueError("Unresolved TeX layout error")
        src = PdfReader(BytesIO((Path(temp) / "Questions.pdf").read_bytes()))
    if len(src.pages) != len(pages):
        raise ValueError(f"Expected {len(pages)} pages, got {len(src.pages)}")
    writer = PdfWriter()
    writer.clone_document_from_reader(src)
    for i, (page, part, title) in enumerate(
        zip(writer.pages, pages, titles, strict=True), 1
    ):
        if re.findall(r"^% page \| (.*)$", part, re.MULTILINE) != [title]:
            raise ValueError(f"Title mismatch on page {i}")
        proof = next(
            s.split()[2] for s in part.splitlines() if s.startswith("% proof ")
        )
        page.merge_page(marks(i, titles, proof))
        writer.add_outline_item(title=title, page_number=i - 1)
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
    print(f"Wrote {output.relative_to(ROOT)} with {len(pages)} pages.")


if __name__ == "__main__":
    render()
