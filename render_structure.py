# /// script
# requires-python = ">=3.11"
# dependencies = ["pypdf==7.4.1", "reportlab==5.1.3"]
# ///
"""Build just the classification manuscript. Use uv run render_structure.py."""
from render import render

TITLES = [
    "Classification and listing", "Occurrence criterion", "A four-vertex example",
    "Split bases", "Local interpolation", "Perpendicular assembly",
    "The coefficient test", "A finite alphabet",
    "The scalar construction", "Capacity at one level", "Self-perpendicular subgroups",
    "Reading the family", "Rational descent", "The inverse construction",
    "Totally real fields", "Recovering the scalars", "Isomorphism and all bases",
    "Degrees and symmetries",
    "Square classes", "A necessary factorization", "Integer keys", "Rational extraction", "Generating candidates",
    "Exact recovery", "A pivot estimate", "Four disjoint blocks", "Prefix counts",
    "Counting trials", "Comparison with a census", "Distance-regular graphs",
    "Lean verification", "Context and sources",
]

if __name__ == "__main__":
    render("Structure", TITLES, "The split bases of rank-two average mixing",
           "basis occurrence, graph isomorphism classes, rational listing and work bound",
           show_bits=True)
