"""Shared Matplotlib defaults for the A²ODA experiment notebooks."""

from pathlib import Path

import matplotlib as mpl
from cycler import cycler


# Line colors, darkened for contrast on white.
PALETTE = ("#789D91", "#6C8FA6", "#8982A9", "#B9744D", "#AD8357")
FIGURE_DIR = Path(__file__).resolve().parent / "figures"
METHOD_STYLES = {
    "A²ODA": (PALETTE[3], "-"),
    "A²ODA p=2": (PALETTE[0], "-"),
    "AC-FGM": (PALETTE[2], "--"),
    "AdaNAG-G12": (PALETTE[4], "-."),
    "AdGD": (PALETTE[1], ":"),
    "FISTA-BT": (PALETTE[0], "--"),
    "p-norm GD": (PALETTE[2], ":"),
    "ℓp-AGM": (PALETTE[1], (0, (5, 2, 1, 2))),
    "ℓp-AGM p=2": (PALETTE[1], (0, (2, 1))),
}


def paper_style():
    """Apply the shared paper defaults before creating figures."""
    mpl.rcParams.update({
        "font.family": "serif",
        "font.serif": ["DejaVu Serif"],
        "mathtext.fontset": "cm",
        "font.size": 9,
        "axes.titlesize": 9.5,
        "axes.titleweight": "normal",
        "axes.labelsize": 9,
        "axes.labelpad": 4,
        "axes.prop_cycle": cycler(color=PALETTE),
        "axes.edgecolor": "#767676",
        "axes.labelcolor": "#262626",
        "axes.linewidth": 0.65,
        "axes.spines.left": True,
        "axes.spines.right": True,
        "axes.spines.bottom": True,
        "axes.spines.top": True,
        "xtick.top": False,
        "ytick.right": False,
        "axes.axisbelow": True,
        "axes.grid": True,
        "axes.grid.axis": "both",
        "axes.grid.which": "major",
        "grid.color": "#D9D9D9",
        "grid.linewidth": 0.55,
        "text.color": "#262626",
        "xtick.color": "#414141",
        "ytick.color": "#414141",
        "xtick.labelsize": 8,
        "ytick.labelsize": 8,
        "xtick.major.size": 3,
        "ytick.major.size": 3,
        "xtick.major.width": 0.65,
        "ytick.major.width": 0.65,
        "lines.linewidth": 1.65,
        "legend.frameon": False,
        "legend.fontsize": 8,
        "legend.handlelength": 2.4,
        "legend.columnspacing": 1.3,
        "legend.labelspacing": 0.4,
        "figure.dpi": 120,
        "figure.titlesize": 10.5,
        "figure.titleweight": "normal",
        "figure.facecolor": "white",
        "savefig.facecolor": "white",
        "pdf.fonttype": 42,
        "ps.fonttype": 42,
    })


def method_style(name):
    """Return a consistent (color, line style) pair for a method label."""
    if name.startswith("A²ODA"):
        key = name.split(",")[0].split(" (")[0]
        return METHOD_STYLES.get(key, METHOD_STYLES["A²ODA"])
    if name == "ℓp-AGM p=2":
        return METHOD_STYLES[name]
    return next(
        (style for key, style in METHOD_STYLES.items() if name.startswith(key)),
        ("#414141", "-"),
    )


def p_style(p, ps):
    """Use hue and dash together to distinguish the geometries in a sweep."""
    if p == 2:
        return PALETTE[0], (0, (5, 2, 1, 2))
    if p < 2:
        lower = sorted(value for value in ps if value < 2)
        if len(lower) == 1 and max(ps) > 2:
            return PALETTE[1], "--"
        styles = (
            (PALETTE[3], "-"),
            (PALETTE[1], "--"),
            (PALETTE[2], "-."),
            (PALETTE[4], ":"),
        )
        return styles[lower.index(p) % len(styles)]
    styles = (
        (PALETTE[3], (0, (7, 2, 2, 2))),
        (PALETTE[4], "--"),
        (PALETTE[1], "-."),
        (PALETTE[2], ":"),
    )
    higher = sorted((value for value in ps if value > 2), key=lambda value: (value != 4, value))
    return styles[higher.index(p) % len(styles)]


def save_figure(fig, stem):
    """Export matched paper-size PNG and vector PDF files."""
    FIGURE_DIR.mkdir(exist_ok=True)
    for extension in ("png", "pdf"):
        fig.savefig(FIGURE_DIR / f"{stem}.{extension}", dpi=300)
