import os, numpy as np, matplotlib
import matplotlib.pyplot as plt
from fractions import Fraction as Fr
# Local output by default. LL_OUT can point to a mounted folder.
OUT = os.environ.get("LL_OUT", ".")
if OUT.startswith("/content/drive") and not os.path.isdir("/content/drive/MyDrive"):
    raise RuntimeError("Google Drive is not mounted: mount it, then re-run this cell.")
os.makedirs(OUT, exist_ok=True)
DPI = 350
plt.rcParams.update({
    "font.family": "Liberation Sans", "font.size": 10, "axes.labelsize": 10,
    "xtick.labelsize": 8, "ytick.labelsize": 8, "legend.fontsize": 9,
    "axes.linewidth": 0.8, "xtick.direction": "out", "ytick.direction": "out",
    "xtick.major.width": 0.8, "ytick.major.width": 0.8, "lines.linewidth": 1.6,
    "axes.spines.top": True, "axes.spines.right": True,
    "legend.frameon": False, "figure.facecolor": "white", "axes.facecolor": "white",
    "savefig.bbox": None, "savefig.facecolor": "white", "pdf.fonttype": 42, "ps.fonttype": 42,
    "svg.fonttype": "none", "axes.titlesize": 10, "svg.hashsalt": "leanlandslide",
})
# Restrained colours taken from the ColorBrewer Spectral scheme.
COL_A, COL_B = "#3288BD", "#D53E4F"     # case A (blue) / case B (red-pink)
COL_P1, COL_P2 = "#5E4FA2", "#66C2A5"   # path 1 / path 2
GREY = "#6B6B6B"
SEQ = "YlGnBu"                          # sequential map for nonnegative maps
ANN = 9                                  # annotation size

def panel_letter(ax, s, dx=-0.17, dy=1.03):
    ax.text(dx, dy, s, transform=ax.transAxes, fontsize=11,
            fontweight="bold", va="bottom", ha="left")

def save_all(fig, stem):
    for ext in ("pdf", "svg", "png"):
        meta = {"pdf": {"CreationDate": None, "ModDate": None}, "svg": {"Date": None}, "png": {}}[ext]
        fig.savefig(os.path.join(OUT, f"{stem}.{ext}"), dpi=DPI, metadata=meta)
    print("saved", stem, "(pdf, svg, png)")

# ---- Figure S1: allocation geometry of two independent paths (M = 10 kN) ----
from matplotlib.patches import Polygon as MPoly, Patch
M = 10.0
def feasible_poly(M, d):
    w = M - d
    return [(0, 0), (w, 0), (M, d), (M, M), (d, M), (0, w)]
def shoelace(p):
    return abs(sum(x1 * y2 - x2 * y1 for (x1, y1), (x2, y2) in zip(p, p[1:] + p[:1]))) / 2
DS = (2.0, 5.0, 8.0)
FR = [shoelace(feasible_poly(M, d)) / M**2 for d in DS]
assert np.allclose(FR, [0.96, 0.75, 0.36])
cases = [("(3, 7)", (8, 2), (3, 7)), ("(7, 3)", (8, 2), (7, 3))]
Uc = [sum(min(x, y) for x, y in zip(a, c)) for _, a, c in cases]
Lc = [sum(abs(x - y) for x, y in zip(a, c)) for _, a, c in cases]
assert Uc == [5, 9] and Lc == [10, 2]
SEC = ["#ABDDA4", "#66C2A5", "#3288BD"]          # Spectral shades for d = 2, 5, 8

fig = plt.figure(figsize=(174/25.4, 6.4), dpi=DPI)
gs = fig.add_gridspec(2, 2, height_ratios=[1.2, 1], width_ratios=[1.55, 1], hspace=0.48, wspace=0.40, left=0.102, right=0.91, top=0.92, bottom=0.105)

# (a) total usable reserve. Draw the analytic contour boundaries exactly.
ax = fig.add_subplot(gs[0, 0])
g = np.linspace(0, M, 201)
X, Y = np.meshgrid(g, g)
Z = M - np.abs(X-Y)
im = ax.contourf(X, Y, Z, levels=np.arange(11), cmap=SEQ)
for d in DS:
    w = M - d
    for x, y in [([w,M],[0,d]), ([0,d],[w,M])]:
        ax.plot(x, y, color="white" if d>=5 else "#273949", lw=1.0)
    ax.text(d*0.5, M-d*0.5, f"{d:g}", va="center", ha="center",
            fontsize=8, bbox=dict(fc="white", ec="none", pad=0.8))
ax.plot(g,g,ls="--",color="white",lw=0.9)
for cap, val, y in [(3,5,1.3),(7,9,8.6)]:
    ax.plot(8,cap,"o",ms=5,mfc="white",mec="black")
    ax.annotate(f"U = {val}", (8,cap), xytext=(6.1,y),ha="center",va="center",fontsize=8,
                bbox=dict(fc="white",ec="none",pad=1.3),arrowprops=dict(arrowstyle="-",lw=0.8))
ax.set_aspect("equal")
ax.set_xlabel("Reserve $a_1$ (kN)")
ax.set_ylabel("Cap $C_1$ (kN)")
cb = fig.colorbar(im,ax=ax,fraction=0.048,pad=0.05,ticks=range(0,11,2))
cb.set_label("Usable reserve U (kN)")
panel_letter(ax, "a", dx=-0.34,dy=1.05)

# (b) horizontal sections d = 2, 5, 8 kN
gsb = gs[0, 1].subgridspec(3, 1, hspace=0.18)
for k, (d, col, fr) in enumerate(zip(DS, SEC, FR)):
    axs = fig.add_subplot(gsb[k])
    axs.add_patch(MPoly(feasible_poly(M, d), closed=True, fc=col, ec="black", lw=0.7))
    for tri in ([(M - d, 0), (M, 0), (M, d)], [(0, M - d), (0, M), (d, M)]):
        axs.add_patch(MPoly(tri, closed=True, fc="#E6E6E6", ec="#6B6B6B", lw=0.6, hatch="////"))
    axs.plot([0, M], [0, M], ls="--", color="black", lw=0.8)
    axs.set_xlim(0, M); axs.set_ylim(0, M); axs.set_aspect("equal")
    axs.set_xticks([0, 5, 10]); axs.set_yticks([0, 5, 10])
    if k < 2: axs.set_xticklabels([])
    axs.text(1.12, 0.5, f"d = {d:g} kN\n{100 * fr:.0f}% area", transform=axs.transAxes, fontsize=ANN, va="center")
    if k == 1: axs.set_ylabel("Cap $C_1$ (kN)")
    if k == 2: axs.set_xlabel("Reserve $a_1$ (kN)")
    if k == 0: panel_letter(axs, "b", dx=-0.95, dy=1.25)

# (c) structural mismatch at equal totals A = B = 10 kN
ax = fig.add_subplot(gs[1, 0])
xs = np.array([0.0, 1.35]); w = 0.5
for xi, (lab, a, c), U_, L_ in zip(xs, cases, Uc, Lc):
    u1, u2 = min(a[0], c[0]), min(a[1], c[1])
    ax.bar(xi, M, w, facecolor="white", edgecolor="black", lw=1.0, zorder=1)
    ax.bar(xi, u1, w * 0.72, color=COL_P1, zorder=2)
    ax.bar(xi, u2, w * 0.72, bottom=u1, color=COL_P2, hatch="///", edgecolor="white", lw=0, zorder=2)
    ax.text(xi + w * 0.56, U_, f"U = {U_}", va="center", fontsize=ANN)
    ax.text(xi, M + 0.4, f"L = {L_} kN\nE = L/2 = {L_ // 2} kN", ha="center", va="bottom", fontsize=ANN)
ax.set_xticks(xs, ["Reserves (8, 2)\ncaps (3, 7)", "Reserves (8, 2)\ncaps (7, 3)"])
ax.set_xlim(-0.5, 2.3); ax.set_ylim(0, 20.5); ax.set_ylabel("Reserve bound (kN)")
ax.legend(handles=[Patch(facecolor="white", edgecolor="black", label="Pooled bound P = M"),
                   Patch(facecolor=COL_P1, label="Path 1: min($a_1$, $C_1$)"),
                   Patch(facecolor=COL_P2, hatch="///", edgecolor="white", label="Path 2: min($a_2$, $C_2$)")],
          loc="upper left", fontsize=8, handlelength=1.4, borderaxespad=0.2)
panel_letter(ax, "c", dx=-0.16)

# (d) feasible-area contraction f(d) = 1 - (d/M)^2
ax = fig.add_subplot(gs[1, 1])
dd = np.linspace(0, M, 401)
ax.plot(dd, 1 - (dd / M) ** 2, color="black", lw=1.4, label="$1-(d/M)^2$")
di = np.arange(0, 11)
ax.plot(di, [shoelace(feasible_poly(M, d)) / M**2 for d in di], "o", ms=4.5, mfc="white", mec="black", mew=0.8, ls="none", label="Polygon area")
for d, col, fr in zip(DS, SEC, FR):
    ax.plot(d, fr, "s", ms=6, mfc=col, mec="black", mew=0.7, zorder=3)
ax.set_xlim(-0.3, 10.3); ax.set_ylim(-0.03, 1.12); ax.set_xticks(range(0, 11, 2))
ax.set_xlabel("Deficit d (kN)"); ax.set_ylabel("Feasible fraction of\nthe $(a_1, C_1)$ square")
ax.legend(loc="lower left", bbox_to_anchor=(0.0, 0.19), fontsize=8, handlelength=1.2, borderaxespad=0.2)
ax.text(0.04, 0.05, "Area in these axes,\nnot a probability", transform=ax.transAxes, fontsize=8, color=GREY)
panel_letter(ax, "d", dx=-0.3)
save_all(fig, "FigS1_geometry")
FIGS = globals().setdefault("FIGS", {}); FIGS["FigS1_geometry"] = fig
