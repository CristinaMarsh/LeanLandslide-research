# LeanLandslide v25. Reproduction instructions

This archive accompanies *Formalizing mechanical reasoning in landslide analysis using Lean 4*. All examples are constructed. The code is provided for noncommercial research under the terms of lean/LICENSE. See fonts/LICENSE.txt for the bundled fonts.

## Read the example first

Read Table 1 first. One block requires 7 kN. With path limits of 3 and 7 kN in A, both (3,4) and (2.1,4.9) meet the force conditions. Moment balance with equal arms requires (3.5,3.5), outside the first limit. Section S9 follows the proof and explains why an early predicate allowing excess coverage can be used here. In B, the first neighbour has 17 kN in reserve but its contact allows only 3 kN. The second contact allows 7 kN but that neighbour has only 3 kN in reserve. The two paths can take 6 kN. Fig. 2 relates the Lean definitions to the workflow. Section S1 derives Corollary 1, and S4 tests whether adding moment balance preserves sufficiency. S6 distinguishes three calculations that give shortfalls of 1, 0.75 and 0.5 kN. S7 explains why changing the order of the calculation changes the sign attributed to the contacts.

## Reproduce the checks

From the extracted review directory run `bash verify.sh` with Python 3.11 or later and assertions enabled. The numerical checks use the Python standard library. See Supplement_S1.md for the mapping between the article, Lean statements and hand calculations. The check of axioms.txt reads the archived output for 185 names at 95fccfb41cecfed687f79c0e2dd05e4ec3fa540e. This audit includes results beyond the article.

A fresh proof build requires Lean 4.19.0 and network access for the locked dependencies. From the review directory run

    cd lean
    lake exe cache get
    lake build
    lake env lean ../Inspect.lean
    lake env lean docs/Audit.lean > audit.new.txt
    python scripts/check_axiom_audit.py docs/Audit.lean audit.new.txt

## Artwork provenance

The Drive notebook saved on 21 December 2026 at 06:27:47 UTC retains a v18 filename. It contains the newer MathText workflow in cell 24. We extracted the saved PNG outputs of cells 11, 13, 15, 17, 19, 21 and 24 (zero based) and used their plotting source to reproduce vector files locally. All seven reproduced PNGs matched the stored RGBA pixels. The notebook's export log records 21 graphics. No direct byte comparison with the external Colab output directory was possible. The old workflow named Fig2 inside that notebook is deliberately unused.

* See art/saved for the original PNGs and art/verification.json for hashes. The notebook code in art/drive.py omits the Colab sync and font archive cells. The bundled fonts are required. Running python art/prepare.py from here renders the originals in LeanLandslide_artwork, compares them, and generates two annotated article variants. The raw images remain unchanged.
* Fig. 1 adds positive transverse directions on the source. Fig. 6 labels total parallel force explicitly. Figs. 3, 4 and 5 and Workflow.pdf use the notebook geometry. Fig. 2 and Fig. S2 are built directly from Lean by python listing.py. Fig. S1 is the existing equal-total geometry plot (art/figS1.py). Fig. S3 uses python regimes.py. The main article pairs the Lean listing and Workflow.pdf in Fig. 2. Rebuild both LaTeX documents after updates.
* Original run environment for this rebuild included Matplotlib 3.10.8, NumPy 2.3.5, ReportLab 4.4.10 and PyMuPDF 1.26.6. Initial font metadata warnings refer to timestamps. All PDF fonts were checked for embedding. PDF metadata and rasterization may differ across environments.
