import LeanLandslide.RobustTransfer

/- Run from the repository root after lake exe cache get and lake build.
   lake env lean Examples/RobustTransfer.lean

   Units are kN. Both reserve and cap equal 2, and the deficit varies
   independently in [1,2]. The original-demand ceiling is initially absent. -/
set_option warningAsError true
open LeanLandslide

private def box : TransferBox where
  aLo := 2
  aHi := 2
  cLo := 2
  cHi := 2
  dLo := 1
  dHi := 2
  reserve := by norm_num
  capacity := by norm_num
  deficit := by norm_num

-- The common transfer q = 2 works at every point including both endpoints.
example : UniformFeasible box := by
  rw [uniform_iff_adjustable, robustTransfer_iff]
  norm_num [box]

-- If R = 0 then D = d. Each state still has a solution under q ≤ D.
example (d : ℝ) (hd : d ∈ Set.Icc (1 : ℝ) 2) :
    ∃ q, TransferAdmissible 2 (-d) 2 q ∧ q ≤ d :=
  demand_quantifiers_counterexample.1 d hd

-- The same ceiling rules out every common transfer. Try d = 1 and d = 2.
example : ¬ ∃ q, ∀ d ∈ Set.Icc (1 : ℝ) 2, TransferAdmissible 2 (-d) 2 q ∧ q ≤ d :=
  demand_quantifiers_counterexample.2
