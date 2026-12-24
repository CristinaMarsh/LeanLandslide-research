import LeanLandslide.FeasibilityMargin

/- Run from the repository root after lake exe cache get and lake build.
   lake env lean Examples/FeasibilityMargin.lean

   All forces are in kN. A has reserve 10 and the cap is 8. B has fixed
   resistance 2 and demand 6. Its initial margin is therefore -4. -/
set_option warningAsError true
open LeanLandslide

-- Feasibility survives the ceiling q ≤ 6. Try lowering the cap below 4.
example : ∃ q, TransferAdmissible 10 (resistanceMargin 2 6) 8 q ∧ q ≤ 6 := by
  rw [fixedResistance_demand_iff 10 2 6 8 (by norm_num) (by norm_num),
    transferFeasible_iff_margin]
  norm_num [feasibilityMargin, resistanceMargin]

-- The old witness q = 8 still passes the uncapped-demand test but exceeds D.
example : TransferAdmissible 10 (resistanceMargin 2 6) 8 8 ∧ ¬ (8 : ℝ) ≤ 6 := by
  norm_num [TransferAdmissible, resistanceMargin]

-- A positive aggregate cannot compensate for reducing the cap to 3.
example : ¬ TransferFeasible 10 (-4) 3 := by
  rw [transferFeasible_iff_margin]
  norm_num [feasibilityMargin]

-- At cap 4 the transfer is unique. This says nothing about a physical load path.
example : ∃! q, TransferAdmissible 10 (-4) 4 q := by
  apply (margin_zero_iff_unique _ _ _).mp
  norm_num [feasibilityMargin]

-- The negative case follows from the same equivalence on all real inputs.
example (a b C : ℝ) : ¬ TransferFeasible a b C ↔ feasibilityMargin a b C < 0 := by
  rw [transferFeasible_iff_margin, not_le]

-- Outside the nonnegative resistance assumption, D = 1, R = -1 gives d = 2.
example : TransferFeasible 2 (-2) 2 ∧
    ¬ ∃ q, TransferAdmissible 2 (-2) 2 q ∧ q ≤ 1 := by
  rw [transferWithDemand_iff, transferFeasible_iff_margin]
  norm_num [feasibilityMargin]
