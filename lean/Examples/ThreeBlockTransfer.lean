import LeanLandslide.ThreeBlockTransfer

/- Run from the repository root after lake exe cache get and lake build.
   lake env lean Examples/ThreeBlockTransfer.lean

   Reserves (8,2) and independent path caps (3,7) are in kN. The deficit
   magnitude is d. No load may switch between paths after allocation. -/
set_option warningAsError true
open LeanLandslide

-- Change d to study either side of the threshold. Only 3 + 2 is usable.
example (d : ℝ) (hd : 0 ≤ d) : StarFeasible 8 2 3 7 d ↔ d ≤ 5 := by
  rw [starFeasible_iff (by norm_num) (by norm_num) (by norm_num) (by norm_num) hd]
  norm_num

-- At equality both paths are saturated in usable reserve. The split is forced.
example (x y : ℝ) : StarAdmissible 8 2 3 7 5 x y ↔ x = 3 ∧ y = 2 := by
  constructor
  · rintro ⟨⟨_, h₁, _⟩, ⟨_, _, h₂⟩, h⟩
    constructor <;> linarith
  · rintro ⟨rfl, rfl⟩
    norm_num [StarAdmissible]

-- Pooling reserves and caps would predict 10. A deficit of 6 is already too large.
example : ¬ StarFeasible 8 2 3 7 6 := by
  rw [starFeasible_iff (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)]
  norm_num

-- No deficit and no open path. Only zero transfers work.
example (x y : ℝ) : StarAdmissible 8 2 0 0 0 x y ↔ x = 0 ∧ y = 0 := by
  constructor
  · rintro ⟨⟨hx, hx', _⟩, ⟨hy, hy', _⟩, _⟩
    exact ⟨le_antisymm hx' hx, le_antisymm hy' hy⟩
  · rintro ⟨rfl, rfl⟩
    norm_num [StarAdmissible]

-- With original demand 5, the constructed split respects the total ceiling.
example : ∃ x y, StarAdmissible 8 2 3 7 5 x y ∧ x + y ≤ 5 := by
  rw [starWithDemand_iff (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)]
  exact ⟨⟨3, 2, by norm_num [StarAdmissible]⟩, le_rfl⟩

-- A finite family of paths with equal usable bounds can split a fractional deficit.
example : ∃ q : Fin 3 → ℝ, (∀ i ∈ Finset.univ, 0 ≤ q i ∧ q i ≤ 2) ∧
    ∑ i, q i = 11 / 2 := by
  apply (bounded_sum_eq_iff Finset.univ (fun _ : Fin 3 => (2 : ℝ))
    (fun _ _ => by norm_num) (by norm_num : (0 : ℝ) ≤ 11 / 2)).mpr
  norm_num
