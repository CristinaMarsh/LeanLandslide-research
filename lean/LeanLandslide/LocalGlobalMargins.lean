import LeanLandslide.BlockStability

set_option warningAsError true
open scoped BigOperators

namespace LeanLandslide

/-- Capacity minus prescribed driving force, in a common force unit.
This algebraic margin is not a dynamical stability criterion. -/
def resistanceMargin (R D : ℝ) : ℝ := R - D

theorem margin_nonneg_iff (R D : ℝ) :
    0 ≤ resistanceMargin R D ↔ D ≤ R := by
  unfold resistanceMargin
  exact sub_nonneg

/-- Equivalence only for the prescribed-force block model and positive D. -/
theorem margin_ge_zero_iff_factorOfSafety_ge_one (A c sigma u mu D : ℝ)
    (hD : 0 < D) :
    0 ≤ resistanceMargin (A * shearCapacity c sigma u mu) D ↔
      1 ≤ factorOfSafety A c sigma u mu D := by
  rw [margin_nonneg_iff, factorOfSafety_ge_one_iff A c sigma u mu D hD]

/-- Sum of scalar margins along a common reference direction.
This is a bookkeeping quantity, not a general global stability criterion. -/
def aggregateMargin (n : ℕ) (m : Fin n → ℝ) : ℝ := ∑ i, m i

/-- Local nonnegativity suffices for aggregate nonnegativity. -/
theorem aggregateMargin_nonneg (n : ℕ) (m : Fin n → ℝ)
    (h : ∀ i, 0 ≤ m i) : 0 ≤ aggregateMargin n m := by
  unfold aggregateMargin
  exact Finset.sum_nonneg (fun i _ => h i)

/-- Two scalar margins suffice to disprove the converse implication.
The example is algebraic, not an observed landslide. -/
theorem aggregateMargin_counterexample :
    ∃ a b : ℝ, 0 ≤ a + b ∧ b < 0 := by
  use 20, -10
  norm_num

/-- A sufficient scalar compensation condition, not a transmission law. -/
theorem compensation_margin (a b : ℝ) (h : -a ≤ b) :
    0 ≤ a + b := by
  linarith

/-- Componentwise improvement implies improvement of the aggregate.
No claim that an intervention actually improves each component. -/
theorem aggregateMargin_mono (n : ℕ) (m₁ m₂ : Fin n → ℝ)
    (h : ∀ i, m₁ i ≤ m₂ i) :
    aggregateMargin n m₁ ≤ aggregateMargin n m₂ := by
  unfold aggregateMargin
  exact Finset.sum_le_sum (fun i _ => h i)

/-- Equal and opposite scalar transfers preserve the sum.
This assumes the transfer, and does not prove that it is feasible. -/
theorem twoBlockTransfer_preserves_total (a b q : ℝ) :
    (a - q) + (b + q) = a + b := by
  ring

end LeanLandslide
