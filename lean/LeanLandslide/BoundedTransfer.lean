import LeanLandslide.LocalGlobalMargins

set_option warningAsError true
namespace LeanLandslide

/-- Moving demand q from B to A consumes A's reserve and relieves B.
All four inputs are scalars in the same force unit. Admissibility here
refers only to the four inequalities, with no transmission law. -/
def TransferAdmissible (a b C q : ℝ) : Prop :=
  let a' := a - q
  let b' := b + q
  0 ≤ q ∧ q ≤ C ∧ 0 ≤ a' ∧ 0 ≤ b'

/-- Existence of at least one admissible scalar allocation. -/
def TransferFeasible (a b C : ℝ) : Prop := ∃ q, TransferAdmissible a b C q

/-- The full interval of choices, including its endpoints. It can be empty. -/
theorem transferAdmissible_iff (a b C q : ℝ) :
    TransferAdmissible a b C q ↔ q ∈ Set.Icc (max 0 (-b)) (min a C) := by
  simp only [TransferAdmissible, Set.mem_Icc, max_le_iff, le_min_iff, sub_nonneg]
  constructor
  · rintro ⟨hq, hC, ha, hb⟩
    exact ⟨⟨hq, neg_le_iff_add_nonneg'.mpr hb⟩, ha, hC⟩
  · rintro ⟨⟨hq, hb⟩, ha, hC⟩
    exact ⟨hq, hC, ha, neg_le_iff_add_nonneg'.mp hb⟩

/-- Conservation and the capacity bound give independent necessary conditions. -/
theorem transferFeasible_necessary {a b C : ℝ} (h : TransferFeasible a b C) :
    0 ≤ a + b ∧ -b ≤ C := by
  obtain ⟨q, _, hC, ha, hb⟩ := h
  constructor
  · rw [← twoBlockTransfer_preserves_total a b q]
    exact add_nonneg ha hb
  · exact (neg_le_iff_add_nonneg'.mpr hb).trans hC

/-- With A in reserve and B in deficit, the least transfer is exactly -b. -/
theorem transferFeasible_iff (a b C : ℝ) (ha : 0 ≤ a) (hb : b ≤ 0) (hC : 0 ≤ C) :
    TransferFeasible a b C ↔ 0 ≤ a + b ∧ -b ≤ C := by
  refine ⟨transferFeasible_necessary, ?_⟩
  rintro ⟨hsum, hcap⟩
  have fits : max 0 (-b) ≤ min a C :=
    max_le (le_min ha hC) (le_min (neg_le_iff_add_nonneg.mpr hsum) hcap)
  refine ⟨-b, (transferAdmissible_iff a b C (-b)).mpr ?_⟩
  rw [max_eq_right (neg_nonneg.mpr hb)] at fits ⊢
  exact ⟨le_rfl, fits⟩

/-- The same witness works after any componentwise increase. Fix either
the margins or the capacity by using reflexivity for those bounds. -/
theorem transferFeasible_mono {a b C a' b' C' : ℝ} (h : TransferFeasible a b C)
    (ha : a ≤ a') (hb : b ≤ b') (hC : C ≤ C') : TransferFeasible a' b' C' := by
  obtain ⟨q, hq, hbound, hA, hB⟩ := h
  exact ⟨q, hq, hbound.trans hC, hA.trans (sub_le_sub_right ha q),
    hB.trans (add_le_add_right hb q)⟩

/-- Positive aggregate reserve cannot overcome an undersized transfer capacity. -/
theorem transferCapacity_counterexample :
    0 < (20 : ℝ) + (-10) ∧ ¬ TransferFeasible 20 (-10) 9 := by
  refine ⟨by norm_num, fun h => ?_⟩
  have := (transferFeasible_necessary h).2
  norm_num at this

/-- Enough transfer capacity cannot compensate for a shortage of reserve. -/
theorem transferReserve_counterexample :
    -(-10 : ℝ) ≤ 10 ∧ ¬ TransferFeasible 9 (-10) 10 := by
  refine ⟨by norm_num, fun h => ?_⟩
  have := (transferFeasible_necessary h).1
  norm_num at this

/-- Both bounds bind at once. The sole allocation leaves both margins zero. -/
theorem transfer_tight_boundary (q : ℝ) :
    TransferAdmissible 10 (-10) 10 q ↔ q = 10 := by
  rw [transferAdmissible_iff, neg_neg, max_eq_right (by norm_num : (0 : ℝ) ≤ 10),
    min_self, Set.Icc_self, Set.mem_singleton_iff]

/-- Zero capacity suffices when B has no deficit. -/
theorem transfer_zero_boundary : TransferAdmissible 20 0 0 0 := by
  norm_num [TransferAdmissible]

end LeanLandslide
