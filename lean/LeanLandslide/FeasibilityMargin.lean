import LeanLandslide.BoundedTransfer

set_option warningAsError true
namespace LeanLandslide

/-- Signed separation of the endpoints in the Phase 03 interval, in force units. -/
def feasibilityMargin (a b C : ℝ) : ℝ := min a C - max 0 (-b)

theorem transferFeasible_iff_margin (a b C : ℝ) :
    TransferFeasible a b C ↔ 0 ≤ feasibilityMargin a b C := by
  simp only [TransferFeasible, transferAdmissible_iff, feasibilityMargin, sub_nonneg]
  exact Set.nonempty_Icc

/-- Zero slack means one admissible scalar transfer, including at zero demand. -/
theorem margin_zero_iff_unique (a b C : ℝ) :
    feasibilityMargin a b C = 0 ↔ ∃! q, TransferAdmissible a b C q := by
  simp only [feasibilityMargin, sub_eq_zero, transferAdmissible_iff, Set.mem_Icc]
  constructor
  · intro he
    exact ⟨min a C, ⟨he.ge, le_rfl⟩, fun q h => le_antisymm h.2 (he.le.trans h.1)⟩
  · rintro ⟨q, ⟨hl, hu⟩, uniq⟩
    exact (uniq _ ⟨hl.trans hu, le_rfl⟩).trans (uniq _ ⟨le_rfl, hl.trans hu⟩).symm

/-- The endpoints themselves witness the freedom to vary the transfer. -/
theorem margin_pos_iff_two (a b C : ℝ) :
    0 < feasibilityMargin a b C ↔
      ∃ q r, TransferAdmissible a b C q ∧ TransferAdmissible a b C r ∧ q < r := by
  simp only [feasibilityMargin, sub_pos, transferAdmissible_iff, Set.mem_Icc]
  constructor
  · intro h
    exact ⟨_, _, ⟨le_rfl, h.le⟩, ⟨h.le, le_rfl⟩, h⟩
  · rintro ⟨q, r, hq, hr, h⟩
    exact lt_of_le_of_lt hq.1 (lt_of_lt_of_le h hr.2)

/-- An increase in a nonbinding upper bound cannot improve the margin. -/
theorem margin_bottleneck (a b C : ℝ) :
    (a ≤ C → feasibilityMargin a b C = a - max 0 (-b)) ∧
    (C ≤ a → feasibilityMargin a b C = C - max 0 (-b)) := by
  exact ⟨fun h => by rw [feasibilityMargin, min_eq_left h],
    fun h => by rw [feasibilityMargin, min_eq_right h]⟩

/-- Simultaneous errors in the two upper bounds cost at most their larger error.
An error in the lower bound contributes separately. -/
theorem margin_sensitivity (a b C a' b' C' ε δ : ℝ)
    (ha : |a' - a| ≤ ε) (hC : |C' - C| ≤ ε) (hb : |b' - b| ≤ δ) :
    |feasibilityMargin a' b' C' - feasibilityMargin a b C| ≤ ε + δ := by
  have hd := (abs_nonneg _).trans hb
  rw [abs_le] at ha hC hb ⊢
  have u : min a' C' - ε ≤ min a C := le_min
    (by linarith [min_le_left a' C']) (by linarith [min_le_right a' C'])
  have v : min a C - ε ≤ min a' C' := le_min
    (by linarith [min_le_left a C]) (by linarith [min_le_right a C])
  have l : max 0 (-b') ≤ max 0 (-b) + δ := max_le
    (by linarith [le_max_left 0 (-b)]) (by linarith [le_max_right 0 (-b)])
  have k : max 0 (-b) ≤ max 0 (-b') + δ := max_le
    (by linarith [le_max_left 0 (-b')]) (by linarith [le_max_right 0 (-b')])
  unfold feasibilityMargin
  constructor <;> linarith

/-- Under an original-demand ceiling D, the least admissible q must fit as well. -/
theorem transferWithDemand_iff (a b C D : ℝ) :
    (∃ q, TransferAdmissible a b C q ∧ q ≤ D) ↔
      TransferFeasible a b C ∧ max 0 (-b) ≤ D := by
  constructor
  · rintro ⟨q, hq, hD⟩
    exact ⟨⟨q, hq⟩, ((transferAdmissible_iff _ _ _ _).mp hq).1.trans hD⟩
  · rintro ⟨⟨q, hq⟩, hD⟩
    obtain ⟨hl, hu⟩ := (transferAdmissible_iff _ _ _ _).mp hq
    exact ⟨_, (transferAdmissible_iff _ _ _ _).mpr ⟨le_rfl, hl.trans hu⟩, hD⟩

/-- For a fixed nonnegative resistance and demand, the ceiling can trim
individual allocations but cannot change existence. -/
theorem fixedResistance_demand_iff (a R D C : ℝ) (hR : 0 ≤ R) (hD : 0 ≤ D) :
    (∃ q, TransferAdmissible a (resistanceMargin R D) C q ∧ q ≤ D) ↔
      TransferFeasible a (resistanceMargin R D) C := by
  rw [transferWithDemand_iff, and_iff_left (max_le hD (by unfold resistanceMargin; linarith))]

end LeanLandslide
