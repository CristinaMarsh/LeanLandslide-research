import LeanLandslide.BoundedTransfer

set_option warningAsError true
namespace LeanLandslide

/-- Demand leaves a block of initial margin -d and reaches two independent
reserves. Each path has its own cap. All quantities share one force unit. -/
def StarAdmissible (a₁ a₂ C₁ C₂ d q₁ q₂ : ℝ) : Prop :=
  (0 ≤ q₁ ∧ q₁ ≤ C₁ ∧ 0 ≤ a₁ - q₁) ∧
  (0 ≤ q₂ ∧ q₂ ≤ C₂ ∧ 0 ≤ a₂ - q₂) ∧ 0 ≤ -d + (q₁ + q₂)

def StarFeasible (a₁ a₂ C₁ C₂ d : ℝ) : Prop :=
  ∃ q₁ q₂, StarAdmissible a₁ a₂ C₁ C₂ d q₁ q₂

/-- Take as much of d as possible on path one and put the remainder on path two.
The construction covers exactly d, even with surplus capacity. -/
theorem star_split {a₁ a₂ C₁ C₂ d : ℝ} (ha : 0 ≤ a₁) (ha₂ : 0 ≤ a₂)
    (hc : 0 ≤ C₁) (hc₂ : 0 ≤ C₂) (hd : 0 ≤ d)
    (h : d ≤ min a₁ C₁ + min a₂ C₂) :
    let x := min d (min a₁ C₁)
    StarAdmissible a₁ a₂ C₁ C₂ d x (d - x) ∧ x + (d - x) = d := by
  intro x
  have hx : x ≤ min a₁ C₁ := min_le_right _ _
  have hxd : x ≤ d := min_le_left _ _
  have hy : d - x ≤ min a₂ C₂ := by
    unfold x
    rw [sub_le_iff_le_add', ← sub_le_iff_le_add, le_min_iff]
    exact ⟨by linarith [le_min ha₂ hc₂], by linarith⟩
  exact ⟨⟨⟨le_min hd (le_min ha hc), hx.trans (min_le_right _ _),
      sub_nonneg.mpr (hx.trans (min_le_left _ _))⟩,
    ⟨sub_nonneg.mpr hxd, hy.trans (min_le_right _ _),
      sub_nonneg.mpr (hy.trans (min_le_left _ _))⟩, by linarith⟩, by ring⟩

/-- The bound is applied per path before summing. -/
theorem starFeasible_iff {a₁ a₂ C₁ C₂ d : ℝ} (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂)
    (hc₁ : 0 ≤ C₁) (hc₂ : 0 ≤ C₂) (hd : 0 ≤ d) :
    StarFeasible a₁ a₂ C₁ C₂ d ↔ d ≤ min a₁ C₁ + min a₂ C₂ := by
  constructor
  · rintro ⟨x, y, ⟨_, xc, xa⟩, ⟨_, yc, ya⟩, h⟩
    exact le_trans (by linarith : d ≤ x + y)
      (add_le_add (le_min (sub_nonneg.mp xa) xc) (le_min (sub_nonneg.mp ya) yc))
  · intro h
    exact ⟨_, _, (star_split ha₁ ha₂ hc₁ hc₂ hd h).1⟩

/-- A feasible star remains feasible under a total ceiling D exactly when d ≤ D. -/
theorem starWithDemand_iff {a₁ a₂ C₁ C₂ d D : ℝ} (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂)
    (hc₁ : 0 ≤ C₁) (hc₂ : 0 ≤ C₂) (hd : 0 ≤ d) :
    (∃ x y, StarAdmissible a₁ a₂ C₁ C₂ d x y ∧ x + y ≤ D) ↔
      StarFeasible a₁ a₂ C₁ C₂ d ∧ d ≤ D := by
  constructor
  · rintro ⟨x, y, h, hD⟩
    exact ⟨⟨x, y, h⟩, by have := h.2.2; linarith⟩
  · rintro ⟨h, hD⟩
    obtain ⟨hs, he⟩ := star_split ha₁ ha₂ hc₁ hc₂ hd
      ((starFeasible_iff ha₁ ha₂ hc₁ hc₂ hd).mp h)
    exact ⟨_, _, hs, he.le.trans hD⟩

/-- One absent path recovers the two-block problem exactly. -/
theorem star_one_path_iff {a₁ a₂ C d : ℝ} (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂)
    (hc : 0 ≤ C) (hd : 0 ≤ d) :
    StarFeasible a₁ a₂ C 0 d ↔ TransferFeasible a₁ (-d) C := by
  rw [starFeasible_iff ha₁ ha₂ hc le_rfl hd, min_eq_right ha₂, add_zero,
    le_min_iff, transferFeasible_iff a₁ (-d) C ha₁ (neg_nonpos.mpr hd) hc,
    neg_neg, ← sub_eq_add_neg, sub_nonneg]

/-- Same margins and total capacity, different attachment of the only open path. -/
theorem star_connectivity_counterexample :
    StarFeasible 8 2 6 0 6 ∧ ¬ StarFeasible 8 2 0 6 6 := by
  have h8 : (0 : ℝ) ≤ 8 := by norm_num
  have h2 : (0 : ℝ) ≤ 2 := by norm_num
  have h6 : (0 : ℝ) ≤ 6 := by norm_num
  rw [starFeasible_iff h8 h2 h6 le_rfl h6, starFeasible_iff h8 h2 le_rfl h6 h6]
  norm_num

/-- Independent divisible allocations on any finite set. For a star use
u i = min (a i) (C i). No routing or interaction between paths is assumed. -/
theorem bounded_sum_eq_iff {ι : Type*} (s : Finset ι) (u : ι → ℝ) {d : ℝ}
    (hu : ∀ i ∈ s, 0 ≤ u i) (hd : 0 ≤ d) :
    (∃ q : ι → ℝ, (∀ i ∈ s, 0 ≤ q i ∧ q i ≤ u i) ∧ ∑ i ∈ s, q i = d) ↔
      d ≤ ∑ i ∈ s, u i := by
  constructor
  · rintro ⟨q, hq, rfl⟩
    exact Finset.sum_le_sum fun i hi => (hq i hi).2
  · intro h
    rcases hd.eq_or_lt with he | hp
    · exact ⟨fun _ => 0, fun i hi => ⟨le_rfl, hu i hi⟩, by simp [← he]⟩
    · let U := ∑ i ∈ s, u i
      have hU : 0 < U := hp.trans_le h
      refine ⟨fun i => (d / U) * u i, fun i hi => ⟨mul_nonneg (div_nonneg hd hU.le)
        (hu i hi), mul_le_of_le_one_left (hu i hi) ((div_le_one hU).mpr h)⟩, ?_⟩
      rw [← Finset.mul_sum]
      exact div_mul_cancel₀ d hU.ne'

end LeanLandslide
