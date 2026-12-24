import LeanLandslide.ThreeBlockTransfer

set_option warningAsError true
open scoped BigOperators
namespace LeanLandslide

/-- Independent pathwise usable reserve, in one force unit. -/
def usableReserve {ι : Type*} (s : Finset ι) (a C : ι → ℝ) : ℝ :=
  ∑ i ∈ s, min (a i) (C i)

/-- Excess of the pooled upper bound over the pathwise upper bound. -/
def poolingGap {ι : Type*} (s : Finset ι) (a C : ι → ℝ) : ℝ :=
  min (∑ i ∈ s, a i) (∑ i ∈ s, C i) - usableReserve s a C

/-- Exact loss from ignoring the pairing of reserves with path caps.
The formula is algebraic for all real inputs, including the empty set. -/
theorem poolingGap_eq {ι : Type*} (s : Finset ι) (a C : ι → ℝ) :
    poolingGap s a C =
      min (∑ i ∈ s, max 0 (a i - C i)) (∑ i ∈ s, max 0 (C i - a i)) := by
  have hstep (x y : ℝ) : x - min x y = max 0 (x-y) := by
    rcases le_total x y with h | h
    · rw [min_eq_left h, max_eq_left (sub_nonpos.mpr h), sub_self]
    · rw [min_eq_right h, max_eq_right (sub_nonneg.mpr h)]
  have ha : (∑ i ∈ s, a i) - usableReserve s a C =
      ∑ i ∈ s, max 0 (a i - C i) := by
    unfold usableReserve
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun i _ => hstep (a i) (C i))
  have hc : (∑ i ∈ s, C i) - usableReserve s a C =
      ∑ i ∈ s, max 0 (C i - a i) := by
    unfold usableReserve
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [min_comm (a i) (C i)]
    exact hstep (C i) (a i)
  unfold poolingGap
  rw [← ha, ← hc]
  rcases le_total (∑ i ∈ s, a i) (∑ i ∈ s, C i) with h | h
  · rw [min_eq_left h, min_eq_left (sub_le_sub_right h _)]
  · rw [min_eq_right h, min_eq_right (sub_le_sub_right h _)]

/-- Pooling is an optimistic upper bound, not an admissible allocation. -/
theorem poolingGap_nonneg {ι : Type*} (s : Finset ι) (a C : ι → ℝ) :
    0 ≤ poolingGap s a C := by
  rw [poolingGap_eq]
  exact le_min (Finset.sum_nonneg (fun _ _ => le_max_left _ _))
    (Finset.sum_nonneg (fun _ _ => le_max_left _ _))

/-- Exact increase in usable reserve when a single path cap is increased.
An already reserve-limited path has zero gain. -/
theorem path_capacity_gain (a C t : ℝ) (ht : 0 ≤ t) :
    min a (C+t) - min a C = min t (max 0 (a-C)) := by
  by_cases h : C ≤ a
  · rw [min_eq_right h, max_eq_right (sub_nonneg.mpr h)]
    by_cases h' : C+t ≤ a
    · rw [min_eq_right h', min_eq_left (by linarith : t ≤ a-C)]
      ring
    · rw [min_eq_left (le_of_not_ge h'), min_eq_right (by linarith : a-C ≤ t)]
  · have ha : a ≤ C := le_of_not_ge h
    have ha' : a ≤ C+t := by linarith
    rw [min_eq_left ha', min_eq_left ha, max_eq_left (sub_nonpos.mpr ha),
      min_eq_right ht, sub_self]

/-- The same saturation law applies to an increase in receiving reserve. -/
theorem path_reserve_gain (a C t : ℝ) (ht : 0 ≤ t) :
    min (a+t) C - min a C = min t (max 0 (C-a)) := by
  rw [min_comm (a+t) C, min_comm a C]
  exact path_capacity_gain C a t ht

/-- A capacity-only perturbation repairs the star inequality precisely
when its usable gain covers the signed original shortfall. -/
theorem star_capacity_increase_iff {a₁ a₂ C₁ C₂ d t : ℝ}
    (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂) (hc₁ : 0 ≤ C₁) (hc₂ : 0 ≤ C₂)
    (hd : 0 ≤ d) (ht : 0 ≤ t) :
    StarFeasible a₁ a₂ (C₁+t) C₂ d ↔
      d - (min a₁ C₁ + min a₂ C₂) ≤ min t (max 0 (a₁-C₁)) := by
  rw [starFeasible_iff ha₁ ha₂ (add_nonneg hc₁ ht) hc₂ hd]
  have h := path_capacity_gain a₁ C₁ t ht
  constructor <;> intro hh <;> linarith

/-- Pooling is exact iff all strict bottlenecks point in the same direction.
The empty finite set satisfies both universal conditions. -/
theorem poolingGap_eq_zero_iff {ι : Type*} (s : Finset ι) (a C : ι → ℝ) :
    poolingGap s a C = 0 ↔ (∀ i ∈ s, a i ≤ C i) ∨ (∀ i ∈ s, C i ≤ a i) := by
  have hsum (x y : ι → ℝ) :
      (∑ i ∈ s, max 0 (x i - y i)) = 0 ↔ ∀ i ∈ s, x i ≤ y i := by
    constructor
    · intro he i hi
      have hh : max 0 (x i-y i) ≤ ∑ j ∈ s, max 0 (x j-y j) :=
        Finset.single_le_sum (fun j _ => le_max_left 0 (x j-y j)) hi
      have hl := (le_max_right 0 (x i-y i)).trans hh
      linarith
    · intro h
      exact Finset.sum_eq_zero (fun i hi => max_eq_left (sub_nonpos.mpr (h i hi)))
  rw [poolingGap_eq]
  let X := ∑ i ∈ s, max 0 (a i-C i)
  let Y := ∑ i ∈ s, max 0 (C i-a i)
  change min X Y = 0 ↔ _
  have hx : 0 ≤ X := Finset.sum_nonneg (fun _ _ => le_max_left _ _)
  have hy : 0 ≤ Y := Finset.sum_nonneg (fun _ _ => le_max_left _ _)
  constructor
  · intro h
    rcases le_total X Y with hl | hr
    · rw [min_eq_left hl] at h
      exact Or.inl ((hsum a C).mp h)
    · rw [min_eq_right hr] at h
      exact Or.inr ((hsum C a).mp h)
  · rintro (ha | hc)
    · have h : X = 0 := (hsum a C).mpr ha
      rw [h, min_eq_left hy]
    · have h : Y = 0 := (hsum C a).mpr hc
      rw [h, min_eq_right hx]

/-- Independent finite allocations, with divisible shares and no routing. -/
def IndependentAdmissible {ι : Type*} (s : Finset ι)
    (a C q : ι → ℝ) (d : ℝ) : Prop :=
  (∀ i ∈ s, 0 ≤ q i ∧ (q i ≤ a i ∧ q i ≤ C i)) ∧ ∑ i ∈ s, q i = d

/-- Connect the previously defined usable reserve to exact admissibility. -/
theorem independentAllocation_iff {ι : Type*} (s : Finset ι) (a C : ι → ℝ)
    {d : ℝ} (ha : ∀ i ∈ s, 0 ≤ a i) (hc : ∀ i ∈ s, 0 ≤ C i) (hd : 0 ≤ d) :
    (∃ q, IndependentAdmissible s a C q d) ↔ d ≤ usableReserve s a C := by
  simpa only [IndependentAdmissible, usableReserve, le_min_iff] using
    (bounded_sum_eq_iff s (fun i => min (a i) (C i))
      (fun i hi => le_min (ha i hi) (hc i hi)) hd)

/-- Exact loss from a nonnegative reduction s, including reduction past zero
algebraically. Physical caps require 0 ≤ s ≤ C. -/
theorem path_capacity_loss (a C s : ℝ) (hs : 0 ≤ s) :
    min a C - min a (C-s) = max 0 (s-max 0 (C-a)) := by
  rcases le_total a C with h | h
  · rw [min_eq_left h, max_eq_right (sub_nonneg.mpr h)]
    by_cases hh : a ≤ C-s
    · rw [min_eq_left hh, max_eq_left (by linarith : s-(C-a) ≤ 0), sub_self]
    · rw [min_eq_right (le_of_not_ge hh), max_eq_right (by linarith : 0 ≤ s-(C-a))]
      ring
  · rw [min_eq_right h, min_eq_right (by linarith : C-s ≤ a),
      max_eq_left (sub_nonpos.mpr h), sub_zero, max_eq_right hs]
    ring

/-- Exact joint change in independent reserve and capacity, for signed r,t.
This is not a law for the response of physical interventions. -/
theorem path_joint_change (a C r t : ℝ) :
    min (a+r) (C+t) - min a C =
      min (r+max 0 (a-C)) (t+max 0 (C-a)) := by
  rcases le_total a C with h | h
  · rw [min_eq_left h, max_eq_left (sub_nonpos.mpr h),
      max_eq_right (sub_nonneg.mpr h), add_zero]
    rcases le_total (a+r) (C+t) with hh | hh
    · rw [min_eq_left hh, min_eq_left (by linarith : r ≤ t+(C-a))]
      ring
    · rw [min_eq_right hh, min_eq_right (by linarith : t+(C-a) ≤ r)]
      ring
  · rw [min_eq_right h, max_eq_right (sub_nonneg.mpr h),
      max_eq_left (sub_nonpos.mpr h), add_zero]
    rcases le_total (a+r) (C+t) with hh | hh
    · rw [min_eq_left hh, min_eq_left (by linarith : r+(a-C) ≤ t)]
      ring
    · rw [min_eq_right hh, min_eq_right (by linarith : t ≤ r+(a-C))]
      ring

/-- Independent single-parameter gains need not add on the same path. -/
theorem path_joint_gain_not_additive :
    (min (0+1 : ℝ) (0+1) - min 0 0) ≠
      (min (0+1 : ℝ) 0 - min 0 0) + (min (0 : ℝ) (0+1) - min 0 0) := by
  norm_num

end LeanLandslide
