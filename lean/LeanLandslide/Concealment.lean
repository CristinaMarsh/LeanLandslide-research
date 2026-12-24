import LeanLandslide.MismatchGeometry

/-!
# Corollary 1. When a nonnegative sum conceals an infeasible allocation

One source has signed margin m. Receiver reserves and connection caps use
the same force unit. Shares are divisible and independent, with fixed bounds.
The tests concern scalar bookkeeping only. AI-assisted formalization.
-/

set_option warningAsError true
open scoped BigOperators
namespace LeanLandslide

/-- Index 0 is the source. All other entries are the receiver margins. -/
theorem aggregateMargin_split (n : ℕ) (m : Fin (n+1) → ℝ) :
    aggregateMargin (n+1) m = m 0 + ∑ i : Fin n, m i.succ := by
  exact Fin.sum_univ_succ m

/-- The positive part matters if the source itself has spare resistance. -/
theorem aggregate_pass_iff (m A : ℝ) (hA : 0 ≤ A) :
    0 ≤ m + A ↔ max 0 (-m) ≤ A := by
  rw [max_le_iff]
  constructor
  · intro h
    exact ⟨hA, by linarith⟩
  · rintro ⟨_, h⟩
    linarith

variable {ι : Type*} (s : Finset ι) (a C : ι → ℝ)

/-- Corollary 1, Eq. (5). Exact coverage fails despite a nonnegative total.
The left endpoint is feasible. At the right endpoint the total may be zero. -/
theorem aggregate_concealment_iff (m : ℝ)
    (ha : ∀ i ∈ s, 0 ≤ a i) (hc : ∀ i ∈ s, 0 ≤ C i) :
    (0 ≤ m + ∑ i ∈ s, a i ∧
      ¬ ∃ q, IndependentAdmissible s a C q (max 0 (-m))) ↔
    max 0 (-m) ∈ Set.Ioc (usableReserve s a C) (∑ i ∈ s, a i) := by
  rw [aggregate_pass_iff m _ (Finset.sum_nonneg ha),
      independentAllocation_iff s a C ha hc (le_max_left 0 (-m)),
      not_le, Set.mem_Ioc, and_comm]

/-- Corollary 1, Eq. (5). The pooled endpoint belongs to the first
segment when U < P. Either segment can be empty. -/
theorem concealment_partition :
    let A := ∑ i ∈ s, a i
    let P := min A (∑ i ∈ s, C i)
    let U := usableReserve s a C
    Set.Ioc U A = Set.Ioc U P ∪ Set.Ioc P A ∧
      Disjoint (Set.Ioc U P) (Set.Ioc P A) := by
  intro A P U
  have hup : U ≤ P := sub_nonneg.mp (poolingGap_nonneg s a C)
  have hpa : P ≤ A := min_le_left _ _
  constructor
  · ext d
    constructor
    · rintro ⟨hu, ha⟩
      rcases le_or_gt d P with hp | hp
      · exact Or.inl ⟨hu, hp⟩
      · exact Or.inr ⟨hp, ha⟩
    · rintro (⟨hu, hp⟩ | ⟨hp, ha⟩)
      · exact ⟨hu, hp.trans hpa⟩
      · exact ⟨lt_of_le_of_lt hup hp, ha⟩
  · exact Set.disjoint_left.mpr (fun _ h₁ h₂ => (not_lt_of_ge h₁.2) h₂.1)

/-- Corollary 1, Eq. (6). Width in force units, with no probability model. -/
theorem concealment_width :
    let A := ∑ i ∈ s, a i
    let B := ∑ i ∈ s, C i
    let U := usableReserve s a C
    A - U = poolingGap s a C + max 0 (A-B) ∧
    A - U = (pairMismatch s a C + A - B) / 2 := by
  intro A B U
  constructor
  · change A - U = min A B - U + max 0 (A-B)
    rcases le_total A B with h | h
    · rw [min_eq_left h, max_eq_left (sub_nonpos.mpr h), add_zero]
    · rw [min_eq_right h, max_eq_right (sub_nonneg.mpr h)]
      ring
  · have h : U = (A+B-pairMismatch s a C) / 2 := usableReserve_eq_L1 s a C
    rw [h]
    ring

/-- Agreement for every nonnegative deficit requires sufficient capacity
at each receiver, even if pooling is exact in the opposite ordering. -/
theorem aggregate_exact_for_all_iff
    (ha : ∀ i ∈ s, 0 ≤ a i) (hc : ∀ i ∈ s, 0 ≤ C i) :
    (∀ d : ℝ, 0 ≤ d → (d ≤ ∑ i ∈ s, a i ↔
        ∃ q, IndependentAdmissible s a C q d)) ↔ ∀ i ∈ s, a i ≤ C i := by
  constructor
  · intro h i hi
    obtain ⟨q, hq, he⟩ := (h _ (Finset.sum_nonneg ha)).mp le_rfl
    have hnon : ∀ j ∈ s, 0 ≤ a j - q j :=
      fun j hj => sub_nonneg.mpr (hq j hj).2.1
    have hle : a i - q i ≤ ∑ j ∈ s, (a j - q j) :=
      Finset.single_le_sum hnon hi
    rw [Finset.sum_sub_distrib, he, sub_self] at hle
    exact (sub_nonpos.mp hle).trans (hq i hi).2.2
  · intro h d hd
    have hu : usableReserve s a C = ∑ i ∈ s, a i :=
      Finset.sum_congr rfl (fun i hi => min_eq_left (h i hi))
    rw [independentAllocation_iff s a C ha hc hd, hu]

end LeanLandslide
