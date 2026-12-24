import LeanLandslide.AllocationStructure

/-!
# Phase 09-G: L1 mismatch geometry of independent allocations

The identities and inequalities below are included in docs/Audit.lean.
The area, volume and total variation interpretations are separate hand derivations.

The identities are algebraic over the reals. Their mechanical reading requires
nonnegative reserves and caps and the existing independent-path assumptions.
-/

set_option warningAsError true
open scoped BigOperators
namespace LeanLandslide

/-- Half-sum form of the minimum, valid for all real inputs. -/
theorem min_eq_half_sub_abs (x y : ℝ) : min x y = (x + y - |x - y|) / 2 := by
  rcases le_total x y with h | h
  · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]
    ring
  · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]
    ring

/-- L1 mismatch between paired reserves and caps on a finite set of paths. -/
noncomputable def pairMismatch {ι : Type*} (s : Finset ι) (a C : ι → ℝ) : ℝ :=
  ∑ i ∈ s, |a i - C i|

/-- G1: usable reserve from totals and L1 mismatch. -/
theorem usableReserve_eq_L1 {ι : Type*} (s : Finset ι) (a C : ι → ℝ) :
    usableReserve s a C =
      ((∑ i ∈ s, a i) + (∑ i ∈ s, C i) - pairMismatch s a C) / 2 := by
  unfold usableReserve pairMismatch
  have h : ∀ i ∈ s, min (a i) (C i) = (a i + C i - |a i - C i|) / 2 :=
    fun i _ => min_eq_half_sub_abs (a i) (C i)
  rw [Finset.sum_congr rfl h, ← Finset.sum_div, Finset.sum_sub_distrib,
    Finset.sum_add_distrib]

/-- G1: pooling gap from L1 mismatch and the difference of totals. -/
theorem poolingGap_eq_L1 {ι : Type*} (s : Finset ι) (a C : ι → ℝ) :
    poolingGap s a C =
      (pairMismatch s a C - |(∑ i ∈ s, a i) - ∑ i ∈ s, C i|) / 2 := by
  unfold poolingGap
  rw [usableReserve_eq_L1, min_eq_half_sub_abs]
  ring

/-- G2: equal totals M give U = M - L/2. -/
theorem usableReserve_equalTotal {ι : Type*} (s : Finset ι) (a C : ι → ℝ) {M : ℝ}
    (ha : ∑ i ∈ s, a i = M) (hc : ∑ i ∈ s, C i = M) :
    usableReserve s a C = M - pairMismatch s a C / 2 := by
  rw [usableReserve_eq_L1, ha, hc]
  ring

/-- G2: equal totals M give E = L/2. -/
theorem poolingGap_equalTotal {ι : Type*} (s : Finset ι) (a C : ι → ℝ) {M : ℝ}
    (ha : ∑ i ∈ s, a i = M) (hc : ∑ i ∈ s, C i = M) :
    poolingGap s a C = pairMismatch s a C / 2 := by
  rw [poolingGap_eq_L1, ha, hc, sub_self, abs_zero]
  ring

/-- G2: with the existing admissibility predicate `IndependentAdmissible`,
equal totals turn feasibility into an L1 condition. -/
theorem independentAllocation_equalTotal_iff {ι : Type*} (s : Finset ι)
    (a C : ι → ℝ) {M d : ℝ}
    (ha0 : ∀ i ∈ s, 0 ≤ a i) (hc0 : ∀ i ∈ s, 0 ≤ C i) (hd : 0 ≤ d)
    (ha : ∑ i ∈ s, a i = M) (hc : ∑ i ∈ s, C i = M) :
    (∃ q, IndependentAdmissible s a C q d) ↔ pairMismatch s a C ≤ 2 * (M - d) := by
  rw [independentAllocation_iff s a C ha0 hc0 hd, usableReserve_equalTotal s a C ha hc]
  constructor <;> intro h <;> linarith

/-- G4: two paths with equal totals M. -/
theorem twoPath_usable (M a₁ C₁ : ℝ) :
    min a₁ C₁ + min (M - a₁) (M - C₁) = M - |a₁ - C₁| := by
  rw [min_eq_half_sub_abs, min_eq_half_sub_abs,
    show M - a₁ - (M - C₁) = -(a₁ - C₁) by ring, abs_neg]
  ring

/-- G4: exact two-path feasibility with the existing `StarFeasible` predicate. -/
theorem twoPath_feasible_iff {M a₁ C₁ d : ℝ} (ha : 0 ≤ a₁) (ha' : a₁ ≤ M)
    (hc : 0 ≤ C₁) (hc' : C₁ ≤ M) (hd : 0 ≤ d) :
    StarFeasible a₁ (M - a₁) C₁ (M - C₁) d ↔ d ≤ M - |a₁ - C₁| := by
  rw [starFeasible_iff ha (sub_nonneg.mpr ha') hc (sub_nonneg.mpr hc') hd,
    twoPath_usable]

/-- G4: the same condition as two linear inequalities (a convex polyhedron
together with the box constraints and d ≥ 0). -/
theorem twoPath_feasible_linear (M a₁ C₁ d : ℝ) :
    d ≤ M - |a₁ - C₁| ↔ d + (a₁ - C₁) ≤ M ∧ d - (a₁ - C₁) ≤ M := by
  constructor
  · intro h
    have h1 := le_abs_self (a₁ - C₁)
    have h2 := neg_abs_le (a₁ - C₁)
    constructor <;> linarith
  · rintro ⟨h1, h2⟩
    have h3 : |a₁ - C₁| ≤ M - d := abs_le.mpr ⟨by linarith, by linarith⟩
    linarith

end LeanLandslide
