import LeanLandslide.ThreeBlockTransfer

set_option warningAsError true
namespace LeanLandslide

/-- Local gauge pore pressure for constant fluid unit weight gamma.
H and z refer to the same point and datum; velocity head is neglected.
This is not a groundwater-flow solver. -/
def porePressureFromHead (gamma H z : ℝ) : ℝ := gamma * (H - z)

/-- Scalar source margin under fixed mechanical parameters and local head. -/
def headMargin (A c sigma mu gamma z D H : ℝ) : ℝ :=
  resistanceMargin (A * shearCapacity c sigma (porePressureFromHead gamma H z) mu) D

theorem porePressure_datum_shift (gamma H z t : ℝ) :
    porePressureFromHead gamma (H + t) (z + t) = porePressureFromHead gamma H z := by
  unfold porePressureFromHead
  ring

/-- The head dependence is affine when all other inputs stay fixed. -/
theorem headMargin_affine (A c sigma mu gamma z D H : ℝ) :
    headMargin A c sigma mu gamma z D H =
      headMargin A c sigma mu gamma z D z - (H - z) * (A * mu * gamma) := by
  unfold headMargin resistanceMargin shearCapacity effectiveNormalStress porePressureFromHead
  ring

/-- Conditional monotonicity in head; no statement about coupled mechanics. -/
theorem headMargin_antitone (A c sigma mu gamma z D H₁ H₂ : ℝ)
    (hk : 0 ≤ A * mu * gamma) (hH : H₁ ≤ H₂) :
    headMargin A c sigma mu gamma z D H₂ ≤ headMargin A c sigma mu gamma z D H₁ := by
  rw [headMargin_affine A c sigma mu gamma z D H₂,
      headMargin_affine A c sigma mu gamma z D H₁]
  have hm := mul_le_mul_of_nonneg_right (sub_le_sub_right hH z) hk
  linarith

/-- The zero-sensitivity case is not a finite-head threshold problem. -/
theorem headMargin_zero_slope (A c sigma mu gamma z D H : ℝ)
    (hk : A * mu * gamma = 0) :
    headMargin A c sigma mu gamma z D H = headMargin A c sigma mu gamma z D z := by
  rw [headMargin_affine A c sigma mu gamma z D H, hk, mul_zero, sub_zero]

/-- Algebraic threshold for a fixed extra allowance U; k must be positive. -/
theorem headMargin_withReserve_iff (A c sigma mu gamma z D H U : ℝ)
    (hk : 0 < A * mu * gamma) :
    0 ≤ headMargin A c sigma mu gamma z D H + U ↔
      H ≤ z + (headMargin A c sigma mu gamma z D z + U) / (A * mu * gamma) := by
  rw [headMargin_affine A c sigma mu gamma z D H]
  constructor
  · intro h
    have hp : (H - z) * (A * mu * gamma) ≤
        headMargin A c sigma mu gamma z D z + U := by linarith
    have hh := (le_div_iff₀ hk).mpr hp
    linarith
  · intro h
    have hh : H - z ≤
        (headMargin A c sigma mu gamma z D z + U) / (A * mu * gamma) := by linarith
    have hp := (le_div_iff₀ hk).mp hh
    linarith

/-- Local scalar demand coverage, not a real failure head. -/
theorem headMargin_nonneg_iff (A c sigma mu gamma z D H : ℝ)
    (hk : 0 < A * mu * gamma) :
    0 ≤ headMargin A c sigma mu gamma z D H ↔
      H ≤ z + headMargin A c sigma mu gamma z D z / (A * mu * gamma) := by
  simpa using headMargin_withReserve_iff A c sigma mu gamma z D H 0 hk

/-- Exact algebraic threshold for a single head-dependent source, with
two fixed receiving reserves and independent fixed path caps. -/
theorem headStar_iff_threshold (A c sigma mu gamma z D H a₁ a₂ C₁ C₂ : ℝ)
    (hk : 0 < A * mu * gamma) (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂)
    (hc₁ : 0 ≤ C₁) (hc₂ : 0 ≤ C₂) :
    StarFeasible a₁ a₂ C₁ C₂ (max 0 (-headMargin A c sigma mu gamma z D H)) ↔
      H ≤ z + (headMargin A c sigma mu gamma z D z + (min a₁ C₁ + min a₂ C₂)) /
        (A * mu * gamma) := by
  rw [starFeasible_iff ha₁ ha₂ hc₁ hc₂ (le_max_left 0 _)]
  have hU : 0 ≤ min a₁ C₁ + min a₂ C₂ := add_nonneg (le_min ha₁ hc₁) (le_min ha₂ hc₂)
  have he : max 0 (-headMargin A c sigma mu gamma z D H) ≤ min a₁ C₁ + min a₂ C₂ ↔
      0 ≤ headMargin A c sigma mu gamma z D H + (min a₁ C₁ + min a₂ C₂) := by
    constructor
    · intro h
      have hl := (le_max_right 0 (-headMargin A c sigma mu gamma z D H)).trans h
      linarith
    · intro h
      exact max_le hU (by linarith)
  rw [he]
  exact headMargin_withReserve_iff A c sigma mu gamma z D H (min a₁ C₁ + min a₂ C₂) hk

end LeanLandslide
