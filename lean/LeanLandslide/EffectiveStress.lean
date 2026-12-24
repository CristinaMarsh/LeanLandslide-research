import Mathlib

set_option warningAsError true
namespace LeanLandslide

/-- Scalar effective normal stress in a stipulated saturated-soil model.
Compression is positive; both arguments use the same stress unit. -/
def effectiveNormalStress (sigma u : ℝ) : ℝ := sigma - u

/-- At fixed total normal stress, increasing pore pressure cannot increase
    effective normal stress. This is algebra, not a proof of the physical law. -/
theorem effectiveStress_antitone (sigma u1 u2 : ℝ) (hu : u1 ≤ u2) :
    effectiveNormalStress sigma u2 ≤ effectiveNormalStress sigma u1 := by
  unfold effectiveNormalStress
  linarith

/-- The stipulated compressive effective-stress domain. -/
theorem effectiveStress_nonneg (sigma u : ℝ) (h : u ≤ sigma) :
    0 ≤ effectiveNormalStress sigma u := by
  unfold effectiveNormalStress
  linarith

end LeanLandslide
