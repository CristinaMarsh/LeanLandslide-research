import LeanLandslide.EffectiveStress

set_option warningAsError true
namespace LeanLandslide

/-- Scalar Mohr–Coulomb shear capacity under an assumed constitutive law.
mu represents tan(phi); it is dimensionless. c, sigma and u share stress units.
Physical use is restricted to an appropriate compressive effective-stress domain. -/
def shearCapacity (c sigma u mu : ℝ) : ℝ :=
  c + effectiveNormalStress sigma u * mu

/-- Conditional monotonicity, holding c, sigma and mu fixed. -/
theorem shearCapacity_antitone (c sigma u1 u2 mu : ℝ)
    (hmu : 0 ≤ mu) (hu : u1 ≤ u2) :
    shearCapacity c sigma u2 mu ≤ shearCapacity c sigma u1 mu := by
  unfold shearCapacity
  exact add_le_add_left
    (mul_le_mul_of_nonneg_right (effectiveStress_antitone sigma u1 u2 hu) hmu) c

/-- Nonnegative capacity on a specified physical parameter domain. -/
theorem shearCapacity_nonneg (c sigma u mu : ℝ)
    (hc : 0 ≤ c) (hs : u ≤ sigma) (hmu : 0 ≤ mu) :
    0 ≤ shearCapacity c sigma u mu := by
  unfold shearCapacity
  exact add_nonneg hc (mul_nonneg (effectiveStress_nonneg sigma u hs) hmu)

/-- Signed capacity difference at fixed material parameters and total stress. -/
theorem shearCapacity_difference (c sigma u1 u2 mu : ℝ) :
    shearCapacity c sigma u1 mu - shearCapacity c sigma u2 mu = (u2-u1)*mu := by
  unfold shearCapacity effectiveNormalStress
  ring

end LeanLandslide
