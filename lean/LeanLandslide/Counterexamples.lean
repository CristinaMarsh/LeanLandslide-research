import LeanLandslide.ShearStrength

set_option warningAsError true
namespace LeanLandslide

/-- Higher pore pressure does not imply lower effective stress if total stress
    can change simultaneously. An algebraic counterexample, not a field case. -/
theorem changingTotalStress_counterexample :
    (20 : ℝ) > 10 ∧ effectiveNormalStress 120 20 > effectiveNormalStress 100 10 := by
  norm_num [effectiveNormalStress]

/-- Strict weakening fails for a zero friction coefficient. -/
theorem zeroFriction_noWeakening (c sigma u1 u2 : ℝ) :
    shearCapacity c sigma u1 0 = shearCapacity c sigma u2 0 := by
  simp [shearCapacity]

end LeanLandslide
