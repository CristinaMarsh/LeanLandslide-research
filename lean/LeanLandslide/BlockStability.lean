import LeanLandslide.ShearStrength

set_option warningAsError true
namespace LeanLandslide

/-- Idealized planar sliding block: uniform shear capacity over area A,
    with a prescribed positive driving shear force D. Not a general slope model.

    Marked `noncomputable` because division on `ℝ` depends on
    `Real.instDivInvMonoid`, which has no executable code in this foundation.
    The annotation does not change the mathematical definition.

    The function is total on `ℝ`. In this foundation `a / 0 = 0`, so the value
    at `D = 0` is not a physical safety factor. The theorems below assume `D > 0`. -/
noncomputable def factorOfSafety (A c sigma u mu D : ℝ) : ℝ :=
  A * shearCapacity c sigma u mu / D

/-- Conditional pore-pressure monotonicity with all other inputs fixed. -/
theorem factorOfSafety_antitone (A c sigma u1 u2 mu D : ℝ)
    (hA : 0 ≤ A) (hD : 0 < D) (hmu : 0 ≤ mu) (hu : u1 ≤ u2) :
    factorOfSafety A c sigma u2 mu D ≤ factorOfSafety A c sigma u1 mu D := by
  unfold factorOfSafety
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (shearCapacity_antitone c sigma u1 u2 mu hmu hu) hA)
    (le_of_lt hD)

/-- In this model only, FS ≥ 1 iff shear resistance ≥ driving force. -/
theorem factorOfSafety_ge_one_iff (A c sigma u mu D : ℝ) (hD : 0 < D) :
    1 ≤ factorOfSafety A c sigma u mu D ↔ D ≤ A * shearCapacity c sigma u mu := by
  unfold factorOfSafety
  rw [le_div_iff₀ hD, one_mul]

end LeanLandslide
