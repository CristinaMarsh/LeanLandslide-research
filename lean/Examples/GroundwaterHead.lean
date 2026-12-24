import LeanLandslide.GroundwaterHead

set_option warningAsError true
open LeanLandslide

-- Constructed inputs: A=2 m², c=5 kPa, sigma=30 kPa, mu=1/2,
-- gamma=10 kN/m³, z=100 m, D=30 kN. All heads are local, in m.
example : headMargin 2 5 30 (1/2) 10 100 30 101 = 0 := by
  norm_num [headMargin, resistanceMargin, shearCapacity, effectiveNormalStress, porePressureFromHead]

-- Local margin becomes negative above 101 m; a fixed 5 kN usable reserve
-- extends the algebraic allocation threshold to 101.5 m.
example : headMargin 2 5 30 (1/2) 10 100 30 (203/2) = -5 := by
  norm_num [headMargin, resistanceMargin, shearCapacity, effectiveNormalStress, porePressureFromHead]

example : StarFeasible 8 2 3 7 (max 0 (-headMargin 2 5 30 (1/2) 10 100 30 (203/2))) := by
  rw [headStar_iff_threshold 2 5 30 (1/2) 10 100 30 (203/2) 8 2 3 7 (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  norm_num [headMargin, resistanceMargin, shearCapacity, effectiveNormalStress, porePressureFromHead]

example : ¬ StarFeasible 8 2 3 7 (max 0 (-headMargin 2 5 30 (1/2) 10 100 30 102)) := by
  rw [headStar_iff_threshold 2 5 30 (1/2) 10 100 30 102 8 2 3 7 (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  norm_num [headMargin, resistanceMargin, shearCapacity, effectiveNormalStress, porePressureFromHead]

-- The zero-friction model cannot imply a strict head sensitivity.
example (H : ℝ) : headMargin 2 5 30 0 10 100 30 H =
    headMargin 2 5 30 0 10 100 30 100 := by
  apply headMargin_zero_slope
  norm_num

-- Total stress changing alongside head can reverse the fixed-stress conclusion.
example : headMargin 2 5 45 (1/2) 10 100 30 102 >
    headMargin 2 5 30 (1/2) 10 100 30 101 := by
  norm_num [headMargin, resistanceMargin, shearCapacity, effectiveNormalStress, porePressureFromHead]
