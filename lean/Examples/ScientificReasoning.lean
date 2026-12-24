import LeanLandslide.AllocationStructure
import LeanLandslide.HeadHeterogeneity

set_option warningAsError true
open LeanLandslide

-- The nominal totals (10 and 10 kN) overstate usable reserve (5 kN).
example : poolingGap (Finset.univ : Finset (Fin 2))
    (fun i => if i = 0 then 8 else 2) (fun i => if i = 0 then 3 else 7) = 5 := by
  norm_num [poolingGap, usableReserve, Fin.sum_univ_two]

-- Increasing the already nonbinding cap does not help.
example : min (2 : ℝ) (7+1) - min 2 7 = 0 := by
  rw [path_capacity_gain 2 7 1 (by norm_num)]
  norm_num

-- A 4 kN increment can yield only 1 kN beyond an existing cap of 7.
example : min (8 : ℝ) (7+4) - min 8 7 = 1 := by
  rw [path_capacity_gain 8 7 4 (by norm_num)]
  norm_num

-- The 1 kN shortfall is repaired by a 1 kN increment on the binding path.
example : StarFeasible 8 2 (3+1) 7 6 := by
  rw [star_capacity_increase_iff (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  norm_num

-- Equal total perturbations alone do not imply equal sums with heterogeneous sensitivity.
example : (1 : ℝ) * 2 + 2 * 1 ≠ 1 * 1 + 2 * 2 := by norm_num
