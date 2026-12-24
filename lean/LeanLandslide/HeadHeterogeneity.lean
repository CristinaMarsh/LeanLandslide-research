import LeanLandslide.GroundwaterHead

set_option warningAsError true
open scoped BigOperators
namespace LeanLandslide

/-- Finite head perturbations at fixed per-location parameters. The change
in total scalar margin is a sensitivity-weighted sum, not a flow law. -/
theorem headMargin_sum_change {ι : Type*} (s : Finset ι)
    (A c sigma mu gamma z D H delta : ι → ℝ) :
    (∑ i ∈ s, headMargin (A i) (c i) (sigma i) (mu i) (gamma i) (z i) (D i)
      (H i + delta i)) =
      (∑ i ∈ s, headMargin (A i) (c i) (sigma i) (mu i) (gamma i) (z i) (D i) (H i)) -
      (∑ i ∈ s, (A i * mu i * gamma i) * delta i) := by
  calc
    _ = ∑ i ∈ s, (headMargin (A i) (c i) (sigma i) (mu i) (gamma i) (z i) (D i) (H i)
        - (A i * mu i * gamma i) * delta i) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [headMargin_affine (A i) (c i) (sigma i) (mu i) (gamma i) (z i) (D i)
        (H i + delta i),
        headMargin_affine (A i) (c i) (sigma i) (mu i) (gamma i) (z i) (D i) (H i)]
      ring
    _ = _ := Finset.sum_sub_distrib

/-- With equal sensitivity, equal total head perturbation is sufficient for
equal total margin, while individual margins may differ. -/
theorem headMargin_sum_equal_of_uniform_sensitivity {ι : Type*} (s : Finset ι)
    (A c sigma mu gamma z D H delta₁ delta₂ : ι → ℝ) (k : ℝ)
    (hk : ∀ i ∈ s, A i * mu i * gamma i = k)
    (hdelta : (∑ i ∈ s, delta₁ i) = ∑ i ∈ s, delta₂ i) :
    (∑ i ∈ s, headMargin (A i) (c i) (sigma i) (mu i) (gamma i) (z i) (D i)
      (H i + delta₁ i)) =
    (∑ i ∈ s, headMargin (A i) (c i) (sigma i) (mu i) (gamma i) (z i) (D i)
      (H i + delta₂ i)) := by
  rw [headMargin_sum_change s A c sigma mu gamma z D H delta₁,
    headMargin_sum_change s A c sigma mu gamma z D H delta₂]
  have h₁ : (∑ i ∈ s, (A i * mu i * gamma i) * delta₁ i) =
      k * ∑ i ∈ s, delta₁ i := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i hi => by rw [hk i hi])
  have h₂ : (∑ i ∈ s, (A i * mu i * gamma i) * delta₂ i) =
      k * ∑ i ∈ s, delta₂ i := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i hi => by rw [hk i hi])
  rw [h₁, h₂, hdelta]

/-- Same head multiset, same aggregate margin, same fixed caps and source
deficit, but opposite allocation feasibility. The receiving heads are
swapped; the source head and all other parameters are preserved. -/
theorem groundwater_permutation_counterexample :
    let m := fun D H : ℝ => headMargin 2 5 30 (1/2) 10 100 D H
    m 22 (1009/10) + m 28 (1001/10) + m 30 (1017/10) =
      m 22 (1001/10) + m 28 (1009/10) + m 30 (1017/10) ∧
    StarFeasible (m 22 (1009/10)) (m 28 (1001/10)) 3 7
      (max 0 (-m 30 (1017/10))) ∧
    ¬ StarFeasible (m 22 (1001/10)) (m 28 (1009/10)) 3 7
      (max 0 (-m 30 (1017/10))) := by
  dsimp only
  have hA : headMargin 2 5 30 (1/2) 10 100 22 (1009/10) = 9 := by
    norm_num [headMargin, resistanceMargin, shearCapacity, effectiveNormalStress, porePressureFromHead]
  have hB : headMargin 2 5 30 (1/2) 10 100 28 (1001/10) = 11 := by
    norm_num [headMargin, resistanceMargin, shearCapacity, effectiveNormalStress, porePressureFromHead]
  have hA' : headMargin 2 5 30 (1/2) 10 100 22 (1001/10) = 17 := by
    norm_num [headMargin, resistanceMargin, shearCapacity, effectiveNormalStress, porePressureFromHead]
  have hB' : headMargin 2 5 30 (1/2) 10 100 28 (1009/10) = 3 := by
    norm_num [headMargin, resistanceMargin, shearCapacity, effectiveNormalStress, porePressureFromHead]
  have hD : headMargin 2 5 30 (1/2) 10 100 30 (1017/10) = -7 := by
    norm_num [headMargin, resistanceMargin, shearCapacity, effectiveNormalStress, porePressureFromHead]
  rw [hA, hB, hA', hB', hD, neg_neg, max_eq_right (by norm_num : (0 : ℝ) ≤ 7)]
  refine ⟨by norm_num, ⟨3, 4, by norm_num [StarAdmissible]⟩, ?_⟩
  rw [starFeasible_iff
    (by norm_num : (0 : ℝ) ≤ 17) (by norm_num : (0 : ℝ) ≤ 3)
    (by norm_num : (0 : ℝ) ≤ 3) (by norm_num : (0 : ℝ) ≤ 7)
    (by norm_num : (0 : ℝ) ≤ 7)]
  norm_num

/-- Same total head perturbation at two locations but different
aggregate response when sensitivities differ (here via area). -/
theorem headSensitivity_heterogeneous_counterexample :
    let m := fun A H : ℝ => headMargin A 5 30 (1/2) 10 100 22 H
    (1+0 : ℝ) = 0+1 ∧ m 2 101 + m 4 100 ≠ m 2 100 + m 4 101 := by
  norm_num [headMargin, resistanceMargin, shearCapacity,
    effectiveNormalStress, porePressureFromHead]

/-- The earlier permutation uses uniform sensitivity and pressures in the
nonnegative effective normal stress regime. This is not field validation. -/
theorem groundwater_permutation_pressure_domain :
    (2 * (1/2) * 10 : ℝ) = 10 ∧
    0 ≤ porePressureFromHead 10 (1009/10) 100 ∧
    porePressureFromHead 10 (1009/10) 100 ≤ 30 ∧
    0 ≤ porePressureFromHead 10 (1001/10) 100 ∧
    porePressureFromHead 10 (1001/10) 100 ≤ 30 ∧
    0 ≤ porePressureFromHead 10 (1017/10) 100 ∧
    porePressureFromHead 10 (1017/10) 100 ≤ 30 := by
  norm_num [porePressureFromHead]

end LeanLandslide
