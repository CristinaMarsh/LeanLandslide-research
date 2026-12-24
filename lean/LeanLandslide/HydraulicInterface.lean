import LeanLandslide.InterfaceBounds
import LeanLandslide.GroundwaterHead

/-!
A compressed patch, a prescribed local hydraulic head and a frozen tangential
reference force. See docs/HYDRAULIC_INTERFACE.md for the constitutive domain.
AI-assisted. The algebra does not certify contact closure or equilibrium.
-/
set_option warningAsError true
open scoped BigOperators
namespace LeanLandslide

/-- Coulomb radius in force units. N is total compressive force, not stress. -/
def patchRadius (S c N mu gamma H e : ℝ) : ℝ :=
  c*S + mu*(N-S*porePressureFromHead gamma H e)

/-- Forward force increment at fixed transverse component w. Use only after
checking T ≥ 0 and reference membership. No positive-part clipping. -/
noncomputable def forwardCap (T t w : ℝ) : ℝ := Real.sqrt (T^2-w^2) - t

theorem patchRadius_change (S c N₀ N₁ mu gamma H₀ H₁ e : ℝ) :
    patchRadius S c N₀ mu gamma H₀ e - patchRadius S c N₁ mu gamma H₁ e =
      mu*(S*gamma*(H₁-H₀)-(N₁-N₀)) := by
  unfold patchRadius porePressureFromHead
  ring

theorem patchRadius_falls_iff (S c N₀ N₁ mu gamma H₀ H₁ e : ℝ) (hm : 0 < mu) :
    patchRadius S c N₁ mu gamma H₁ e < patchRadius S c N₀ mu gamma H₀ e ↔
      N₁-N₀ < S*gamma*(H₁-H₀) := by
  rw [← sub_pos, patchRadius_change, mul_pos_iff_of_pos_left hm, sub_pos]

/-- Both effective compressive forces are positive. A rising head alone
does not order the radii if the normal reaction also changes. -/
theorem rising_head_larger_radius :
    (0:ℝ) < 1 ∧ 0 < 20-porePressureFromHead 10 0 0 ∧
    0 < 32-porePressureFromHead 10 1 0 ∧
    patchRadius 1 0 20 (1/2) 10 0 0 = 10 ∧ patchRadius 1 0 32 (1/2) 10 1 0 = 11 := by
  norm_num [patchRadius, porePressureFromHead]

theorem forwardCap_nonneg (T t w : ℝ) (hi : t^2+w^2 ≤ T^2) :
    0 ≤ forwardCap T t w :=
  (remaining_shear_iff T t w 0 hi le_rfl).mp (by simpa using hi)

/-- Exact force budget for a prescribed forward increment, with loss L.
Reference membership and nonnegative radius refer to the final state. -/
theorem target_budget_iff (T L t w q : ℝ) (hT : 0 ≤ T-L)
    (hi : t^2+w^2 ≤ (T-L)^2) (hq : 0 ≤ q) :
    q ≤ forwardCap (T-L) t w ↔ L ≤ T-Real.sqrt ((t+q)^2+w^2) := by
  unfold forwardCap
  rw [← remaining_shear_iff (T-L) t w q hi hq,
    show L ≤ T-Real.sqrt ((t+q)^2+w^2) ↔ Real.sqrt ((t+q)^2+w^2) ≤ T-L by
      constructor <;> intro h <;> linarith, Real.sqrt_le_iff]
  exact ⟨fun h => ⟨hT,h⟩,fun h => h.2⟩

/-- The loss in forward allowance is at least the loss in radius.
The inequality is strict for nonzero transverse preload and a strict drop. -/
theorem forwardCap_loss (T₀ T₁ t w : ℝ) (hT : 0 ≤ T₁) (h : T₁ ≤ T₀)
    (hi : t^2+w^2 ≤ T₁^2) :
    T₀-T₁ ≤ forwardCap T₀ t w - forwardCap T₁ t w ∧
    (T₁ < T₀ → w ≠ 0 → T₀-T₁ < forwardCap T₀ t w - forwardCap T₁ t w) := by
  have hs : T₁^2 ≤ T₀^2 := by nlinarith
  have h₀ := Real.sq_sqrt (show 0 ≤ T₀^2-w^2 by nlinarith [sq_nonneg t])
  have h₁ := Real.sq_sqrt (show 0 ≤ T₁^2-w^2 by nlinarith [sq_nonneg t])
  have hn := Real.sqrt_nonneg (T₀^2-w^2)
  have ha : Real.sqrt (T₁^2-w^2) ≤ T₁ :=
    Real.sqrt_le_iff.mpr ⟨hT,by nlinarith [sq_nonneg w]⟩
  unfold forwardCap
  constructor
  · have hb : (Real.sqrt (T₁^2-w^2)+(T₀-T₁))^2 ≤ (Real.sqrt (T₀^2-w^2))^2 := by
      nlinarith only [h₀,h₁,mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr ha)]
    nlinarith only [hb,hn]
  · intro hd hw
    have hl : Real.sqrt (T₁^2-w^2) < T₁ := by
      rcases ha.eq_or_lt with he | he
      · rw [he] at h₁
        nlinarith [sq_pos_of_ne_zero hw]
      · exact he
    have hb : (Real.sqrt (T₁^2-w^2)+(T₀-T₁))^2 < (Real.sqrt (T₀^2-w^2))^2 := by
      nlinarith only [h₀,h₁,mul_pos (sub_pos.mpr hd) (sub_pos.mpr hl)]
    nlinarith only [hb,hn]

/-- Independent disks reduce exactly to the existing finite allocation test.
The scalar bounds a are separate receiver reserves. -/
theorem diskAllocation_iff {ι : Type*} (s : Finset ι) (a T t w : ι → ℝ) (d : ℝ)
    (ha : ∀ i ∈ s, 0 ≤ a i) (hd : 0 ≤ d)
    (hi : ∀ i ∈ s, (t i)^2+(w i)^2 ≤ (T i)^2) :
    (∃ q : ι → ℝ, (∀ i ∈ s, 0 ≤ q i ∧ q i ≤ a i ∧
      (t i+q i)^2+(w i)^2 ≤ (T i)^2) ∧ ∑ i ∈ s, q i = d) ↔
    d ≤ usableReserve s a (fun i => forwardCap (T i) (t i) (w i)) := by
  refine Iff.trans ?_ (independentAllocation_iff s a (fun i => forwardCap (T i) (t i) (w i)) ha
    (fun i h => forwardCap_nonneg _ _ _ (hi i h)) hd)
  constructor
  · rintro ⟨q,hq,he⟩
    refine ⟨q,?_,he⟩
    intro i h
    obtain ⟨hn,hb,hc⟩ := hq i h
    exact ⟨hn,hb,(remaining_shear_iff _ _ _ _ (hi i h) hn).mp hc⟩
  · rintro ⟨q,hq,he⟩
    refine ⟨q,?_,he⟩
    intro i h
    obtain ⟨hn,hb,hc⟩ := hq i h
    exact ⟨hn,hb,(remaining_shear_iff _ _ _ _ (hi i h) hn).mpr hc⟩

/-- Clipping an inadmissible reference to zero accepts q=0 spuriously. -/
theorem clipping_counterexample :
    0 ≤ max 0 (forwardCap 4 4 3) ∧
    ¬ ∃ q : ℝ, 0 ≤ q ∧ (4+q)^2+3^2 ≤ 4^2 := by
  refine ⟨le_max_left _ _,?_⟩
  rintro ⟨q,hq,h⟩
  nlinarith [sq_nonneg q]

/-- A 0.1 m rise removes 0.5 kN of radius but 1.5 kN of forward capacity. -/
theorem transverse_head_example :
    patchRadius 1 0 26 (1/2) 10 0 0 = 13 ∧
    patchRadius 1 0 26 (1/2) 10 (1/10) 0 = 25/2 ∧
    forwardCap 13 0 12 = 5 ∧ forwardCap (25/2) 0 12 = 7/2 := by
  have h₀ : Real.sqrt ((13:ℝ)^2-12^2) = 5 := by
    rw [show (13:ℝ)^2-12^2 = 5^2 by norm_num, Real.sqrt_sq (show (0:ℝ) ≤ 5 by norm_num)]
  have h₁ : Real.sqrt ((25/2:ℝ)^2-12^2) = 7/2 := by
    rw [show (25/2:ℝ)^2-12^2 = (7/2)^2 by norm_num, Real.sqrt_sq (show (0:ℝ) ≤ 7/2 by norm_num)]
  refine ⟨by norm_num [patchRadius,porePressureFromHead],
    by norm_num [patchRadius,porePressureFromHead],?_,?_⟩
  · simp only [forwardCap,sub_zero,h₀]
  · simp only [forwardCap,sub_zero,h₁]

/-- Subtracting only the radius loss from the old cap reverses the verdict. -/
theorem linear_loss_false_positive :
    StarFeasible 9 11 3 (forwardCap 13 0 12 - (13-25/2)) 7 ∧
    ¬ StarFeasible 9 11 3 (forwardCap (25/2) 0 12) 7 := by
  rw [transverse_head_example.2.2.1, transverse_head_example.2.2.2]
  constructor <;>
    rw [starFeasible_iff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)] <;>
    norm_num

/-- On the previous hypothetical response curve, lever arms 4 and 3
leave no positive k feasible, even though the independent bound is 15/11. -/
theorem caseA_yaw_hydraulic_iff (k : ℝ) (hk : 0 ≤ k) :
    YawSplit (max 0 (3-13/10*k)) (max 0 (7-9/10*k)) 4 3 7 ↔ k = 0 := by
  rw [yaw_split_iff _ _ 4 3 7 (by norm_num) (by norm_num) (by norm_num)]
  constructor
  · intro h
    by_contra hn
    have hkpos := lt_of_le_of_ne hk (Ne.symm hn)
    have hl : max 0 (3-13/10*k) < 3 := max_lt (by norm_num) (by linarith)
    linarith [h.1]
  · rintro rfl
    norm_num

/-- Test the reference and the target together, without presupposing disk
membership. The final radius must also be nonnegative. For physical use,
check compressive contact separately. The normal reaction may vary. -/
theorem hydraulic_endpoints_iff (S c N₀ N₁ mu gamma H₀ H₁ e t w q : ℝ) :
    (0 ≤ patchRadius S c N₁ mu gamma H₁ e ∧
     t^2+w^2 ≤ (patchRadius S c N₁ mu gamma H₁ e)^2 ∧
     (t+q)^2+w^2 ≤ (patchRadius S c N₁ mu gamma H₁ e)^2) ↔
    mu*(S*gamma*(H₁-H₀)-(N₁-N₀)) ≤ patchRadius S c N₀ mu gamma H₀ e -
      max (Real.sqrt (t^2+w^2)) (Real.sqrt ((t+q)^2+w^2)) := by
  rw [← patchRadius_change S c N₀ N₁ mu gamma H₀ H₁ e, sub_le_sub_iff_left,
    max_le_iff, Real.sqrt_le_iff, Real.sqrt_le_iff]
  tauto

/-- Exact head threshold in the two-path illustration. Valid up to the last
head where the reference alone fits. The first patch and both reserves are fixed. -/
theorem two_path_head_threshold (h : ℝ) (hh : h ≤ 1/5) :
    StarFeasible 9 11 3 (forwardCap (patchRadius 1 0 26 (1/2) 10 h 0) 0 12) 7 ↔
      h ≤ (13-Real.sqrt 160)/5 := by
  have he : patchRadius 1 0 26 (1/2) 10 h 0 = 13-5*h := by
    unfold patchRadius porePressureFromHead
    ring
  have hr : 12 ≤ 13-5*h := by linarith
  have hi : (0:ℝ)^2 + 12^2 ≤ (13-5*h)^2 := by nlinarith
  have hb := target_budget_iff 13 (5*h) 0 12 4 (by linarith) hi (by norm_num)
  rw [show ((0:ℝ)+4)^2+12^2 = 160 by norm_num] at hb
  rw [he,starFeasible_iff (by norm_num) (by norm_num) (by norm_num)
    (forwardCap_nonneg _ _ _ hi) (by norm_num), min_eq_right (show (3:ℝ) ≤ 9 by norm_num)]
  constructor
  · intro ha
    have hc := min_le_right (11:ℝ) (forwardCap (13-5*h) 0 12)
    linarith [hb.mp (by linarith)]
  · intro ha
    have hc := hb.mpr (by linarith)
    have hm : (4:ℝ) ≤ min 11 (forwardCap (13-5*h) 0 12) := le_min (by norm_num) hc
    linarith

end LeanLandslide
