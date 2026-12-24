import LeanLandslide.Concealment
import LeanLandslide.ShearStrength

/-!
Conditional bounds on downslope shear. All loads use one force unit.
No assumption of a solution to the full equilibrium equations.
AI-assisted draft for independent mechanical review.
-/
set_option warningAsError true
open scoped BigOperators
namespace LeanLandslide

/-- A force envelope on a closed, compressed patch with uniform pressure. -/
theorem interface_force_eq (S c sigma p mu : ℝ) :
    S * shearCapacity c sigma p mu = c*S + mu*(sigma*S-p*S) := by
  unfold shearCapacity effectiveNormalStress
  ring

/-- Fixed total normal force, area and material. Both states must be
compressive for a physical interpretation. -/
theorem interface_force_head_loss (S c sigma p mu gamma h : ℝ) :
    S * shearCapacity c sigma p mu - S * shearCapacity c sigma (p+gamma*h) mu =
      S*mu*gamma*h := by
  unfold shearCapacity effectiveNormalStress
  ring

/-- The tangential force has an existing signed parallel component t
and a frozen transverse component z. Only the forward increment q varies.
Initial membership is essential even when q = 0. -/
theorem remaining_shear_iff (T t z q : ℝ) (hinit : t^2 + z^2 ≤ T^2) (hq : 0 ≤ q) :
    (t+q)^2 + z^2 ≤ T^2 ↔ q ≤ Real.sqrt (T^2-z^2) - t := by
  have h : 0 ≤ T^2-z^2 := by nlinarith [sq_nonneg t]
  have hs := Real.sq_sqrt h
  have hn := Real.sqrt_nonneg (T^2-z^2)
  have ht : -Real.sqrt (T^2-z^2) ≤ t := by
    by_contra! hl
    nlinarith [mul_pos_of_neg_of_neg (show t + Real.sqrt (T^2-z^2) < 0 by linarith)
      (show t - Real.sqrt (T^2-z^2) < 0 by linarith)]
  constructor
  · intro hb
    by_contra! hl
    nlinarith [mul_pos (show 0 < t+q-Real.sqrt (T^2-z^2) by linarith)
      (show 0 < t+q+Real.sqrt (T^2-z^2) by linarith)]
  · intro hb
    nlinarith [mul_nonneg (show 0 ≤ Real.sqrt (T^2-z^2)-(t+q) by linarith)
      (show 0 ≤ Real.sqrt (T^2-z^2)+(t+q) by linarith)]

/-- A 7 kN envelope cannot accommodate 4 kN along slope with 6 kN transverse. -/
theorem transverse_counterexample :
    (4 : ℝ) ≤ 7 ∧ (6 : ℝ)^2 ≤ 7^2 ∧ (7 : ℝ)^2 < 4^2+6^2 := by norm_num

/-- One-sided exclusion. Even signed reactions and excess coverage are
allowed. The mechanical task is to justify these bounds for every state. -/
theorem support_excluded {ι : Type*} (s : Finset ι) (a C : ι → ℝ) (d : ℝ)
    (h : usableReserve s a C < d) :
    ¬ ∃ q : ι → ℝ, (∀ i ∈ s, q i ≤ a i ∧ q i ≤ C i) ∧ d ≤ ∑ i ∈ s, q i := by
  rintro ⟨q,hq,hd⟩
  have hu : (∑ i ∈ s, q i) ≤ usableReserve s a C :=
    Finset.sum_le_sum (fun i hi => le_min (hq i hi).1 (hq i hi).2)
  exact (not_le_of_gt h) (hd.trans hu)

/-- A separate two-reaction model. No other yaw moments, positive arms.
This is not a full rigid-body equilibrium check. -/
def YawSplit (b₁ b₂ y₁ y₂ d : ℝ) : Prop :=
  ∃ x y : ℝ, 0 ≤ x ∧ x ≤ b₁ ∧ 0 ≤ y ∧ y ≤ b₂ ∧ x+y = d ∧ x*y₁ = y*y₂

/-- Exact criterion in cross-multiplied form. -/
theorem yaw_split_iff (b₁ b₂ y₁ y₂ d : ℝ) (h₁ : 0 < y₁) (h₂ : 0 < y₂) (hd : 0 ≤ d) :
    YawSplit b₁ b₂ y₁ y₂ d ↔ d*y₂ ≤ b₁*(y₁+y₂) ∧ d*y₁ ≤ b₂*(y₁+y₂) := by
  have hp := add_pos h₁ h₂
  constructor
  · rintro ⟨x,y,_,hx,_,hy,rfl,hm⟩
    constructor
    · nlinarith [mul_le_mul_of_nonneg_right hx hp.le]
    · nlinarith [mul_le_mul_of_nonneg_right hy hp.le]
  · rintro ⟨h,k⟩
    refine ⟨d*y₂/(y₁+y₂),d*y₁/(y₁+y₂),div_nonneg (mul_nonneg hd h₂.le) hp.le,
      (div_le_iff₀ hp).mpr h,div_nonneg (mul_nonneg hd h₁.le) hp.le,
      (div_le_iff₀ hp).mpr k,?_,?_⟩
    · rw [← add_div, div_eq_iff hp.ne']
      ring
    · rw [div_mul_eq_mul_div, div_mul_eq_mul_div]
      ring

theorem caseA_yaw_iff (y₁ y₂ : ℝ) (h₁ : 0 < y₁) (h₂ : 0 < y₂) :
    YawSplit 3 7 y₁ y₂ 7 ↔ 4*y₂ ≤ 3*y₁ := by
  rw [yaw_split_iff 3 7 y₁ y₂ 7 h₁ h₂ (by norm_num)]
  constructor
  · intro h
    linarith [h.1]
  · intro h
    constructor <;> linarith

theorem symmetric_yaw_counterexample :
    StarFeasible 9 11 3 7 7 ∧ ¬ YawSplit 3 7 1 1 7 := by
  constructor
  · rw [starFeasible_iff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    norm_num
  · rw [caseA_yaw_iff 1 1 (by norm_num) (by norm_num)]
    norm_num

/-- Hypothetical clipped cap response to the mean adjacent head increment.
A uses 1.3 and 0.9 m. B uses 0.9 and 1.3 m. No flow law is asserted. -/
theorem caseA_cap_threshold (k : ℝ) (hk : 0 ≤ k) :
    StarFeasible 9 11 (max 0 (3-13/10*k)) (max 0 (7-9/10*k)) 7 ↔ k ≤ 15/11 := by
  rw [starFeasible_iff (by norm_num) (by norm_num) (le_max_left _ _) (le_max_left _ _) (by norm_num)]
  have h₁ : max 0 (3-13/10*k) ≤ 9 := max_le (by norm_num) (by linarith)
  have h₂ : max 0 (7-9/10*k) ≤ 11 := max_le (by norm_num) (by linarith)
  rw [min_eq_right h₁,min_eq_right h₂]
  simp only [max_def]
  split_ifs <;> constructor <;> intro h <;> linarith

/-- The first cap alone suffices to exclude B when the other receiver
has reserve 3. The second cap may even increase. -/
theorem caseB_excluded (c₁ c₂ : ℝ) (h₁ : 0 ≤ c₁) (h₂ : 0 ≤ c₂) (hc : c₁ ≤ 3) :
    ¬ StarFeasible 17 3 c₁ c₂ 7 := by
  rw [starFeasible_iff (by norm_num) (by norm_num) h₁ h₂ (by norm_num)]
  exact not_le.mpr (lt_of_le_of_lt (add_le_add ((min_le_right 17 c₁).trans hc)
    (min_le_left 3 c₂)) (by norm_num))

/-- Forget the yaw equation, keep the same shares, and reuse the necessity
direction of the independent allocation theorem. Each path has already
been reduced to a single bound, so both input bounds are set to it. -/
theorem yaw_split_reuses (b₁ b₂ y₁ y₂ d : ℝ) (h₁ : 0 ≤ b₁) (h₂ : 0 ≤ b₂) (hd : 0 ≤ d)
    (h : YawSplit b₁ b₂ y₁ y₂ d) :
    d ≤ b₁ + b₂ := by
  have bound : d ≤ usableReserve Finset.univ ![b₁, b₂] ![b₁, b₂] := by
    obtain ⟨x, y, hx, hxb, hy, hyb, he, _⟩ := h
    refine (independentAllocation_iff Finset.univ ![b₁, b₂] ![b₁, b₂] ?_ ?_ hd).mp
      ⟨![x, y], ?_, by simp [Fin.sum_univ_two, he]⟩ <;>
    · intro i _
      fin_cases i <;> simp [*]
  simpa [usableReserve, Fin.sum_univ_two] using bound

end LeanLandslide
