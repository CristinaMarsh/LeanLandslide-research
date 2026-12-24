import LeanLandslide.ReferenceState

/-!
Conditional exclusion with uncertain transverse shear, and a test of H5.
All force components use one common direction and force unit.
AI-assisted. No contact law, field envelope or equilibrium is inferred.
-/
set_option warningAsError true
open scoped BigOperators
namespace LeanLandslide

/-- A fixed effective receiver limit exists for this affine feedback model
when the net marginal cost 1-k is positive. F is total signed support. -/
theorem affine_receiver_iff (a k F : ℝ) (hk : k < 1) :
    F ≤ a + k*F ↔ F ≤ a/(1-k) := by
  rw [le_div_iff₀ (sub_pos.mpr hk)]
  constructor <;> intro h <;> nlinarith

/-- With unchanged unit benefit at the source, affine receiver feedback
changes the absolute bound but does not destroy cancellation of preload.
b is an absolute directional bound, not an incremental allowance. -/
theorem affine_reference_iff {ι : Type*} (s : Finset ι) (m : ℝ) (a k b t : ι → ℝ)
    (hk : ∀ i ∈ s, k i < 1) (ha : ∀ i ∈ s, t i ≤ a i + k i*t i)
    (hb : ∀ i ∈ s, t i ≤ b i) :
    (∃ q : ι → ℝ, (∀ i ∈ s, 0 ≤ q i ∧
      t i+q i ≤ a i + k i*(t i+q i) ∧ t i+q i ≤ b i) ∧
      ∑ i ∈ s, q i = max 0 (-(m + ∑ i ∈ s, t i))) ↔
    0 ≤ m + usableReserve s (fun i => a i/(1-k i)) b := by
  have hu : ∀ i ∈ s, t i ≤ a i/(1-k i) :=
    fun i hi => (affine_receiver_iff _ _ _ (hk i hi)).mp (ha i hi)
  refine Iff.trans ?_ (reference_allocation_iff s m _ b t hu hb)
  constructor
  · rintro ⟨q,hq,he⟩
    refine ⟨q,?_,he⟩
    intro i hi
    obtain ⟨hn,hr,hd⟩ := hq i hi
    have hf := (affine_receiver_iff _ _ _ (hk i hi)).mp hr
    exact ⟨hn,le_sub_iff_add_le.mpr ((add_comm (q i) (t i)).le.trans hf),
      le_sub_iff_add_le.mpr ((add_comm (q i) (t i)).le.trans hd)⟩
  · rintro ⟨q,hq,he⟩
    refine ⟨q,?_,he⟩
    intro i hi
    obtain ⟨hn,hr,hd⟩ := hq i hi
    change q i ≤ a i/(1-k i)-t i at hr
    change q i ≤ b i-t i at hd
    have hswap := (add_comm (t i) (q i)).le
    exact ⟨hn,(affine_receiver_iff _ _ _ (hk i hi)).mpr
      (hswap.trans (le_sub_iff_add_le.mp hr)),hswap.trans (le_sub_iff_add_le.mp hd)⟩

/-- A positive feedback example. Bare 4 would reject 5, yet the model
allows 5. For a negative coefficient the unadjusted test can also overaccept. -/
theorem affine_uncorrected_errors :
    ((4:ℝ) < 5 ∧ (5:ℝ) ≤ 4+(1/4)*5 ∧ (5:ℝ) ≤ 6) ∧
    ((4:ℝ) ≤ 4 ∧ (4:ℝ) > 4+(-1/4)*4 ∧ (4:ℝ) ≤ 6) := by norm_num

/-- A bound on a scalar component remains valid for either sign of w.
No independence assumption is used. -/
theorem component_le_radius_bound (F w T R : ℝ)
    (hT : 0 ≤ T) (hr : T ≤ R) (hd : F^2+w^2 ≤ T^2) : F ≤ R := by
  have hf : F ≤ T := by nlinarith [sq_nonneg w]
  exact hf.trans hr

/-- A one-sided exclusion for any set of possible states, even coupled.
F is total support, m is the bare signed source budget in that state.
M, A and R must be simultaneous upper bounds for all candidate states.
A nonnegative score yields no witness. -/
theorem uncertain_disk_exclusion {ι Ω : Type*} (s : Finset ι) (ok : Ω → Prop)
    (m : Ω → ℝ) (F a T w : Ω → ι → ℝ) (M : ℝ) (A R : ι → ℝ)
    (hm : ∀ x, ok x → m x ≤ M)
    (hc : ∀ x, ok x → ∀ i ∈ s, F x i ≤ a x i ∧ a x i ≤ A i ∧
      0 ≤ T x i ∧ T x i ≤ R i ∧ (F x i)^2+(w x i)^2 ≤ (T x i)^2)
    (hneg : M + usableReserve s A R < 0) :
    ¬ ∃ x, ok x ∧ 0 ≤ m x + ∑ i ∈ s, F x i := by
  rintro ⟨x,hx,hcover⟩
  have hu : (∑ i ∈ s, F x i) ≤ usableReserve s A R := by
    apply Finset.sum_le_sum
    intro i hi
    obtain ⟨hf,ha,ht,hr,hd⟩ := hc x hx i hi
    exact le_min (hf.trans ha) (component_le_radius_bound _ _ _ _ ht hr hd)
  linarith [hm x hx]

/-- If w is unrestricted, the radius is attained by the relaxed disk.
This asserts nothing about attainability with other constraints. -/
theorem relaxed_disk_sharp (T : ℝ) (ht : 0 ≤ T) :
    (∀ F w : ℝ, F^2+w^2 ≤ T^2 → F ≤ T) ∧
    (∃ w : ℝ, T^2+w^2 ≤ T^2) := by
  exact ⟨fun F w hd => component_le_radius_bound F w T T ht le_rfl hd,
    ⟨0,by simp⟩⟩

/-- A per-path upper bound is sufficient but not logically necessary
for a valid aggregate upper bound when the supports are coupled. -/
theorem coupled_total_only :
    (∀ x y : ℝ, x+y ≤ 8 → x+y ≤ 5+5) ∧
    (∃ x y : ℝ, 0 ≤ x ∧ 0 ≤ y ∧ x+y ≤ 8 ∧ 5 < x) := by
  constructor
  · intro x y h
    linarith
  · exact ⟨6,0,by norm_num⟩

/-- Magnitude subtraction gives 8 although an increment of 10 lies
strictly inside the disk and the directional limit is 12. -/
theorem magnitude_false_rejection :
    (13:ℝ)-Real.sqrt (0^2+5^2) = 8 ∧ forwardCap 13 0 5 = 12 ∧
    (8:ℝ) < 10 ∧ (0+10:ℝ)^2+5^2 < 13^2 := by
  have h : Real.sqrt ((13:ℝ)^2-5^2) = 12 := by
    rw [show (13:ℝ)^2-5^2 = 12^2 by norm_num,Real.sqrt_sq (show (0:ℝ) ≤ 12 by norm_num)]
  unfold forwardCap
  rw [h,show (0:ℝ)^2+5^2 = 5^2 by norm_num,Real.sqrt_sq (show (0:ℝ) ≤ 5 by norm_num)]
  norm_num

/-- Rationalized loss of projected half-width relative to the radius. -/
theorem projection_deficit (T w : ℝ) (ht : 0 < T) (hw : w^2 ≤ T^2) :
    T - Real.sqrt (T^2-w^2) = w^2/(T+Real.sqrt (T^2-w^2)) := by
  rw [eq_div_iff (add_pos_of_pos_of_nonneg ht (Real.sqrt_nonneg _)).ne']
  nlinarith [Real.sq_sqrt (sub_nonneg.mpr hw)]

/-- Exact finite-step error, with no division by the radius change or
by the sum of half-widths. For fixed positive radii it exhibits a w² factor. -/
theorem finite_gap_identity (T₀ T₁ t w : ℝ) (ht : 0 < T₁) (hle : T₁ ≤ T₀)
    (hw : w^2 ≤ T₁^2) :
    let f₀ := Real.sqrt (T₀^2-w^2)
    let f₁ := Real.sqrt (T₁^2-w^2)
    (forwardCap T₀ t w - forwardCap T₁ t w - (T₀-T₁))*(f₀+f₁) =
      (T₀-T₁)*w^2*(1/(T₀+f₀)+1/(T₁+f₁)) := by
  intro f₀ f₁
  have h₀ := lt_of_lt_of_le ht hle
  have hw₀ : w^2 ≤ T₀^2 := by nlinarith
  have hs₀ : f₀^2 = T₀^2-w^2 := Real.sq_sqrt (sub_nonneg.mpr hw₀)
  have hs₁ : f₁^2 = T₁^2-w^2 := Real.sq_sqrt (sub_nonneg.mpr hw)
  have hp₀ : T₀-f₀ = w^2/(T₀+f₀) := projection_deficit _ _ h₀ hw₀
  have hp₁ : T₁-f₁ = w^2/(T₁+f₁) := projection_deficit _ _ ht hw
  change (f₀-t-(f₁-t)-(T₀-T₁))*(f₀+f₁) = _
  calc
    _ = (T₀-T₁)*((T₀-f₀)+(T₁-f₁)) := by nlinarith only [hs₀,hs₁]
    _ = _ := by rw [hp₀,hp₁]; ring

end LeanLandslide
