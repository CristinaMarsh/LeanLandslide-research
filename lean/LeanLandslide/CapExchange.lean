import LeanLandslide.FlankPermutation

/-!
# Freeze or update the two caps after exchanging the basal heads
Numerical values use kPa and kN with the unit patches of FlankPermutation.
The frozen comparison reuses A's caps at the specified stress. It is a
counterfactual scalar constraint, not an assertion of hydraulic equilibrium.
AI-assisted. No transfer path, sign or reserve definition in v19 is changed.
-/
set_option warningAsError true
namespace LeanLandslide.FlankPermutation

/-- B's reserves and deficit, A's path capacities. -/
def frozenB (l n : ℝ) : Prop :=
  exactSplit (basal 22 (1/10)) (basal 28 (9/10)) (cap l n (9/10) (1/4))
    (cap l n (1/10) (1/2)) (max 0 (-basal 30 (17/10)))

theorem frozen_caseB_iff (l n : ℝ) (hu : l ≤ 1) (h : closedDomain l n) :
    frozenB l n ↔ 21 + 8*l ≤ n := by
  obtain ⟨x,y,_,_⟩ := four_caps l n h
  unfold frozenB
  rw [margins.2.2.1,margins.2.2.2.1,margins.2.2.2.2,x,y]
  constructor
  · rintro ⟨u,v,_,_,hx,_,hv,_,he⟩
    linarith
  · intro hn
    refine ⟨4,3,?_,?_,?_,?_,?_,?_,?_⟩ <;> linarith

/-- Only the difference of the two B thresholds. The coefficients are
specific to this choice of head increments, areas and friction. -/
theorem threshold_reduction (l : ℝ) :
    (21+8*l) - (13+16*l) = 8*(1-l) := by ring

theorem coupled_threshold_order (l : ℝ) (hl : 7/16 ≤ l) (hu : l ≤ 1) :
    9+8*l < (27+40*l)/3 ∧ (27+40*l)/3 < 13+16*l ∧
    13+16*l ≤ 21+8*l ∧ (13+16*l = 21+8*l ↔ l = 1) := by
  refine ⟨by linarith,by linarith,by linarith,?_⟩
  constructor <;> intro he <;> linarith

/-- All three independent decisions. The upper endpoint belongs to frozen
success. The lower endpoint is already a success under the updated caps. -/
theorem update_window_iff (l n : ℝ) (hu : l ≤ 1) (h : closedDomain l n) :
    (covers l n (9/10) (1/10) ∧ ¬ frozenB l n ∧ covers l n (1/10) (9/10)) ↔
    13+16*l ≤ n ∧ n < 21+8*l := by
  rw [caseA_iff l n hu h, frozen_caseB_iff l n hu h, caseB_iff l n hu h, not_le]
  have ho := (coupled_threshold_order l ((domain_iff l n hu).mp h).1 hu).2.1
  exact ⟨fun p => ⟨p.2.2,p.2.1⟩, fun p => ⟨by linarith [p.1],p.2,p.1⟩⟩

/-- Includes admissibility, so a witness cannot be obtained by evaluating
a total square root outside the model domain. -/
theorem update_window_exists_iff (l : ℝ) (hu : l ≤ 1) :
    (∃ n, closedDomain l n ∧ covers l n (9/10) (1/10) ∧
      ¬ frozenB l n ∧ covers l n (1/10) (9/10)) ↔ 7/16 ≤ l ∧ l < 1 := by
  constructor
  · rintro ⟨n,h,hc⟩
    obtain ⟨a,b⟩ := (update_window_iff l n hu h).mp hc
    exact ⟨((domain_iff l n hu).mp h).1,by linarith⟩
  · rintro ⟨hl,ht⟩
    have h : closedDomain l (13+16*l) :=
      (domain_iff _ _ hu).mpr ⟨hl,by linarith⟩
    exact ⟨_,h,(update_window_iff _ _ hu h).mpr ⟨le_rfl,by linarith⟩⟩

theorem update_window_example :
    closedDomain (1/2) 23 ∧ covers (1/2) 23 (9/10) (1/10) ∧
    ¬ frozenB (1/2) 23 ∧ covers (1/2) 23 (1/10) (9/10) := by
  have h : closedDomain (1/2) 23 := (domain_iff _ _ (by norm_num)).mpr (by norm_num)
  exact ⟨h,(update_window_iff _ _ (by norm_num) h).mpr (by norm_num)⟩

/-- Even a single common cap, identical across paths and cases, suffices. -/
theorem equal_cap_reversal_iff (C : ℝ) :
    (exactSplit 9 11 C C 7 ∧ ¬ exactSplit 17 3 C C 7) ↔ 7/2 ≤ C ∧ C < 4 := by
  have a : exactSplit 9 11 C C 7 ↔ 7/2 ≤ C := by
    constructor
    · rintro ⟨u,v,_,_,hu,_,_,hv,he⟩
      linarith
    · intro h
      refine ⟨7/2,7/2,?_,?_,?_,?_,?_,?_,?_⟩ <;> linarith
  have b : exactSplit 17 3 C C 7 ↔ 4 ≤ C := by
    constructor
    · rintro ⟨u,v,_,_,hu,_,hv,_,he⟩
      linarith
    · intro h
      refine ⟨4,3,?_,?_,?_,?_,?_,?_,?_⟩ <;> linarith
  rw [a,b,not_le]

theorem same_caps_reversal :
    closedDomain 1 25 ∧ cap 1 25 (9/10) (1/4) = 3 ∧ cap 1 25 (1/10) (1/2) = 6 ∧
    cap 1 25 (1/10) (1/4) = 3 ∧ cap 1 25 (9/10) (1/2) = 6 ∧
    covers 1 25 (9/10) (1/10) ∧ ¬ covers 1 25 (1/10) (9/10) := by
  have h : closedDomain 1 25 := (domain_iff _ _ le_rfl).mpr (by norm_num)
  have hc := four_caps _ _ h
  norm_num at hc
  exact ⟨h,hc.1,hc.2.1,hc.2.2.1,hc.2.2.2,(reversal_iff _ _ le_rfl h).mpr (by norm_num)⟩

/-- Frozen caps p*x, q*y become p*y, q*x. Here p,q are nonnegative
multipliers and 0 < x ≤ y are the two effective forces, in the same units.
This is a universal decision property, not monotonicity of usable reserve. -/
def swapPreserves (a r d : ℝ) : Prop :=
  ∀ p q x y : ℝ, 0 ≤ p → 0 ≤ q → 0 < x → x ≤ y →
    exactSplit a r (p*x) (q*y) d → exactSplit a r (p*y) (q*x) d

/-- Sharp over unrestricted positive force levels and nonnegative multipliers.
The first receiver can carry the full demand in reserve. -/
theorem swap_preserves_iff (a r d : ℝ) (hd : 0 < d) (ha : d ≤ a) :
    swapPreserves a r d ↔ 2*r ≤ d := by
  constructor
  · intro h
    by_contra! hr
    let v := min r d
    have hv : d/2 < v := lt_min (by linarith) (by linarith)
    have vr : v ≤ r := min_le_left _ _
    have vd : v ≤ d := min_le_right _ _
    let p := (d-v)/d
    have hp : 0 ≤ p := div_nonneg (sub_nonneg.mpr vd) hd.le
    have he : p*d = d-v := div_mul_cancel₀ _ hd.ne'
    have hf : exactSplit a r (p*d) ((1/2)*(2*v)) d :=
      ⟨d-v,v,by linarith,by linarith,he.ge,by linarith,vr,by linarith,by ring⟩
    obtain ⟨u,z,_,_,hu,_,_,hz,hs⟩ := h p (1/2) d (2*v) hp (by norm_num) hd (by linarith) hf
    have hsum : d ≤ p*(2*v)+(1/2)*d := by linarith
    have hm := mul_le_mul_of_nonneg_right hsum hd.le
    have ht := congrArg (fun b : ℝ => b*(2*v)) he
    dsimp only at ht
    nlinarith [sq_pos_of_pos (show 0 < 2*v-d by linarith)]
  · intro hr p q x y hp hq hx hxy hf
    obtain ⟨u,v,hu,hua,hux,hv,hvr,hvy,hs⟩ := hf
    have hpu := hux.trans (mul_le_mul_of_nonneg_left hxy hp)
    by_cases h : v ≤ q*x
    · exact ⟨u,v,hu,hua,hpu,hv,hvr,h,hs⟩
    have hqp : q ≤ p := le_of_mul_le_mul_right (by linarith : q*x ≤ p*x) hx
    have hn := mul_nonneg (sub_nonneg.mpr hqp) (sub_nonneg.mpr hxy)
    have h0 := mul_nonneg hq hx.le
    exact ⟨d-q*x,q*x,by linarith,by linarith,by linarith, h0,by linarith,le_rfl,by ring⟩

/-- Even changing the friction pair alone cannot turn a frozen B success
into a failure at fixed common stress and zero transverse preload. -/
theorem original_B_swap_preserves : swapPreserves 17 3 7 :=
  (swap_preserves_iff _ _ _ (by norm_num) (by norm_num)).mpr (by norm_num)

/-- Equal receiver demands of 25 kN each instead of 22 and 28. Both
configurations still have total receiver reserve 20 and source deficit 7.
The previously successful frozen test now fails after the update. -/
theorem equal_demands_adverse_update :
    let x := cap (1/2) 16 (9/10) (1/4)
    let y := cap (1/2) 16 (1/10) (1/2)
    let z := cap (1/2) 16 (1/10) (1/4)
    let t := cap (1/2) 16 (9/10) (1/2)
    closedDomain (1/2) 16 ∧ basal 25 (9/10) = 6 ∧ basal 25 (1/10) = 14 ∧
    exactSplit 6 14 x y 7 ∧ exactSplit 14 6 x y 7 ∧ ¬ exactSplit 14 6 z t 7 := by
  have h : closedDomain (1/2) 16 := (domain_iff _ _ (by norm_num)).mpr (by norm_num)
  obtain ⟨a,b,c,d⟩ := four_caps _ _ h
  dsimp only
  rw [a,b,c,d]
  refine ⟨h,?_,?_,⟨3/2,11/2,by norm_num⟩,⟨3/2,11/2,by norm_num⟩,?_⟩
  · norm_num [basal,headMargin,resistanceMargin,shearCapacity,effectiveNormalStress,porePressureFromHead]
  · norm_num [basal,headMargin,resistanceMargin,shearCapacity,effectiveNormalStress,porePressureFromHead]
  · rintro ⟨u,v,_,_,hu,_,_,hv,hs⟩
    linarith

/-- The original B can lose a frozen success if the common stress falls
between configurations. This is no longer a pure exchange at fixed stress. -/
theorem lower_stress_adverse_update :
    closedDomain (1/2) 26 ∧ closedDomain (1/2) 20 ∧
    covers (1/2) 26 (9/10) (1/10) ∧ frozenB (1/2) 26 ∧ ¬ covers (1/2) 20 (1/10) (9/10) := by
  have a : closedDomain (1/2) 26 := (domain_iff _ _ (by norm_num)).mpr (by norm_num)
  have b : closedDomain (1/2) 20 := (domain_iff _ _ (by norm_num)).mpr (by norm_num)
  rw [caseA_iff _ _ (by norm_num) a,frozen_caseB_iff _ _ (by norm_num) a,
      caseB_iff _ _ (by norm_num) b]
  exact ⟨a,b,by norm_num⟩

/-- The other bookkeeping order, retaining A's reserves with B's caps. -/
def updatedA (l n : ℝ) : Prop :=
  exactSplit (basal 22 (9/10)) (basal 28 (1/10)) (cap l n (1/10) (1/4))
    (cap l n (9/10) (1/2)) (max 0 (-basal 30 (17/10)))

theorem updated_A_iff (l n : ℝ) (hu : l ≤ 1) (h : closedDomain l n) :
    updatedA l n ↔ 35+32*l ≤ 3*n := by
  obtain ⟨_,_,a,b⟩ := four_caps _ _ h
  have hl := ((domain_iff _ _ hu).mp h).1
  unfold updatedA
  rw [margins.1,margins.2.1,margins.2.2.2.2,a,b]
  constructor
  · rintro ⟨u,v,_,_,hx,_,_,hy,he⟩
    linarith
  · intro hn
    refine ⟨(11-4*l)/3,(10+4*l)/3,?_,?_,?_,?_,?_,?_,?_⟩ <;> linarith

/-- Positive shift at A and negative shift at B when l < 1. -/
theorem opposite_threshold_shifts (l : ℝ) (hl : l < 1) :
    (35+32*l)/3 - (27+40*l)/3 = 8*(1-l)/3 ∧
    (27+40*l)/3 < (35+32*l)/3 ∧ 13+16*l < 21+8*l := by
  exact ⟨by ring,by linarith,by linarith⟩

/-- The very same cap update has opposite effects on usable reserve. -/
theorem order_counterexample :
    let x := cap (1/2) 23 (9/10) (1/4)
    let y := cap (1/2) 23 (1/10) (1/2)
    let z := cap (1/2) 23 (1/10) (1/4)
    let t := cap (1/2) 23 (9/10) (1/2)
    closedDomain (1/2) 23 ∧
    (min 9 z + min 11 t) - (min 9 x + min 11 y) = -1 ∧
    (min 17 z + min 3 t) - (min 17 x + min 3 y) = 1 := by
  have h : closedDomain (1/2) 23 := (domain_iff _ _ (by norm_num)).mpr (by norm_num)
  obtain ⟨a,b,c,d⟩ := four_caps _ _ h
  dsimp only
  rw [a,b,c,d]
  exact ⟨h,by norm_num [min_def]⟩

/-- B, both friction coefficients 1/2, pressure means 9 and 5 kPa.
The stress gap is 3 kPa, not the pressure difference 4 kPa. -/
theorem equal_friction_thresholds (n : ℝ) (h : closedDomain (1/2) n) :
    (exactSplit 17 3 (cap (1/2) n (9/10) (1/2))
      (cap (1/2) n (1/10) (1/2)) 7 ↔ 17 ≤ n) ∧
    (exactSplit 17 3 (cap (1/2) n (1/10) (1/2))
      (cap (1/2) n (9/10) (1/2)) 7 ↔ 14 ≤ n) := by
  obtain ⟨_,b,_,a⟩ := four_caps _ _ h
  rw [a,b]
  constructor
  · constructor
    · rintro ⟨u,v,_,_,hu,_,hv,_,he⟩
      linarith
    · intro hn
      refine ⟨4,3,?_,?_,?_,?_,?_,?_,?_⟩ <;> linarith
  · constructor
    · rintro ⟨u,v,_,_,hu,_,_,hv,he⟩
      linarith
    · intro hn
      refine ⟨9/2,5/2,?_,?_,?_,?_,?_,?_,?_⟩ <;> linarith

/-- The pure gravity equations at the prescribed inclination. No restriction
on external actions is inferred for any of the other results. -/
theorem gravity_only_incompatible (W D : ℝ) (hn : W*(4/5) = 30*2)
    (hd : D = W*(3/5)) : D = 45 ∧ D ≠ 22 ∧ D ≠ 28 ∧ D ≠ 30 := by
  refine ⟨?_,?_,?_,?_⟩ <;> linarith

end LeanLandslide.FlankPermutation
