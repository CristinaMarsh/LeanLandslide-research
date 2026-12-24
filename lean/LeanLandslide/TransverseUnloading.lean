import LeanLandslide.FlankPermutation

/-!
# Transverse unloading in the matched example
The second flank carries an imposed orthogonal shear w ≥ 0 in kN. It
unloads the source base and loads receiver 2 equally. Hold the total
flank normal reactions and pressures fixed, with zero parallel preload.
Local flank compression uses the v19 domain. Basal compression here is
a resultant check under a lumped model. The split has no moment law.
AI-assisted formalization of a conditional calculation.
-/
set_option warningAsError true
namespace LeanLandslide.FlankPermutation

/-- Change the total normal force by F kN over a 2 m² base. -/
noncomputable def loaded (D h F : ℝ) : ℝ :=
  headMargin 2 5 (30+F/2) (1/2) 10 100 D (100+h)

theorem loaded_eq (D h F : ℝ) : loaded D h F = basal D h + F/2 := by
  unfold loaded basal headMargin resistanceMargin shearCapacity effectiveNormalStress
  ring

/-- Positive base resultants, with no assertion about local basal traction. -/
def baseCompression (h₁ h₂ w : ℝ) : Prop :=
  0 < 2*(30-10*(17/10))-w ∧ 0 < 2*(30-10*h₁) ∧ 0 < 2*(30-10*h₂)+w

theorem base_compression_iff (w : ℝ) (hw : 0 ≤ w) :
    (baseCompression (9/10) (1/10) w ∧ baseCompression (1/10) (9/10) w) ↔ w < 26 := by
  unfold baseCompression
  constructor
  · intro h
    linarith [h.1.1]
  · intro h
    refine ⟨⟨?_,?_,?_⟩,⟨?_,?_,?_⟩⟩ <;> linarith

/-- The matched radii are the capacities at zero parallel and transverse
shear. A trial on path 2 must then satisfy the full squared disk bound. -/
def transverseDomain (h₁ h₂ w : ℝ) : Prop :=
  closedDomain (3/4) 23 ∧ 0 ≤ w ∧ baseCompression h₁ h₂ w ∧
  w ≤ cap (3/4) 23 h₂ (1/2)

def unloadingSplit (h₁ h₂ w : ℝ) : Prop :=
  transverseDomain h₁ h₂ w ∧
  ∃ u v : ℝ, 0 ≤ u ∧ u ≤ basal 22 h₁ ∧ u ≤ cap (3/4) 23 h₁ (1/4) ∧
    0 ≤ v ∧ v ≤ loaded 28 h₂ w ∧ v^2+w^2 ≤ (cap (3/4) 23 h₂ (1/2))^2 ∧
    u+v = max 0 (-loaded 30 (17/10) (-w))

theorem transverse_domains (w : ℝ) :
    (transverseDomain (9/10) (1/10) w ↔ 0 ≤ w ∧ w ≤ 7) ∧
    (transverseDomain (1/10) (9/10) w ↔ 0 ≤ w ∧ w ≤ 6) := by
  obtain ⟨hc,_,a,_,b,_⟩ := matched_contrast
  unfold transverseDomain
  rw [a,b]
  constructor
  · exact ⟨fun h => ⟨h.2.1,h.2.2.2⟩, fun h =>
      ⟨hc,h.1,((base_compression_iff w h.1).mpr (by linarith [h.2])).1,h.2⟩⟩
  · exact ⟨fun h => ⟨h.2.1,h.2.2.2⟩, fun h =>
      ⟨hc,h.1,((base_compression_iff w h.1).mpr (by linarith [h.2])).2,h.2⟩⟩

theorem unloading_deficit (w : ℝ) (hw : 0 ≤ w) :
    max 0 (-loaded 30 (17/10) (-w)) = 7+w/2 := by
  have h : basal 30 (17/10) = -7 := by
    norm_num [basal,headMargin,resistanceMargin,shearCapacity,effectiveNormalStress,porePressureFromHead]
  rw [loaded_eq,h,max_eq_right (by linarith : (0 : ℝ) ≤ -(-7 + -w/2))]
  ring

theorem transverse_budget_sum (w : ℝ) :
    loaded 30 (17/10) (-w) + basal 22 (9/10) + loaded 28 (1/10) w = 13 ∧
    loaded 30 (17/10) (-w) + basal 22 (1/10) + loaded 28 (9/10) w = 13 := by
  norm_num [loaded,basal,headMargin,resistanceMargin,shearCapacity,effectiveNormalStress,
    porePressureFromHead]
  constructor <;> ring

/-- Derive the quadratic from a force split, without squaring a signed
radical inequality. The reverse witness is (3, 4 + w/2). -/
theorem unloading_quadratic_iff (w : ℝ) (h : transverseDomain (9/10) (1/10) w) :
    unloadingSplit (9/10) (1/10) w ↔ 5*w^2+16*w ≤ 132 := by
  obtain ⟨_,a,b,_⟩ := matched_contrast
  have hw := h.2.1
  unfold unloadingSplit
  rw [a,b,loaded_eq 28, margins.1,margins.2.1,unloading_deficit w hw]
  constructor
  · rintro ⟨_,u,v,_,_,hu,_,_,hv,hs⟩
    have hsq := mul_nonneg (show 0 ≤ v-(4+w/2) by linarith)
      (show 0 ≤ v+(4+w/2) by linarith)
    nlinarith
  · intro he
    refine ⟨h,3,4+w/2,?_,?_,?_,?_,?_,?_,?_⟩ <;> nlinarith

noncomputable def criticalW : ℝ := (2*Real.sqrt 181-8)/5

theorem criticalW_equation :
    5*criticalW^2+16*criticalW = 132 ∧ 378/100 < criticalW ∧ criticalW < 379/100 := by
  have h := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 181)
  have hn := Real.sqrt_nonneg (181:ℝ)
  unfold criticalW
  refine ⟨by nlinarith,?_,?_⟩
  · by_contra! he
    nlinarith [mul_nonneg (show 0 ≤ 269/20-Real.sqrt 181 by linarith)
      (show 0 ≤ 269/20+Real.sqrt 181 by linarith)]
  · by_contra! he
    nlinarith [mul_nonneg (show 0 ≤ Real.sqrt 181-539/40 by linarith)
      (show 0 ≤ Real.sqrt 181+539/40 by linarith)]

theorem transverse_unloading_iff (w : ℝ) (h : transverseDomain (9/10) (1/10) w) :
    unloadingSplit (9/10) (1/10) w ↔ w ≤ criticalW := by
  rw [unloading_quadratic_iff w h]
  obtain ⟨he,hl,_⟩ := criticalW_equation
  have hp : 0 < 5*(w+criticalW)+16 := by linarith [h.2.1]
  constructor
  · intro hw
    by_contra! ht
    nlinarith [mul_pos (sub_pos.mpr ht) hp]
  · intro hw
    nlinarith [mul_nonneg (sub_nonneg.mpr hw) hp.le]

/-- A failed domain check must be distinguished from a coverage failure. -/
theorem transverse_B_excluded (w : ℝ) (h : transverseDomain (1/10) (9/10) w) :
    ¬ unloadingSplit (1/10) (9/10) w := by
  obtain ⟨_,_,_,a,_⟩ := matched_contrast
  unfold unloadingSplit
  rw [a,loaded_eq 28,margins.2.2.2.1,unloading_deficit w h.2.1]
  rintro ⟨_,u,v,_,_,hu,_,hv,_,hs⟩
  linarith

theorem transverse_boundary :
    transverseDomain (9/10) (1/10) criticalW ∧ transverseDomain (1/10) (9/10) criticalW ∧
    unloadingSplit (9/10) (1/10) criticalW ∧ ¬ unloadingSplit (1/10) (9/10) criticalW ∧
    (4+criticalW/2)^2+criticalW^2 = 7^2 := by
  obtain ⟨he,hl,hh⟩ := criticalW_equation
  have ha := (transverse_domains criticalW).1.mpr ⟨by linarith,by linarith⟩
  have hb := (transverse_domains criticalW).2.mpr ⟨by linarith,by linarith⟩
  exact ⟨ha,hb,(transverse_unloading_iff _ ha).mpr le_rfl,transverse_B_excluded _ hb,by nlinarith⟩

/-- Rounding down the threshold and excluding equality creates a false rejection. -/
theorem rounding_counterexample :
    unloadingSplit (9/10) (1/10) (378/100) ∧
    transverseDomain (9/10) (1/10) (379/100) ∧ ¬ unloadingSplit (9/10) (1/10) (379/100) := by
  have ha := (transverse_domains (378/100)).1.mpr (by norm_num)
  have hb := (transverse_domains (379/100)).1.mpr (by norm_num)
  exact ⟨(unloading_quadratic_iff _ ha).mpr (by norm_num),hb,
    fun h => (by norm_num : ¬ (5*(379/100:ℝ)^2+16*(379/100) ≤ 132))
      ((unloading_quadratic_iff _ hb).mp h)⟩

/-- Updating just the disk and forgetting source unloading at w = 4
accepts (3,4), although the true demand in this model is 9. -/
theorem disk_only_false_positive :
    transverseDomain (9/10) (1/10) 4 ∧
    exactSplit 9 11 3 (forwardCap 7 0 4) 7 ∧ ¬ unloadingSplit (9/10) (1/10) 4 := by
  have ha := (transverse_domains 4).1.mpr (by norm_num)
  have hx : (4 : ℝ) ≤ forwardCap 7 0 4 :=
    (remaining_shear_iff 7 0 4 4 (by norm_num) (by norm_num)).mp (by norm_num)
  rw [unloading_quadratic_iff _ ha]
  exact ⟨ha,⟨3,4,by norm_num,by norm_num,le_rfl,by norm_num,by norm_num,hx,by norm_num⟩,
    by norm_num⟩

/-- Opposite sign. Here w ≥ 0 denotes *magnitude* and receiver 2 unloads.
The contact interval is the same for either sign. -/
def oppositeSplit (w : ℝ) : Prop :=
  transverseDomain (9/10) (1/10) w ∧ baseCompression (9/10) (1/10) (-w) ∧
    exactSplit 9 (loaded 28 (1/10) (-w)) 3 (forwardCap 7 0 (-w))
      (max 0 (-loaded 30 (17/10) w))

noncomputable def oppositeCriticalW : ℝ := (2*Real.sqrt 181+8)/5

theorem opposite_critical_equation :
    5*oppositeCriticalW^2-16*oppositeCriticalW = 132 ∧
    698/100 < oppositeCriticalW ∧ oppositeCriticalW < 699/100 := by
  obtain ⟨he,hl,hu⟩ := criticalW_equation
  have h : oppositeCriticalW = criticalW + 16/5 := by unfold oppositeCriticalW criticalW; ring
  rw [h]
  exact ⟨by nlinarith,by linarith,by linarith⟩

theorem opposite_unloading_iff (w : ℝ) (h : transverseDomain (9/10) (1/10) w) :
    oppositeSplit w ↔ w ≤ oppositeCriticalW := by
  obtain ⟨hw,hu⟩ := (transverse_domains w).1.mp h
  have hb : baseCompression (9/10) (1/10) (-w) := by
    unfold baseCompression
    refine ⟨?_,?_,?_⟩ <;> linarith
  have hi : (0:ℝ)^2 + (-w)^2 ≤ 7^2 :=
    by nlinarith [mul_nonneg (show 0 ≤ 7-w by linarith) (show 0 ≤ 7+w by linarith)]
  have he : basal 30 (17/10) = -7 := by
    norm_num [basal,headMargin,resistanceMargin,shearCapacity,effectiveNormalStress,porePressureFromHead]
  obtain ⟨hr,hl,_⟩ := opposite_critical_equation
  have hp : 0 < 5*(w+oppositeCriticalW)-16 := by linarith
  unfold oppositeSplit
  rw [loaded_eq,loaded_eq,margins.2.1,he,max_eq_right (by linarith : (0:ℝ) ≤ -(-7+w/2))]
  constructor
  · rintro ⟨_,_,u,v,_,_,hx,hv,_,hy,hs⟩
    have hq := (remaining_shear_iff 7 0 (-w) v hi hv).mpr hy
    have ht := mul_nonneg (show 0 ≤ v-(4-w/2) by linarith)
      (show 0 ≤ v+(4-w/2) by linarith)
    by_contra! hn
    nlinarith [mul_pos (sub_pos.mpr hn) hp]
  · intro hh
    have hv : 0 ≤ 4-w/2 := by linarith
    refine ⟨h,hb,3,4-w/2,by norm_num,by norm_num,le_rfl,hv,by linarith,?_,by ring⟩
    exact (remaining_shear_iff 7 0 (-w) _ hi hv).mp
      (by nlinarith [mul_nonneg (sub_nonneg.mpr hh) hp.le])

theorem opposite_boundary :
    oppositeSplit oppositeCriticalW ∧
    ¬ unloadingSplit (9/10) (1/10) oppositeCriticalW ∧
    ¬ transverseDomain (1/10) (9/10) oppositeCriticalW := by
  obtain ⟨_,a,b⟩ := opposite_critical_equation
  have ha := (transverse_domains oppositeCriticalW).1.mpr ⟨by linarith,by linarith⟩
  rw [opposite_unloading_iff _ ha,transverse_unloading_iff _ ha,
      (transverse_domains oppositeCriticalW).2]
  exact ⟨le_rfl,by linarith [criticalW_equation.2.2],fun h => by linarith [h.2]⟩

/-- Signed w₁,w₂, positive when unloading the source. These three
inequalities already exclude B, even without checking any other bounds.
The first disk has radius 7/2, and the second receiver has bare reserve 3. -/
theorem two_flank_B_exclusion (u v w₁ w₂ : ℝ)
    (h₁ : u^2+w₁^2 ≤ (7/2)^2) (h₂ : v ≤ 3+w₂/2) :
    u+v < 7+(w₁+w₂)/2 := by
  have hb : 2*u-w₁ < 8 := by
    by_contra! hn
    have ht := mul_nonneg (show 0 ≤ 2*u-w₁-8 by linarith)
      (show 0 ≤ 2*u-w₁+8 by linarith)
    nlinarith [sq_nonneg (u+2*w₁)]
  linarith

/-- Link the relaxed exclusion directly to the signed base load convention.
The omitted receiver and disk inequalities can only restrict the set. -/
theorem two_flank_B_no_split (w₁ w₂ : ℝ) :
    ¬ ∃ u v : ℝ, u^2+w₁^2 ≤ (cap (3/4) 23 (1/10) (1/4))^2 ∧
      v ≤ loaded 28 (9/10) w₂ ∧
      max 0 (-loaded 30 (17/10) (-(w₁+w₂))) ≤ u+v := by
  obtain ⟨_,_,_,a,_⟩ := matched_contrast
  have he : basal 30 (17/10) = -7 := by
    norm_num [basal,headMargin,resistanceMargin,shearCapacity,effectiveNormalStress,porePressureFromHead]
  rw [a,loaded_eq,loaded_eq,margins.2.2.2.1,he]
  rintro ⟨u,v,hx,hy,hs⟩
  linarith [two_flank_B_exclusion u v w₁ w₂ hx hy,(le_max_right _ _).trans hs]

/-- Sign convention as above. Sharp minimum residual demand in B,
without moment constraints. -/
noncomputable def residualB : ℝ := 4-7*Real.sqrt 5/4

theorem residualB_bound (u v w₁ w₂ : ℝ)
    (h₁ : u^2+w₁^2 ≤ (7/2)^2) (h₂ : v ≤ 3+w₂/2) :
    0 < residualB ∧ residualB ≤ 7+(w₁+w₂)/2-(u+v) := by
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)
  have hn := Real.sqrt_nonneg (5:ℝ)
  have hb : 2*u-w₁ ≤ 7*Real.sqrt 5/2 := by
    by_contra! ht
    have h := mul_pos (show 0 < 2*u-w₁-7*Real.sqrt 5/2 by linarith)
      (show 0 < 2*u-w₁+7*Real.sqrt 5/2 by linarith)
    nlinarith [sq_nonneg (u+2*w₁)]
  unfold residualB
  constructor
  · by_contra! ht
    nlinarith [mul_nonneg (show 0 ≤ 7*Real.sqrt 5-16 by linarith)
      (show 0 ≤ 7*Real.sqrt 5+16 by linarith)]
  · linarith

/-- Attained at w₂ = 0. All three effective base forces are positive.
The maximizing point saturates disk 1, as a limiting force calculation. -/
theorem residualB_attained :
    let w₁ := -7*Real.sqrt 5/10
    let u := 7*Real.sqrt 5/5
    let w₂ : ℝ := 0
    let v : ℝ := 3
    0 < 26-w₁-w₂ ∧ 0 < 58+w₁ ∧ 0 < 42+w₂ ∧
    0 ≤ u ∧ u ≤ 17+w₁/2 ∧ 0 ≤ v ∧ v ≤ 3+w₂/2 ∧
    u^2+w₁^2 = (7/2)^2 ∧ v^2+w₂^2 ≤ 6^2 ∧
    7+(w₁+w₂)/2-(u+v) = residualB := by
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)
  have hn := Real.sqrt_nonneg (5:ℝ)
  have ht : Real.sqrt 5 < 3 := by
    by_contra! hh
    nlinarith [mul_nonneg (show 0 ≤ Real.sqrt 5-3 by linarith)
      (show 0 ≤ Real.sqrt 5+3 by linarith)]
  dsimp only
  unfold residualB
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> nlinarith

end LeanLandslide.FlankPermutation
