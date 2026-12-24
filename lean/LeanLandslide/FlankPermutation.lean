import LeanLandslide.HydraulicInterface

/-!
Constructed final states for the groundwater permutation. Numerical units are
m, kPa, m² and kN. Each local flank patch has area 1 m². Its in-plane
height r runs from 0 to 1 m along the basal normal, with vertical rise 4r/5.
The lateral total stress n is prescribed, uniform and common to both flanks.
The weight l, pressure profile and friction coefficients are inputs.
This is a scalar coverage model, without a flow or equilibrium solution.
-/
set_option warningAsError true
namespace LeanLandslide.FlankPermutation

/-- Pressure head at the foot, interpolating local pressure heads at equal elevation. -/
noncomputable def foot (l h : ℝ) : ℝ := l * (17/10) + (1-l) * h

noncomputable def pressure (l h r : ℝ) : ℝ := porePressureFromHead 10 (foot l h) (4*r/5)

/-- Area mean for an affine profile on a rectangular patch, evaluated at mid-height. -/
noncomputable def meanP (l h : ℝ) : ℝ := pressure l h (1/2)

def closedDomain (l n : ℝ) : Prop :=
  ∀ h : ℝ, 1/10 ≤ h → h ≤ 9/10 → ∀ r : ℝ, 0 ≤ r → r ≤ 1 →
    0 ≤ pressure l h r ∧ pressure l h r < n

/-- Eq. (11) with zero flank cohesion, unit area and zero initial shear. -/
noncomputable def cap (l n h mu : ℝ) : ℝ :=
  forwardCap (patchRadius 1 0 n mu 10 (foot l h) (2/5)) 0 0

noncomputable def basal (D h : ℝ) : ℝ := headMargin 2 5 30 (1/2) 10 100 D (100+h)

/-- Shares must sum exactly to the deficit. No yaw or compatibility constraint. -/
def exactSplit (a b x y d : ℝ) : Prop :=
  ∃ u v : ℝ, 0 ≤ u ∧ u ≤ a ∧ u ≤ x ∧ 0 ≤ v ∧ v ≤ b ∧ v ≤ y ∧ u+v = d

def covers (l n h₁ h₂ : ℝ) : Prop :=
  exactSplit (basal 22 h₁) (basal 28 h₂) (cap l n h₁ (1/4)) (cap l n h₂ (1/2))
    (max 0 (-basal 30 (17/10)))

theorem pressure_pair (l h r : ℝ) :
    (pressure l h r + pressure l h (1-r))/2 = meanP l h := by
  unfold meanP pressure porePressureFromHead
  ring

theorem mean_pair (l : ℝ) :
    meanP l (9/10) = 5+8*l ∧ meanP l (1/10) = 16*l-3 := by
  unfold meanP pressure porePressureFromHead foot
  constructor <;> ring

/-- Zero pore pressure at the top is allowed. Zero effective compression at
the foot is excluded, even if the mean effective stress is positive. -/
theorem domain_iff (l n : ℝ) (hu : l ≤ 1) :
    closedDomain l n ↔ 7/16 ≤ l ∧ 9+8*l < n := by
  constructor
  · intro h
    have a := (h (1/10) le_rfl (by norm_num) 1 (by norm_num) le_rfl).1
    have b := (h (9/10) (by norm_num) le_rfl 0 le_rfl (by norm_num)).2
    unfold pressure porePressureFromHead foot at a b
    constructor <;> linarith
  · rintro ⟨hl, hn⟩ h h0 h1 r r0 r1
    have a := mul_le_mul_of_nonneg_left h0 (sub_nonneg.mpr hu)
    have b := mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr hu)
    unfold pressure porePressureFromHead foot
    constructor <;> linarith

theorem cap_eq (l n h mu : ℝ) (hm : 0 ≤ mu) (hp : meanP l h < n) :
    cap l n h mu = mu * (n-meanP l h) := by
  have hr : patchRadius 1 0 n mu 10 (foot l h) (2/5) = mu*(n-meanP l h) := by
    norm_num [patchRadius, meanP, pressure, porePressureFromHead]
  unfold cap forwardCap
  rw [hr, zero_pow (by decide : 2 ≠ 0), sub_zero, sub_zero,
    Real.sqrt_sq (mul_nonneg hm (sub_nonneg.mpr hp.le))]

theorem four_caps (l n : ℝ) (h : closedDomain l n) :
    cap l n (9/10) (1/4) = (n-5-8*l)/4 ∧
    cap l n (1/10) (1/2) = (n+3-16*l)/2 ∧
    cap l n (1/10) (1/4) = (n+3-16*l)/4 ∧
    cap l n (9/10) (1/2) = (n-5-8*l)/2 := by
  have a : meanP l (9/10) < n := (h _ (by norm_num) le_rfl _ (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).2
  have b : meanP l (1/10) < n := (h _ le_rfl (by norm_num) _ (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).2
  rw [cap_eq _ _ _ _ (by norm_num) a, cap_eq _ _ _ _ (by norm_num) b,
      cap_eq _ _ _ _ (by norm_num) b, cap_eq _ _ _ _ (by norm_num) a,
      (mean_pair l).1, (mean_pair l).2]
  refine ⟨?_,?_,?_,?_⟩ <;> ring

theorem margins :
    basal 22 (9/10) = 9 ∧ basal 28 (1/10) = 11 ∧
    basal 22 (1/10) = 17 ∧ basal 28 (9/10) = 3 ∧
    max 0 (-basal 30 (17/10)) = 7 := by
  norm_num [basal, headMargin, resistanceMargin, shearCapacity, effectiveNormalStress,
    porePressureFromHead]

/-- At threshold, the witness exhausts both paths. It still works at any
higher n because both caps increase, while the basal margins stay fixed. -/
theorem caseA_iff (l n : ℝ) (hu : l ≤ 1) (h : closedDomain l n) :
    covers l n (9/10) (1/10) ↔ 27 + 40*l ≤ 3*n := by
  have hl := ((domain_iff l n hu).mp h).1
  obtain ⟨a,b,_,_⟩ := four_caps l n h
  unfold covers
  rw [margins.1, margins.2.1, margins.2.2.2.2, a,b]
  constructor
  · rintro ⟨u,v,_,_,hx,_,_,hy,he⟩
    linarith
  · intro hn
    refine ⟨1+4*l/3,6-4*l/3,?_,?_,?_,?_,?_,?_,?_⟩ <;> linarith

theorem caseB_iff (l n : ℝ) (hu : l ≤ 1) (h : closedDomain l n) :
    covers l n (1/10) (9/10) ↔ 13 + 16*l ≤ n := by
  have hl := ((domain_iff l n hu).mp h).1
  obtain ⟨_,_,a,b⟩ := four_caps l n h
  unfold covers
  rw [margins.2.2.1, margins.2.2.2.1, margins.2.2.2.2, a,b]
  constructor
  · rintro ⟨u,v,_,_,hx,_,hv,_,he⟩
    linarith
  · intro hn
    refine ⟨4,3,?_,?_,?_,?_,?_,?_,?_⟩ <;> linarith

theorem reversal_iff (l n : ℝ) (hu : l ≤ 1) (h : closedDomain l n) :
    (covers l n (9/10) (1/10) ∧ ¬ covers l n (1/10) (9/10)) ↔
    (27+40*l)/3 ≤ n ∧ n < 13+16*l := by
  rw [caseA_iff l n hu h, caseB_iff l n hu h, not_le, div_le_iff₀ (by norm_num)]
  constructor <;> rintro ⟨ha,hb⟩ <;> exact ⟨by linarith,hb⟩

theorem no_reverse_order (l n : ℝ) (hu : l ≤ 1) (h : closedDomain l n) :
    covers l n (1/10) (9/10) → covers l n (9/10) (1/10) := by
  have hl := ((domain_iff l n hu).mp h).1
  rw [caseA_iff l n hu h,caseB_iff l n hu h]
  intro hh
  linarith

theorem midpoint_ratio (K : ℝ) (h : 13/30 < K) :
    (covers (1/2) (30*K) (9/10) (1/10) ∧ ¬ covers (1/2) (30*K) (1/10) (9/10)) ↔
    47/90 ≤ K ∧ K < 7/10 := by
  have hc : closedDomain (1/2) (30*K) :=
    (domain_iff _ _ (by norm_num)).mpr ⟨by norm_num, by linarith⟩
  rw [reversal_iff _ _ (by norm_num) hc]
  constructor <;> rintro ⟨a,b⟩ <;> constructor <;> linarith

theorem example_caps :
    cap (1/2) 18 (9/10) (1/4) = 9/4 ∧ cap (1/2) 18 (1/10) (1/2) = 13/2 ∧
    cap (1/2) 18 (1/10) (1/4) = 13/4 ∧ cap (1/2) 18 (9/10) (1/2) = 9/2 := by
  have h := four_caps (1/2) 18 ((domain_iff _ _ (by norm_num)).mpr (by norm_num))
  norm_num at h ⊢
  exact h

theorem example_reversal :
    closedDomain (1/2) 18 ∧ covers (1/2) 18 (9/10) (1/10) ∧
    ¬ covers (1/2) 18 (1/10) (9/10) := by
  have hc : closedDomain (1/2) 18 := (domain_iff _ _ (by norm_num)).mpr (by norm_num)
  exact ⟨hc,(reversal_iff _ _ (by norm_num) hc).mpr (by norm_num)⟩

/-- Varying only the boundary reaction can erase the contrast in either direction. -/
theorem stress_counterexamples :
    (closedDomain (1/2) 15 ∧ ¬ covers (1/2) 15 (9/10) (1/10) ∧
      ¬ covers (1/2) 15 (1/10) (9/10)) ∧
    (closedDomain (1/2) 21 ∧ covers (1/2) 21 (9/10) (1/10) ∧
      covers (1/2) 21 (1/10) (9/10)) := by
  have a : closedDomain (1/2) 15 := (domain_iff _ _ (by norm_num)).mpr (by norm_num)
  have b : closedDomain (1/2) 21 := (domain_iff _ _ (by norm_num)).mpr (by norm_num)
  rw [caseA_iff _ _ (by norm_num) a,caseB_iff _ _ (by norm_num) a,
      caseA_iff _ _ (by norm_num) b,caseB_iff _ _ (by norm_num) b]
  exact ⟨⟨a,by norm_num,by norm_num⟩,⟨b,by norm_num,by norm_num⟩⟩

theorem interpolation_counterexample :
    closedDomain (3/4) 18 ∧ ¬ covers (3/4) 18 (9/10) (1/10) ∧
      ¬ covers (3/4) 18 (1/10) (9/10) := by
  have h : closedDomain (3/4) 18 := (domain_iff _ _ (by norm_num)).mpr (by norm_num)
  rw [caseA_iff _ _ (by norm_num) h,caseB_iff _ _ (by norm_num) h]
  exact ⟨h,by norm_num,by norm_num⟩

theorem edge_not_closed :
    0 < 13 - meanP (1/2) (9/10) ∧ ¬ closedDomain (1/2) 13 := by
  rw [(mean_pair _).1,domain_iff _ _ (by norm_num)]
  norm_num

/-- Even at the same arithmetic mean friction, replacing both coefficients by
3/8 makes B pass. Each example uses the exact margins proved above. -/
theorem uniform_friction :
    let x := cap (1/2) 18 (9/10) (3/8)
    let y := cap (1/2) 18 (1/10) (3/8)
    exactSplit 9 11 x y 7 ∧ exactSplit 17 3 y x 7 := by
  dsimp only
  rw [cap_eq _ _ _ _ (by norm_num) (by rw [(mean_pair _).1]; norm_num),
      cap_eq _ _ _ _ (by norm_num) (by rw [(mean_pair _).2]; norm_num)]
  rw [(mean_pair _).1, (mean_pair _).2]
  exact ⟨⟨3,4,by norm_num⟩,⟨4,3,by norm_num⟩⟩

/-- A different friction assignment can even reverse the ordering.
The no_reverse_order theorem fixes the original ordering of the coefficients. -/
theorem exchanged_friction :
    closedDomain (1/2) 16 ∧
    ¬ exactSplit 9 11 (cap (1/2) 16 (9/10) (1/2)) (cap (1/2) 16 (1/10) (1/4)) 7 ∧
    exactSplit 17 3 (cap (1/2) 16 (1/10) (1/2)) (cap (1/2) 16 (9/10) (1/4)) 7 := by
  have h : closedDomain (1/2) 16 := (domain_iff _ _ (by norm_num)).mpr (by norm_num)
  obtain ⟨a,b,c,d⟩ := four_caps _ _ h
  rw [a,b,c,d]
  refine ⟨h,?_,⟨11/2,3/2,by norm_num⟩⟩
  rintro ⟨u,v,_,_,hx,_,_,hy,he⟩
  linarith

/-- For A at l=1/2 and n=18, a scalar split can satisfy an additional yaw
constraint for arms 5 and 2, but cannot do so for equal positive arms.
Both arms are expressed in the same arbitrary length unit. -/
theorem yaw_example :
    let x := min 9 (cap (1/2) 18 (9/10) (1/4))
    let y := min 11 (cap (1/2) 18 (1/10) (1/2))
    YawSplit x y 5 2 7 ∧ ¬ YawSplit x y 1 1 7 := by
  dsimp only
  rw [example_caps.1, example_caps.2.1,
    yaw_split_iff _ _ 1 1 7 (by norm_num) (by norm_num) (by norm_num)]
  exact ⟨⟨2,5,by norm_num⟩,by norm_num⟩

/-- Matching the old fixed caps in A identifies the parameters only within
this chosen model. It does not identify physical parameters from data. -/
theorem match_A_iff (l n : ℝ) (h : closedDomain l n) :
    (cap l n (9/10) (1/4) = 3 ∧ cap l n (1/10) (1/2) = 7) ↔ l = 3/4 ∧ n = 23 := by
  obtain ⟨a,b,_,_⟩ := four_caps l n h
  rw [a,b]
  constructor <;> rintro ⟨x,y⟩ <;> constructor <;> linarith

theorem matched_contrast :
    closedDomain (3/4) 23 ∧
    cap (3/4) 23 (9/10) (1/4) = 3 ∧ cap (3/4) 23 (1/10) (1/2) = 7 ∧
    cap (3/4) 23 (1/10) (1/4) = 7/2 ∧ cap (3/4) 23 (9/10) (1/2) = 6 ∧
    covers (3/4) 23 (9/10) (1/10) ∧ ¬ covers (3/4) 23 (1/10) (9/10) := by
  have h : closedDomain (3/4) 23 := (domain_iff _ _ (by norm_num)).mpr (by norm_num)
  obtain ⟨a,b,c,d⟩ := four_caps _ _ h
  rw [a,b,c,d,reversal_iff _ _ (by norm_num) h]
  exact ⟨h,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num⟩

end LeanLandslide.FlankPermutation
