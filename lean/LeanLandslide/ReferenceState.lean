import LeanLandslide.HydraulicInterface

/-!
Reference states for the independent disk model. AI-assisted.
The results concern force bounds, not slip kinematics. Physical use requires
a compressed, sticking reference patch and nonnegative physical radii.
-/
set_option warningAsError true
open scoped BigOperators
namespace LeanLandslide

/-- Exact compensation of a pressure-force increment leaves the disk and
its directional allowance unchanged at fixed tangential preload. -/
theorem compensated_cap (S c N₀ N₁ mu gamma H₀ H₁ e t w : ℝ)
    (hn : N₁-N₀ = S*gamma*(H₁-H₀)) :
    forwardCap (patchRadius S c N₁ mu gamma H₁ e) t w =
    forwardCap (patchRadius S c N₀ mu gamma H₀ e) t w := by
  have h := patchRadius_change S c N₀ N₁ mu gamma H₀ H₁ e
  rw [hn,sub_self,mul_zero] at h
  rw [sub_eq_zero.mp h]

/-- The two-path threshold depends on the uncompensated pressure force.
Here n is the change in total normal force in kN on the 1 m² patch.
The domain ensures that the final radius is at least 12 kN. -/
theorem two_path_reaction_threshold (h n : ℝ) (hi : 10*h-n ≤ 2) :
    StarFeasible 9 11 3 (forwardCap (patchRadius 1 0 (26+n) (1/2) 10 h 0) 0 12) 7 ↔
    10*h-n ≤ 2*(13-Real.sqrt 160) := by
  have he : patchRadius 1 0 (26+n) (1/2) 10 h 0 =
      patchRadius 1 0 26 (1/2) 10 (h-n/10) 0 := by
    unfold patchRadius porePressureFromHead
    ring
  rw [he,two_path_head_threshold (h-n/10) (by linarith)]
  constructor <;> intro h' <;> linarith

/-- The loss equals the radius loss exactly in the two degenerate cases. -/
theorem forwardCap_loss_eq_iff (T₀ T₁ t w : ℝ) (hT : 0 ≤ T₁) (h : T₁ ≤ T₀)
    (hi : t^2+w^2 ≤ T₁^2) :
    forwardCap T₀ t w - forwardCap T₁ t w = T₀-T₁ ↔ w = 0 ∨ T₀ = T₁ := by
  constructor
  · intro he
    by_cases hw : w = 0
    · exact Or.inl hw
    right
    by_contra hn
    exact (ne_of_gt ((forwardCap_loss _ _ _ _ hT h hi).2
      (lt_of_le_of_ne h (Ne.symm hn)) hw)) he
  · rintro (rfl | rfl)
    · simp only [forwardCap,zero_pow (by decide : 2 ≠ 0),sub_zero,
        Real.sqrt_sq hT,Real.sqrt_sq (hT.trans h)]
      ring
    · simp

/-- On the force boundary the remaining increment depends on orientation.
For negative t the segment starts by unloading. No motion is inferred. -/
theorem boundary_forwardCap (T t w : ℝ) (he : t^2+w^2 = T^2) :
    forwardCap T t w = |t|-t := by
  unfold forwardCap
  rw [show T^2-w^2 = t^2 by linarith,Real.sqrt_sq_eq_abs]

theorem boundary_forwardCap_zero_iff (T t w : ℝ) (he : t^2+w^2 = T^2) :
    forwardCap T t w = 0 ↔ 0 ≤ t := by
  rw [boundary_forwardCap T t w he,sub_eq_zero]
  constructor
  · intro ht
    linarith [abs_nonneg t]
  · exact abs_of_nonneg

/-- A bound on the transverse component alone suffices for the numerical
loss inequality. Full membership remains essential for interpretation. -/
theorem projected_loss (T₀ T₁ t w : ℝ) (hT : 0 ≤ T₁) (h : T₁ ≤ T₀)
    (hw : w^2 ≤ T₁^2) :
    T₀-T₁ ≤ forwardCap T₀ t w - forwardCap T₁ t w := by
  have hl := (forwardCap_loss T₀ T₁ 0 w hT h (by simpa using hw)).1
  unfold forwardCap at *
  linarith

/-- If b is the total directional support and a the uncharged reserve,
the signed reference reaction t must be removed from both bounds. -/
theorem usableReserve_rebase {ι : Type*} (s : Finset ι) (a b t : ι → ℝ) :
    usableReserve s (fun i => a i-t i) (fun i => b i-t i) =
      usableReserve s a b - ∑ i ∈ s, t i := by
  unfold usableReserve
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rcases le_total (a i) (b i) with h | h
  · rw [min_eq_left h,min_eq_left (sub_le_sub_right h _)]
  · rw [min_eq_right h,min_eq_right (sub_le_sub_right h _)]

/-- Reactions cancel in the signed aggregate. -/
theorem reference_aggregate {ι : Type*} (s : Finset ι) (m : ℝ) (a t : ι → ℝ) :
    (m + ∑ i ∈ s, t i) + (∑ i ∈ s, (a i-t i)) = m + ∑ i ∈ s, a i := by
  rw [Finset.sum_sub_distrib]
  ring

/-- Exact decision after rebasing. The source receives t and the receivers
pay t. All available intervals must contain the preload at their upper end.
The adjusted source may have either sign. -/
theorem reference_allocation_iff {ι : Type*} (s : Finset ι) (m : ℝ) (a b t : ι → ℝ)
    (ha : ∀ i ∈ s, t i ≤ a i) (hb : ∀ i ∈ s, t i ≤ b i) :
    (∃ q, IndependentAdmissible s (fun i => a i-t i) (fun i => b i-t i) q
      (max 0 (-(m + ∑ i ∈ s, t i)))) ↔ 0 ≤ m + usableReserve s a b := by
  have hr : 0 ≤ usableReserve s (fun i => a i-t i) (fun i => b i-t i) :=
    Finset.sum_nonneg (fun i h => le_min (sub_nonneg.mpr (ha i h)) (sub_nonneg.mpr (hb i h)))
  rw [independentAllocation_iff s _ _ (fun i h => sub_nonneg.mpr (ha i h))
    (fun i h => sub_nonneg.mpr (hb i h)) (le_max_left _ _),
    ← aggregate_pass_iff _ _ hr,usableReserve_rebase]
  constructor <;> intro h <;> linarith

/-- Independent shear disks with a signed parallel preload. Corollary 1
now uses bare margins and total projected bounds on the right. No assumption
that an uncharged zero-preload state was ever physically attained. -/
theorem reference_disk_concealment_iff {ι : Type*} (s : Finset ι) (m : ℝ)
    (a T t w : ι → ℝ) (ha : ∀ i ∈ s, t i ≤ a i)
    (hi : ∀ i ∈ s, (t i)^2+(w i)^2 ≤ (T i)^2) :
    (0 ≤ (m + ∑ i ∈ s, t i) + ∑ i ∈ s, (a i-t i) ∧
      ¬ ∃ q : ι → ℝ, (∀ i ∈ s, 0 ≤ q i ∧ q i ≤ a i-t i ∧
        (t i+q i)^2+(w i)^2 ≤ (T i)^2) ∧
        ∑ i ∈ s, q i = max 0 (-(m + ∑ i ∈ s, t i))) ↔
    0 ≤ m + ∑ i ∈ s, a i ∧
    m + usableReserve s a (fun i => Real.sqrt ((T i)^2-(w i)^2)) < 0 := by
  have hr : ∀ i ∈ s, 0 ≤ a i-t i := fun i h => sub_nonneg.mpr (ha i h)
  have hc : ∀ i ∈ s, 0 ≤ forwardCap (T i) (t i) (w i) :=
    fun i h => forwardCap_nonneg _ _ _ (hi i h)
  rw [reference_aggregate, diskAllocation_iff s _ T t w _ hr (le_max_left _ _) hi,
    ← independentAllocation_iff s _ _ hr hc (le_max_left _ _)]
  have hb : ∀ i ∈ s, t i ≤ Real.sqrt ((T i)^2-(w i)^2) :=
    fun i h => sub_nonneg.mp (hc i h)
  unfold forwardCap
  rw [reference_allocation_iff s m a _ t ha hb,not_le]

/-- Only subtracting the existing force from the cap, while keeping the
original deficit, can reject a feasible increment. A second path is unused. -/
theorem inconsistent_reference_example :
    StarFeasible (9-2) 0 (5-2) 0 (5-2) ∧ ¬ StarFeasible 9 0 (5-2) 0 5 := by
  constructor <;>
    rw [starFeasible_iff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)] <;>
    norm_num

/-- A small arm perturbation changes the limiting result in case A. -/
theorem caseA_yaw_shorter (k : ℝ) :
    YawSplit (max 0 (3-13/10*k)) (max 0 (7-9/10*k)) 4 (29/10) 7 ↔ k ≤ 40/897 := by
  rw [yaw_split_iff _ _ _ _ _ (by norm_num) (by norm_num) (by norm_num)]
  simp only [max_def]
  split_ifs <;> constructor
  all_goals
    intro h
    first | linarith | constructor <;> linarith

theorem caseA_yaw_longer (k : ℝ) (hk : 0 ≤ k) :
    ¬ YawSplit (max 0 (3-13/10*k)) (max 0 (7-9/10*k)) 4 (31/10) 7 := by
  rw [yaw_split_iff _ _ _ _ _ (by norm_num) (by norm_num) (by norm_num)]
  have hu : max 0 (3-13/10*k) ≤ 3 := max_le (by norm_num) (by linarith)
  intro h
  linarith [h.1]

/-- For any nonzero transverse preload and strict loss of radius, some
positive target strictly below the linear estimate fails the final disk.
This concerns the patch alone. Other bounds could mask the discrepancy. -/
theorem linear_shortcut_gap (T₀ T₁ t w : ℝ) (hT : 0 ≤ T₁) (hd : T₁ < T₀)
    (hw : w ≠ 0) (hi : t^2+w^2 ≤ T₁^2) :
    ∃ q : ℝ, 0 < q ∧ q < forwardCap T₀ t w - (T₀-T₁) ∧
      T₁^2 < (t+q)^2+w^2 := by
  have hl := (forwardCap_loss T₀ T₁ t w hT hd.le hi).2 hd hw
  have hn := forwardCap_nonneg _ _ _ hi
  obtain ⟨q,hq,hu⟩ := exists_between
    (show forwardCap T₁ t w < forwardCap T₀ t w - (T₀-T₁) by linarith)
  have hp := lt_of_le_of_lt hn hq
  refine ⟨q,hp,hu,lt_of_not_ge ?_⟩
  intro h
  exact (not_le.mpr hq) ((remaining_shear_iff T₁ t w q hi hp.le).mp h)

/-- The effect need not require a transverse load near the radius.
Here |w|/T₀ = 5/13. The target falls in a narrow gap. -/
theorem moderate_preload_gap :
    (219/20:ℝ) < forwardCap 13 0 5 - (13-12) ∧
    (0:ℝ)^2+5^2 < 12^2 ∧ (12:ℝ)^2 < (0+219/20)^2+5^2 := by
  have he : Real.sqrt ((13:ℝ)^2-5^2) = 12 := by
    rw [show (13:ℝ)^2-5^2 = 12^2 by norm_num,Real.sqrt_sq (show (0:ℝ) ≤ 12 by norm_num)]
  unfold forwardCap
  rw [he]
  norm_num

end LeanLandslide
