import LeanLandslide.FeasibilityMargin

set_option warningAsError true
namespace LeanLandslide

/-- A nonempty closed box of reserves, path caps and deficit magnitudes.
Each coordinate may vary independently. No probability model is assumed. -/
structure TransferBox where
  aLo : ℝ
  aHi : ℝ
  cLo : ℝ
  cHi : ℝ
  dLo : ℝ
  dHi : ℝ
  reserve : 0 ≤ aLo ∧ aLo ≤ aHi
  capacity : 0 ≤ cLo ∧ cLo ≤ cHi
  deficit : 0 ≤ dLo ∧ dLo ≤ dHi

def TransferBox.Contains (B : TransferBox) (a C d : ℝ) : Prop :=
  a ∈ Set.Icc B.aLo B.aHi ∧ C ∈ Set.Icc B.cLo B.cHi ∧ d ∈ Set.Icc B.dLo B.dHi

/-- Every state can be covered, allowing q to depend on the state. -/
def AdjustableFeasible (B : TransferBox) : Prop :=
  ∀ a C d, B.Contains a C d → TransferFeasible a (-d) C

/-- A single q must work before the state is known. -/
def UniformFeasible (B : TransferBox) : Prop :=
  ∃ q, ∀ a C d, B.Contains a C d → TransferAdmissible a (-d) C q

/-- A single, explicit transfer covers the entire box if the adverse
corner has nonnegative slack. Milder states can receive excess relief. -/
theorem robust_witness (B : TransferBox) (h : 0 ≤ min B.aLo B.cLo - B.dHi) :
    ∀ a C d, B.Contains a C d → TransferAdmissible a (-d) C B.dHi := by
  intro a C d hs
  have hu := le_min_iff.mp (sub_nonneg.mp h)
  exact ⟨B.deficit.1.trans B.deficit.2, hu.2.trans hs.2.1.1,
    sub_nonneg.mpr (hu.1.trans hs.1.1), by linarith [hs.2.2.2]⟩

/-- The joint adverse corner belongs to the box. -/
theorem robustTransfer_iff (B : TransferBox) :
    AdjustableFeasible B ↔ 0 ≤ min B.aLo B.cLo - B.dHi := by
  constructor
  · intro h
    have hw := h B.aLo B.cLo B.dHi
      ⟨⟨le_rfl, B.reserve.2⟩, ⟨le_rfl, B.capacity.2⟩, B.deficit.2, le_rfl⟩
    rw [transferFeasible_iff_margin, feasibilityMargin, neg_neg,
      max_eq_right (B.deficit.1.trans B.deficit.2)] at hw
    exact hw
  · exact fun h a C d hs => ⟨_, robust_witness B h a C d hs⟩

/-- For this independent box the two quantifier orders agree. -/
theorem uniform_iff_adjustable (B : TransferBox) :
    UniformFeasible B ↔ AdjustableFeasible B := by
  constructor
  · rintro ⟨q, h⟩ a C d hs
    exact ⟨q, h a C d hs⟩
  · intro h
    exact ⟨_, robust_witness B ((robustTransfer_iff B).mp h)⟩

/-- Correlated states (a,C,d) = (1,1,1) and (2,2,2) give disjoint singletons.
A common transfer would need to be at most one and at least two. -/
theorem correlated_transfer_counterexample :
    TransferFeasible 1 (-1) 1 ∧ TransferFeasible 2 (-2) 2 ∧
    ¬ ∃ q, TransferAdmissible 1 (-1) 1 q ∧ TransferAdmissible 2 (-2) 2 q := by
  refine ⟨⟨1, by norm_num [TransferAdmissible]⟩,
    ⟨2, by norm_num [TransferAdmissible]⟩, ?_⟩
  rintro ⟨q, h₁, h₂⟩
  linarith [h₁.2.1, h₂.2.2.2]

/-- With R = 0 and D = d in [1,2], every state permits q = d. The
state-dependent original-demand ceiling prevents a common choice. -/
theorem demand_quantifiers_counterexample :
    (∀ d ∈ Set.Icc (1 : ℝ) 2, ∃ q, TransferAdmissible 2 (-d) 2 q ∧ q ≤ d) ∧
    ¬ ∃ q, ∀ d ∈ Set.Icc (1 : ℝ) 2, TransferAdmissible 2 (-d) 2 q ∧ q ≤ d := by
  constructor
  · intro d hd
    exact ⟨d, ⟨by linarith [hd.1], hd.2, sub_nonneg.mpr hd.2, by linarith⟩, le_rfl⟩
  · rintro ⟨q, h⟩
    have lo := h 1 (by norm_num [Set.mem_Icc])
    have hi := h 2 (by norm_num [Set.mem_Icc])
    linarith [lo.2, hi.1.2.2.2]

end LeanLandslide
