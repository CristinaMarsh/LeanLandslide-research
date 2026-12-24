# Cap exchange and transverse unloading

Research extension of the v19 proof snapshot at 1282f6603b621fc9ec3bb79b7224ffbfd93c9ce9. No manuscript edit. The new modules are [CapExchange](../LeanLandslide/CapExchange.lean) and [TransverseUnloading](../LeanLandslide/TransverseUnloading.lean) in namespace LeanLandslide.FlankPermutation. The [v19 assumptions](FLANK_PERMUTATION.md) apply unless explicitly varied. AI-assisted research code, pending independent review of these proofs and mechanical interpretation. No empirical validation.

## Four decisions, including two accounting counterfactuals

For each path a nonnegative share is bounded by both the reserve and the cap. Shares must sum to 7 kN. Denote the imposed interpolation weight by l and common uniform total flank stress by n (kPa). The closed-domain condition for l ≤ 1 is l ≥ 7/16 and n > 9 + 8l. Zero top pressure is allowed. Zero local effective compression is excluded, even at the foot. The prescribed means H = 5 + 8l and L = 16l − 3 are pressures in kPa, unrelated to the hydraulic head symbol H in the manuscript.

For unit flank areas, let x = n − H and y = n − L be the effective normal forces in kN, with 0 < x ≤ y. A uses capacities (x/4, y/2) and B uses (y/4, x/2). Use the same numerical n for all four comparisons. Frozen means reusing the A pair at that n. It does not mean constants independent of n.

| Reserves (kN) | Cap pair | Cover iff n is at least (kPa) | Threshold split (kN) | Lean theorem |
|---|---|---|---|---|
| A (9, 11) | A | (27 + 40l)/3 | (1 + 4l/3, 6 − 4l/3) | caseA_iff |
| B (17, 3) | A | 21 + 8l | (4, 3) | frozen_caseB_iff |
| B (17, 3) | B | 13 + 16l | (4, 3) | caseB_iff |
| A (9, 11) | B | (35 + 32l)/3 | ((11 − 4l)/3, (10 + 4l)/3) | updated_A_iff |

The off-diagonal combinations break the imposed mapping between basal increments and flank pressures. They are algebraic controls. No intermediate hydraulic configuration, time evolution or causal intervention is asserted.

* update_window_iff gives [13 + 16l, 21 + 8l) for A success, B failure with frozen caps and B success with updated caps. The lower endpoint permits equality, whereas at the upper endpoint frozen B already succeeds. update_window_exists_iff gives 7/16 ≤ l < 1. At l = 1 this interval is empty, yet at n = 25 the identical caps (3,6) give usable totals 9 and 6 kN in A and B.
* The original A-only window with both cases evaluated under their own pressure rule is [(27 + 40l)/3, 13 + 16l). It is a different interval. A common cap C on both paths in both cases gives A-only exactly for 7/2 ≤ C < 4 (equal_cap_reversal_iff).
* With l = 1/2, n = 23 the four entries above have U of 12.5, 6.5, 7.5 and 11.5 kN. The identical cap update changes U by +1 at B and −1 at A (order_counterexample). The full difference is −5 in either order. The critical stress falls by 8(1−l) at B and rises by 8(1−l)/3 at A. No unique additive mechanical attribution follows.
* The equality between the B threshold difference and H − L does not extend to all friction pairs. At l = 1/2 and coefficients (1/2,1/2), the frozen threshold is 17 and the updated threshold is 14 kPa (equal_friction_thresholds). At 14 the updated shares (4.5,2.5) exhaust both caps. At 13 the updated second cap would only be 2, and the foot would also violate strict compression. Subtracting thresholds gives 3 kPa, less than the pressure gap of 4. The limiting constraints have changed.

## When can an update remove a successful split?

Theorem swap_preserves_iff distinguishes the yes/no decision from the value of U. For demand d > 0, first reserve a ≥ d and second reserve r, consider all nonnegative multipliers p,q and all forces 0 < x ≤ y. The following implication holds universally exactly when 2r ≤ d.

    exactSplit a r (p x) (q y) d  implies  exactSplit a r (p y) (q x) d

Here juxtaposition denotes multiplication. If the old second share v fits q x, keep the split. Otherwise p x ≥ d − r ≥ r ≥ v > q x, so p > q. The new sum of caps is no smaller. Use (d − q x, q x). Conversely, for 2r > d let v = min(r,d), x = d, y = 2v, p = (d − v)/d and q = 1/2. The old shares (d − v,v) fit exactly, while the new total capacity falls short by (2v − d)²/(2d). This converse uses unrestricted force pairs. It does not claim every such pair is attainable by the v19 hydraulic interpolation.

* For the original B, 2 × 3 < 7. Changing friction alone cannot destroy a frozen success under this pure exchange. This implication does not require the 8(1−l) threshold formula.
* An adverse update is possible even within the pressure family after a reserve change. At l = 1/2 and n = 16, set both receiver demands to 25 kN, preserving their sum. A has reserves (6,14) and B has (14,6). The frozen caps (1.75,5.5) allow both splits with U = 7.25. Updated B caps (2.75,3.5) give U = 6.25. See equal_demands_adverse_update.
* Holding the original budgets, a drop of common total stress from 26 to 20 kPa at l = 1/2 also destroys a frozen success (lower_stress_adverse_update). If the total normal reaction instead tracks the change in water force on each patch, the earlier compensated_cap theorem gives unchanged caps at fixed shear. Neither reaction law is inferred from basal heads.

## Signed transverse loads at the matched point

At l = 3/4, n = 23, the radii are (3,7) for A and (3.5,6) for B. The initial parallel components are zero. A positive signed transverse force wᵢ unloads the source base and loads receiver i. Normal forces and shear forces are in kN. Each base has area 2 m² and basal friction coefficient 1/2. loaded_eq is derived by changing total basal stress by F/2 kPa in headMargin. A force F added to a base increases its budget by F/2 kN. Opposite forces enter exactly once. Prescribing w in this way holds flank radii and pressures fixed. No dilation, stiffness, full moment balance or displacement compatibility is represented.

For loading on flank 2 alone, the effective basal resultants are (26 − w, 42, 58 + w) in A and (26 − w, 58, 42 + w) in B, ordered source first. Strict positivity of all these resultants for w ≥ 0 requires w < 26. The disks impose tighter bounds. The A reference admits magnitudes up to 7, B up to 6, including limiting membership. The shared range ends at 6. A failure of disk membership is an invalid input, separate from allocation failure. Positive basal resultants do not prove positive basal traction everywhere.

| Flank 2 direction, magnitude w ≥ 0 | Exact A witness | Inclusive A upper endpoint (kN) |
|---|---|---|
| Source unloaded | (3, 4 + w/2) | (2√181 − 8)/5 ≈ 3.781449619 |
| Source loaded | (3, 4 − w/2) | (2√181 + 8)/5 ≈ 6.981449619 |

The respective quadratics are 5w² + 16w ≤ 132 and 5w² − 16w ≤ 132. Both threshold witnesses lie on the disk. The second endpoint lies outside B's reference range. At 3.78 kN the adverse sign still permits coverage. At 3.79 it does not. At 4, changing only the disk accepts (3,4) and misses the increase in demand to 9. See transverse_unloading_iff, opposite_unloading_iff, transverse_boundary, opposite_boundary, rounding_counterexample and disk_only_false_positive.

For B, allow any signed pair w₁,w₂. With shares u,v the first disk requires u² + w₁² ≤ 49/4 and the second reserve gives v ≤ 3 + w₂/2. Hence 2u − w₁ ≤ 7√5/2 < 8. The missing force is at least 4 − 7√5/4 ≈ 0.086881 kN. This lower bound holds already in a relaxation. It is attained in the scalar model at w₁ = −7√5/10, w₂ = 0, u = 7√5/5, v = 3 with positive base resultants. See two_flank_B_no_split, residualB_bound and residualB_attained. The maximizing assignment does not establish an equilibrium of a physical slide.

## Other limitations

The pure self-weight equations for the illustrative inclination would imply 45 kN of downslope load per zone (gravity_only_incompatible). The specified demands require independent loading or support. The basal averages and flank traces need not form a single realizable hydraulic field. No seepage, geological parameter inference, probabilistic claim or slope stability conclusion follows from these proofs.
