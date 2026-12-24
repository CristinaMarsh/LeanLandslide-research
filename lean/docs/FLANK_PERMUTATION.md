# Can a head exchange change the allocation decision under Eq. (11)?

Proof source [FlankPermutation.lean](../LeanLandslide/FlankPermutation.lean), namespace LeanLandslide.FlankPermutation. Revision f7ce1a7d780f4deff505627e8253572553f7d31b. This is a synthetic comparison of two potential configurations. No field calibration or stability assessment is intended.

## What must be supplied in addition to the basal heads

* Each base has area 2 m², cohesion 5 kPa, total normal stress 30 kPa, friction coefficient 1/2 and initial pressure head zero. Demand is (22,28,30) kN in receiver 1, receiver 2, source order. The two head increments in the receivers are (0.9,0.1) m for A and (0.1,0.9) m for B. The source increment is 1.7 m in both. With water unit weight 10 kN/m³, the budgets are (9,11,−7) and (17,3,−7) kN. Each comparison therefore keeps G = 13 kN and d = 7 kN.
* A confined rectangular flank patch has lengths 1 m along slope and 1 m along the basal normal. The patch may be part of a deeper contact. Its top is not a specified free surface. At a given station the local base is the elevation datum. A point at distance r along the basal normal has elevation 0.8r relative to the foot. The profile repeats along slope. Fig. 1 illustrates the axes only.
* Use η = 1.7λ + (1−λ)h metres at the foot with 0 ≤ λ ≤ 1 and h the receiver increment. This is imposed interpolation of local pressure heads at equal reference elevation. It is neither a seepage solution nor an average of total heads taken at different elevations. Basal inputs are representative values, not simultaneous boundary values at the contact. The pressure trace p(r) = 10(η−0.8r) kPa is affine. The mean equals the average of the two endpoint pressures by integration over the rectangle. Lean uses the midpoint definition and proves the symmetric-pair identity. The integration is by hand.
* Impose equal, uniform total normal stresses s on both flanks, constant across A and B. With unit areas and opposed collinear resultants the two lateral forces on the source cancel. Reactions elsewhere are unspecified. Treat s as an input, not a lateral earth-pressure law. For general area use N = s Sᶠ, not s as a force. A change in total normal reaction equal to area times the change in mean pore pressure would cancel the change in effective force.
* A closed, sticking reference has zero parallel and transverse shear. Hold the normal and transverse components fixed during a trial, with no induced change in basal loading. Parallel transfers are tangential to both bases. Use zero flank cohesion and path-specific friction (1/4,1/2). For nonnegative local effective stress and constant friction, integrating local traction bounds and applying the triangle inequality justifies a resultant upper bound. Mobilization everywhere, rotational balance, stiffness and drainage are not proved. Other active paths would require new bounds. A failed upper-bound test can exclude coverage only for configurations satisfying these bounds. A pass is only scalar feasibility.

## Domain and arithmetic

Lean uses l for λ and n for the numerical stress s in kPa, distinct from the basal normal in Fig. 1. In the code the unit area converts s numerically to kN. For λ ≤ 1 the smallest pressure occurs at h = 0.1 and r = 1, the largest at h = 0.9 and r = 0. Requiring p ≥ 0 and s − p > 0 at all points gives λ ≥ 7/16 and s > 9 + 8λ. The first endpoint permits zero pressure. At λ = 1/2 and s = 13 kPa, mean effective stresses are positive but one edge has zero effective compression. No extrapolation or clipping is justified there. Negative water pressure is excluded by choice, not as a universal prohibition on suction.

The two means for h = 0.9 and 0.1 are H = 5 + 8λ and L = 16λ − 3 kPa, respectively. H and L here denote pressures only. Equation (11) reduces to C = μ Sᶠ(s − mean p) because w = τ = 0 and T ≥ 0. Thus the cap pairs are ((s−H)/4,(s−L)/2) and ((s−L)/4,(s−H)/2) kN. They bound separate shares. A split is tested against both caps and both reserves, with nonnegative shares summing exactly to 7.

For A, summing the two caps gives a necessary inequality 3s ≥ 27 + 40λ. The witness (1 + 4λ/3, 6 − 4λ/3) fits the reserves and attains both caps at equality. For B the second reserve limits its share to 3. Path 1 must carry at least 4, so s ≥ 13 + 16λ. At equality the second cap is 4 + 4λ and (4,3) works. Increasing s preserves either witness. The A-only interval is closed on the left and open on the right. B alone is impossible under these fixed assignments. Neither statement includes yaw equilibrium.

| Setting (λ, s in kPa) | A caps (kN) | B caps (kN) | A usable | B usable | Scalar result |
|---|---|---|---:|---:|---|
| Fixed control | 3, 7 | 3, 7 | 10 | 6 | A only |
| 3/4, 23 matched | 3, 7 | 3.5, 6 | 10 | 6.5 | A only |
| 1/2, 18 forward | 2.25, 6.5 | 3.25, 4.5 | 8.75 | 6.25 | A only |
| 1/2, 15 | 1.5, 5 | 2.5, 3 | 6.5 | 5.5 | Neither |
| 1/2, 21 | 3, 8 | 4, 6 | 11 | 7 | Both |
| 3/4, 18 | 1.75, 4.5 | 2.25, 3.5 | 6.25 | 5.25 | Neither |
| 1/2, 18 with equal friction 3/8 | 3.375, 4.875 | 4.875, 3.375 | 8.25 | 7.875 | Both |
| 1/2, 16 with exchanged friction | 3.5, 2.75 | 5.5, 1.75 | 6.25 | 7.25 | B only |

The matched pair solves two imposed equations for two unknowns. It supplies no independent evidence for either parameter. At the forward point a split (2,5) also balances yaw for arms in ratio 5 to 2 if the remaining moments cancel. Equal arms would demand 3.5 on the first path and fail. Do not read the equal arms in Fig. 1 as a realization of the scalar witness.

## Verification

The audit checks 21 new declarations. The module uses the existing headMargin, patchRadius, forwardCap and YawSplit definitions. Its exactSplit predicate explicitly enforces both receiver and path bounds. The direct proof need not assume the general allocation corollary. The theorem names and statements are in the source. Check the pinned job at https://github.com/CristinaMarsh/LeanLandslide/actions/runs/50724684912/job/156524684814 .

Run python scripts/check_flank_permutation.py on the manuscript branch. This independent rational calculation uses endpoint averaging and intersection of the share intervals. Of 8,859 parameter pairs, 6,081 are excluded, 629 fail both, 965 pass only A and 1,184 pass both. These counts do not estimate frequencies or robustness. The grid includes points exactly on and just to either side of each threshold. The formal theorems quantify over real inputs in their stated domain.
