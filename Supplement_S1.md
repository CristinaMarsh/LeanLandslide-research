# Online Resource 1. Proof and calculation index

LeanLandslide, revision 95fccfb41cecfed687f79c0e2dd05e4ec3fa540e

Repository at the reviewed revision
https://github.com/CristinaMarsh/LeanLandslide/tree/95fccfb41cecfed687f79c0e2dd05e4ec3fa540e

This record covers the algebra used in the Technical Note. All force quantities use kN. The bounds are independent, divisible and nonnegative. They remain fixed as the deficit varies. No theorem establishes the mechanical origin or empirical relevance of a cap.

## Crosswalk from the text to Lean

All names below have the namespace LeanLandslide. Names of definitions describe assumptions. Only theorems listed in the audit have an axiom report.

| Text | Source or status |
|---|---|
| Eq. (1) | effectiveNormalStress, shearCapacity and resistanceMargin are model definitions. Multiplying a uniform stress by patch area is the adopted force convention. USACE (2003), Appendix C, p. C-2, Eq. C-2 supplies the strength in the numerator. The interval model is additional. |
| Aggregate G | LocalGlobalMargins.lean defines aggregateMargin as a sum over Fin n. Concealment.lean proves aggregateMargin_split and aggregate_pass_iff. Separating one source gives G = m₀ + A. There is no general equality G = A − d for positive m₀. Nonnegative A is essential for G ≥ 0 iff d ≤ A with d = max(0, −m₀). |
| Eqs. (2) and (3), Fig. 2 | AllocationStructure.lean, IndependentAdmissible and independentAllocation_iff. The underlying proportional construction is bounded_sum_eq_iff in ThreeBlockTransfer.lean. |
| Eq. (4) | ThreeBlockTransfer.lean, star_split and starFeasible_iff. StarFeasible uses a covering inequality. Restricting to exact coverage selects a subset with the same nonemptiness test. |
| Eqs. (5) and (6), Fig. 3 | Concealment.lean proves aggregate_concealment_iff, concealment_partition, concealment_width and aggregate_exact_for_all_iff. Exact allocation assumes nonnegative receiver reserves and caps. The source margin may have either sign. The interval partition and width identities have weaker hypotheses. |
| Eq. (7), Fig. S1 | MismatchGeometry.lean, usableReserve_equalTotal, poolingGap_equalTotal, independentAllocation_equalTotal_iff, twoPath_usable, twoPath_feasible_iff and twoPath_feasible_linear. A finite index set and equal totals are hypotheses where required. Fig. S1d follows by hand from two excluded triangles. Areas are coordinate dependent. |
| Eqs. (8) and (9), Fig. 4 | AllocationStructure.lean, path_capacity_gain, path_capacity_loss, path_joint_change and path_joint_gain_not_additive. The loss is used with a reduction no larger than the cap. |
| Eq. (10), Fig. 5 and Table 2 | GroundwaterHead.lean and HeadHeterogeneity.lean, headMargin_affine, headMargin_sum_change, headMargin_sum_equal_of_uniform_sensitivity, groundwater_permutation_counterexample and groundwater_permutation_pressure_domain. The interval endpoints in the table discussion are computed from Corollary 1. |
| Eqs. (11) to (13) | remaining_shear_iff checks projection inside the disk. reference_allocation_iff checks the change of variables. uncertain_disk_exclusion uses uniform upper bounds. The contact law and the choice of bounds require mechanical justification. |
| Table 1 and S4.2 | yaw_split_reuses applies the forward implication of independentAllocation_iff to the same two shares. yaw_split_iff supplies the replacement criterion. The two-reaction assumption excludes a net basal torque. |
| Interpretation | The network cut argument is explanatory. The proof does not implement a general flow solver. No area, constitutive law, contact mechanism, hydraulic field, unit system or site stability is certified. |

## Scope of Corollary 1

Only the source may have a negative margin. If its margin is positive, d = 0, the zero allocation works and G = A + m₀ > A − d. The aggregate pass equivalence still holds. For fixed receiver data the agreement statement quantifies over all d ≥ 0. Agreement at one d does not imply aᵢ ≤ Cᵢ for every i.

The two-deficit calculation in Section 3.2 is a hand counterexample to dropping a hypothesis. With margins (−2, −1, 4) kN in source-first order, the signed shortcut gives a bound of 3 kN for d = 2 kN. No q₁ lies between 0 and −1 kN. This says nothing about feasible flows in an alternative network with multiple deficit nodes. The script also checks the arithmetic.

## Checks

The archived source audit checked 185 declarations. The reported dependencies are propext, Classical.choice and Quot.sound. These are logical dependencies, not physical hypotheses. A named-list audit does not establish that every informal statement is formalized.

- https://github.com/CristinaMarsh/LeanLandslide/actions/runs/50959422532


For the complete private checkout at this revision, use Lean 4.19.0 with its committed Mathlib manifest and run the following from the repository root.

    lake exe cache get
    lake build
    lake env lean docs/Audit.lean
    python -m unittest discover -s scripts -v
    python scripts/casebook.py --check

The bundled lean directory contains the Lean modules, audit, tests and casebook. The repository tests compare direct integer feasibility to the casebook on 3,125 tuples. Separately, running python check_examples.py in the manuscript directory uses only the Python standard library. The script checks the displayed values, including the polygon areas and groundwater table. Its second loop examines 7,500 tuples with four bounds in 0 through 4 and the signed source margin in −9 through 2. For each tuple it enumerates reachable totals directly, compares the aggregate and pooled tests against reachability and checks disjointness of the two intervals. These finite checks are not part of the 185 declarations.

## Reading the groundwater example

The prescribed initial demands are independent of the normal stress. With k = 10 kN/m the receiver and source margins are (18, 12, 10) − 10 times the vector of head rises in metres. After the changes both cases have A = 20, B = 10, P = 10 and d = 7 kN. Here the letters A and B in the equations always refer to totals, while “case A” and “case B” label the scenarios.

| Case | U | Pairing interval | Capacity interval | Length A − U | Result for 7 kN |
|---|---:|---|---|---:|---|
| A | 10 | empty | (10, 20] | 10 | exact split (3, 4) |
| B | 6 | (6, 10] | (10, 20] | 14 | infeasible |

The lower endpoint U is feasible. At d = P, total capacity still suffices. At d = A the aggregate margin vanishes when the source has a deficit. If U = P = A, both intervals are empty.


## Auxiliary yaw calculation




The conditional yaw example uses yaw_split_reuses, yaw_split_iff and symmetric_yaw_counterexample.
With positive equal moment arms and no other residual yaw moment, an exact 7 kN split requires 3.5 kN on each path. The first cap is 3 kN. The scalar split (3,4) therefore fails the added constraint. The prescribed sensitivity curve is a separate stress test. Varying the second arm from 2.9 to 3 to 3.1 at first arm 4 changes the ceiling for nonnegative k from 40/897 to zero to infeasibility even at zero. See caseA_yaw_shorter, caseA_yaw_hydraulic_iff and caseA_yaw_longer. No full equilibrium calculation was performed.


## Interface extension and current audit

| Manuscript | Verification and modelling scope |
|---|---|
| Eq. (11) | The Coulomb radius is a model assumption. The forward projection follows from remaining_shear_iff. Its use as a physical bound requires the geometric and stress assumptions below. |
| Eq. (12) | reference_allocation_iff and reference_disk_concealment_iff. The paper uses τ for the parallel force called t in Lean. The bare receiver budget is a in Lean and the paper's B_i* is the total projected bound called b in the reference-state theorem. Fig. 4 uses t for a capacity increment only. |
| Eq. (13) | uncertain_disk_exclusion and relaxed_disk_sharp. A negative score excludes coverage only if the specified bounds hold for all candidates. coupled_total_only shows why a valid aggregate upper bound can also arise in other ways. |
| Sensitivity | compensated_cap, forwardCap_loss_eq_iff, linear_shortcut_gap, finite_gap_identity. The asymptotic expansion is by hand. |
| H5 | affine_reference_iff and affine_uncorrected_errors concern a separate test of the modelling assumptions. The paper does not assign a feedback coefficient to a real slide. |

Figure 1 has no measured contact data. Fig. 2 shows the two definitions and the theorem directly. The workflow is the lower panel of Fig. 2. In Fig. 1c the shares act upslope on the source. Opposite actions on the receivers are omitted. Figure 3 uses case B of Table 2. Figure 4 uses abstract nonnegative inputs. Figure 6 illustrates magnitude_false_rejection. In Fig. 5 and Table 2 basal effective stresses are 21, 29 and 13 kPa in A and 29, 21 and 13 kPa in B. Neither control specifies flank pressure, normal force or transverse preload. The prescribed caps are not measurements or evaluations of Eq. (11). Markers in Fig. 5a are separated horizontally within each zone for legibility. The diagonal in Fig. 5b intersects the box along the thick segment. Its analogue in Fig. 5c misses the box. Negative receiver margins cannot be used as inputs to Corollary 1.

Run python check_interface.py for 31,066 one-receiver affine checks, 1,207 exact finite-error checks on integer radii with integer projections, and separate rounded comparisons. These checks complement the formal statements. They do not estimate site-specific probabilities.

## Which interface bounds can exclude coverage?

These are conditional
results for a scalar force model. No stress path, parameter value or stability
threshold is inferred for a real slope.

### Assumptions for the force interpretation

* H1. All components are forces resolved along the same unit direction tangent
  to each applicable interface. The two shear components are orthogonal.
  A positive total transfer F_i relieves the source and charges receiver i.
* H2. Use a closed, effectively compressed, sticking reference contact with
  nonnegative Coulomb radius T_i. Check t_i² + w_i² ≤ T_i² and t_i ≤ a_i.
  The boundary is a limiting force calculation. Do not infer a slip history.
* H3. For the exact disk calculation, prescribed normal force, pressure,
  area, strength and transverse shear w_i stay fixed during the trial increment.
* H4. Use one potential deficit, nonnegative referenced receiver budgets and
  divisible independent increments. The exact test for these intervals does
  not impose full force, moment or displacement compatibility.
* H5. In the unmodified model, basal budgets are fixed during transfer.
  Account for all existing normal loads, including projections of transverse
  flank reactions, in the basal balances. An increment tangent to both bases
  with no induced normal redistribution is one sufficient idealization.
  A change in effective basal force requires a new calculation. Inspect the
  vertical component on steep flanks explicitly.

Here m and a_i are signed budgets before charging the parallel reaction.
They do not describe a separate equilibrium state. Under H1 to H5 the exact
coverage score m + Σ min(a_i, sqrt(T_i² − w_i²)) contains no parallel preload
t_i. The result is conditional on admissibility. Missing t_i can prevent
checking that condition. It does not eliminate w_i or compare physical states
after changes in loading. A water head alone supplies neither preload.

### Testing H5

The proposed receiver-only sensitivity model is F ≤ a + k F with F = t + q.
For k < 1 this is F ≤ a/(1−k). At unit source benefit, fixed k and independent
receivers, affine_reference_iff proves that cancellation survives after the
replacement a → a/(1−k). The original bound can fail in either direction.
With a = 4 and b = 6, k = 1/4 allows F = 5. With k = −1/4 even F = 4 fails.
At k = 1 only the sign of a matters for this inequality. For k > 1 the
inequality becomes a lower bound. Neither case uses this reduction.
The coefficient is illustrative. Geometry, changes in the source reaction
and projection of resistance require independent modelling.

### Exclusion when transverse force is unknown

Suppose every candidate x obeys m(x) ≤ M, F_i(x) ≤ a_i(x) ≤ A_i,
0 ≤ T_i(x) ≤ R_i and F_i(x)² + w_i(x)² ≤ T_i(x)². Then

    M + Σ min(A_i, R_i) < 0

excludes coverage even for coupled candidates. Equality does not exclude.
These are bounds on total forces. In incremental coordinates subtract the
reference force consistently on both sides. The disk with unrestricted w
attains the component R at T = R, w = 0. This is a relaxation, not a measured
or assumed transverse state. No positive verdict follows, and an arbitrary
reference radius is not necessarily a uniform R. If w affects basal loading,
bound m and a over that variation as well. With no justified upper bounds,
report insufficient information.

Separate component bounds are sufficient for this argument. A bound on the
sum alone can suffice, e.g. F₁+F₂ ≤ 8 implies F₁+F₂ ≤ 10 even though (6,0)
violates the individual limits (5,5). A supremum need not be attained. Avoid
assuming that separate maxima are simultaneously realizable.

Subtracting the magnitude of the existing force gives 13 − 5 = 8 for
T = 13, t = 0, w = 5 kN. The projected allowance is 12. An increment of
10 lies strictly inside the disk. An underestimated cap can falsely reject.

### Finite step versus derivative

Write f_j = sqrt(T_j² − w²), Δ = T₀ − T₁ and G = f₀ − f₁ − Δ.
For T₀ > T₁ > 0 and |w| ≤ T₁ the exact identity in finite_gap_identity gives

    G/Δ = w² [1/(T₀+f₀) + 1/(T₁+f₁)] / (f₀+f₁).

At fixed positive radii the leading term as w → 0 is w²/(2 T₀ T₁)
by continuity. This limit is a hand derivation. The finite-step ratio depends
on both radii. The differential excess 1/sqrt(1−(w/T)²) − 1 is a different
quantity. For (T₀,T₁,w) = (13,12.5,12), the finite excess is 200% and the
initial differential excess is 160%. For (13,12,5) they are about 9.13%
and 8.33%. These are illustrations, not field frequencies.

The contact analogy follows [Itasca FLAC3D 7.0, interface formulation,
eqs. (2) and (3)](https://docs.itascasoftware.com/flac3d700/flac3d/docproject/source/theory/interfaces/formulation.html).
The constitutive update itself is outside the Lean proofs.

## Companion files

ESM_1.pdf reproduces the exact declaration and proof of aggregate_concealment_iff and the equal-total diagram. In the accompanying source bundle, run lake build LeanLandslide, lake env lean ../Inspect.lean and lake env lean docs/Audit.lean from lean/ after installing the pinned toolchain and fetching dependencies. Inspect.lean only requests information about existing declarations. Prior audit results refer to the pinned Lean source. Check branch CI separately for any subsequent runs.

The sign-linked example on page S4 is a hand calculation beyond affine_reference_iff. No value of its coefficient is inferred from Fig. 1.

## Pressure-dependent comparison

See Fig. S3 and the bundled lean/docs/FLANK_PERMUTATION.md. Pages S5 to S7 specify the pressure model and its limits. The proof revision includes the exact arithmetic checker.

## Exchange of contact limits

The equal-capacity interval, gravity-only incompatibility, order example and exchange implication are in LeanLandslide/CapExchange.lean, namespace LeanLandslide.FlankPermutation. The corresponding declarations are equal_cap_reversal_iff, gravity_only_incompatible, order_counterexample and swap_preserves_iff. The comparison in S7 varies the inputs in two different orders. Intermediate combinations are counterfactual. The full audit includes research outside this article. Run python scripts/check_exchange_unloading.py in lean/ to reproduce a separate rational grid.


## Method in Table 1 and Section S9

AllocationStructure.lean defines IndependentAdmissible with exact equality. ThreeBlockTransfer.lean defines StarFeasible using at least the deficit and proves star_split with an exact witness under the bound. Section S9 gives a separate hand derivation by scaling. The counterexample in InterfaceBounds.lean is symmetric_yaw_counterexample. The replacement test follows from yaw_split_iff and caseA_yaw_iff. The captions and Table 1 assume all other relevant moments cancel. The checks in check_article.py are finite arithmetic comparisons. Section S9 reads the definitions and theorem excerpts from the same Lean sources shipped here.
