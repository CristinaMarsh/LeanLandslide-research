# Hydraulic head and the remaining interface force

AI-assisted research note. This is a conditional model for a landslide flank.
No field data, hydraulic simulation, stability calculation or design threshold is supplied.

See [conditional exclusion](CONDITIONAL_EXCLUSION.md) for H1 to H5, the role of basal loading, and the unknown transverse force case.

## What the cap represents

Consider a closed, compressed, unbonded flank patch between two zones
of a potential landslide. For a residual loading interpretation, take the
reference contact to be sticking. Bulk motion alone does not specify relative
slip. Treat equality as a limiting force state. The disk does not determine
slip velocity, unloading or a post-yield response. The transfer direction must be tangent to this patch. Choose its
sign so that a positive increment opposes the source deficit. The neighbouring
compartment takes the equal and opposite increment. Use a common tangential direction.
For bare margins m and a_i that omit interface forces, a signed initial
reaction t_i resisting the source gives reference margins

    m_ref = m + sum_i t_i,    a_ref,i = a_i - t_i.

Use d_ref = max(0, -m_ref). Require every a_ref,i ≥ 0. If margins already
include these reactions, do not apply the adjustment again. With t_i = 0
this reduces to the original convention. Account for transverse components
in a separate equilibrium calculation. A projected force on an inclined patch with a normal
component needs a different model.

Use m, kN and kPa. Let S > 0 be fixed area, N total compressive normal force,
c ≥ 0 interface cohesion, mu = tan(delta) ≥ 0 and gamma > 0 water unit weight.
With negligible velocity head, local pressure p = gamma (H - e) uses hydraulic
head and elevation at a common datum. Use a uniform pressure or a patch
area mean for the resultant, fixed material and N - S p > 0 at each state.
For a heterogeneous field, check pointwise compression separately. With
constant material and direction, integrating local bounds and using the
triangle inequality gives an upper bound on the resultant. Attainment can
fail. A positive mean effective stress does not prove local closure. No suction law is assumed.
The Coulomb force radius T = c S + mu (N - S p) follows the form of
[Itasca, FLAC3D 7, Interface formulation, eq. 2](https://docs.itascasoftware.com/flac3d700/flac3d/docproject/source/theory/interfaces/formulation.html).
This is a patch idealization. Neither the head at a flank nor the normal
reaction follows from the mean of neighbouring basal heads. FLAC3D's
sliding update and possible dilation (eq. 3) are outside this calculation.

During each trial increment hold N, p, S and the transverse tangential
component w fixed. Add q to the signed reference force t. The independent
test excludes rotation, dilation and load-dependent contact reactions.
First require t² + w² ≤ T². A forward increment q ≥ 0 is possible within
the disk exactly when q ≤ C = sqrt(T² - w²) - t. A negative t can permit
a larger increment than the radius because the force first unloads.
Lean's real square root is total. Its value cannot certify an admissible state.
Check compression, nonnegative radius and disk membership before evaluating C.

## Head change

For two states at fixed elevation the radius loss is
L = T0 - T1 = mu [S gamma (H1 - H0) - (N1 - N0)].
With mu > 0 the radius falls precisely when the pressure force increment
exceeds the increase in total compression. Holding total N fixed is one
conditional scenario. A lateral stress path requires independent justification.
At unchanged effective compression, N1 - N0 = S gamma (H1 - H0), so both
radius and allowance are unchanged for fixed t and w. With partial
compensation there is still a loss. At fixed N the target q requires

    S mu gamma (H1 - H0) ≤ T0 - sqrt((t + q)² + w²).

This follows by substituting the loss in target_budget_iff, subject to
the final reference check. For t < 0 check the starting point separately.
For T0 ≥ T1 ≥ 0 and final reference membership the forward loss is at least L,
strictly larger for w ≠ 0 and L > 0. Equality holds iff w = 0 or L = 0. The bound is finite and includes a final
disk tangent to the line of increments. No derivative is needed.

## Constructed tests

* S = 1, c = 0, mu = 0.5, gamma = 10, e = 0. Raising H from 0 to 1
  while increasing N from 20 to 32 raises T from 10 to 11. This is a
  prescribed pair of states, not a law for normal reaction.
* At fixed N = 26 a rise of 0.1 lowers T from 13 to 12.5. With t = 0 and
  w = 12 the forward cap falls from 5 to 3.5. Subtracting 0.5 directly from
  5 gives 4.5. For reserves (9,11), first cap 3 and deficit 7, that shortcut
  accepts an impossible allocation in this model. The starting ratio
  |w|/T = 12/13 was chosen near the limit. The derivative of the projected
  half-width with respect to T is 1/sqrt(1-(w/T)²) for T > |w|. This hand
  calculation gives 2.6 initially, distinct from the finite loss ratio of 3.
  The construction does not estimate field sensitivity. It is separate from A.
* At T = 4, t = 4 and w = 3 even q = 0 fails. Clipping the allowance to zero
  would accept it. Trigger a new contact or redistribution analysis instead.
* Separately, the prescribed clipped sensitivities of case A admit k ≤ 15/11
  under independent paths for k ≥ 0. Requiring zero net yaw with arms 4 and 3
  fixes the reactions at 3 and 4, saturating path one at k = 0. Only k = 0
  remains for these arms. For arms (4, 2.9) the upper k is 40/897, whereas
  (4, 3.1) fails even at zero and for all positive k. Here k is a sensitivity
  coefficient in force per length, not head or permeability.

## Scope of verification

diskAllocation_iff connects independent disks to the finite reserve test for
nonnegative reserves and deficit. All disks must contain the reference state.
The theorem uses squared radii. Their physical nonnegativity is a modelling
condition. Exactness applies only to divisible transfers with fixed, independent
constraints. Where every real configuration obeys these upper bounds, failure
of the bound excludes coverage. Passing does not prove compatibility, full
force and moment equilibrium, a realizable loading history or slope stability.
If pressure changes basal reserves, the source deficit, contact state or
preload, recompute the affected inputs. Do not infer a slope response from an
isolated interface response. A prescribed common normal force leaves the
two incremental disks separable. If reactions adjust with the unknown
allocation, a coupled analysis may be required. A refutation then needs
bounds valid for all relevant configurations.

Run `lake build` and `lake env lean docs/Audit.lean` with the repository pin.
The theorem statements and audit list are authoritative for formal scope.

## A hydraulic threshold for the constructed example

The theorem hydraulic_endpoints_iff checks the reference and target together.
It keeps the larger of their two tangential norms. This prevents an unloading
target from masking an already inadmissible starting force. The algebra also
covers signed q. Use q ≥ 0 for forward transfer.

In two_path_head_threshold, h is the head at elevation zero relative to the
initial zero head. Consider 0 ≤ h ≤ 1/5 m. Only the second interface changes.
Its radius is 13 - 5h. Covering 7 with at most 3 on path one requires at
least 4 on path two. The minimum radius is therefore sqrt(4² + 12²).
The exact upper head is (13 - sqrt(160))/5 m. Equality is included.
At h = 1/5 m the preloaded reference just fits, with no forward allowance.
For 0.2 < h < 2.6 m the initial shear lies outside the disk despite
positive effective compression. At h = 2.6 m compression vanishes.
The Lean equivalence extends algebraically to negative h. This does not model
suction. The threshold concerns the constructed allocation only.

## Reference-state audit

[ReferenceState.lean](../LeanLandslide/ReferenceState.lean) records the
follow-up to the AI-assisted review of dc0a5d6. Let b_i = sqrt(T_i²-w_i²).
With admissible preloads, the absolute bounds a_i and b_i are both shifted
by t_i. The usable increment U_ref = sum min(a_i,b_i) - sum t_i.
Thus the exact coverage test becomes m + sum min(a_i,b_i) ≥ 0.
The aggregate remains m + sum a_i. Concealment requires the latter to be
nonnegative and the former strictly negative. These formulas compare
consistent descriptions of the same force limits. They do not allow
changing a physical preload while ignoring changes in N, w or basal strength.

For example m = -5, a = 9, b = 5 and t = 2 give reference deficit 3,
reserve 7 and cap 3. Retaining deficit 5 while reducing the cap to 3
would reject a feasible allocation. At t² + w² = T² the geometric
allowance is |t| - t, zero for t ≥ 0. For t < 0 the increment begins
by unloading. This algebra cannot establish a subsequent motion.

For the constructed second path, let n be the numerical increment in total
normal force (kN), h the head increment (m), with S = 1 m² and gamma =
10 kN/m³. Then T = 13 - (10h - n)/2 in kN. Within 10h - n ≤ 2,
coverage holds iff 10h - n ≤ 2(13 - sqrt(160)). Only n = 0 recovers
the quoted fixed-total-force calculation as a function of h. If n = 10h
the allowance stays at 5. No lateral reaction law is inferred.

## What requires near-limit parameters?

The magnitude in the 12/13 example is deliberately large. The possibility
of a wrong decision is more general. For any strict radius drop and nonzero
fixed w with final membership, the interval

    C_final < q < C_initial - (T_initial - T_final)

contains a positive target. The linear estimate admits that target with
slack even though it lies outside the final disk (linear_shortcut_gap).
This need not change a system decision if the receiver or another path
limits the allocation. In moderate_preload_gap take T_initial = 13,
T_final = 12, t = 0 and w = 5 kN. The initial allowance is 12 and the
shortcut gives 11. The exact final allowance is sqrt(119), about 10.909.
At q = 10.95 kN, the squared norm exceeds the squared radius by 361/400
kN². The load must be close to the decision boundary in this example.
No frequency of such decisions in the field is inferred.

## Suggested text for the Technical Note

The allocation example uses prescribed connection limits and zero initial
parallel reactions. One possible upper bound follows from a closed flank
contact in compression. Resolve the shear resultant into components t_i
along the direction of transfer and w_i perpendicular to it in the contact
plane. For a sticking reference state inside a Coulomb disk of radius T_i,
the available increment at fixed w_i is sqrt(T_i² - w_i²) - t_i. An initial
reaction supporting the source increases its signed margin by t_i and
reduces the corresponding receiver margin by the same amount. With these
adjustments, Corollary 1 applies to the remaining force intervals. An
increase in pore pressure reduces the radius only to the extent that the
increase in hydraulic force exceeds the change in total compression, for
positive friction. The flank reaction is not determined by the basal head
data. Failure of the allocation test excludes coverage when the assumed
bounds apply to every candidate reaction. A pass alone cannot establish
equilibrium or compatible deformation.
