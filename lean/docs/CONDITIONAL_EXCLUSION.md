# Which interface bounds can exclude coverage?

AI-assisted response to the review of PR #14 at 4809d5f. These are conditional
results for a scalar force model. No stress path, parameter value or stability
threshold is inferred for a real slope.

## Assumptions for the force interpretation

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

## Testing H5

The proposed receiver-only sensitivity model is F ≤ a + k F with F = t + q.
For k < 1 this is F ≤ a/(1−k). At unit source benefit, fixed k and independent
receivers, affine_reference_iff proves that cancellation survives after the
replacement a → a/(1−k). The original bound can fail in either direction.
With a = 4 and b = 6, k = 1/4 allows F = 5. With k = −1/4 even F = 4 fails.
At k = 1 only the sign of a matters for this inequality. For k > 1 the
inequality becomes a lower bound. Neither case uses this reduction.
The coefficient is illustrative. Geometry, changes in the source reaction
and projection of resistance require independent modelling.

## Exclusion when transverse force is unknown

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

## Finite step versus derivative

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
