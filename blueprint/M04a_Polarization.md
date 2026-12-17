# M04a — Polarization: (16) and (21) from the first-order approximation (14)–(15)

> **Quality pass (December 2026, `blueprint/QUALITY_PASS.md`).** `tendsto_log_pow_div_sqrt_natCast`
> (§3.14) and RiemannSum's `tendsto_log_pow_div_sqrt` were merged into
> `CS.tendsto_log_pow_div_sqrt` (`Asymptotics.lean`). `exists_pos_forall_le_of_isCompact`
> (`Local.lean`) is Mathlib's `IsCompact.exists_forall_le'`, and `hasDerivAt_fst`
> (`Partial.lean`) is Tau Ceti's `hasDerivAt_slice_left`.

**Paper pages:** pp. 10–12 (Section 2: (14), (15), the polarization `Q(z, w)`, (16), (17), (18),
(19)–(21)).

**Files:** `CountingStatistics/Polarization/Partial.lean`, `Polarization/Symmetry.lean`,
`Polarization/Local.lean`, `CountingStatistics/Polarization.lean` (≈ 1010 lines in all).

**Status:** the scaffold is already the implementation: every declaration below is **proved**
(no `sorry`), the four files build with **no warning**, and
`#print axioms CS.norm_diag_sub_le` / `CS.norm_sq_sub_modelKernel_le` give only
`[propext, Classical.choice, Quot.sound]`. The two pinned statements are verbatim (checked by a
script against README §4). This document records the mathematics and the Lean route for the
referees.

**Depends on.**
- M00 `Defs.lean`: `qLap`, `polB0`, `polB1`, `firstOrderKernel`, `BulkPotential` (only the field
  `qLap_pos`), `KernelEstimates` (only the field `firstOrder`, i.e. (14)–(15) with a polarization
  `Q₂`).
- M00 `GaussEnergy.lean`: `modelKernel`.
- Mathlib only (no Tau Ceti; alternatives in Tau Ceti are listed in §7).

**Provides.**
- `CS.norm_diag_sub_le` (pinned): used by M06 (`Bulk.lean`, §5.5 of README: `F_n(f-g) ≤ 2Cn‖f-g‖`)
  and available to M04 (Lemma 5.2 uses `K_n(w,w) ≥ cn` on `K`).
- `CS.norm_sq_sub_modelKernel_le` (pinned): used by M04 (`Reduction.lean`, Lemma 5.3).
- Auxiliary, public and reusable: `CS.PolarizationBounds`, `CS.exists_polarizationBounds` (all the
  uniform local bounds of a polarization), `CS.polB0_antiDiag_eq_qLap` (`B₀(w, w̄) = ΔQ(w)`),
  `CS.polarization_conj_symm` (Hermitian symmetry), `CS.amp_mul_exp_le` (Gaussian decay of
  `𝒦¹_n` near the diagonal: `|𝒦¹_n(z,w)| ≤ C n e^{-(a₀/2) n |z-w|²}`).

## 1. Overview

The paper quotes four facts about the correlation kernel near the bulk diagonal: the first-order
approximation (14)–(15) [Berman, AHM Thm 2.3], the diagonal asymptotics (16) [33], the bound (18),
and the Berezin asymptotics (21) ("a slightly more refined version of (7.5) in [9]"). Following
the design (README §1), only (14)–(15) (and (17)) are hypotheses; this module **derives** (16) on
compact sets and the corrected (21) from (14)–(15):

1. `B₀(w, w̄) = ΔQ(w)` (quarter Laplacian), from the chain rule for `Q(z) = Q₂(z, z̄)`.
2. `B₀(z, w̄) = ΔQ(w) + O(|z - w|)` and `B₁(z, w̄) = O(1)` near the diagonal, uniformly for `w` in a
   compact `L` (analyticity of `B₀`, `log B₀` and compactness).
3. `Re (Q₂(z, w̄) - Q(z)/2 - Q(w)/2) = -ΔQ(w)|z - w|²/2 + O(|z - w|³)` uniformly.
4. (16): at `z = w` the exponent of (15) vanishes, so `𝒦¹_n(w,w) = nΔQ(w) + B₁(w, w̄)`.
5. (21): `|𝒦¹_n(z,w)|² = |nB₀ + B₁|² e^{2n Re(…)}` and steps 2–3 give
   `|𝒦¹_n|² = (1 + O(|z-w| + n|z-w|³ + 1/n)) n² ΔQ(w)² e^{-nΔQ(w)|z-w|²}`; then
   `||K_n|² - |𝒦¹_n|²| ≤ |K_n - 𝒦¹_n| (2|𝒦¹_n| + |K_n - 𝒦¹_n|) = O(e^{-cn|z-w|²}) + O(n⁻²)`.

**Differences from the paper (NOTEBOOK candidates in §5).**
- (16), (21) are derived, not quoted; (21) gets the relative error `O(|z - w|)` that the printed
  second line drops (N-12) and, in the `|K_n|²` normalisation, the additive errors
  `C e^{-cn|z-w|²} + C/n²` (the cross term `2 Re 𝒦¹ conj(K - 𝒦¹)`).
- **Route for step 3 (simplification).** Instead of a second-order Taylor expansion of
  `Q₂(w + h, w̄ + k)` with a uniform third-order remainder and the reality relations of its
  coefficients, we prove the **Hermitian symmetry** `Q₂(z, w̄) = conj Q₂(w, z̄)` (identity theorem
  across the totally real plane `{(z, z̄)}`), which turns the exponent into an exact mixed second
  difference:
  `Re Q₂(z, w̄) - Q(z)/2 - Q(w)/2 = -½ [Q₂(z, z̄) - Q₂(z, w̄) - Q₂(w, z̄) + Q₂(w, w̄)]`,
  and the mixed difference is `|z-w|² B₀(w, w̄) + O(|z-w|³)` by two one-variable mean value
  inequalities. Only first derivatives of `B₀` are bounded; no Taylor polynomial is needed.

## 2. Setting and notation

`F : ℂ × ℂ → ℂ` is a section variable in `Partial.lean` and `Symmetry.lean`. `ℂ × ℂ` carries the
sup norm, so `closedBall (z₀, w₀) ρ = closedBall z₀ ρ ×ˢ closedBall w₀ ρ` (`closedBall_prod_same`,
`ball_prod_same`) and `dist (a, b) (c, d) = max (dist a c) (dist b d)` (`Prod.dist_eq`).

`polB0 F z w = deriv (fun w' => deriv (fun z' => F (z', w')) z) w` (`= ∂_w ∂_z F`, inner derivative
in `z`) and `polB1 F z w = deriv (fun w' => deriv (fun z' => log (polB0 F z' w')) z) w / 2`; note
that **definitionally** `polB1 F z w = polB0 (fun q => log (polB0 F q.1 q.2)) z w / 2`, which is
how `polB1` is handled (§3.3).

`qLap Q z = Δ Q z / 4` with Mathlib's standard Laplacian (`open scoped Laplacian`), i.e. the
paper's `ΔQ = ∂∂̄Q`. `antiDiag : ℂ →L[ℝ] ℂ × ℂ`, `antiDiag z = (z, z̄)`.

From `hE.firstOrder L hL hLU` we get `ε > 0`, an open `V ⊆ ℂ × ℂ`, `Q₂` with
`AnalyticOnNhd ℂ Q₂ V`, and for `w ∈ L`, `‖z - w‖ < ε`: `(z, w̄) ∈ V`, `(z, z̄) ∈ V`,
`Q₂(z, z̄) = Q(z)`; and `C₀, n₀` with `‖K n z w - firstOrderKernel Q Q₂ n z w‖ ≤ C₀/n` for
`n ≥ n₀`, `w ∈ L`, `‖z - w‖ < ε`. (`C₀` is not known to be `≥ 0`: we use `max C₀ 0`.)

## 3. Detailed proofs

### 3.1 `hasDerivAt_fst` (Partial)
If `F` is ℂ-differentiable at `(z, w)` then `z' ↦ F(z', w)` has derivative `DF(z,w)(1, 0)` at `z`:
chain rule `HasFDerivAt.comp_hasDerivAt` with the curve `z' ↦ (z', w)`, whose derivative is
`(1, 0)` (`(hasDerivAt_id z).prodMk (hasDerivAt_const z w)`, `HasDerivAt.prodMk`).

### 3.2 `hasDerivAt_deriv_fst`, `polB0_eq_fderiv`, `hasDerivAt_polB0` (Partial)
**Claim.** If `F` is analytic at `(z, w)`, then `w' ↦ ∂_z F(z, w')` has derivative
`D²F(z, w)((0,1), (1,0))` at `w`; hence `polB0 F z w = fderiv ℂ (fderiv ℂ F) (z, w) (0, 1) (1, 0)`.

*Proof.* `AnalyticAt.eventually_analyticAt` gives analyticity of `F` at `(z, w')` for `w'` near `w`
(pulled back by the continuous `w' ↦ (z, w')`); there, by 3.1,
`deriv (fun z' => F (z', w')) z = fderiv ℂ F (z, w') (1, 0)` (`HasDerivAt.deriv`). The map
`q ↦ fderiv ℂ F q (1, 0)` has derivative `(D²F(z,w)).flip (1, 0)` at `(z, w)` by
`HasFDerivAt.clm_apply` (with the constant `(1, 0)`; `D(fderiv F)` exists since
`AnalyticAt.fderiv`); compose with `w' ↦ (z, w')` (`HasFDerivAt.comp_hasDerivAt`), simplify
`flip_apply`, and conclude with `HasDerivAt.congr_of_eventuallyEq`. `polB0_eq_fderiv` is
`.deriv` of this; `hasDerivAt_polB0` restates it with value `polB0 F z w`.

### 3.3 `analyticOnNhd_polB0`, `isOpen_polB0_mem_slitPlane`, `analyticOnNhd_polB1` (Partial)
`q ↦ D²F(q)((0,1),(1,0))` is analytic on `V`: `AnalyticAt.fderiv` twice
(`(hF q hq).fderiv.fderiv`), then post-composition with the two evaluation CLMs
`ContinuousLinearMap.apply ℂ _ (0,1)` and `ContinuousLinearMap.apply ℂ ℂ (1,0)`
(`ContinuousLinearMap.analyticAt`, `AnalyticAt.comp`). **Lean pitfall:** elaborating
`(ContinuousLinearMap.apply …).analyticAt` fails (the CLM's source carries
`ContinuousLinearMap.topologicalSpace`/`addCommMonoid` instances, not the normed ones); passing
`(𝕜 := ℂ) (E := …) (F := …)` explicitly to `ContinuousLinearMap.analyticAt` fixes it, and the
second `comp` needs `(f := …) (x := q)` explicitly. By 3.2 this function equals
`q ↦ polB0 F q.1 q.2` on the open `V` (`AnalyticOnNhd.congr`).
The set `W = {q ∈ V | polB0 F q.1 q.2 ∈ slitPlane}` is open
(`ContinuousOn.isOpen_inter_preimage`, `isOpen_slitPlane`). On `W`,
`G q = log (polB0 F q.1 q.2)` is analytic (`analyticAt_clog`, composition), so by the first part
applied to `G` on `W`, `q ↦ polB0 G q.1 q.2 = 2 polB1 F q.1 q.2` is analytic on `W`
(`AnalyticAt.div_const`).

### 3.4 `antiDiag`, `laplacian_comp_antiDiag` (Partial)
**Claim.** If `F` is analytic at `(w, w̄)`, then `Δ (z ↦ F(z, z̄)) w = 4 polB0 F w w̄`.

*Proof.* Let `s = {q | AnalyticAt ℂ F q}` (open, `isOpen_analyticAt`); `F` is `ContDiffOn ℝ 2`
on `s` (`AnalyticOnNhd.contDiffOn`, `ContDiffOn.restrict_scalars`). By
`ContinuousLinearMap.iteratedFDerivWithin_comp_right` on the open sets `s` and `antiDiag ⁻¹' s`,
and `iteratedFDerivWithin_of_isOpen`,
`D²_ℝ(F ∘ antiDiag)(w) = D²_ℝF(w, w̄) ∘ (antiDiag, antiDiag)` (the global
`iteratedFDeriv_comp_right` needs `ContDiff` on all of `ℂ × ℂ` and does not apply). By
`ContDiffAt.restrictScalars_iteratedFDeriv`, `D²_ℝF = (D²_ℂF).restrictScalars ℝ`. With
`InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane` and `iteratedFDeriv_two_apply`,
writing `B = fderiv ℂ (fderiv ℂ F) (w, w̄)` and using `antiDiag 1 = (1, 1)`,
`antiDiag I = (I, -I)`:
`Δ = B(1,1)(1,1) + B(I,-I)(I,-I)`. Expand `(1,1) = (1,0) + (0,1)`,
`(I,-I) = I•(1,0) + (-I)•(0,1)` (`map_add`, `map_smul`, `add_apply`, `smul_apply`; note the
root-namespace names, `ContinuousLinearMap.add_apply` does not exist in this Mathlib):
`= B₁₁ + B₁₂ + B₂₁ + B₂₂ + I²(B₁₁ - B₁₂ - B₂₁ + B₂₂) = 2(B₁₂ + B₂₁)`, and `B₁₂ = B₂₁` by
`ContDiffAt.isSymmSndFDerivAt_of_omega` (analytic ⇒ `C^ω`). So `Δ = 4 B₂₁ = 4 polB0 F w w̄`
(3.2).

### 3.5 `polB0_antiDiag_eq_qLap` (Partial) — `B₀(w, w̄) = ΔQ(w)`
**Hypotheses:** `F` analytic at `(w, w̄)` and `F(z, z̄) = Q(z)` eventually near `w`.
*Proof.* `g = F ∘ antiDiag` is `ContDiffAt ℝ 2` at `w`; `ofRealCLM ∘ Q =ᶠ g`, hence
`ofRealCLM ∘ Q` and then `Q = reCLM ∘ ofRealCLM ∘ Q` are `C²` at `w` (no use of
`hQ.contDiff`). `ContDiffAt.laplacian_CLM_comp_left`: `Δ(ofReal ∘ Q) w = ofReal (ΔQ w)`;
`InnerProductSpace.laplacian_congr_nhds`: `Δ(ofReal ∘ Q) w = Δ g w = 4 polB0 F w w̄` (3.4). So
`polB0 F w w̄ = ↑(ΔQ w / 4) = ↑(qLap Q w)` (in particular it is real), by `linear_combination`.

### 3.6 `eqOn_zero_of_forall_real`, `eq_zero_of_forall_real₂` (Symmetry)
(a) `f` holomorphic on `B(0, r)`, `f(x) = 0` for real `|x| < r` ⇒ `f = 0` on `B(0, r)`:
`DifferentiableOn.analyticOnNhd`, then
`AnalyticOnNhd.eqOn_zero_of_preconnected_of_frequently_eq_zero` (ball preconnected, centre `0`).
Frequent vanishing in `𝓝[≠] 0`: given `U ∈ 𝓝[≠] 0`, `Metric.mem_nhdsWithin_iff` gives
`ε`; the real point `x = min (ε/2) (r/2) > 0` is in `U` and `f x = 0` (`Filter.frequently_iff`).
(b) `G(s, t)` separately holomorphic on `B(0, r)²`, `G(x, y) = 0` for real `|x|, |y| < r` ⇒
`G = 0` on the bidisc: apply (a) to `s ↦ G(s, y)` for each real `y`, then to `t ↦ G(s, t)` for
each `s` (it vanishes at real `t` by the first step).

### 3.7 `polarization_conj_symm` (Symmetry) — Hermitian symmetry
**Claim.** `F` ℂ-differentiable on `B((w, w̄), r)` (sup norm), `F(z, z̄) = Q(z)` (real) for
`|z - w| < r` ⇒ `F(z, w̄) = conj F(w, z̄)` for `|z - w| < r`.

*Proof.* Put `p(s, t) = (w + (s + It), w̄ + (s - It))`; for `|s|, |t| < r/2`,
`‖p(s,t) - (w, w̄)‖ ≤ |s| + |t| < r`. Let `G(s, t) = F(p(s,t)) - conj F(p(s̄, t̄))`. It is
holomorphic in `s` and in `t` separately (chain rule for the first term; the second is
`conj ∘ f ∘ conj` of a holomorphic `f`, `DifferentiableAt.conj_conj`). For real `x, y`,
`p(x, y) = (ζ, ζ̄)` with `ζ = w + x + Iy`, `|ζ - w| ≤ |x| + |y| < r`, and `p(x̄, ȳ) = p(x, y)`,
so `G(x, y) = Q(ζ) - conj Q(ζ) = 0`. By 3.6(b) `G = 0` on the bidisc. At `s = (z - w)/2`,
`t = -I(z - w)/2` (both of modulus `|z - w|/2 < r/2`): `p(s, t) = (z, w̄)` and
`p(s̄, t̄) = (w, z̄)` (`ring_nf` + `I_sq`), whence the claim.
(This is the uniqueness of the polarization that the paper states; with it the radius is
uniform in `w`, which a pointwise "eventually" identity theorem would not give.)

### 3.8 `re_exponent_eq` (Symmetry)
From `F(z, w̄) = conj F(w, z̄)`, `F(z, z̄) = Q(z)`, `F(w, w̄) = Q(w)`:
`↑(Re F(z, w̄) - Q(z)/2 - Q(w)/2) = -(F(z,z̄) - F(z,w̄) - F(w,z̄) + F(w,w̄))/2` in `ℂ`. Compare
real parts (`Re F(w, z̄) = Re F(z, w̄)`) and imaginary parts (`Im F(w, z̄) = -Im F(z, w̄)`, the
diagonal values are real) — `Complex.ext`, `simp`, `ring`.

### 3.9 `norm_deriv_fst_sub_le`, `norm_mixedDiff_sub_le` (Symmetry)
**Hypotheses:** `F` analytic on `closedBall (z₀, w₀) ρ`, `Λ ≥ 0`, and
`|B₀(z₀+h, w₀+k) - B₀(z₀, w₀)| ≤ Λ(|h| + |k|)` for `|h|, |k| ≤ ρ`. Write `m = B₀(z₀, w₀)`.
(i) For fixed `|h| ≤ ρ`, `φ(k') = ∂_zF(z₀+h, w₀+k') - k' m` has derivative
`B₀(z₀+h, w₀+k') - m` (3.2 `hasDerivAt_polB0`, `HasDerivAt.comp_const_add`,
`hasDerivAt_mul_const`), bounded by `Λ(|h| + |k|)` on `closedBall 0 |k|`; the mean value
inequality `Convex.norm_image_sub_le_of_norm_deriv_le` on that ball gives
`|∂_zF(z₀+h, w₀+k) - ∂_zF(z₀+h, w₀) - k m| ≤ Λ(|h|+|k|)|k|`.
(ii) For fixed `|k| ≤ ρ`, `χ(h') = F(z₀+h', w₀+k) - F(z₀+h', w₀) - F(z₀, w₀+k) + F(z₀, w₀) - h'km`
has derivative `∂_zF(z₀+h', w₀+k) - ∂_zF(z₀+h', w₀) - km` (3.1), bounded by (i) by
`Λ(|h|+|k|)|k|` on `closedBall 0 |h|`, and `χ(0) = 0`; the mean value inequality gives
`|F(z₀+h, w₀+k) - F(z₀+h, w₀) - F(z₀, w₀+k) + F(z₀, w₀) - hkm| ≤ Λ(|h|+|k|)|h||k|`.

### 3.10 `abs_re_exponent_le` (Symmetry)
**Claim.** `F` analytic on `closedBall (w, w̄) r`, `F(z, z̄) = Q(z)` for `|z - w| < r`, the
Lipschitz hypothesis of 3.9 at `(w, w̄)` with radius `r`, and `B₀(w, w̄) = qLap Q w`; then for
`|z - w| < r`:
`|Re F(z, w̄) - Q(z)/2 - Q(w)/2 + ΔQ(w)|z - w|²/2| ≤ Λ|z - w|³`.
*Proof.* 3.7 + 3.8 give `Re(…) = -D/2` with `D` the mixed difference at `(w, w̄)` with
`h = z - w`, `k = conj h` (`w + h = z`, `w̄ + h̄ = z̄`). 3.9 with `h k̄ … = h h̄ = |h|²`
(`mul_conj`, `normSq_eq_norm_sq`) and `B₀(w, w̄) = ΔQ(w)`:
`|D - |h|² ΔQ(w)| ≤ Λ(2|h|)|h|²`. Hence `|Re(…) + ΔQ(w)|h|²/2| = |D - |h|²ΔQ(w)|/2 ≤ Λ|h|³`.

### 3.11 `PolarizationBounds`, `exists_uniform_closedBall`, `exists_pos_forall_le_of_isCompact`, `norm_polB0_sub_le`, `exists_polarizationBounds` (Local)
`PolarizationBounds Q Q₂ L` bundles `ρ > 0, a₀ > 0, a₁, Λ ≥ 0, C₁ ≥ 0` with, for `w ∈ L` and
`|z - w| ≤ ρ`: `a₀ ≤ ΔQ(w) ≤ a₁`, `Q₂(w, w̄) = Q(w)`, `B₀(w, w̄) = ΔQ(w)`,
`|B₀(z, w̄) - ΔQ(w)| ≤ Λ|z - w|`, `|B₁(z, w̄)| ≤ C₁`,
`|Re Q₂(z, w̄) - Q(z)/2 - Q(w)/2 + ΔQ(w)|z - w|²/2| ≤ Λ|z - w|³`.

- `exists_uniform_closedBall`: `D = antiDiag '' L` is compact and `⊆ W`;
  `IsCompact.exists_cthickening_subset_open` gives `δ > 0` with `K₁ = cthickening δ D ⊆ W`;
  `K₁` is compact (`IsCompact.cthickening`); `closedBall (w, w̄) δ ⊆ K₁` by
  `mem_cthickening_of_dist_le`.
- `exists_pos_forall_le_of_isCompact`: `L = ∅` (take `1`) or `IsCompact.exists_isMinOn`.
- `norm_polB0_sub_le`: mean value inequality `Convex.norm_image_sub_le_of_norm_fderiv_le` for
  `q ↦ polB0 F q.1 q.2` on `closedBall p δ ⊆ V` (differentiable by 3.3). Give
  `(f := fun q => polB0 F q.1 q.2)` explicitly (otherwise a `whnf` timeout).
- `exists_polarizationBounds` (hypotheses: `L` compact, `qLap Q > 0` on `L`, `ε > 0`, `V` open,
  `Q₂` analytic on `V`, and for `w ∈ L`, `|z - w| < ε`: `(z, z̄) ∈ V`, `Q₂(z, z̄) = Q(z)`;
  conclusion `∃ B, B.ρ < ε`). Steps:
  1. `B₀(w, w̄) = ΔQ(w)` for `w ∈ L` (3.5; the eventual identity from `ball w ε ∈ 𝓝 w`).
  2. `W = {q ∈ V | B₀(q) ∈ slitPlane}` is open and contains `(w, w̄)` for `w ∈ L`
     (`ofReal_mem_slitPlane`, `ΔQ(w) > 0`). `exists_uniform_closedBall` gives `δ`, `K₁ ⊆ W ⊆ V`.
  3. Bounds on `K₁` (`IsCompact.exists_bound_of_continuousOn`): `‖fderiv ℂ B₀‖ ≤ Λ'`
     (continuity from `AnalyticOnNhd.fderiv`), `‖B₁‖ ≤ C₁'` (3.3, continuous on `W`),
     `‖B₀‖ ≤ A`. Put `Λ = max Λ' 0`, `C₁ = max C₁' 0`, `a₁ = A`.
  4. `w ↦ Re B₀(w, w̄) = ΔQ(w)` is continuous on `L`; positive lower bound `a₀`.
  5. `ρ = min (δ/2) (ε/2) < ε`. Lipschitz: for `q ∈ closedBall (w, w̄) δ`,
     `|B₀(q) - ΔQ(w)| ≤ Λ dist(q, (w, w̄))`, with `dist((w+h, w̄+k), (w, w̄)) = max |h| |k|`.
     `abs_re_exponent_le` is applied with `r = min δ ε` (so that `Q₂(z,z̄) = Q(z)` holds for
     `|z - w| < r`, and `|z - w| ≤ ρ < r`).
  **Lean pitfall:** the structure-instance notation `{ ρ := …, Λ := … }` failed to parse here; the
  anonymous constructor is used.

### 3.12 `firstOrderKernel_self`, `norm_firstOrderKernel`, `abs_norm_sq_sub_norm_sq_le` (main file)
- `Q₂(w, w̄) = Q(w)` ⇒ the exponent `n(Q₂(w,w̄) - Q(w)/2 - Q(w)/2) = 0`, so
  `𝒦¹_n(w,w) = nB₀(w,w̄) + B₁(w,w̄)`.
- `|𝒦¹_n(z,w)| = |nB₀ + B₁| e^{n(Re Q₂(z, w̄) - Q(z)/2 - Q(w)/2)}` (`Complex.norm_exp`).
- `||a|² - |b|²| = ||a| - |b||(|a| + |b|) ≤ |a - b|(2|b| + |a - b|)`.

### 3.13 `abs_norm_sq_amp_sub_le`, `abs_sq_amp_mul_exp_sub_le`, `amp_mul_exp_le` (main file)
Real-number lemmas with explicit constants; hypotheses `n ≥ 1`, `0 < a₀ ≤ a ≤ a₁`, `Λ, C₁, r ≥ 0`,
`r ≤ ρ`, `|b₀ - a| ≤ Λr`, `|b₁| ≤ C₁`, `|e + ar²/2| ≤ Λr³`, `2Λnr³ ≤ 1`.
- Amplitude: `|nb₀ + b₁ - na| ≤ nΛr + C₁`; with 3.12,
  `||nb₀+b₁|² - n²a²| ≤ (nΛr + C₁)(2na + nΛr + C₁) ≤ n(Λ+C₁)(r + 1/n) · n(2a₁ + Λρ + C₁)
  ≤ C₂ (r + 1/n) n²a²`, `C₂ = (Λ + C₁)(2a₁ + Λρ + C₁)/a₀²` (using `a²/a₀² ≥ 1`).
- Core of (21): with `θ = e + ar²/2`, `e^{2ne} = e^{-nar²} E`, `E = e^{2nθ}`, `|2nθ| ≤ 1`, so
  `|E - 1| ≤ 2|2nθ| ≤ 4Λnr³` (`Real.abs_exp_sub_one_le`) and `E ≤ 3`. Writing `X = |nb₀+b₁|²`,
  `x₀ = n²a²`, `y₀ = e^{-nar²}`: `X y₀E - x₀y₀ = (X - x₀)y₀E + x₀y₀(E - 1)`, so
  `|…| ≤ 3C₂(r + 1/n)x₀y₀ + 4Λnr³ x₀y₀ ≤ (3C₂ + 4Λ)(r + nr³ + 1/n) x₀y₀`.
- Decay: `|nb₀ + b₁| ≤ n(a₁ + Λρ + C₁)` and `ne ≤ -na r²/2 + nΛr³ ≤ -(a₀/2)nr² + 1/2`;
  `e^{1/2} ≤ e < 3` (`Real.exp_one_lt_d9`): `|nb₀+b₁|e^{ne} ≤ 3(a₁ + Λρ + C₁) n e^{-(a₀/2)nr²}`.

### 3.14 `tendsto_log_pow_div_sqrt_natCast`, `eventually_log_div_sqrt_le` (main file)
`(log x)^k = o(x^{1/2})` (`isLittleO_log_rpow_rpow_atTop`, `IsLittleO.tendsto_div_nhds_zero`),
composed with `tendsto_natCast_atTop_atTop`; `Real.rpow_natCast`, `Real.sqrt_eq_rpow`. Then for
`n ≥ 1`: `n(|M| log n/√n)³ = |M|³ (log n)³/√n` (`field_simp`, `Real.sq_sqrt`), and both
quantities are eventually `< τ` (`tendsto_order`).

### 3.15 `norm_diag_sub_le` (pinned)
Take `B` from 3.11 (with `hpos w hw = hQ.qLap_pos w (hLU hw)`), `C = max C₀ 0 + B.C₁`,
`n₀' = max n₀ 1`. For `n ≥ n₀'`, `w ∈ L`: by 3.12, `𝒦¹_n(w,w) = n ΔQ(w) + B₁(w, w̄)`; since
`nΔQ(w) ≥ 0`, `|‖K_n(w,w)‖ - nΔQ(w)| ≤ ‖K_n(w,w) - nΔQ(w)‖ ≤ ‖K_n - 𝒦¹_n‖ + |B₁(w,w̄)|
≤ max C₀ 0/n + C₁ ≤ max C₀ 0 + C₁` (`abs_norm_sub_norm_le`, `div_le_self`).

### 3.16 `norm_sq_sub_modelKernel_le` (pinned)
Constants (after `M`): `C₀' = max C₀ 0`, `C₂` as in 3.13, `C₃ = 3C₂ + 4Λ`,
`C₄ = 3(a₁ + Λρ + C₁)`, `C = C₃ + 2C₀'C₄ + C₀'²`, `c = a₀/2`; `τ = min ρ (1/(2Λ+1))`, `n₁` from
3.14 for `τ`, `n₀' = max (max n₀ 1) n₁`. For `n ≥ n₀'`, `w ∈ L`, `r = |z - w| ≤ M log n/√n`:
`r ≤ |M| log n/√n ≤ τ ≤ ρ < ε` (`Real.log_natCast_nonneg`), `nr³ ≤ τ ≤ 1/(2Λ+1)` so
`2Λnr³ ≤ 1`. By 3.11–3.13: `||𝒦¹_n|² - modelKernel| ≤ C₃(r + nr³ + 1/n) modelKernel`
(`modelKernel (qLap Q) n w z` unfolds by `rfl` to `n² a² e^{-nar²}`), `|𝒦¹_n| ≤ C₄ n e^{-cnr²}`,
and `|K_n - 𝒦¹_n| ≤ C₀'/n`, so by 3.12
`||K_n|² - |𝒦¹_n|²| ≤ (C₀'/n)(2C₄ n e^{-cnr²} + C₀'/n) = 2C₀'C₄e^{-cnr²} + C₀'²/n²`. Add
(`abs_sub_le`) and enlarge each constant to `C`. (`n = 0`: excluded by `n₀' ≥ 1`; the case
`M ≤ 0` needs no split since `r ≤ |M| log n/√n`; `L = ∅` is vacuous; `ΔQ ≤ 0` is impossible on
`L` by `qLap_pos`.) Lean: `set … with` the constants, rewrite them into the instantiated lemmas
(`rw [← hC₃] at hamp`), then `clear_value` before the final arithmetic (otherwise `ring`/`gcongr`
unfold them).

## 4. Lean statements (verbatim from the files; proofs omitted)

`Partial.lean` and `Symmetry.lean` have `variable {F : ℂ × ℂ → ℂ}`; `Partial.lean` opens
`scoped Laplacian` (for `Δ`).

### `CountingStatistics/Polarization/Partial.lean`

```lean
/-- The derivative of `z' ↦ F(z', w)` is the Fréchet derivative of `F` in the direction `(1, 0)`.
-/
theorem hasDerivAt_fst {z w : ℂ} (hF : DifferentiableAt ℂ F (z, w)) :
    HasDerivAt (fun z' => F (z', w)) (fderiv ℂ F (z, w) (1, 0)) z

/-- The mixed partial derivative `∂_w ∂_z F` as a second Fréchet derivative. -/
theorem hasDerivAt_deriv_fst {z w : ℂ} (hF : AnalyticAt ℂ F (z, w)) :
    HasDerivAt (fun w' => deriv (fun z' => F (z', w')) z)
      (fderiv ℂ (fderiv ℂ F) (z, w) (0, 1) (1, 0)) w

/-- `B₀ = ∂_w ∂_z F` is the second Fréchet derivative `D²F((0,1),(1,0))`. -/
theorem polB0_eq_fderiv {z w : ℂ} (hF : AnalyticAt ℂ F (z, w)) :
    polB0 F z w = fderiv ℂ (fderiv ℂ F) (z, w) (0, 1) (1, 0)

/-- The derivative of `w' ↦ ∂_z F(z, w')` is `polB0 F z w`. -/
theorem hasDerivAt_polB0 {z w : ℂ} (hF : AnalyticAt ℂ F (z, w)) :
    HasDerivAt (fun w' => deriv (fun z' => F (z', w')) z) (polB0 F z w) w

/-- `(z, w) ↦ B₀(z, w)` is analytic where `F` is. -/
theorem analyticOnNhd_polB0 {V : Set (ℂ × ℂ)} (hV : IsOpen V) (hF : AnalyticOnNhd ℂ F V) :
    AnalyticOnNhd ℂ (fun q : ℂ × ℂ => polB0 F q.1 q.2) V

/-- The set where `F` is analytic and `B₀` takes values in the slit plane (where `log B₀` is
analytic) is open. -/
theorem isOpen_polB0_mem_slitPlane {V : Set (ℂ × ℂ)} (hV : IsOpen V)
    (hF : AnalyticOnNhd ℂ F V) :
    IsOpen {q ∈ V | polB0 F q.1 q.2 ∈ slitPlane}

/-- `(z, w) ↦ B₁(z, w)` is analytic where `F` is analytic and `B₀` lies in the slit plane. -/
theorem analyticOnNhd_polB1 {V : Set (ℂ × ℂ)} (hV : IsOpen V) (hF : AnalyticOnNhd ℂ F V) :
    AnalyticOnNhd ℂ (fun q : ℂ × ℂ => polB1 F q.1 q.2) {q ∈ V | polB0 F q.1 q.2 ∈ slitPlane}

/-- The real-linear embedding `z ↦ (z, z̄)` of `ℂ` onto the totally real plane of `ℂ × ℂ`. -/
noncomputable def antiDiag : ℂ →L[ℝ] ℂ × ℂ :=
  (ContinuousLinearMap.id ℝ ℂ).prod (conjCLE : ℂ →L[ℝ] ℂ)

/-- `antiDiag z = (z, z̄)`. -/
@[simp]
theorem antiDiag_apply (z : ℂ) : antiDiag z = (z, conj z)

/-- The Laplacian of `z ↦ F(z, z̄)` is `4 ∂_w ∂_z F(z, z̄)` (Mathlib's `Δ` is the standard
Laplacian, four times the paper's). -/
theorem laplacian_comp_antiDiag {w : ℂ} (hF : AnalyticAt ℂ F (w, conj w)) :
    Δ (fun z => F (z, conj z)) w = 4 * polB0 F w (conj w)

/-- **`B₀(w, w̄) = ΔQ(w)`.** If `F(z, z̄) = Q(z)` near `w`, then `∂_w ∂_z F(w, w̄)` is the quarter
Laplacian of `Q` at `w` (the paper's `ΔQ(w)`, eq. (6)). -/
theorem polB0_antiDiag_eq_qLap {Q : ℂ → ℝ} {w : ℂ} (hF : AnalyticAt ℂ F (w, conj w))
    (hQ : ∀ᶠ z in 𝓝 w, F (z, conj z) = Q z) :
    polB0 F w (conj w) = qLap Q w

```

### `CountingStatistics/Polarization/Symmetry.lean`

```lean
/-- One-variable identity theorem across the real axis: a function holomorphic on the disc
`B(0, r)` that vanishes on the real diameter vanishes on the disc. -/
theorem eqOn_zero_of_forall_real {f : ℂ → ℂ} {r : ℝ} (hf : DifferentiableOn ℂ f (ball 0 r))
    (h0 : ∀ x : ℝ, |x| < r → f x = 0) : EqOn f 0 (ball 0 r)

/-- Identity theorem across `ℝ² ⊆ ℂ²` for separately holomorphic functions on a bidisc: if
`G(s, t)` is holomorphic in each variable on `B(0, r)²` and vanishes at the real points, it
vanishes on the bidisc. -/
theorem eq_zero_of_forall_real₂ {G : ℂ → ℂ → ℂ} {r : ℝ}
    (h₁ : ∀ t ∈ ball (0 : ℂ) r, DifferentiableOn ℂ (fun s => G s t) (ball 0 r))
    (h₂ : ∀ s ∈ ball (0 : ℂ) r, DifferentiableOn ℂ (G s) (ball 0 r))
    (h₀ : ∀ x y : ℝ, |x| < r → |y| < r → G x y = 0) {s t : ℂ} (hs : s ∈ ball (0 : ℂ) r)
    (ht : t ∈ ball (0 : ℂ) r) : G s t = 0

/-- **Hermitian symmetry of a polarization.** If `F` is holomorphic on the bidisc
`B((w, w̄), r)` and `F(z, z̄) = Q(z)` is real for `|z - w| < r`, then
`F(z, w̄) = conj F(w, z̄)` for `|z - w| < r`. -/
theorem polarization_conj_symm {Q : ℂ → ℝ} {w : ℂ} {r : ℝ}
    (hF : ∀ q ∈ ball (w, conj w) r, DifferentiableAt ℂ F q)
    (hdiag : ∀ z : ℂ, ‖z - w‖ < r → F (z, conj z) = Q z) {z : ℂ} (hz : ‖z - w‖ < r) :
    F (z, conj w) = conj (F (w, conj z))

/-- The real part of the exponent of (15) as a mixed second difference (uses the Hermitian
symmetry `F(z, w̄) = conj F(w, z̄)` and `F(z, z̄) = Q(z)`, `F(w, w̄) = Q(w)`). -/
theorem re_exponent_eq {Q : ℂ → ℝ} {z w : ℂ} (hzw : F (z, conj w) = conj (F (w, conj z)))
    (hz : F (z, conj z) = Q z) (hw : F (w, conj w) = Q w) :
    (((F (z, conj w)).re - Q z / 2 - Q w / 2 : ℝ) : ℂ) =
      -(F (z, conj z) - F (z, conj w) - F (w, conj z) + F (w, conj w)) / 2

/-- First mean value step for the mixed difference: for fixed `h`, the function
`k ↦ ∂_z F(z₀ + h, w₀ + k)` has derivative `B₀(z₀ + h, w₀ + k)`, which is `Λ (|h| + |k|)`-close
to `B₀(z₀, w₀)`. -/
theorem norm_deriv_fst_sub_le {z₀ w₀ : ℂ} {ρ Λ : ℝ} (hΛ : 0 ≤ Λ)
    (hF : ∀ q ∈ closedBall (z₀, w₀) ρ, AnalyticAt ℂ F q)
    (hlip : ∀ h k : ℂ, ‖h‖ ≤ ρ → ‖k‖ ≤ ρ →
      ‖polB0 F (z₀ + h) (w₀ + k) - polB0 F z₀ w₀‖ ≤ Λ * (‖h‖ + ‖k‖))
    {h k : ℂ} (hh : ‖h‖ ≤ ρ) (hk : ‖k‖ ≤ ρ) :
    ‖deriv (fun z' => F (z', w₀ + k)) (z₀ + h) - deriv (fun z' => F (z', w₀)) (z₀ + h)
        - k * polB0 F z₀ w₀‖ ≤ Λ * (‖h‖ + ‖k‖) * ‖k‖

/-- **The mixed second difference.** `F(z₀+h, w₀+k) - F(z₀+h, w₀) - F(z₀, w₀+k) + F(z₀, w₀)`
is `h k B₀(z₀, w₀)` up to `Λ (|h| + |k|) |h| |k|`. -/
theorem norm_mixedDiff_sub_le {z₀ w₀ : ℂ} {ρ Λ : ℝ} (hΛ : 0 ≤ Λ)
    (hF : ∀ q ∈ closedBall (z₀, w₀) ρ, AnalyticAt ℂ F q)
    (hlip : ∀ h k : ℂ, ‖h‖ ≤ ρ → ‖k‖ ≤ ρ →
      ‖polB0 F (z₀ + h) (w₀ + k) - polB0 F z₀ w₀‖ ≤ Λ * (‖h‖ + ‖k‖))
    {h k : ℂ} (hh : ‖h‖ ≤ ρ) (hk : ‖k‖ ≤ ρ) :
    ‖F (z₀ + h, w₀ + k) - F (z₀ + h, w₀) - F (z₀, w₀ + k) + F (z₀, w₀)
        - h * k * polB0 F z₀ w₀‖ ≤ Λ * (‖h‖ + ‖k‖) * ‖h‖ * ‖k‖

/-- **The real part of the exponent of (15).** For a polarization `F` of `Q` near `w`:
`|Re F(z, w̄) - Q(z)/2 - Q(w)/2 + ΔQ(w)|z - w|²/2| ≤ Λ |z - w|³` (with `ΔQ` the quarter
Laplacian `qLap`). -/
theorem abs_re_exponent_le {Q : ℂ → ℝ} {w : ℂ} {r Λ : ℝ} (hΛ : 0 ≤ Λ)
    (hF : ∀ q ∈ closedBall (w, conj w) r, AnalyticAt ℂ F q)
    (hdiag : ∀ z : ℂ, ‖z - w‖ < r → F (z, conj z) = Q z)
    (hlip : ∀ h k : ℂ, ‖h‖ ≤ r → ‖k‖ ≤ r →
      ‖polB0 F (w + h) (conj w + k) - polB0 F w (conj w)‖ ≤ Λ * (‖h‖ + ‖k‖))
    (hB0 : polB0 F w (conj w) = qLap Q w) {z : ℂ} (hz : ‖z - w‖ < r) :
    |(F (z, conj w)).re - Q z / 2 - Q w / 2 + qLap Q w * ‖z - w‖ ^ 2 / 2| ≤
      Λ * ‖z - w‖ ^ 3

```

### `CountingStatistics/Polarization/Local.lean`

```lean
/-- Uniform bounds, on the `ρ`-neighbourhood of a compact set `L`, for a polarization `Q₂` of
`Q` (the consequences of analyticity used in (16) and (21)). -/
structure PolarizationBounds (Q : ℂ → ℝ) (Q₂ : ℂ × ℂ → ℂ) (L : Set ℂ) where
  /-- The radius. -/
  ρ : ℝ
  /-- A lower bound of `ΔQ` on `L`. -/
  a₀ : ℝ
  /-- An upper bound of `ΔQ` on `L`. -/
  a₁ : ℝ
  /-- The Lipschitz constant of `B₀` (and the constant of the cubic error of the exponent). -/
  Λ : ℝ
  /-- A bound of `B₁`. -/
  C₁ : ℝ
  /-- The radius is positive. -/
  ρ_pos : 0 < ρ
  /-- The lower bound of `ΔQ` is positive. -/
  a₀_pos : 0 < a₀
  /-- The Lipschitz constant is nonnegative. -/
  Λ_nonneg : 0 ≤ Λ
  /-- The bound of `B₁` is nonnegative. -/
  C₁_nonneg : 0 ≤ C₁
  /-- `a₀ ≤ ΔQ` on `L`. -/
  qLap_ge : ∀ w ∈ L, a₀ ≤ qLap Q w
  /-- `ΔQ ≤ a₁` on `L`. -/
  qLap_le : ∀ w ∈ L, qLap Q w ≤ a₁
  /-- `Q₂(w, w̄) = Q(w)` on `L`. -/
  diag : ∀ w ∈ L, Q₂ (w, conj w) = Q w
  /-- `B₀(w, w̄) = ΔQ(w)` on `L`. -/
  polB0_diag : ∀ w ∈ L, polB0 Q₂ w (conj w) = qLap Q w
  /-- `|B₀(z, w̄) - ΔQ(w)| ≤ Λ |z - w|`. -/
  norm_polB0_sub : ∀ w ∈ L, ∀ z : ℂ, ‖z - w‖ ≤ ρ →
    ‖polB0 Q₂ z (conj w) - qLap Q w‖ ≤ Λ * ‖z - w‖
  /-- `|B₁(z, w̄)| ≤ C₁`. -/
  norm_polB1_le : ∀ w ∈ L, ∀ z : ℂ, ‖z - w‖ ≤ ρ → ‖polB1 Q₂ z (conj w)‖ ≤ C₁
  /-- `|Re (Q₂(z, w̄) - Q(z)/2 - Q(w)/2) + ΔQ(w)|z - w|²/2| ≤ Λ |z - w|³`. -/
  abs_re_exponent_le : ∀ w ∈ L, ∀ z : ℂ, ‖z - w‖ ≤ ρ →
    |(Q₂ (z, conj w)).re - Q z / 2 - Q w / 2 + qLap Q w * ‖z - w‖ ^ 2 / 2| ≤ Λ * ‖z - w‖ ^ 3

/-- A compact set of points `(w, w̄)` inside an open set `W` has a uniform closed polydisc
neighbourhood inside a compact subset of `W`. -/
theorem exists_uniform_closedBall {W : Set (ℂ × ℂ)} (hW : IsOpen W) {L : Set ℂ}
    (hL : IsCompact L) (hLW : ∀ w ∈ L, (w, conj w) ∈ W) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ K₁ : Set (ℂ × ℂ), IsCompact K₁ ∧ K₁ ⊆ W ∧
      ∀ w ∈ L, closedBall (w, conj w) δ ⊆ K₁

/-- A continuous function that is positive on a compact set has a positive lower bound there. -/
theorem exists_pos_forall_le_of_isCompact {f : ℂ → ℝ} {L : Set ℂ} (hL : IsCompact L)
    (hf : ContinuousOn f L) (hpos : ∀ w ∈ L, 0 < f w) : ∃ a₀ : ℝ, 0 < a₀ ∧ ∀ w ∈ L, a₀ ≤ f w

/-- Mean value inequality for `B₀` on a closed polydisc on which `F` is analytic. -/
theorem norm_polB0_sub_le {F : ℂ × ℂ → ℂ} {V : Set (ℂ × ℂ)} (hV : IsOpen V)
    (hF : AnalyticOnNhd ℂ F V) {p : ℂ × ℂ} {δ Λ : ℝ} (hsub : closedBall p δ ⊆ V)
    (hbound : ∀ q ∈ closedBall p δ,
      ‖fderiv ℂ (fun q : ℂ × ℂ => polB0 F q.1 q.2) q‖ ≤ Λ)
    {q : ℂ × ℂ} (hq : q ∈ closedBall p δ) :
    ‖polB0 F q.1 q.2 - polB0 F p.1 p.2‖ ≤ Λ * dist q p

/-- **Uniform bounds for the polarization** (construction of `PolarizationBounds`). The
hypotheses are those provided by `KernelEstimates.firstOrder` and `BulkPotential.qLap_pos`. -/
theorem exists_polarizationBounds {Q : ℂ → ℝ} {L : Set ℂ} (hL : IsCompact L)
    (hpos : ∀ w ∈ L, 0 < qLap Q w) {ε : ℝ} (hε : 0 < ε) {V : Set (ℂ × ℂ)} (hV : IsOpen V)
    {Q₂ : ℂ × ℂ → ℂ} (hQ₂ : AnalyticOnNhd ℂ Q₂ V)
    (hdiag : ∀ w ∈ L, ∀ z : ℂ, ‖z - w‖ < ε → (z, conj z) ∈ V ∧ Q₂ (z, conj z) = Q z) :
    ∃ B : PolarizationBounds Q Q₂ L, B.ρ < ε

```

### `CountingStatistics/Polarization.lean`

```lean
/-- On the diagonal the exponent of (15) vanishes:
`𝒦¹_n(w, w) = n B₀(w, w̄) + B₁(w, w̄)`. -/
theorem firstOrderKernel_self {Q : ℂ → ℝ} {Q₂ : ℂ × ℂ → ℂ} {w : ℂ} (hw : Q₂ (w, conj w) = Q w)
    (n : ℕ) :
    firstOrderKernel Q Q₂ n w w = n * polB0 Q₂ w (conj w) + polB1 Q₂ w (conj w)

/-- `|𝒦¹_n(z, w)| = |n B₀(z, w̄) + B₁(z, w̄)| e^{n Re (Q(z, w̄) - Q(z)/2 - Q(w)/2)}`. -/
theorem norm_firstOrderKernel (Q : ℂ → ℝ) (Q₂ : ℂ × ℂ → ℂ) (n : ℕ) (z w : ℂ) :
    ‖firstOrderKernel Q Q₂ n z w‖ =
      ‖(n : ℂ) * polB0 Q₂ z (conj w) + polB1 Q₂ z (conj w)‖ *
        Real.exp (n * ((Q₂ (z, conj w)).re - Q z / 2 - Q w / 2))

/-- `||a|² - |b|²| ≤ |a - b| (2|b| + |a - b|)`. -/
theorem abs_norm_sq_sub_norm_sq_le (a b : ℂ) :
    |‖a‖ ^ 2 - ‖b‖ ^ 2| ≤ ‖a - b‖ * (2 * ‖b‖ + ‖a - b‖)

/-- The amplitude of (15): `|n b₀ + b₁|² = n² a² (1 + O(r + 1/n))` when `|b₀ - a| ≤ Λ r` and
`|b₁| ≤ C₁`, with an explicit constant. -/
theorem abs_norm_sq_amp_sub_le {n : ℕ} (hn : 1 ≤ n) {a a₀ a₁ Λ C₁ ρ r : ℝ} {b₀ b₁ : ℂ}
    (ha₀ : 0 < a₀) (ha : a₀ ≤ a) (ha₁ : a ≤ a₁) (hΛ : 0 ≤ Λ) (hC₁ : 0 ≤ C₁) (hr : 0 ≤ r)
    (hrρ : r ≤ ρ) (hb₀ : ‖b₀ - a‖ ≤ Λ * r) (hb₁ : ‖b₁‖ ≤ C₁) :
    |‖(n : ℂ) * b₀ + b₁‖ ^ 2 - n ^ 2 * a ^ 2| ≤
      (Λ + C₁) * (2 * a₁ + Λ * ρ + C₁) / a₀ ^ 2 * (r + 1 / n) * (n ^ 2 * a ^ 2)

/-- **Algebraic core of (21).** If `|b₀ - a| ≤ Λ r`, `|b₁| ≤ C₁`,
`|e + a r²/2| ≤ Λ r³` and `2Λ n r³ ≤ 1`, then
`(|n b₀ + b₁| e^{n e})² = (1 + O(r + n r³ + 1/n)) n² a² e^{-n a r²}`, with an explicit constant. -/
theorem abs_sq_amp_mul_exp_sub_le {n : ℕ} (hn : 1 ≤ n) {a a₀ a₁ Λ C₁ ρ r e : ℝ} {b₀ b₁ : ℂ}
    (ha₀ : 0 < a₀) (ha : a₀ ≤ a) (ha₁ : a ≤ a₁) (hΛ : 0 ≤ Λ) (hC₁ : 0 ≤ C₁) (hr : 0 ≤ r)
    (hrρ : r ≤ ρ) (hb₀ : ‖b₀ - a‖ ≤ Λ * r) (hb₁ : ‖b₁‖ ≤ C₁)
    (he : |e + a * r ^ 2 / 2| ≤ Λ * r ^ 3) (hsmall : 2 * Λ * n * r ^ 3 ≤ 1) :
    |(‖(n : ℂ) * b₀ + b₁‖ * Real.exp (n * e)) ^ 2 - n ^ 2 * a ^ 2 * Real.exp (-(n * a * r ^ 2))| ≤
      (3 * ((Λ + C₁) * (2 * a₁ + Λ * ρ + C₁) / a₀ ^ 2) + 4 * Λ) * (r + n * r ^ 3 + 1 / n) *
        (n ^ 2 * a ^ 2 * Real.exp (-(n * a * r ^ 2)))

/-- Gaussian decay of the first-order kernel near the diagonal:
`|n b₀ + b₁| e^{n e} ≤ 3 (a₁ + Λρ + C₁) n e^{-(a₀/2) n r²}`. -/
theorem amp_mul_exp_le {n : ℕ} (hn : 1 ≤ n) {a a₀ a₁ Λ C₁ ρ r e : ℝ} {b₀ b₁ : ℂ}
    (ha₀ : 0 < a₀) (ha : a₀ ≤ a) (ha₁ : a ≤ a₁) (hΛ : 0 ≤ Λ) (hr : 0 ≤ r) (hrρ : r ≤ ρ)
    (hb₀ : ‖b₀ - a‖ ≤ Λ * r) (hb₁ : ‖b₁‖ ≤ C₁) (he : |e + a * r ^ 2 / 2| ≤ Λ * r ^ 3)
    (hsmall : 2 * Λ * n * r ^ 3 ≤ 1) :
    ‖(n : ℂ) * b₀ + b₁‖ * Real.exp (n * e) ≤
      3 * (a₁ + Λ * ρ + C₁) * n * Real.exp (-(a₀ / 2 * n * r ^ 2))

/-- `(log n)^k / √n → 0`. -/
theorem tendsto_log_pow_div_sqrt_natCast (k : ℕ) :
    Tendsto (fun n : ℕ => Real.log n ^ k / √n) atTop (𝓝 0)

/-- For `n` large, `|M| log n / √n ≤ τ` and `n (|M| log n / √n)³ ≤ τ`. -/
theorem eventually_log_div_sqrt_le (M : ℝ) {τ : ℝ} (hτ : 0 < τ) :
    ∀ᶠ n : ℕ in atTop, |M| * Real.log n / √n ≤ τ ∧ n * (|M| * Real.log n / √n) ^ 3 ≤ τ

/-- (16) (p. 11) on compact sets: `K_n(w,w) = n ΔQ(w) + O(1)`, derived from (14)–(15) (p. 10)
(NOTEBOOK N-19: this also gives (18) on compact subsets of the bulk). -/
theorem norm_diag_sub_le {Q Qc : ℂ → ℝ} {U : Set ℂ} {K : ℕ → ℂ → ℂ → ℂ}
    (hQ : BulkPotential Q Qc U) (hE : KernelEstimates Q Qc U K) {L : Set ℂ} (hL : IsCompact L)
    (hLU : L ⊆ U) :
    ∃ C : ℝ, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ w ∈ L, |‖K n w w‖ - n * qLap Q w| ≤ C

/-- The Berezin asymptotics (21) (p. 12), in the form used in Section 5 and with the relative error
`O(|z-w|)` included (NOTEBOOK N-12): `|K_n(z,w)|² = (1 + O(|z-w| + n|z-w|³ + 1/n)) n² ΔQ(w)²
e^{-nΔQ(w)|z-w|²} + O(e^{-c n |z-w|²}) + O(n⁻²)` for `w ∈ L`, `|z - w| ≤ M log n / √n`. -/
theorem norm_sq_sub_modelKernel_le {Q Qc : ℂ → ℝ} {U : Set ℂ} {K : ℕ → ℂ → ℂ → ℂ}
    (hQ : BulkPotential Q Qc U) (hE : KernelEstimates Q Qc U K) {L : Set ℂ} (hL : IsCompact L)
    (hLU : L ⊆ U) (M : ℝ) :
    ∃ C c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ w ∈ L, ∀ z : ℂ, ‖z - w‖ ≤ M * Real.log n / √n →
      |‖K n z w‖ ^ 2 - modelKernel (qLap Q) n w z| ≤
        C * (‖z - w‖ + n * ‖z - w‖ ^ 3 + 1 / n) * modelKernel (qLap Q) n w z
          + C * Real.exp (-(c * n * ‖z - w‖ ^ 2)) + C / n ^ 2

```

## 5. NOTEBOOK candidates (pp. 10–12; checked against the PDF page images)

Already in `NOTEBOOK.md`: N-12 ((21) drops `O(|z-w|)`), N-19 ((18) does not follow from (17) off
`K`). This module confirms both; new or supplementary items:

1. **(E, supplement to N-12) An explicit radial example.** p. 12, second line of (21):
   `(1 + O(n|z-w|³) + O(n⁻¹)) nΔQ(w) e^{-nΔQ(w)|z-w|²} + O(n⁻²)`. For `Q(z) = |z|² + |z|⁴`
   (real analytic, radial, `ΔQ = 1 + 4|z|² > 0`; the droplet is a disc): `Q(z, w) = zw + z²w²`,
   `B₀(z, w) = 1 + 4zw`, and with `h = z - w`,
   `|B₀(w, z̄)|²/ΔQ(w)² = 1 + 8 Re(w h̄)/(1 + 4|w|²) + 16|w|²|h|²/(1 + 4|w|²)²`. For `w ≠ 0` in the
   bulk and `h = n^{-3/4} w/|w|` the relative deviation is `8|w| n^{-3/4}/(1 + 4|w|²)`, while the
   printed allowance is `n|h|³ + 1/n = n^{-5/4} + n^{-1}`. By (14), at this scale
   `|𝒦_n(z,w)|² = |𝒦¹_n(z,w)|² + O(1)` with `|𝒦¹_n|² ≍ n²`, the factor `e^{2n Re(…)}` is
   `e^{-nΔQ(w)|h|²}(1 + O(n|h|³))`, and `𝒦_n(w,w) = nΔQ(w) + O(1)`; so the true Berezin kernel has
   the same relative deviation `≍ n^{-3/4}`, not `O(n^{-1})`. Correction:
   `(1 + O(|z-w|) + O(n|z-w|³) + O(n⁻¹))`, as `norm_sq_sub_modelKernel_le` states.
2. **(T) Argument order in (21).** (15) defines `𝒦¹_n(z, w)` with `B₀(z, w̄)`; (21) uses
   `B₀(w, z̄)`, i.e. `𝒦¹_n(w, z)`. This is legitimate by `|𝒦_n(z,w)| = |𝒦_n(w,z)|`, but then (14) is
   applied with the roles of `z` and `w` exchanged (the point near `K` becomes `z`). The
   formalization uses `𝒦¹_n(z, w)` with `w ∈ K`.
3. **(C) Range of (14).** p. 10: "uniformly for `|z - w| < ε`" does not say where `w` lies. As used
   in Section 5 it is `w ∈ K` (or `w` in a neighbourhood of `K`), `|z - w| < ε`; this is the
   hypothesis `KernelEstimates.firstOrder`.
4. **(C) Branch of the logarithm in `B₁`** (p. 11). `B₁ = ½ ∂_z∂_w log ∂_z∂_w Q(z, w)` needs a branch
   of `log B₀`. Near the diagonal `B₀(z, w̄) = ΔQ(w) + O(|z - w|)` with `ΔQ(w) > 0`, so the
   principal branch is analytic on a uniform neighbourhood of `{(w, w̄) : w ∈ K}`
   (`analyticOnNhd_polB1`, `exists_polarizationBounds`).
5. **(S) (16) need not be quoted from [33].** p. 11: on compact subsets of the bulk, (16) follows
   from (14)–(15) at `z = w`: `Q(w, w̄) = Q(w)` kills the exponent, `B₀(w, w̄) = ∂_z∂_{z̄}Q(w) =
   ΔQ(w)` (with the paper's `Δ = ∂∂̄`, (6)), and `B₁` is bounded on compacts; so
   `𝒦_n(w,w) = nΔQ(w) + O(1)` uniformly on `K` (`norm_diag_sub_le`). This also gives (18) on `K`,
   which is all Section 5 uses (cf. N-19).
6. **(C) The exponent of (21) uses the Hermitian symmetry of the polarization.** The first line of
   (21) needs `2 Re(Q(w, z̄) - Q(z)/2 - Q(w)/2) = -ΔQ(w)|z-w|² + O(|z-w|³)`, not justified in the
   text. It follows from the uniqueness of the polarization: `conj Q(w̄', z̄')` is also analytic and
   agrees with `Q(z', w')` on `{w' = z̄'}`, so `Q(z, w̄) = conj Q(w, z̄)` near the diagonal
   (identity theorem across the totally real plane). Then exactly
   `Re Q(z, w̄) - Q(z)/2 - Q(w)/2 = -½[Q(z,z̄) - Q(z,w̄) - Q(w,z̄) + Q(w,w̄)]`, and the mixed second
   difference is `|z-w|² B₀(w, w̄) + O(|z-w|³)`. (Formalized: `polarization_conj_symm`,
   `re_exponent_eq`, `norm_mixedDiff_sub_le`, `abs_re_exponent_le`.)
7. **(C) The additive `O(n⁻²)` of (21).** Writing `𝒦_n = 𝒦¹_n + E_n`, `|E_n| ≤ C/n`, the cross
   term `2 Re(𝒦¹_n Ē_n)` is `O(e^{-nΔQ(w)|z-w|²/2 + O(n|z-w|³)})`, with half the Gaussian exponent;
   after division by `𝒦_n(w,w) ≈ nΔQ(w)` it is `O(e^{-s/2}/n)` (`s = nΔQ(w)|z-w|²`), which is
   absorbed into `O(1/n)·nΔQ e^{-s} + O(n⁻²)` only via `e^{-s/2}/n ≤ (e^{-s} + n⁻²)/2`. Correct,
   but unexplained. The formalization keeps the unnormalised form with the separate additive
   terms `C e^{-cn|z-w|²} + C n⁻²` (pinned statement).

## 6. Requests

None. Two remarks for the coordinator:
- Of `KernelEstimates.firstOrder` this module uses only `(z, z̄) ∈ V`, `Q₂(z, z̄) = Q(z)` and the
  estimate (14); the conjunct `(z, w̄) ∈ V` is never used (it is recovered at a smaller radius from
  the openness of `V`, §3.11). It could be dropped from the hypothesis (less to prove for the
  Ginibre instance), if no other module needs it. Of `BulkPotential` only `qLap_pos` is used.
- Note on a duplicate: the branch of M10 (`g6-riemann-printed`, `RiemannSum.lean`) proves
`CS.tendsto_log_pow_div_sqrt` with the same statement as this module's
`CS.tendsto_log_pow_div_sqrt_natCast`; the latter was renamed to avoid a clash when both files are
imported. At merge time one of the two can be removed (e.g. keep M10's and delete
`tendsto_log_pow_div_sqrt_natCast`, after `import CountingStatistics.RiemannSum` — or move it to a
shared file). (For the coordinator: README §3 lists the module file as `Polarization.lean`; it is now
`Polarization.lean` + `Polarization/{Partial,Symmetry,Local}.lean`, as allowed by convention 1.
`norm_diag_sub_le`, `amp_mul_exp_le` and `PolarizationBounds` give M04/M06 the bounds
`c n ≤ |K_n(w,w)| ≤ C n` on `L` and `|K_n(z,w)| ≤ C n e^{-cn|z-w|²} + C/n` for `|z-w| ≤ ρ`, if
needed.)

## 7. Alternatives (not used)

- Tau Ceti (`.lake/packages/TauCeti`): `AnalyticAt.eventually_eq_zero_of_eventually_real`
  (`Analysis/Analytic/Complexification/Basic.lean`: identity theorem at the real points, for
  functions on `ι → ℂ`; pointwise "eventually", so the uniform radius of 3.7 would need an extra
  connectedness argument); `TauCeti.fderiv_fderiv_comp_apply` (second-order chain rule,
  `Analysis/Calculus/SecondDerivative.lean`) and `ContDiffAt.fderiv_fderiv_restrictScalars_apply`
  (an alternative route for 3.4).
- A second-order Taylor expansion of `Q₂(w + h, w̄ + k)` with a uniform third-derivative remainder
  (three mean value inequalities on iterated derivatives) plus the reality relations
  `∂₂Q₂ = conj ∂₁Q₂`, `∂₂₂Q₂ = conj ∂₁₁Q₂` at `(w, w̄)`: longer than §§3.6–3.10.

## 8. Build

```
$ scripts/lbuild CountingStatistics.Polarization
✔ [18407/18410] Built CountingStatistics.Polarization.Local
✔ [18409/18410] Built CountingStatistics.Polarization
Build completed successfully (18410 jobs).
```
(no warnings; no `sorry`, `set_option`, `axiom`.)
