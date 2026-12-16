# M02b `Perimeter.lean`: the structure theorem (24)

Paper: p. 13, equation (24), `[𝟙_A]^ω_BV = ∫_{∂_*A} ω dℋ¹`. Also p. 5 (definition of `∂_*A`
with open balls `B(z, r)`, `m₂(B(z, r)) = πr²`) and pp. 12–13 (definition of `[f]^ω_BV`,
corrected in N-02).

**Status: fully proved** (no `sorry`). `CountingStatistics/Perimeter.lean`, 329 lines, builds with
no warnings. `#print axioms` gives only `propext`, `Classical.choice` and `Quot.sound` for the
pinned theorem and for its strengthening `weightedVariation_indicator_eq_lintegral`, Tau Ceti
included.

**Depends on.**
- M00 `Defs.lean`: `weightedVariation`, `divergence`, `measureTheoreticBoundary`.
- Tau Ceti (commit `b1f62893`). Imports: `TauCeti.Analysis.BoundedVariation.Slicing.Criterion`,
  `TauCeti.Analysis.BoundedVariation.Weighted.ReducedBoundary`,
  `TauCeti.Analysis.Calculus.BumpFunction.Cutoff`, `TauCeti.Geometry.Euclidean.Volume.Measure`.
  The Tau Ceti declarations used:
  - weighted variation: `TauCeti.weightedVariation`, `TauCeti.weightedPerimeter`,
    `TauCeti.weightedVariation_eq_iSup_norm_le_exp_neg`,
    `TauCeti.ofReal_integral_trace_fderiv_mul_le_weightedVariation`,
    `TauCeti.weightedVariation_zero_weight`,
    `TauCeti.exists_mul_totalVariationOn_le_weightedVariation`;
  - total variation and perimeter: `TauCeti.totalVariationOn`,
    `TauCeti.ofReal_integral_le_totalVariationOn`, `TauCeti.totalVariationOn_le_iff`,
    `TauCeti.perimeter_def`;
  - De Giorgi, through the weighted variation measure:
    `TauCeti.weightedPerimeter_eq_lintegral_reducedBoundary`, which combines
    `TauCeti.weightedVariation_eq_lintegral_variationMeasure` with
    `TauCeti.variationMeasure_eq_comap_restrict_reducedBoundary`;
  - Federer's theorem and Federer's criterion:
    `TauCeti.essentialBoundary_inter_ae_eq_reducedBoundary`,
    `TauCeti.perimeter_le_euclideanHausdorffMeasure_essentialBoundary_inter`;
  - reduced and essential boundaries: `TauCeti.reducedBoundary`,
    `TauCeti.measurableSet_reducedBoundary`, `TauCeti.reducedBoundary_subset`,
    `TauCeti.essentialBoundary`, `TauCeti.mem_essentialBoundary`,
    `TauCeti.mem_essentialInterior`, `TauCeti.mem_essentialExterior`, `TauCeti.HasDensityAt`,
    `TauCeti.essentialBoundary_subset_frontier`;
  - test fields and cutoffs: `TestFunction.divergenceCLM_apply`,
    `IsCompact.exists_contDiff_cutoff`, `IsCompact.exists_contDiff_cutoff_eventuallyEq_one`,
    `ContDiffOn.contDiff_smul_of_tsupport_subset`;
  - measures: `MeasureTheory.Measure.addHaar_closedBall_ae_eq_ball`,
    `MeasureTheory.Measure.euclideanHausdorffMeasure_one`.

**Provides.**
- `CS.weightedVariation_indicator_eq_lintegral_of_ne_top` (pinned), used by M06 for `theorem11_hausdorff`.
- `CS.weightedVariation_indicator_eq_lintegral`: the same statement without `hper` (Request R1).
- Tools M02 may also use (Request R5): `CS.divergence_eq_trace`,
  `CS.weightedVariation_one_eq_totalVariationOn`,
  `CS.weightedVariation_eq_tauCeti_weightedVariation` (the dictionary between our weighted
  variation and Tau Ceti's), `CS.exists_contDiff_exp_neg_eq`,
  `CS.measureTheoreticBoundary_eq_essentialBoundary`,
  `CS.measureTheoreticBoundary_subset_closure`, `CS.euclideanHausdorffMeasure_finrank_sub_one`.

## 1. Overview

Notation: `[u]^ω = weightedVariation ω u`, the corrected definition of N-02. It is the supremum
of `ofReal (∫ u · div ψ dx dy)` over the `C^∞` fields `ψ : ℂ → ℂ` with compact support and
`‖ψ z‖ ≤ ω z` for **all** `z`.

Tau Ceti works in a finite-dimensional real inner product space `E` with `volume`; here `E = ℂ`,
`finrank ℝ ℂ = 2` (`Complex.finrank_real_complex`). The relevant objects are:
- `V_W(u; U) = TauCeti.weightedVariation W U u`: the supremum of `∫ (div X − DW X) e^{−W} u` over
  `X ∈ 𝓓(U, ℂ)` with `‖X‖ ≤ 1`. For a `C¹` weight `W` and `u` locally integrable on `U`, it equals
  the supremum of `∫ div Y · u` over `Y ∈ 𝓓(U, ℂ)` with `‖Y‖ ≤ e^{−W}` (the density-bounded form).
- `TauCeti.weightedPerimeter W U A = V_W(𝟙_A; U)`.
- `∂*A = TauCeti.reducedBoundary volume U A` and `∂ᵉA = TauCeti.essentialBoundary volume A`, the
  latter defined with closed-ball densities.

The proof has four steps.
1. **Dictionary** (§3). If `W` is globally `C¹`, `e^{−W} = ω ≥ 0` on an open `U`, and
   `supp u ⊆ L ⊆ U` with `L` compact, then `[u]^ω = V_W(u; U)`. In one direction a test field of
   Tau Ceti's is admissible for us, because off `U` it vanishes and `0 ≤ ω`. In the other, a field
   of ours is cut off by `χ`, with `χ = 1` near `L` and `tsupport χ ⊆ U`.
2. **Weight** (§4). Given `ω` positive and `C¹` on `V ⊇ L`, take `W = −log(χω + 1 − χ)` for a
   smooth cutoff `χ ∈ [0, 1]` with `tsupport χ ⊆ V` and `χ = 1` on an open `U ⊇ L`. This `W` is
   `C¹` on `ℂ` and `e^{−W} = ω` on `U`.
3. **Chain** (§5). For `A` of locally finite perimeter in `U`:
   - `V_W(𝟙_A; U) = ∫_{∂*A} e^{−W} dμHE[1]` (Tau Ceti; De Giorgi);
   - `= ∫_{∂*A} ω dμHE[1]`, since `∂*A ⊆ U`;
   - `= ∫_{∂ᵉA ∩ U} ω dμHE[1]` (Federer);
   - `= ∫_{∂ᵉA} ω dμHE[1]`, since `∂ᵉA ⊆ frontier A ⊆ closure A ⊆ L ⊆ U`;
   - `= ∫_{∂_*A} ω dμH[1]`, since `μHE[1] = μH[1]` and `∂ᵉA = ∂_*A` (a circle is Lebesgue null).
4. **Finite perimeter.** `hper` gives `[𝟙_A]_BV = TauCeti.totalVariationOn volume ⊤ 𝟙_A < ∞`,
   hence the local finiteness `hfin` that Tau Ceti requires, with the open set `⊤` for every
   compact set.

**Difference from the paper.** The paper (p. 13) derives (24) from [4, Thm 3.84] applied to
`∇(ω𝟙_A)`, which belongs to its printed definition of `[f]^ω` (N-02). With the corrected
definition, (24) follows from three facts:
- `[𝟙_A]^ω = ∫ ω d|D𝟙_A|`;
- De Giorgi: `|D𝟙_A| = ℋ¹⌊∂*A`;
- Federer: `ℋ¹(∂_*A \ ∂*A) = 0`.

**Hypotheses of the pinned statement.**
- `hω0` is needed. If `ω(z₀) < 0` somewhere, no field is admissible, so the left side is `0`
  while the right side can be positive.
- `hV`, `hω`, `hωpos`, `hL`, `hLV`, `hA`, `hAL` are used by the Tau Ceti route, whose weighted
  variation needs a `C¹` log-weight. Unformalized remark: for `A` of finite perimeter, continuity
  and nonnegativity of `ω` near `L` should suffice, since `[𝟙_A]^ω = ∫ ω d|D𝟙_A|` for continuous
  `ω ≥ 0`. The `hper`-free version below uses a positive lower bound of `ω` on `L`.
- `hper` is used in the proof but is **mathematically superfluous**. By Federer's criterion
  `P(A) ≤ ℋ¹(∂ᵉA)` (`TauCeti.perimeter_le_euclideanHausdorffMeasure_essentialBoundary_inter`),
  both sides of (24) are `∞` when `A` has infinite perimeter. Hence the additional theorem
  `CS.weightedVariation_indicator_eq_lintegral` (§6), with all the pinned hypotheses except
  `hper`. It is proved by case analysis on `hper`, calling the pinned theorem in the finite case.
  See Requests R1, R2: Theorem 1.1 then holds in its printed form, with `ℋ¹(∂_*A)`, for every
  Borel `A ⋐ S̊_Q`.

**Lean pitfalls for anyone editing this file.**
- `A.indicator fun _ => 1` (ours) and `A.indicator 1` (Tau Ceti) agree by `rfl` but not
  syntactically. Use `change` or `show` before `rw`.
- Our integrand is `u z * divergence ψ z`; Tau Ceti's is `divergenceCLM Y z * u z`. The proofs
  use `mul_comm`.
- `hψc.smul_left` must be given `(f := χ)` explicitly. Otherwise unifying `χ • ψ` with
  `fun z => χ z • ψ z` times out (`whnf`, 200000 heartbeats).
- `Filter.EventuallyEq.inter` is deprecated. Use `Filter.EventuallyEqSet.inter`, for example
  `Filter.EventuallyEqSet.rfl.inter h`.

## 2. `ℂ` as a Euclidean plane

### 2.1 `divergence_eq_trace`
`divergence ψ z = trace (Dψ(z))`. Take the orthonormal basis `b = (1, I)`
(`Complex.orthonormalBasisOneI`).
- `LinearMap.trace_eq_sum_inner` gives `trace T = ⟪1, T 1⟫ + ⟪I, T I⟫`, using `Fin.sum_univ_two`.
- `Complex.inner` gives `⟪w, z⟫_ℝ = (conj w · z).re`, so `⟪1, a⟫ = a.re` and
  `⟪I, a⟫ = (−I a).re = a.im`.
- Proof: `rw [LinearMap.trace_eq_sum_inner _ Complex.orthonormalBasisOneI, Fin.sum_univ_two];
  simp [divergence, Complex.inner]`.

### 2.2 `euclideanHausdorffMeasure_finrank_sub_one`
Rewrite `Complex.finrank_real_complex`, so `2 − 1 = 1`, then apply
`Measure.euclideanHausdorffMeasure_one` (Tau Ceti: `μHE[1] = μH[1]` on every extended metric
space).

### 2.3 `measureTheoreticBoundary_eq_essentialBoundary` (for every `A`, measurable or not)
For every `z` and `r`, both quotients `volume (A ∩ B) / volume B` agree for `B = ball z r` and
`B = closedBall z r`:
- denominators: `Measure.addHaar_closedBall_eq_addHaar_ball` (Mathlib, `ℂ` nontrivial);
- numerators: `measure_congr (Filter.EventuallyEqSet.rfl.inter
  (Measure.addHaar_closedBall_ae_eq_ball volume z r))`, since `closedBall =ᵐ ball` (Tau Ceti).

This holds as an equality of functions of `r` (`funext`), so the two `Tendsto` statements coincide.
Unfold `TauCeti.mem_essentialBoundary`, `mem_essentialInterior`, `mem_essentialExterior` and
`HasDensityAt` (twice), rewrite with the function equality, and finish with `rfl` (the membership
of `measureTheoreticBoundary` in the intersection of two `setOf` sets is the conjunction).

### 2.4 `measureTheoreticBoundary_subset_closure`
By 2.3, this is `TauCeti.essentialBoundary_subset_frontier` (any measure) followed by
`frontier_subset_closure`.

## 3. The dictionary

### 3.1 `weightedVariation_one_eq_totalVariationOn`
`[u]^1 = TauCeti.totalVariationOn volume ⊤ u` for every `u`, by `le_antisymm`.
- (≤) Let `ψ` be admissible for weight 1. The test field
  `φ : TestFunction (⊤ : Opens ℂ) ℂ (⊤ : ℕ∞) := ⟨ψ, hψ, hψc, subset_univ _⟩` has `‖φ‖ ≤ 1`, so
  `TauCeti.ofReal_integral_le_totalVariationOn φ hψ1` applies. The integrands agree pointwise
  (`TestFunction.divergenceCLM_apply`, `divergence_eq_trace`, `mul_comm`, then `rfl` for the
  coercion of `φ`), via `integral_congr_ae (ae_of_all _ …)`.
- (≥) Use `TauCeti.totalVariationOn_le_iff`. Each `φ ∈ 𝓓(⊤, ℂ)` with `‖φ‖ ≤ 1` is admissible for
  us via `φ.contDiff`, `φ.hasCompactSupport` and `le_iSup_of_le` four times, and the integrands
  agree as before.

### 3.2 `tauCeti_weightedVariation_le_weightedVariation` (needs `hω0`; no support condition)
Rewrite with `TauCeti.weightedVariation_eq_iSup_norm_le_exp_neg hW hu`, which needs `W` `C¹` and
`u` locally integrable on `U`. Take `Y ∈ 𝓓(U, ℂ)` with `‖Y z‖ ≤ e^{−W z}` for all `z`.
- If `z ∈ U`, then `e^{−W z} = ω z`, so `‖Y z‖ ≤ ω z`.
- If `z ∉ U`, then `z ∉ tsupport Y` (`Y.tsupport_subset`), so `Y z = 0`
  (`image_eq_zero_of_notMem_tsupport`) and `‖Y z‖ = 0 ≤ ω z` by `hω0`.

So `Y` is admissible for `ω`, using `Y.contDiff` (`C^∞`) and `Y.hasCompactSupport`, and the
integrands agree as in 3.1.

### 3.3 `weightedVariation_le_tauCeti_weightedVariation` (needs `supp u ⊆ L` compact `⊆ U`)
Take `χ` from `hL.exists_contDiff_cutoff_eventuallyEq_one U.isOpen hLU`: `χ` is `C^∞` with values
in `[0, 1]`, `χ = 1` near every point of `L`, and `tsupport χ ⊆ U`. Let `ψ` be admissible for
`ω` and set `φ = fun z => χ z • ψ z`. Then:
- `φ` is `C¹`: `(hχ.of_le _).smul (hψ.of_le _)`;
- `φ` has compact support: `hψc.smul_left (f := χ)`;
- `tsupport φ ⊆ U`: `tsupport_smul_subset_left` followed by `hχU`;
- `‖φ z‖ ≤ e^{−W z}` for all `z`. On `U`, `‖φ z‖ = χ z ‖ψ z‖ ≤ ‖ψ z‖ ≤ ω z = e^{−W z}`. Off `U`,
  `χ z = 0`, so `φ z = 0 ≤ e^{−W z}`.

So `TauCeti.ofReal_integral_trace_fderiv_mul_le_weightedVariation hW hu hφ hφc hφU hφW` bounds
`ofReal (∫ trace(Dφ) · u)` by `V_W(u; U)`. The integrands equal `u · div ψ` pointwise:
- where `u z = 0` both vanish (`simp`);
- otherwise `z ∈ L`, so `φ =ᶠ[𝓝 z] ψ`, hence `fderiv ℝ φ z = fderiv ℝ ψ z`
  (`Filter.EventuallyEq.fderiv_eq`); then apply `divergence_eq_trace` and `mul_comm`.

No integrability is needed, because the integrands are equal.

### 3.4 `weightedVariation_eq_tauCeti_weightedVariation`
`le_antisymm` of 3.3 and 3.2.

## 4. The weight: `exists_contDiff_exp_neg_eq`
Take `χ` from `hL.exists_contDiff_cutoff hV hLV`: `C^∞`, values in `[0, 1]`,
`L ⊆ interior (χ ⁻¹' {1})`, `tsupport χ ⊆ V`. Put `ω̃ = χ • ω + (1 − χ)` and
`U = interior (χ ⁻¹' {1})`, which is open and contains `L`.
- **`ω̃` is `C¹`:** `hω.contDiff_smul_of_tsupport_subset hV hχ1.contDiffOn hχV` (Tau Ceti; `χ ω` is
  `C¹` on `ℂ` because `tsupport χ ⊆ V` and `ω` is `C¹` on `V`), plus `contDiff_const.sub hχ1`.
- **`ω̃ > 0` everywhere:**
  - If `z ∈ V` and `χ z < 1`: `χ z ω z ≥ 0` and `1 − χ z > 0`.
  - If `z ∈ V` and `χ z = 1`: `ω̃ z = ω z > 0`.
  - If `z ∉ V`: `χ z = 0` (`image_eq_zero_of_notMem_tsupport`), so `ω̃ z = 1`.
- **`W = −log ω̃`:** `W` is `C¹` by `(hω̃.log fun z => (hpos z).ne').neg`. On `U`, `χ = 1`
  (`interior_subset`), so `e^{−W} = e^{log ω̃} = ω̃ = ω` by `neg_neg`, `Real.exp_log` and `simp`.

## 5. Equation (24)

### 5.1 `setLIntegral_reducedBoundary_eq`
Assume `hu : LocallyIntegrableOn (A.indicator 1) U` and `hfin`, the local finiteness of
`TauCeti.totalVariationOn` on `U` as in Tau Ceti. Let `hn : 2 ≤ finrank ℝ ℂ`, which follows by
rewriting with `Complex.finrank_real_complex`. Then:
1. `setLIntegral_congr_fun TauCeti.measurableSet_reducedBoundary` with
   `hWU z (TauCeti.reducedBoundary_subset hz)` replaces `e^{−W}` by `ω` on `∂*A ⊆ U`.
   The reduced boundary is measurable; for the essential boundary no measurability lemma
   exists, so the swap must be done on `∂*A`.
2. `← setLIntegral_congr (TauCeti.essentialBoundary_inter_ae_eq_reducedBoundary hn hu hfin)`
   (Federer) replaces `∂*A` by `∂ᵉA ∩ U`. `setLIntegral_congr` needs no measurability.
3. `inter_eq_left.2 hsub`, where
   `hsub : ∂ᵉA ⊆ U := essentialBoundary_subset_frontier.trans (frontier_subset_closure.trans
   ((closure_minimal hAL hL.isClosed).trans hLU))`.
4. `euclideanHausdorffMeasure_finrank_sub_one`, then
   `measureTheoreticBoundary_eq_essentialBoundary`.

### 5.2 `weightedVariation_indicator_eq_lintegral_of_exp_neg_eq`
`hu := ((locallyIntegrable_const 1).indicator hA).locallyIntegrableOn _`. Then:
1. `change weightedVariation ω (A.indicator 1) = _`.
2. Rewrite with 3.4, using `support_indicator_subset.trans hAL`.
3. `change TauCeti.weightedPerimeter W U A = _`.
4. Rewrite with `TauCeti.weightedPerimeter_eq_lintegral_reducedBoundary hW hn hu hfin`.
5. Finish with 5.1.

### 5.3 `weightedVariation_indicator_eq_lintegral_of_ne_top` (pinned)
Obtain `U, W` from §4. Then apply 5.2 with
`hfin := fun K _ _ => ⟨⊤, by simp, ?_⟩`, where `?_` is closed by
`rw [← weightedVariation_one_eq_totalVariationOn]; exact hper`.
The open set in Tau Ceti's local finiteness need not lie in `U`.

## 6. Sets of infinite perimeter

### 6.1 `weightedVariation_eq_top_of_weightedVariation_one_eq_top`
Rewrite with 3.4. `TauCeti.exists_mul_totalVariationOn_le_weightedVariation hW hL hLU` gives an
open `U' ⊇ L` and `m : ℝ≥0`, `m ≠ 0`, with `m · TV(U', v) ≤ V_W(v; U)` for every `v` locally
integrable on `U`. By `TauCeti.weightedVariation_zero_weight` and 3.4 at `(ω, W, U) := (1, 0, U')`
(using `contDiff_zero_fun`, and `simp` for `e^{−0} = 1`), `TV(U', u) = V_0(u; U') = [u]^1 = ⊤`.
Then `ENNReal.mul_top` and `top_le_iff` conclude.

### 6.2 `lintegral_measureTheoreticBoundary_eq_top` (Federer's criterion)
1. `TauCeti.perimeter volume ⊤ A = ⊤`: by `TauCeti.perimeter_def` and 3.1, it equals `htop`.
2. `TauCeti.perimeter_le_euclideanHausdorffMeasure_essentialBoundary_inter ⊤ hA.nullMeasurableSet`
   gives `⊤ ≤ μHE[1](∂ᵉA ∩ univ)`, using `Opens.coe_top`, `inter_univ`, 2.2 and 2.3. Hence
   `μH[1](∂_*A) = ⊤`.
3. `hL.exists_forall_le' hω hωpos` gives `m > 0` with `m ≤ ω` on `L`.
4. Pointwise, `L.indicator (fun _ => ofReal m) ≤ ofReal ∘ ω` (`indicator_of_mem`,
   `indicator_of_notMem`). By `lintegral_mono`, `lintegral_indicator_const hL.measurableSet`,
   `Measure.restrict_apply hL.measurableSet` and `inter_eq_right.2 (∂_*A ⊆ L)` (2.4 and
   `closure_minimal`), the integral is at least `ofReal m · ⊤ = ⊤`.

No measurability of `∂_*A` or of `ω` is needed.

### 6.3 `weightedVariation_indicator_eq_lintegral`
`by_cases hper`. If it holds, apply 5.3. Otherwise (`not_ne_iff`):
- obtain `U, W` from §4;
- the left side is `⊤` by 6.1, with `(locallyIntegrable_const 1).indicator hA` and
  `support_indicator_subset.trans hAL`;
- the right side is `⊤` by 6.2, with `hω.continuousOn.mono hLV` and `hωpos ∘ hLV`.

## 7. Lean statements (verbatim from `CountingStatistics/Perimeter.lean`)

```lean
/-! ### `ℂ` as a two-dimensional Euclidean space -/

/-- The divergence `∂ₓ (Re ψ) + ∂ᵧ (Im ψ)` is the trace of the real derivative, the divergence of
Tau Ceti (`TestFunction.divergenceCLM_apply`). -/
theorem divergence_eq_trace (ψ : ℂ → ℂ) (z : ℂ) :
    divergence ψ z = LinearMap.trace ℝ ℂ (fderiv ℝ ψ z : ℂ →ₗ[ℝ] ℂ)

/-- On `ℂ`, the Euclidean Hausdorff measure of codimension one, `μHE[dim ℂ - 1]`, is the
one-dimensional Hausdorff measure `μH[1]` (`ℋ¹`). -/
theorem euclideanHausdorffMeasure_finrank_sub_one :
    (μHE[Module.finrank ℝ ℂ - 1] : Measure ℂ) = μH[1]

/-- The measure theoretic boundary `∂_* A` of the paper (p. 5), defined with open balls, is Tau
Ceti's essential boundary, defined with closed balls: in `ℂ` a circle is Lebesgue null. -/
theorem measureTheoreticBoundary_eq_essentialBoundary (A : Set ℂ) :
    measureTheoreticBoundary A = TauCeti.essentialBoundary volume A

/-- The measure theoretic boundary lies in the closure. -/
theorem measureTheoreticBoundary_subset_closure (A : Set ℂ) :
    measureTheoreticBoundary A ⊆ closure A

/-! ### Comparison with Tau Ceti's variations -/

/-- The unweighted variation `[u]_BV` is Tau Ceti's total variation of `u` on the whole plane. -/
theorem weightedVariation_one_eq_totalVariationOn (u : ℂ → ℝ) :
    weightedVariation (fun _ => 1) u = TauCeti.totalVariationOn volume ⊤ u

/-- Tau Ceti's weighted variation on `U` for the density `e^{-W}` is at most ours for a weight
`ω ≥ 0` equal to `e^{-W}` on `U`: its test fields, supported in `U` and bounded by `e^{-W}`, are
admissible for `ω`. -/
theorem tauCeti_weightedVariation_le_weightedVariation {ω W : ℂ → ℝ} (hω0 : ∀ z, 0 ≤ ω z)
    (hW : ContDiff ℝ 1 W) {U : Opens ℂ} (hWU : ∀ z ∈ U, Real.exp (-W z) = ω z) {u : ℂ → ℝ}
    (hu : LocallyIntegrableOn u U) :
    TauCeti.weightedVariation W U u ≤ weightedVariation ω u

/-- Our weighted variation of a function supported in a compact subset `L` of `U` is at most Tau
Ceti's weighted variation on `U` for the density `e^{-W}`, if `e^{-W} = ω` on `U`: a field bounded
by `ω` is cut off near `L`. -/
theorem weightedVariation_le_tauCeti_weightedVariation {ω W : ℂ → ℝ} (hW : ContDiff ℝ 1 W)
    {U : Opens ℂ} (hWU : ∀ z ∈ U, Real.exp (-W z) = ω z) {L : Set ℂ} (hL : IsCompact L)
    (hLU : L ⊆ U) {u : ℂ → ℝ} (hu : LocallyIntegrableOn u U) (huL : Function.support u ⊆ L) :
    weightedVariation ω u ≤ TauCeti.weightedVariation W U u

/-- **The dictionary.** For `u` supported in a compact subset of the open set `U`, a weight
`ω ≥ 0` and a global `C¹` function `W` with `e^{-W} = ω` on `U`, our weighted variation `[u]^ω` is
Tau Ceti's weighted variation `V_μ(u; U)` for the density `e^{-W}`. -/
theorem weightedVariation_eq_tauCeti_weightedVariation {ω W : ℂ → ℝ} (hω0 : ∀ z, 0 ≤ ω z)
    (hW : ContDiff ℝ 1 W) {U : Opens ℂ} (hWU : ∀ z ∈ U, Real.exp (-W z) = ω z) {L : Set ℂ}
    (hL : IsCompact L) (hLU : L ⊆ U) {u : ℂ → ℝ} (hu : LocallyIntegrableOn u U)
    (huL : Function.support u ⊆ L) :
    weightedVariation ω u = TauCeti.weightedVariation W U u

/-! ### The weight -/

/-- A weight that is positive and `C¹` on an open set `V` agrees, on an open neighbourhood `U` of
a compact subset `L` of `V`, with `e^{-W}` for a global `C¹` function `W`:
`W = -log (χ ω + 1 - χ)` for a smooth cutoff `χ` equal to `1` near `L` and supported in `V`. -/
theorem exists_contDiff_exp_neg_eq {ω : ℂ → ℝ} {V : Set ℂ} (hV : IsOpen V)
    (hω : ContDiffOn ℝ 1 ω V) (hωpos : ∀ z ∈ V, 0 < ω z) {L : Set ℂ} (hL : IsCompact L)
    (hLV : L ⊆ V) :
    ∃ U : Opens ℂ, L ⊆ U ∧ ∃ W : ℂ → ℝ, ContDiff ℝ 1 W ∧ ∀ z ∈ U, Real.exp (-W z) = ω z

/-! ### Equation (24) -/

/-- The integral of `e^{-W}` over the reduced boundary `∂^* A` against `μHE[1]` is the integral of
`ω` over the measure theoretic boundary `∂_* A` against `ℋ¹`, when `e^{-W} = ω` on the open set
`U` containing the closure of `A` (Federer's theorem: `∂^* A` and `∂_* A ∩ U` agree
`ℋ¹`-almost everywhere). -/
theorem setLIntegral_reducedBoundary_eq {ω W : ℂ → ℝ} {U : Opens ℂ}
    (hWU : ∀ z ∈ U, Real.exp (-W z) = ω z) {L : Set ℂ} (hL : IsCompact L) (hLU : L ⊆ U)
    {A : Set ℂ} (hAL : A ⊆ L) (hu : LocallyIntegrableOn (A.indicator (1 : ℂ → ℝ)) U)
    (hfin : ∀ K, IsCompact K → K ⊆ U →
      ∃ U' : Opens ℂ, K ⊆ (U' : Set ℂ) ∧ TauCeti.totalVariationOn volume U' (A.indicator 1) ≠ ⊤) :
    ∫⁻ z in TauCeti.reducedBoundary volume U A, ENNReal.ofReal (Real.exp (-W z))
        ∂μHE[Module.finrank ℝ ℂ - 1] =
      ∫⁻ z in measureTheoreticBoundary A, ENNReal.ofReal (ω z) ∂μH[1]

/-- (24) in Tau Ceti's setting: a global `C¹` function `W` with `e^{-W} = ω` on an open
neighbourhood `U` of the compact set `L ⊇ A`, and `A` of locally finite perimeter in `U`. -/
theorem weightedVariation_indicator_eq_lintegral_of_exp_neg_eq {ω W : ℂ → ℝ}
    (hω0 : ∀ z, 0 ≤ ω z) (hW : ContDiff ℝ 1 W) {U : Opens ℂ}
    (hWU : ∀ z ∈ U, Real.exp (-W z) = ω z) {L : Set ℂ} (hL : IsCompact L) (hLU : L ⊆ U)
    {A : Set ℂ} (hA : MeasurableSet A) (hAL : A ⊆ L)
    (hfin : ∀ K, IsCompact K → K ⊆ U →
      ∃ U' : Opens ℂ, K ⊆ (U' : Set ℂ) ∧ TauCeti.totalVariationOn volume U' (A.indicator 1) ≠ ⊤) :
    weightedVariation ω (A.indicator fun _ => 1) =
      ∫⁻ z in measureTheoreticBoundary A, ENNReal.ofReal (ω z) ∂μH[1]

/-- (24) for a set `A` of finite perimeter (De Giorgi, Federer), compactly contained in an open
set `V` on which the weight `ω ≥ 0` is positive and `C¹`. -/
theorem weightedVariation_indicator_eq_lintegral_of_ne_top {ω : ℂ → ℝ} (hω0 : ∀ z, 0 ≤ ω z) {V : Set ℂ}
    (hV : IsOpen V) (hω : ContDiffOn ℝ 1 ω V) (hωpos : ∀ z ∈ V, 0 < ω z) {L : Set ℂ}
    (hL : IsCompact L) (hLV : L ⊆ V) {A : Set ℂ} (hA : MeasurableSet A) (hAL : A ⊆ L)
    (hper : weightedVariation (fun _ => 1) (A.indicator fun _ => 1) ≠ ⊤) :
    weightedVariation ω (A.indicator fun _ => 1) =
      ∫⁻ z in measureTheoreticBoundary A, ENNReal.ofReal (ω z) ∂μH[1]

/-! ### Sets of infinite perimeter (blueprint, Request R1) -/

/-- If `[u]_BV = ∞` for `u` supported in a compact subset of `U`, then `[u]^ω = ∞` for every
weight `ω ≥ 0` equal on `U` to `e^{-W}`, `W` a global `C¹` function. -/
theorem weightedVariation_eq_top_of_weightedVariation_one_eq_top {ω W : ℂ → ℝ}
    (hω0 : ∀ z, 0 ≤ ω z) (hW : ContDiff ℝ 1 W) {U : Opens ℂ}
    (hWU : ∀ z ∈ U, Real.exp (-W z) = ω z) {L : Set ℂ} (hL : IsCompact L) (hLU : L ⊆ U)
    {u : ℂ → ℝ} (hu : LocallyIntegrable u) (huL : Function.support u ⊆ L)
    (htop : weightedVariation (fun _ => 1) u = ⊤) :
    weightedVariation ω u = ⊤

/-- **Federer's criterion, weighted form.** A measurable set `A ⊆ L` of infinite perimeter has
`∫_{∂_* A} ω dℋ¹ = ∞` for every weight `ω` continuous and positive on the compact set `L`. -/
theorem lintegral_measureTheoreticBoundary_eq_top {ω : ℂ → ℝ} {L : Set ℂ} (hL : IsCompact L)
    (hω : ContinuousOn ω L) (hωpos : ∀ z ∈ L, 0 < ω z) {A : Set ℂ} (hA : MeasurableSet A)
    (hAL : A ⊆ L) (htop : weightedVariation (fun _ => 1) (A.indicator fun _ => 1) = ⊤) :
    ∫⁻ z in measureTheoreticBoundary A, ENNReal.ofReal (ω z) ∂μH[1] = ⊤

/-- **(24) without the finite perimeter hypothesis** (NOTEBOOK N-20; pinned by the coordinator, R1 accepted; the finite-perimeter version is now the
helper `weightedVariation_indicator_eq_lintegral_of_ne_top`): for a
measurable set `A` compactly contained in an open set `V` on which the weight `ω ≥ 0` is positive
and `C¹`, `[𝟙_A]^ω_BV = ∫_{∂_* A} ω dℋ¹` in `[0, ∞]`. -/
theorem weightedVariation_indicator_eq_lintegral {ω : ℂ → ℝ} (hω0 : ∀ z, 0 ≤ ω z) {V : Set ℂ}
    (hV : IsOpen V) (hω : ContDiffOn ℝ 1 ω V) (hωpos : ∀ z ∈ V, 0 < ω z) {L : Set ℂ}
    (hL : IsCompact L) (hLV : L ⊆ V) {A : Set ℂ} (hA : MeasurableSet A) (hAL : A ⊆ L) :
    weightedVariation ω (A.indicator fun _ => 1) =
      ∫⁻ z in measureTheoreticBoundary A, ENNReal.ofReal (ω z) ∂μH[1]
```

## 8. NOTEBOOK candidates

1. **N-20 (update; G → settled).** (24) holds for every measurable `A ⋐ V`, with both sides `∞`
   when `A` has infinite perimeter (Federer's criterion `P(A) ≤ ℋ¹(∂ᵉA)`: Federer 4.5.11, EG
   §5.11).
   - The paper introduces (24) on p. 13 for indicators, "one particular class of functions of
     bounded variation", so finite perimeter is implicit there.
   - The unrestricted claim is Theorem 1.1, p. 5, for "any Borel set `A ⋐ S̊_Q`". Its
     `ℋ¹(∂_*A)` form (10) needs (24) also for sets of infinite perimeter, which Federer's
     criterion supplies.
   - Formalized: `weightedVariation_indicator_eq_lintegral`. Consequence: (10) holds as printed
     for every Borel `A ⋐ S̊_Q` (Request R2).
   - The limit in (10) always exists in `[0, ∞]`, and it is finite exactly when `A` has finite
     perimeter. This is the corrected reading of the p. 5 remark "the limit exists if and only
     if `A` is a Caccioppoli set" (N-16).
2. **(24), p. 13 (C; complements N-02).** The paper's justification, "[4, Theorem 3.84] for
   `∇(ω𝟙_A)`", belongs to its printed definition of `[f]^ω`, which measures `ω𝟙_A` (N-02). For
   the corrected definition the route is:
   - `[𝟙_A]^ω = ∫ ω d|D𝟙_A|`, for `ω ≥ 0` continuous;
   - De Giorgi: `|D𝟙_A| = ℋ¹⌊∂*A`;
   - Federer: `ℋ¹(∂_*A △ ∂*A) = 0`.
3. **p. 5 (C).** `∂_*A` is defined with open balls `B(z, r)`; Tau Ceti, Evans–Gariepy and Maggi
   use closed balls. They are equal because a circle is Lebesgue null
   (`measureTheoreticBoundary_eq_essentialBoundary`, for every `A`, measurable or not).
4. **p. 13, "positive C¹ weight [13]" (C).** The formal statement assumes `ω` positive and `C¹`
   on `V ⊇ L`, because Tau Ceti's weighted variation requires a `C¹` log-weight. For the paper's
   weight `ω = √ΔQ` this holds on `S̊_Q`, where `Q` is real analytic and `ΔQ > 0`. Unformalized
   remark: for sets of finite perimeter, `ω ≥ 0` continuous near `L` should suffice.

## 9. Requests

- **R1 (coordinator; README §4, pinned M02b).** Drop `hper` from the pinned
  `weightedVariation_indicator_eq_lintegral_of_ne_top`. The statement without it is proved as
  `weightedVariation_indicator_eq_lintegral`. If accepted:
  - give the pinned name the primed statement and body;
  - rename the current pinned proof to a helper (e.g. `…_of_ne_top`) and call it in the
    `hper` branch;
  - delete the primed theorem.

  Nothing else changes.
- **R2 (coordinator and M06/G2; pinned `theorem11_hausdorff`).** With R1, `hper` can be dropped
  from `theorem11_hausdorff`, giving the printed Theorem 1.1 in full. The proof is `theorem11`
  plus `weightedVariation_indicator_eq_lintegral` with `ω = √(qLap Q)` and `V = U`
  (`hQ.isOpen`). It needs:
  - `ContDiffOn ℝ 1 (fun z => √(qLap Q z)) U`, from `hQ.analyticOnNhd` (`qLap Q` analytic on
    `U`) and `hQ.qLap_pos` (`Real.sqrt` is smooth away from `0`);
  - positivity from `hQ.qLap_pos`.

  This route has not been tested in Lean. In particular the `ContDiffOn` step is left to M06.
- **R3 (coordinator; README §1 table, row "(24)").** "proved for `C¹` weights and all measurable
  sets (finite perimeter not needed; Federer's criterion)", and the row for Theorem 1.1
  accordingly if R2 is accepted.
- **R4 (information).** `Perimeter.lean` now imports
  `TauCeti.Analysis.BoundedVariation.Slicing.Criterion`, `…Weighted.ReducedBoundary`,
  `TauCeti.Analysis.Calculus.BumpFunction.Cutoff` and `TauCeti.Geometry.Euclidean.Volume.Measure`
  instead of `DeGiorgi`, `EssentialBoundary` and `Weighted.VariationMeasure`, which the new
  imports contain. Building them added 10 Tau Ceti modules to the shared package build (about
  16 s).
- **R5 (suggestion to M02/G2, `BV.lean`; name-checked only, not tested).** The dictionary
  `weightedVariation_eq_tauCeti_weightedVariation` transports Tau Ceti's weighted BV toolbox to
  `[·]^ω`, but only for functions supported in a compact `L ⊆ U` with `ω = e^{−W}` on `U`, `W`
  of class `C¹` (from `exists_contDiff_exp_neg_eq`, which needs `ω` positive and `C¹` near `L`).
  Possible uses inside M06's setting, where `ω = √(qLap Q)` on the bulk:
  - (B4) lower semicontinuity: `TauCeti.weightedVariation_le_liminf`;
  - `[g]^ω = ∫ |∇g| ω` for `g ∈ C¹_c` supported in `L`:
    `HasWeakFDerivOn.variationMeasure_eq_withDensity` with
    `TauCeti.weightedVariation_eq_lintegral_variationMeasure`;
  - (B6) monotonicity in the weight, via `TauCeti.weightedVariation_eq_lintegral_variationMeasure`.

  The pinned M02 lemmas do **not** follow from the dictionary as stated:
  `weightedVariation_le_lintegral` holds for an arbitrary `ω`, and `lintegral_le_weightedVariation`
  assumes only `ω` continuous. Their direct proofs (integration by parts; test fields) remain
  necessary.
