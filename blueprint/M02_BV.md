# M02 — Weighted bounded variation (`BV.lean`, `BV/*.lean`)

**Paper.** Section 3, pp. 12–13 (definitions, (22)–(24)); the facts are used in Section 5,
pp. 23 (translation estimate), 26–29 (Lemma 5.7, Lemma 5.9, proof of Proposition 5.1).

**Files.** `CountingStatistics/BV/Basic.lean` (test fields, divergence, congruence, weight
monotonicity/homogeneity/localisation (B6), lower semicontinuity (B4)),
`CountingStatistics/BV/Mollify.lean` (mollification, (B5), duality, (B3)),
`CountingStatistics/BV/IBP.lean` (integration by parts, smooth test fields for (B2)),
`CountingStatistics/BV.lean` (pinned (B1), (B2); (B7)). Import order:
`Basic → Mollify → IBP → BV` (`BV.lean` also imports M02b `Perimeter.lean` for the bridge to
Tau Ceti).

**Depends on.** M00 `Defs.lean`: `weightedVariation`, `divergence`. M02b `Perimeter.lean`:
`weightedVariation_one_eq_totalVariationOn` (the bridge `[u]^1 = TauCeti.totalVariationOn volume ⊤ u`).
Mathlib; Tau Ceti: `TauCeti.tendsto_eLpNorm_normed_convolution_sub` (B5),
`TauCeti.lintegral_enorm_comp_add_sub_le_mul_totalVariationOn` (B7).

**Provides** (used by M06 `Bulk*.lean`, M07b `GinibreBulk.lean`):
`IsTestField`, `weightedVariation_eq_iSup`, `ofReal_integral_le_weightedVariation`,
`weightedVariation_le_of_forall`, `weightedVariation_congr_ae`, `weightedVariation_mono`,
`weightedVariation_const_mul`, `weightedVariation_le_of_le_on`, `weightedVariation_le_liminf`,
`mollify`, `stdBump`, `tendsto_stdBump_rOut`, `contDiff_mollify`, `support_mollify_subset`,
`tsupport_mollify_subset`, `hasCompactSupport_mollify`, `integrable_mollify`,
`lintegral_mollify_le`, `mollify_sub`, `mollify_comp_add_right`,
`tendsto_lintegral_mollify_sub`, `weightedVariation_mollify_le`,
`weightedVariation_mollify_le_mul`, `weightedVariation_le_lintegral` (B1),
`lintegral_le_weightedVariation` (B2, corrected), `weightedVariation_eq_lintegral`,
`lintegral_norm_sub_comp_add_le` (B7).

## 0. Summary of problems found (read first)

1. **The first pin of (B2) was false (resolved).** It assumed `0 < ω` only on `tsupport g`,
   but test fields must satisfy `‖ψ z‖ ≤ ω z` for *all* `z`: if `ω z₀ < 0` somewhere, there is
   no test field and `[g]^ω = 0`, while the left side can be positive (counterexample:
   `ω z = 2 - ‖z‖`, `g` a bump with `tsupport g = closedBall 0 1`). The coordinator replaced
   the pin (commit `196c535`) by the corrected form with `Continuous ω`, `∀ z, 0 ≤ ω z` and no
   `hpos`; this is the statement proved in §5.3.
2. Every weight-comparison statement needs `0 ≤ ω₂` **everywhere** (README §5.2 (B6) omits it):
   the localisation lemma `weightedVariation_le_of_le_on` has `h₂ : ∀ z, 0 ≤ ω₂ z`.
3. Mathlib has no `L¹` convergence of mollifiers; Tau Ceti does
   (`TauCeti.tendsto_eLpNorm_normed_convolution_sub`, same convolution convention as `mollify`),
   and (B5) is **proved** in the scaffold from it. (B7) is **proved** from Tau Ceti's translation
   estimate through M02b's bridge; it needs only `Integrable f` (no compact support).

## 1. Overview

The weighted variation is (Defs.lean, corrected definition, NOTEBOOK N-02)
`[f]^ω = ⨆ { ofReal (∫ f div ψ dx dy) : ψ ∈ C_c^∞(ℂ, ℂ), ‖ψ z‖ ≤ ω z ∀ z }`.
The paper's (22)–(23) ("there are `f_j ∈ C_c^∞` with `f_j → f` in `L¹` and
`∫ |∇f_j| ω → [f]^ω`") are replaced by the toolbox below, which is exactly what Section 5 needs:

* (B1) `[g]^ω ≤ ∫ |∇g| ω` for `g ∈ C¹_c` (integration by parts);
* (B2) `∫ |∇g| ω ≤ [g]^ω` for `g ∈ C¹_c`, `ω` continuous and `≥ 0` (smooth test fields
  approximating `-ω ∇g / |∇g|`);
* (B3) mollification `f_φ = ρ_φ ⋆ f` does not increase the variation, up to the change of the
  weight on a `φ.rOut`-neighbourhood: `[f_φ]^ω ≤ [f]^{ω'}` if `ω x ≤ ω' y` for
  `dist x y < φ.rOut`; localised multiplicative form `[f_φ]^ω ≤ (1 + η) [f]^ω`;
* (B4) lower semicontinuity under `L¹` convergence;
* (B5) `‖f_φ - f‖₁ → 0` as `φ.rOut → 0` (Tau Ceti);
* (B6) localisation: only the weight on a neighbourhood of the support matters;
  homogeneity `[f]^{cω} = c [f]^ω`;
* (B7) `∫ |f(z + h) - f(z)| dz ≤ |h| [f]^1` for `f ∈ L¹` (Tau Ceti).

Together (B1), (B2), (B3), (B5) give the paper's (23) for `f` supported in a compact set on a
neighbourhood of which `ω` is continuous and bounded below (`∫|∇f_φ| ω = [f_φ]^ω ≤ (1 + η)[f]^ω`,
and `[f]^ω ≤ liminf [f_φ]^ω` by (B4)); this is how M06 uses them. (24) is M02b
(`Perimeter.lean`), not here.

**Notation.** `‖·‖ₑ` is the extended norm; `‖f‖₁ = ∫⁻ ‖f z‖ₑ` (volume, `dx dy`);
`I_ω(g) = ∫⁻ z, ‖fderiv ℝ g z‖ₑ * ofReal (ω z)`; `Dg z = fderiv ℝ g z : ℂ →L[ℝ] ℝ`;
`ρ_φ = φ.normed volume` for `φ : ContDiffBump (0 : ℂ)`, `r_φ = φ.rOut`;
`f_φ = mollify φ f = ρ_φ ⋆[lsmul ℝ ℝ, volume] f`, so `f_φ x = ∫ t, ρ_φ t • f (x - t)`.
Facts on `ρ_φ` (`Mathlib/Analysis/Calculus/BumpFunction/Normed.lean`):
`ContDiffBump.nonneg_normed`, `integral_normed` (`∫ ρ_φ = 1`), `support_normed_eq`
(`= ball 0 r_φ`), `tsupport_normed_eq`, `hasCompactSupport_normed`, `contDiff_normed`,
`continuous_normed`, `integrable_normed`, `normed_neg` (`ρ_φ (-x) = ρ_φ x`).

**Tau Ceti.** (B5) and (B7) come from Tau Ceti (the latter via M02b's bridge
`weightedVariation_one_eq_totalVariationOn`). Tau Ceti also has unweighted counterparts of
(B4) (`TauCeti.totalVariationOn_le_liminf_of_tendsto_L1`), (B3) with `ω = ω' = 1`
(`TauCeti.totalVariationOn_convolution_le`) and (B1)+(B2) with `ω = 1`
(`LocallyLipschitzOn.totalVariationOn_eq_setLIntegral_enorm_fderiv`); M06 needs the weighted
forms, and Tau Ceti's weighted theory requires a `C¹` weight `e^{-W} > 0` everywhere, whereas
`√ΔQ` is only continuous and may vanish off the bulk, so the weighted items are proved here.

## 2. `BV/Basic.lean`

### 2.1 `IsTestField`, `weightedVariation_eq_iSup`, `ofReal_integral_le_weightedVariation`, `weightedVariation_le_of_forall`, `IsTestField.nonneg` — **proved in the scaffold**
`IsTestField ω ψ := ContDiff ℝ (⊤ : ℕ∞) ψ ∧ HasCompactSupport ψ ∧ ∀ z, ‖ψ z‖ ≤ ω z`.
`weightedVariation_eq_iSup`: `simp only [weightedVariation, IsTestField, iSup_and]`. The other
two are `le_iSup₂` / `iSup₂_le` after this rewrite. `IsTestField.nonneg`:
`(norm_nonneg _).trans (hψ.2.2 z)`.

### 2.2 `continuous_divergence`
`hψ : ContDiff ℝ 1 ψ` gives `hψ.continuous_fderiv one_ne_zero : Continuous (fderiv ℝ ψ)`.
Then `z ↦ fderiv ℝ ψ z 1` is continuous (`Continuous.clm_apply h continuous_const`), so is its
real part (`Complex.continuous_re.comp`), similarly with `Complex.I` and `Complex.continuous_im`;
add. (`divergence ψ z = (fderiv ℝ ψ z 1).re + (fderiv ℝ ψ z I).im`; unfold with
`simp only [divergence]`.)

### 2.3 `hasCompactSupport_divergence`
`HasCompactSupport.mono (hψ.fderiv (𝕜 := ℝ)) h` with
`h : support (divergence ψ) ⊆ support (fderiv ℝ ψ)`: if `fderiv ℝ ψ z = 0` then
`divergence ψ z = 0` (`simp [divergence, hz]`); contrapositive with `Function.mem_support`.
(`HasCompactSupport.fderiv`: `Mathlib/Analysis/Calculus/FDeriv/Const.lean`.)

### 2.4 `divergence_congr_of_eventuallyEq`
`unfold divergence; rw [h.fderiv_eq]` (`Filter.EventuallyEq.fderiv_eq`).

### 2.5 `divergence_const_smul`
`fderiv_const_smul (hψ z) c : fderiv ℝ (fun x => c • ψ x) z = c • fderiv ℝ ψ z` (needs
`DifferentiableAt ℝ ψ z`, from `hψ z`). Then `(c • L) v = c • L v`,
`(c • w).re = c * w.re` (`Complex.smul_re`, `smul_eq_mul`), same for `im`; `ring`.

### 2.6 `integrable_mul_divergence`
`d := divergence ψ` is continuous (2.2) with compact support (2.3), hence bounded:
`obtain ⟨B, hB⟩ := (continuous_divergence hψ).bounded_above_of_compact_support
(hasCompactSupport_divergence hψc)` (gives `∀ x, ‖d x‖ ≤ B`). Then
`hf.mul_bdd (continuous_divergence hψ).aestronglyMeasurable (ae_of_all _ hB)`
(`MeasureTheory.Integrable.mul_bdd`; check the argument order with `#check`).

### 2.7 `weightedVariation_congr_ae`, `weightedVariation_mono` — **proved in the scaffold**

### 2.8 `weightedVariation_const_mul` (B6, homogeneity)
Statement: `0 ≤ c → weightedVariation (fun z => c * ω z) f = ofReal c * weightedVariation ω f`.
* **Case `c = 0`.** RHS `= 0 * _ = 0` (`zero_mul`). LHS `≤ 0` by
  `weightedVariation_le_of_forall`: a test field for the weight `0 * ω` satisfies
  `‖ψ z‖ ≤ 0`, so `ψ = 0` (`funext`, `norm_le_zero_iff`), `divergence 0 = 0`
  (`simp [divergence]`, `fderiv_const`), integral `0`, `ofReal 0 = 0`.
* **Case `c > 0`.** First the auxiliary inequality, for every `c > 0` and every weight `ω`:
  `(⋆) weightedVariation (fun z => c * ω z) f ≤ ofReal c * weightedVariation ω f`.
  Let `ψ` be a test field for `c ω`. Then `ψ' := fun z => c⁻¹ • ψ z` is a test field for `ω`
  (`contDiff_const.smul hψ.1`; `hψ.2.1.smul_left`; `‖c⁻¹ • ψ z‖ = c⁻¹ ‖ψ z‖ ≤ c⁻¹ c ω z`
  by `norm_smul`, `Real.norm_of_nonneg`). Since `ψ = fun z => c • ψ' z` (`smul_inv_smul₀`),
  `divergence ψ z = c * divergence ψ' z` (2.5), so `∫ f div ψ = c * ∫ f div ψ'`
  (`integral_const_mul` after `mul_left_comm`). Hence
  `ofReal (∫ f div ψ) = ofReal c * ofReal (∫ f div ψ')` (`ENNReal.ofReal_mul hc.le`)
  `≤ ofReal c * [f]^ω` (`mul_le_mul_left'` and 2.1).
  For `≥`: `(⋆)` with `c⁻¹` and the weight `c ω` gives `[f]^ω ≤ ofReal c⁻¹ [f]^{cω}` (the weights
  agree by `funext`, `inv_mul_cancel_left₀`); multiply by `ofReal c` and use
  `ofReal c * ofReal c⁻¹ = 1` (`← ENNReal.ofReal_mul`, `mul_inv_cancel₀`, `ENNReal.ofReal_one`).

### 2.9 `exists_smooth_cutoff`
`K` compact, `W` open, `K ⊆ W`. Get `δ > 0`, `cthickening δ K ⊆ W`
(`hK.exists_cthickening_subset_open hW hKW`). Put `t := cthickening (δ/2) K`. Then
`K ⊆ thickening (δ/2) K ⊆ interior t` (`self_subset_thickening (half_pos hδ) K`,
`thickening_subset_interior_cthickening`). Apply the smooth Urysohn lemma
`exists_contMDiffMap_one_nhds_of_subset_interior 𝓘(ℝ, ℂ) (n := ⊤) hK.isClosed hsub`
(`Mathlib/Geometry/Manifold/PartitionOfUnity.lean`; `ℂ` is `T2`, normal, σ-compact,
finite-dimensional): `F : C^⊤⟮𝓘(ℝ, ℂ), ℂ; 𝓘(ℝ, ℝ), ℝ⟯` with `∀ᶠ x in 𝓝ˢ K, F x = 1`,
`∀ x ∉ t, F x = 0`, `∀ x, F x ∈ Icc 0 1`. Put `χ := ⇑F`:
* smooth: `contMDiff_iff_contDiff.mp F.contMDiff` (`Mathlib/Geometry/Manifold/ContMDiff/
  NormedSpace.lean`); adjust `∞`/`(⊤ : ℕ∞)` coercions if needed;
* `tsupport χ ⊆ t` (`closure_minimal`; support `⊆ t`; `isClosed_cthickening`), and
  `t ⊆ cthickening δ K ⊆ W` (`cthickening_mono`);
* `HasCompactSupport χ`: `IsCompact.of_isClosed_subset hK.cthickening (isClosed_tsupport _) _`;
* bounds from `Icc`; `χ =ᶠ[𝓝 z] 1` for `z ∈ K`: `h.filter_mono (nhds_le_nhdsSet hz)`.
*Fallback* (if the manifold API is awkward): `χ := mollify φ ((cthickening (δ/2) K).indicator 1)`
with `φ.rOut = δ/4` is smooth, `= 1` on `thickening (δ/4) K`, supported in
`cthickening (3δ/4) K`; but `mollify` lives in `BV/Mollify.lean`, so this would require moving
the cutoff and 2.10 there (allowed: report it).

### 2.10 `weightedVariation_le_of_le_on` (B6, localisation)
Hypotheses: `K` compact, `W` open, `K ⊆ W`, `support f ⊆ K`, `∀ z, 0 ≤ ω₂ z`,
`∀ z ∈ W, ω₁ z ≤ ω₂ z`. Use `weightedVariation_le_of_forall`; let `ψ` be a test field for `ω₁`.
Take `χ` from 2.9 and `ψ' := fun z => χ z • ψ z`.
* `IsTestField ω₂ ψ'`: smooth (`hχ.smul hψ.1`), compact support (`hψ.2.1.smul_left`). Norm:
  for `z ∈ W`, `‖χ z • ψ z‖ = χ z ‖ψ z‖ ≤ ‖ψ z‖ ≤ ω₁ z ≤ ω₂ z` (`0 ≤ χ z ≤ 1`); for `z ∉ W`,
  `z ∉ tsupport χ`, so `χ z = 0` (`image_eq_zero_of_notMem_tsupport`) and `0 ≤ ω₂ z`.
* `∫ f div ψ' = ∫ f div ψ`: pointwise equality of the integrands. If `f z = 0` both are `0`.
  Otherwise `z ∈ K`, so `χ =ᶠ[𝓝 z] 1`, hence `ψ' =ᶠ[𝓝 z] ψ` (`.mono fun x hx => by simp [hx]`)
  and `divergence ψ' z = divergence ψ z` (2.4).
* Conclude with 2.1. (No integrability of `f` is needed.)

### 2.11 `weightedVariation_le_liminf` (B4)
Hypotheses: `Integrable f`, `∀ k, Integrable (F k)`, `∫⁻ ‖F k - f‖ₑ → 0`.
`rw [weightedVariation_eq_iSup]; refine iSup₂_le fun ψ hψ => ?_`. Let `d := divergence ψ`,
bounded by `B ≥ 0` (2.6).
1. `Tendsto (fun k => ∫ F k * d) atTop (𝓝 (∫ f * d))`: `MeasureTheory.tendsto_integral_of_L1`
   (`Mathlib/MeasureTheory/Integral/Bochner/Basic.lean`; check its argument list) applied to
   `fun z => f z * d z` and `fun k z => F k z * d z` (integrable by 2.6). Its `L¹` hypothesis:
   `‖F k z * d z - f z * d z‖ₑ = ‖F k z - f z‖ₑ * ‖d z‖ₑ ≤ ‖F k z - f z‖ₑ * ofReal B`
   (`sub_mul`, `eNorm_mul`), so the lintegral is `≤ (∫⁻ ‖F k - f‖ₑ) * ofReal B`
   (`lintegral_mono`, `lintegral_mul_const'`) `→ 0` (`ENNReal.Tendsto.mul_const`); squeeze
   (`tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => zero_le _) hle`).
2. `ENNReal.tendsto_ofReal h1`, so `ofReal (∫ f d) = liminf (fun k => ofReal (∫ F k d))`
   (`Filter.Tendsto.liminf_eq`).
3. `liminf_le_liminf (Eventually.of_forall fun k => ofReal_integral_le_weightedVariation hψ (F k))`.

## 3. `BV/Mollify.lean`

`mollify` (generic codomain `E`) and `stdBump k` (radii `1/(k+2) < 1/(k+1)`) are implemented.
**Proved in the scaffold:** `mollify_apply` (`simp [mollify, convolution_def]`),
`tendsto_stdBump_rOut` (`tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)`), `contDiff_mollify`
(`φ.hasCompactSupport_normed.contDiff_convolution_left _ φ.contDiff_normed hf`), and (B5)
`tendsto_lintegral_mollify_sub` (from `TauCeti.tendsto_eLpNorm_normed_convolution_sub` with
`p = 1`, `memLp_one_iff_integrable`, `eLpNorm_one_eq_lintegral_eNorm`).

### 3.1 `support_mollify_subset`, `tsupport_mollify_subset`, `hasCompactSupport_mollify`
`support_convolution_subset : support (f ⋆[L, μ] g) ⊆ support f + support g` gives
`support f_φ ⊆ support ρ_φ + support f = ball 0 r + support f ⊆ ball 0 r + L`
(`φ.support_normed_eq`, `Set.add_subset_add_left hf`) `= L + ball 0 r` (`add_comm`)
`= thickening r L` (`add_ball_zero : s + ball 0 δ = thickening δ s`).
`tsupport`: `closure_mono` then `closure_thickening_subset_cthickening`.
Compact support: `IsCompact.of_isClosed_subset hL.cthickening (isClosed_tsupport _)
(tsupport_mollify_subset φ hf)`.

### 3.2 `integrable_mollify`
`φ.integrable_normed.integrable_convolution _ hf` (`MeasureTheory.Integrable.
integrable_convolution`; used exactly like this in the proof of (B5)).

### 3.3 `norm_mollify_le`
(`[CompleteSpace E]` is required by `dist_convolution_le`; used with `E = ℝ, ℂ`.)
`hb : ∀ y ∈ ball x r, ‖f y‖ ≤ b`. First `0 ≤ b`: `(norm_nonneg _).trans
(hb x (mem_ball_self φ.rOut_pos))`. Then `dist_convolution_le` (`Mathlib/Analysis/
Convolution.lean`) with `z₀ := 0`, `ε := b`, `R := r`:
`dist_convolution_le hb0 φ.support_normed_eq.subset φ.nonneg_normed φ.integral_normed hf
(fun y hy => by simpa [dist_zero_right] using hb y hy)`; then `dist_zero_right`.

### 3.4 `lintegral_mollify_le` (Young, `‖ρ‖₁ = 1`)
For every `x`: `‖f_φ x‖ₑ ≤ ∫⁻ t, ‖ρ t • f (x - t)‖ₑ` (`mollify_apply`,
`eNorm_integral_le_lintegral_eNorm`; valid also when the integrand is not integrable)
`= ∫⁻ t, ofReal (ρ t) * ‖f (x - t)‖ₑ` (`eNorm_smul`, `Real.eNorm_eq_ofReal (φ.nonneg_normed t)`).
Integrate in `x` and swap (`lintegral_lintegral_swap`; `AEMeasurable` of
`(x, t) ↦ ofReal (ρ t) * ‖f (x - t)‖ₑ` on `volume.prod volume`: `ρ` continuous, and
`f (x - t)` is a.e.-strongly measurable on the product by
`hf.comp_quasiMeasurePreserving (quasiMeasurePreserving_sub_of_right_invariant volume volume)`,
as in the proof of `MeasureTheory.AEStronglyMeasurable.convolution`):
`≤ ∫⁻ t, ofReal (ρ t) * ∫⁻ x, ‖f (x - t)‖ₑ` (`lintegral_const_mul'`)
`= ∫⁻ t, ofReal (ρ t) * ‖f‖₁` (`lintegral_sub_right_eq_self`)
`= (∫⁻ ofReal ρ) * ‖f‖₁ = ‖f‖₁` (`lintegral_mul_const'`; `∫⁻ ofReal ρ = ofReal (∫ ρ) = 1` by
`(ofReal_integral_eq_lintegral_ofReal φ.integrable_normed (ae_of_all _ φ.nonneg_normed)).symm`,
`φ.integral_normed`).

### 3.4b `enorm_mollify_sub_mollify_le` (Minkowski)
`f_φ z - f_φ w = ∫ t, ρ t • (f (z - t) - f (w - t))` (`mollify_apply`, `integral_sub` with the
integrability of 3.5, `smul_sub`); then `eNorm_integral_le_lintegral_eNorm`, `eNorm_smul`,
`Real.eNorm_eq_ofReal (φ.nonneg_normed t)`.

### 3.5 `mollify_sub`
`funext x`; by `mollify_apply`: `∫ ρ t • (f - g)(x - t) = ∫ ρ t • f (x - t) - ∫ ρ t • g (x - t)`
(`smul_sub`, `integral_sub`). Integrability of `t ↦ ρ t • f (x - t)` is
`ConvolutionExistsAt ρ f x (lsmul ℝ ℝ) volume`, from
`(φ.hasCompactSupport_normed.convolutionExists_left (lsmul ℝ ℝ) φ.continuous_normed
hf.locallyIntegrable) x` (`HasCompactSupport.convolutionExists_left`).

### 3.6 `mollify_comp_add_right`
`funext x; simp only [mollify_apply]; congr 1; funext t; rw [sub_add_eq_add_sub]`
(`x - t + h = x + h - t`).

### 3.7 `tendsto_lintegral_mollify_sub` (B5) — **proved in the scaffold** (Tau Ceti).

### 3.8 `integral_mollify_mul` (duality)
`∫ x, f_φ x * g x = ∫ x, f x * g_φ x` for `f ∈ L¹`, `g` continuous with compact support
(`B` bounds `‖g‖`). Write `ρ := ρ_φ`.
1. `∫ x, (∫ t, ρ t * f (x - t)) * g x = ∫ x, ∫ t, ρ t * f (x - t) * g x` (`mollify_apply`,
   `smul_eq_mul`, `integral_mul_const` backwards).
2. Swap (`integral_integral_swap`): `p ↦ ρ p.2 * f (p.1 - p.2) * g p.1` is integrable on
   `volume.prod volume` because `p ↦ ρ p.2 • f (p.1 - p.2)` is
   (`MeasureTheory.Integrable.convolution_integrand (lsmul ℝ ℝ) φ.integrable_normed hf`, whose
   conclusion is `Integrable (fun p => L (f p.2) (g (p.1 - p.2))) (μ.prod ν)`) and `g p.1` is
   bounded and continuous (`Integrable.mul_bdd`). Result: `∫ t, ρ t * ∫ x, f (x - t) * g x`
   (`integral_const_mul`, `mul_assoc`).
3. `∫ x, f (x - t) * g x = ∫ y, f y * g (y + t)` (`integral_sub_right_eq_self` applied to
   `F y := f y * g (y + t)`; `F (x - t) = f (x - t) * g x` by `sub_add_cancel`).
4. Swap back: `∫ t, ρ t * ∫ y, f y * g (y + t) = ∫ y, f y * ∫ t, ρ t * g (y + t)`;
   `(y, t) ↦ f y * (ρ t * g (y + t))` is integrable on the product (dominated by
   `B |f y| ρ t`; `Integrable.mul_prod hf φ.integrable_normed` (check name:
   `MeasureTheory.Integrable.mul_prod`) and `Integrable.mono'`).
5. `∫ t, ρ t * g (y + t) = ∫ s, ρ (-s) * g (y - s)` (`integral_neg_eq_self`, `sub_eq_add_neg`)
   `= ∫ s, ρ s * g (y - s) = g_φ y` (`φ.normed_neg`, `mollify_apply`).

### 3.9 `divergence_mollify`
`funext x`. `HasCompactSupport.hasFDerivAt_convolution_right (lsmul ℝ ℝ) hψc
φ.integrable_normed.locallyIntegrable hψ x` (`Mathlib/Analysis/Calculus/ContDiff/
Convolution.lean`) and `HasFDerivAt.fderiv` give
`fderiv ℝ (mollify φ ψ) x = (ρ ⋆[(lsmul ℝ ℝ).precompR ℂ, volume] fderiv ℝ ψ) x`. Apply to
`v ∈ {1, I}` with `convolution_precompR_apply (lsmul ℝ ℝ) φ.integrable_normed.locallyIntegrable
hψc.fderiv (hψ.continuous_fderiv one_ne_zero) x v`:
`fderiv ℝ ψ_φ x v = mollify φ (fun a => fderiv ℝ ψ a v) x`. Real and imaginary parts commute
with the integral: `(∫ t, ρ t • G t).re = ∫ t, ρ t * (G t).re` (`integral_re` — integrability as
in 3.5 — and `Complex.smul_re`); same with `im` (`integral_im`). Finally
`mollify φ A x + mollify φ B x = mollify φ (A + B) x` (`integral_add`).

### 3.10 `weightedVariation_mollify_le` (B3, global form)
Hypothesis `h : ∀ x y, dist x y < φ.rOut → ω x ≤ ω' y`. `weightedVariation_le_of_forall`; let
`ψ` be a test field for `ω`, `ψ' := mollify φ ψ`.
* `IsTestField ω' ψ'`: smooth (`contDiff_mollify φ hψ.1.continuous.locallyIntegrable`),
  compact support (`hasCompactSupport_mollify φ hψ.2.1 (subset_tsupport ψ)` with
  `L := tsupport ψ`), and for each `y`:
  `norm_mollify_le φ hψ.1.continuous.aestronglyMeasurable (b := ω' y)
  (fun x hx => (hψ.2.2 x).trans (h x y (mem_ball.mp hx)))`.
* `∫ f_φ * div ψ = ∫ f * mollify φ (div ψ)` (3.8 with `g := divergence ψ`, continuous and
  compactly supported by 2.2, 2.3; `hψ.1.of_le (by simp)` gives `C¹`)
  `= ∫ f * div ψ'` (3.9 backwards). Conclude with 2.1.

### 3.11 `weightedVariation_mollify_le_mul` (B3, localised multiplicative form)
`r := φ.rOut > 0`, `W := thickening (2r) L` (open: `isOpen_thickening`),
`K := cthickening r L` (compact: `hL.cthickening`), `K ⊆ W`
(`cthickening_subset_thickening' (by positivity) (by linarith [φ.rOut_pos]) L`),
`ω̂ := W.indicator ω` (`≥ 0`: `Set.indicator_nonneg`).
1. `[f_φ]^ω ≤ [f_φ]^{ω̂}`: `weightedVariation_le_of_le_on hK isOpen_thickening hKW
   ((support_mollify_subset φ hfL).trans (thickening_subset_cthickening _ _)) h₂ hle`, where
   `hle z hz : ω z ≤ ω̂ z` (`Set.indicator_of_mem hz`, `le_refl`).
2. `[f_φ]^{ω̂} ≤ [f]^{(1+η) ω}`: 3.10 with `ω' := fun y => (1 + η) * ω y`; for `dist x y < r`:
   if `x ∈ W`, `ω̂ x = ω x ≤ (1 + η) ω y` by `h`; else `ω̂ x = 0 ≤ (1 + η) ω y`
   (`mul_nonneg (by linarith) (hω y)`).
3. `[f]^{(1+η) ω} = ofReal (1 + η) * [f]^ω` (2.8 with `0 ≤ 1 + η`).

## 4. `BV/IBP.lean`

### 4.1 `integral_mul_divergence`
`g ∈ C¹` with compact support, `ψ ∈ C¹`: `∫ g div ψ = -∫ Dg z (ψ z)`.
Use `integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable` (`Mathlib/Analysis/Calculus/
LineDeriv/IntegrationByParts.lean`; `volume` on the finite-dimensional `ℂ` is an additive Haar
measure) with `𝕜 := ℝ`, `G := ℂ`, `f := g`, `g := ψ`, for `v = 1` and `v = I`:
`∫ x, g x • fderiv ℝ ψ x v = -∫ x, fderiv ℝ g x v • ψ x`.
Side conditions (continuous with compact support ⇒ integrable,
`Continuous.integrable_of_hasCompactSupport`): `x ↦ fderiv ℝ g x v • ψ x` (support in
`tsupport (fderiv ℝ g)`, compact by `hgc.fderiv`; `HasCompactSupport.smul_right`),
`x ↦ g x • fderiv ℝ ψ x v` and `x ↦ g x • ψ x` (support in `tsupport g`);
differentiability: `hg.differentiable one_ne_zero`, `hψ.differentiable one_ne_zero`.
Take real parts for `v = 1` and imaginary parts for `v = I` (`integral_re`, `integral_im`,
`Complex.smul_re`, `Complex.smul_im`, `smul_eq_mul`): `∫ g (∂₁ψ).re = -∫ Dg(1) (ψ).re`,
`∫ g (∂_Iψ).im = -∫ Dg(I) (ψ).im`. Add (`integral_add`) and use, pointwise,
`Dg z (ψ z) = (ψ z).re * Dg z 1 + (ψ z).im * Dg z I`: write
`ψ z = (ψ z).re • (1 : ℂ) + (ψ z).im • I` (`Complex.re_add_im`, `Complex.real_smul`), then
`map_add`, `map_smul`.

### 4.2 `gradField` and its four lemmas
`gradField ω η δ g z := -((max (ω z - η) 0 / √(‖Dg z‖² + δ)) • gradient g z)` (implemented;
`gradient g z = (InnerProductSpace.toDual ℝ ℂ).symm (fderiv ℝ g z)`, Mathlib's
`Mathlib/Analysis/Calculus/Gradient/Basic.lean`). Facts: `‖gradient g z‖ = ‖fderiv ℝ g z‖`
(`simp [gradient]`, tested), `fderiv ℝ g z v = ⟪gradient g z, v⟫_ℝ` (`toDual_gradient`,
`InnerProductSpace.toDual_apply_apply`).
* `continuous_gradField` (`0 < δ`): `gradient g = (toDual ℝ ℂ).symm ∘ fderiv ℝ g`
  (`funext; rfl`), continuous (`LinearIsometryEquiv.continuous`,
  `hg.continuous_fderiv one_ne_zero`); the scalar factor is continuous because
  `√(‖Dg‖² + δ) > 0` (`Continuous.div`, `Real.sqrt_pos.2`).
* `hasCompactSupport_gradField`: `HasCompactSupport.mono (hgc.fderiv (𝕜 := ℝ))`: where
  `fderiv ℝ g z = 0`, `gradient g z = 0` (`map_zero`), so the field vanishes.
* `norm_gradField_le` (`0 < δ`): `‖gradField‖ = max (ω z - η) 0 / √(‖Dg‖² + δ) * ‖Dg‖`
  (`norm_neg`, `norm_smul`, `Real.norm_of_nonneg`) `≤ max (ω z - η) 0`, since
  `‖Dg‖ ≤ √(‖Dg‖² + δ)` (`Real.le_sqrt`).
* `fderiv_apply_gradField`: `Dg z (-(c • ∇g)) = -(c * ⟪∇g, ∇g⟫) = -(c * ‖Dg‖²)`
  (`map_neg`, `map_smul`, `real_inner_self_eq_norm_sq`); `c * a² = m * a² / s`
  (`div_mul_eq_mul_div`). No hypothesis (division by `0` gives `0` on both sides).

### 4.3 `exists_isTestField_mollify`, `tendsto_integral_fderiv_mollify`, `ofReal_neg_integral_le_weightedVariation` (smoothing step of (B2))
Hypotheses: `ω` continuous, `ω ≥ 0`, `g ∈ C¹_c`, `Φ` continuous with compact support,
`η > 0`, `‖Φ z‖ ≤ max (ω z - η) 0`. Let `K := tsupport Φ`, `K₁ := cthickening 1 K` (compact).
`exists_isTestField_mollify` is steps 1–2 below (with `ε₀ := r₀/2` and an arbitrary bump of
radius `≤ ε₀` in place of `stdBump k`); `tendsto_integral_fderiv_mollify` is step 4; the main
lemma combines them with steps 3 and 5 (for `k` with `(stdBump k).rOut ≤ ε₀`, eventually).
1. *Uniform continuity.* `hK₁.uniformContinuousOn_of_continuous hω.continuousOn` and
   `Metric.uniformContinuousOn_iff` give `ρ₀ > 0` with `x, y ∈ K₁`, `dist x y < ρ₀ ⇒
   |ω x - ω y| < η`. Let `r₀ := min ρ₀ 1`.
2. *Test fields.* `ψ_k := mollify (stdBump k) Φ`. Eventually `(stdBump k).rOut < r₀`
   (`(tendsto_order.1 tendsto_stdBump_rOut).2 r₀ hr₀`). For such `k`, `IsTestField ω ψ_k`:
   smooth (`contDiff_mollify _ hΦ.locallyIntegrable`), compact support
   (`hasCompactSupport_mollify _ hΦc (subset_tsupport Φ)`), and for every `y`,
   `norm_mollify_le` with `b := ω y`: for `x ∈ ball y r_k`, if `Φ x = 0` then `0 ≤ ω y`
   (`hω0`); otherwise `x ∈ K ⊆ K₁`, `y ∈ K₁` (`Metric.mem_cthickening_of_dist_le`, distance
   `≤ 1`), `dist x y < ρ₀`, so `ω x < ω y + η` and `‖Φ x‖ ≤ max (ω x - η) 0 ≤ max (ω y) 0 = ω y`.
   Hence eventually `ofReal (∫ g div ψ_k) ≤ [g]^ω` (2.1).
3. `∫ g div ψ_k = -∫ Dg(ψ_k)` (4.1).
4. *Limit.* `∫ Dg z (ψ_k z) → ∫ Dg z (Φ z)` by `tendsto_integral_of_dominated_convergence`
   (`Mathlib/MeasureTheory/Integral/DominatedConvergence.lean`) with `bound z := ‖Dg z‖ * B`,
   `B` a bound of `‖Φ‖`: `‖ψ_k z‖ ≤ B` (3.3 with `b := B`), `‖Dg z (ψ_k z)‖ ≤ ‖Dg z‖ ‖ψ_k z‖`
   (`ContinuousLinearMap.le_opNorm`); `bound` is integrable (continuous with compact support,
   `hgc.fderiv`); pointwise: `ψ_k z → Φ z`
   (`ContDiffBump.convolution_tendsto_right_of_continuous tendsto_stdBump_rOut hΦ z`) and
   `Dg z` is continuous.
5. `ofReal (-∫ Dg(ψ_k)) → ofReal (-∫ Dg(Φ))` (`ENNReal.tendsto_ofReal h.neg`), eventually
   `≤ [g]^ω`; conclude with `le_of_tendsto` (eventual form).

## 5. `BV.lean`

### 5.1 `weightedVariation_le_lintegral` (B1, pinned)
`weightedVariation_le_of_forall`; `ψ` a test field. By 4.1 (`hψ.1.of_le`),
`∫ g div ψ = -∫ Dg z (ψ z)`. Then `ofReal (-∫ Dg(ψ)) ≤ ofReal (∫ ‖Dg z (ψ z)‖)`
(`ENNReal.ofReal_le_ofReal`, `neg_le_abs`, `norm_integral_le_integral_norm`)
`= ∫⁻ ‖Dg z (ψ z)‖ₑ` (`ofReal_integral_norm_eq_lintegral_eNorm`; continuous with compact
support) `≤ ∫⁻ ‖Dg z‖ₑ * ofReal (ω z)` (`lintegral_mono`: `‖L v‖ₑ ≤ ‖L‖ₑ * ‖v‖ₑ` —
`ContinuousLinearMap.le_opENorm`, or `ofReal` of `le_opNorm` — and
`‖ψ z‖ₑ = ofReal ‖ψ z‖ ≤ ofReal (ω z)`, `ofReal_norm`). If `ω` is negative somewhere
there is no test field and the left side is `0`; the proof above covers this automatically.

### 5.2 (number not used: the first, false pin of (B2) was removed, §0)

### 5.3 `lintegral_le_weightedVariation` (B2, pinned, corrected form)
For `j : ℕ` put `η_j = δ_j = 1/(j+1)` and `Φ_j := gradField ω η_j δ_j g`. By 4.2, 4.3:
`ofReal (∫ J_j) ≤ [g]^ω` where `J_j z := max (ω z - η_j) 0 * ‖Dg z‖² / √(‖Dg z‖² + δ_j)`
(`-∫ Dg(Φ_j) = ∫ J_j` by `fderiv_apply_gradField`, `integral_neg`, `neg_neg`).
* Pointwise `J_j z → ω z * ‖Dg z‖`: `max (ω z - η_j) 0 → max (ω z) 0 = ω z` (continuity of
  `max`, `hω0`); if `‖Dg z‖ = 0` all terms are `0`; otherwise
  `‖Dg‖²/√(‖Dg‖² + δ_j) → ‖Dg‖²/√(‖Dg‖²) = ‖Dg‖` (`Real.sqrt_sq`, `Tendsto.div` with nonzero
  limit, continuity of `Real.sqrt`).
* Domination `0 ≤ J_j z ≤ ω z * ‖Dg z‖` (`max (ω - η) 0 ≤ ω`; `‖Dg‖²/√(‖Dg‖²+δ) ≤ ‖Dg‖`),
  integrable (continuous with compact support).
* `tendsto_integral_of_dominated_convergence`: `∫ J_j → ∫ ω ‖Dg‖`; so
  `ofReal (∫ J_j) → ofReal (∫ ω ‖Dg‖) = ∫⁻ ofReal (ω z * ‖Dg z‖)`
  (`ofReal_integral_eq_lintegral_ofReal`) `= ∫⁻ ‖Dg z‖ₑ * ofReal (ω z)` (`ENNReal.ofReal_mul`,
  `ofReal_norm`, `mul_comm`). Conclude with `le_of_tendsto'`.

### 5.4 `weightedVariation_eq_lintegral` — **proved in the scaffold** (5.1 and 5.3).

### 5.5 `lintegral_norm_sub_comp_add_le` (B7) — **proved in the scaffold**
`rw [weightedVariation_one_eq_totalVariationOn]` (M02b) and
`TauCeti.lintegral_enorm_comp_add_sub_le_mul_totalVariationOn hf.locallyIntegrable h`.

## 6. NOTEBOOK candidates (Section 3, pp. 12–13; checked against the PDF)

Already in `NOTEBOOK.md`: N-02 (definition, `dA` normalisation, (23)), N-20 ((24) for infinite
perimeter). New:
* **(C) p. 13, regularity of the weight.** (23)–(24) are quoted for a positive `C¹` weight
  ([13], Baldi), but `ω = √ΔQ` is only continuous on `ℂ` (`Q ∈ C²`) and may vanish (or `ΔQ < 0`)
  outside `S_Q`. Only the weight on a neighbourhood of the support matters (localisation);
  there `√ΔQ` is real analytic and positive. In the formalization, (B1)–(B3) hold for every
  continuous `ω ≥ 0`, and (24) is applied with `V = S̊_Q`, where `√ΔQ ∈ C¹`.
* **(C) p. 13, (22)–(23) with support control.** Section 5 needs approximants supported in a
  fixed compact subset of `S̊_Q` (Lemmas 5.2–5.6 assume support in `K`); (22)–(23) as stated
  give `f_j ∈ C_c^∞(ℂ)` without support control. Mollification gives both (and is what
  Lemma 5.9 uses). (Overlaps N-16, p. 26 item.)

## 7. Requests

* **R1 (resolved in `196c535`).** The false first pin of (B2) was replaced by the corrected
  form (§0).
* **R2 (README §5.2).** (B6) as worded needs `ω₂ ≥ 0` everywhere; the scaffold has it.
* **R3 (resolved).** M02b's bridge `weightedVariation_one_eq_totalVariationOn` is used for (B7).

## 8. Lean statements (verbatim from the scaffold)

### `CountingStatistics/BV/Basic.lean`

```lean
/-- A test field for the weight `ω`: a smooth compactly supported vector field `ψ : ℂ → ℂ` with
`‖ψ z‖ ≤ ω z` everywhere.  `weightedVariation ω f` is the supremum of `∫ f div ψ` over them. -/
def IsTestField (ω : ℂ → ℝ) (ψ : ℂ → ℂ) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) ψ ∧ HasCompactSupport ψ ∧ ∀ z, ‖ψ z‖ ≤ ω z

theorem weightedVariation_eq_iSup (ω f : ℂ → ℝ) :
    weightedVariation ω f =
      ⨆ (ψ : ℂ → ℂ) (_ : IsTestField ω ψ), ENNReal.ofReal (∫ z, f z * divergence ψ z)

/-- Every test field gives a lower bound for the weighted variation. -/
theorem ofReal_integral_le_weightedVariation {ω : ℂ → ℝ} {ψ : ℂ → ℂ} (hψ : IsTestField ω ψ)
    (f : ℂ → ℝ) :
    ENNReal.ofReal (∫ z, f z * divergence ψ z) ≤ weightedVariation ω f

/-- Upper bounds for the weighted variation are checked on test fields. -/
theorem weightedVariation_le_of_forall {ω f : ℂ → ℝ} {c : ℝ≥0∞}
    (h : ∀ ψ : ℂ → ℂ, IsTestField ω ψ → ENNReal.ofReal (∫ z, f z * divergence ψ z) ≤ c) :
    weightedVariation ω f ≤ c

/-- A test field forces the weight to be nonnegative. -/
theorem IsTestField.nonneg {ω : ℂ → ℝ} {ψ : ℂ → ℂ} (hψ : IsTestField ω ψ) (z : ℂ) :
    0 ≤ ω z

theorem continuous_divergence {ψ : ℂ → ℂ} (hψ : ContDiff ℝ 1 ψ) : Continuous (divergence ψ)

theorem hasCompactSupport_divergence {ψ : ℂ → ℂ} (hψ : HasCompactSupport ψ) :
    HasCompactSupport (divergence ψ)

/-- The divergence only depends on the germ of the field. -/
theorem divergence_congr_of_eventuallyEq {ψ₁ ψ₂ : ℂ → ℂ} {z : ℂ} (h : ψ₁ =ᶠ[𝓝 z] ψ₂) :
    divergence ψ₁ z = divergence ψ₂ z

theorem divergence_const_smul (c : ℝ) {ψ : ℂ → ℂ} (hψ : Differentiable ℝ ψ) (z : ℂ) :
    divergence (fun x => c • ψ x) z = c * divergence ψ z

/-- The pairing `∫ f div ψ` is an honest (integrable) integral for `f ∈ L¹` and `ψ ∈ C¹_c`. -/
theorem integrable_mul_divergence {f : ℂ → ℝ} (hf : Integrable f) {ψ : ℂ → ℂ}
    (hψ : ContDiff ℝ 1 ψ) (hψc : HasCompactSupport ψ) :
    Integrable (fun z => f z * divergence ψ z)

theorem weightedVariation_congr_ae (ω : ℂ → ℝ) {f g : ℂ → ℝ} (h : f =ᵐ[volume] g) :
    weightedVariation ω f = weightedVariation ω g

theorem weightedVariation_mono {ω₁ ω₂ : ℂ → ℝ} (h : ∀ z, ω₁ z ≤ ω₂ z) (f : ℂ → ℝ) :
    weightedVariation ω₁ f ≤ weightedVariation ω₂ f

/-- Homogeneity in the weight (B6): `[f]^{cω} = c [f]^ω` for `c ≥ 0`. -/
theorem weightedVariation_const_mul {c : ℝ} (hc : 0 ≤ c) (ω f : ℂ → ℝ) :
    weightedVariation (fun z => c * ω z) f = ENNReal.ofReal c * weightedVariation ω f

/-- A smooth cutoff: `χ = 1` near the compact set `K`, `0 ≤ χ ≤ 1`, `tsupport χ ⊆ W`. -/
theorem exists_smooth_cutoff {K W : Set ℂ} (hK : IsCompact K) (hW : IsOpen W) (hKW : K ⊆ W) :
    ∃ χ : ℂ → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ W ∧
      (∀ z, 0 ≤ χ z ∧ χ z ≤ 1) ∧ ∀ z ∈ K, χ =ᶠ[𝓝 z] fun _ => 1

/-- Localisation (B6): only the values of the weight on a neighbourhood `W` of a compact set `K`
containing the support of `f` matter.  If `ω₁ ≤ ω₂` on `W` and `ω₂ ≥ 0` everywhere, then
`[f]^{ω₁} ≤ [f]^{ω₂}`. -/
theorem weightedVariation_le_of_le_on {K W : Set ℂ} (hK : IsCompact K) (hW : IsOpen W)
    (hKW : K ⊆ W) {f : ℂ → ℝ} (hf : Function.support f ⊆ K) {ω₁ ω₂ : ℂ → ℝ}
    (h₂ : ∀ z, 0 ≤ ω₂ z) (h : ∀ z ∈ W, ω₁ z ≤ ω₂ z) :
    weightedVariation ω₁ f ≤ weightedVariation ω₂ f

/-- Lower semicontinuity of the weighted variation under `L¹` convergence (B4). -/
theorem weightedVariation_le_liminf {ω f : ℂ → ℝ} {F : ℕ → ℂ → ℝ} (hf : Integrable f)
    (hF : ∀ k, Integrable (F k))
    (hlim : Tendsto (fun k => ∫⁻ z, ‖F k z - f z‖ₑ) atTop (𝓝 0)) :
    weightedVariation ω f ≤ liminf (fun k => weightedVariation ω (F k)) atTop
```

### `CountingStatistics/BV/Mollify.lean`

```lean
/-- The mollification `f_φ(x) = ∫ ρ_φ(t) f(x - t) dt` of `f`, with `ρ_φ = φ.normed volume`. -/
noncomputable def mollify (φ : ContDiffBump (0 : ℂ)) (f : ℂ → E) : ℂ → E :=
  φ.normed volume ⋆[lsmul ℝ ℝ, volume] f

/-- The standard sequence of bumps, with radii `1/(k+2) < 1/(k+1)`. -/
noncomputable def stdBump (k : ℕ) : ContDiffBump (0 : ℂ) where
  rIn := 1 / ((k : ℝ) + 2)
  rOut := 1 / ((k : ℝ) + 1)
  rIn_pos := by positivity
  rIn_lt_rOut := one_div_lt_one_div_of_lt (by positivity) (by linarith)

theorem mollify_apply (φ : ContDiffBump (0 : ℂ)) (f : ℂ → E) (x : ℂ) :
    mollify φ f x = ∫ t, φ.normed volume t • f (x - t)

theorem tendsto_stdBump_rOut : Tendsto (fun k => (stdBump k).rOut) atTop (𝓝 0)

theorem contDiff_mollify (φ : ContDiffBump (0 : ℂ)) {f : ℂ → E} (hf : LocallyIntegrable f)
    {n : ℕ∞} : ContDiff ℝ n (mollify φ f)

theorem support_mollify_subset (φ : ContDiffBump (0 : ℂ)) {f : ℂ → E} {L : Set ℂ}
    (hf : Function.support f ⊆ L) : Function.support (mollify φ f) ⊆ thickening φ.rOut L

theorem tsupport_mollify_subset (φ : ContDiffBump (0 : ℂ)) {f : ℂ → E} {L : Set ℂ}
    (hf : Function.support f ⊆ L) : tsupport (mollify φ f) ⊆ cthickening φ.rOut L

theorem hasCompactSupport_mollify (φ : ContDiffBump (0 : ℂ)) {f : ℂ → E} {L : Set ℂ}
    (hL : IsCompact L) (hf : Function.support f ⊆ L) : HasCompactSupport (mollify φ f)

theorem integrable_mollify (φ : ContDiffBump (0 : ℂ)) {f : ℂ → ℝ} (hf : Integrable f) :
    Integrable (mollify φ f)

/-- Pointwise bound: `‖f_φ(x)‖ ≤ b` if `‖f‖ ≤ b` on `ball x φ.rOut`. -/
theorem norm_mollify_le [CompleteSpace E] (φ : ContDiffBump (0 : ℂ)) {f : ℂ → E}
    (hf : AEStronglyMeasurable f)
    {x : ℂ} {b : ℝ} (hb : ∀ y ∈ ball x φ.rOut, ‖f y‖ ≤ b) : ‖mollify φ f x‖ ≤ b

/-- Young's inequality with `‖ρ_φ‖₁ = 1`: `‖f_φ‖₁ ≤ ‖f‖₁`. -/
theorem lintegral_mollify_le (φ : ContDiffBump (0 : ℂ)) {f : ℂ → ℝ}
    (hf : AEStronglyMeasurable f) : ∫⁻ x, ‖mollify φ f x‖ₑ ≤ ∫⁻ x, ‖f x‖ₑ

/-- Minkowski's inequality for the mollification:
`|f_φ(z) - f_φ(w)| ≤ ∫ ρ_φ(t) |f(z - t) - f(w - t)| dt`. -/
theorem enorm_mollify_sub_mollify_le (φ : ContDiffBump (0 : ℂ)) {f : ℂ → ℝ} (hf : Integrable f)
    (z w : ℂ) :
    ‖mollify φ f z - mollify φ f w‖ₑ ≤
      ∫⁻ t, ENNReal.ofReal (φ.normed volume t) * ‖f (z - t) - f (w - t)‖ₑ

theorem mollify_sub (φ : ContDiffBump (0 : ℂ)) {f g : ℂ → ℝ} (hf : Integrable f)
    (hg : Integrable g) : mollify φ (f - g) = mollify φ f - mollify φ g

/-- Mollification commutes with translations. -/
theorem mollify_comp_add_right (φ : ContDiffBump (0 : ℂ)) (f : ℂ → E) (h : ℂ) :
    mollify φ (fun z => f (z + h)) = fun x => mollify φ f (x + h)

/-- (B5) `‖f_φ - f‖₁ → 0` as `φ.rOut → 0`, for `f ∈ L¹` (Tau Ceti's approximate identity). -/
theorem tendsto_lintegral_mollify_sub {φ : ℕ → ContDiffBump (0 : ℂ)}
    (hφ : Tendsto (fun k => (φ k).rOut) atTop (𝓝 0)) {f : ℂ → ℝ} (hf : Integrable f) :
    Tendsto (fun k => ∫⁻ z, ‖mollify (φ k) f z - f z‖ₑ) atTop (𝓝 0)

/-- The adjoint identity `∫ f_φ g = ∫ f g_φ` (the bump `ρ_φ` is even). -/
theorem integral_mollify_mul (φ : ContDiffBump (0 : ℂ)) {f : ℂ → ℝ} (hf : Integrable f)
    {g : ℂ → ℝ} (hg : Continuous g) (hgc : HasCompactSupport g) :
    ∫ x, mollify φ f x * g x = ∫ x, f x * mollify φ g x

/-- The divergence commutes with mollification. -/
theorem divergence_mollify (φ : ContDiffBump (0 : ℂ)) {ψ : ℂ → ℂ} (hψ : ContDiff ℝ 1 ψ)
    (hψc : HasCompactSupport ψ) : divergence (mollify φ ψ) = mollify φ (divergence ψ)

/-- (B3), global form: `[f_φ]^ω ≤ [f]^{ω'}` whenever `ω x ≤ ω' y` for `dist x y < φ.rOut`. -/
theorem weightedVariation_mollify_le (φ : ContDiffBump (0 : ℂ)) {f : ℂ → ℝ}
    (hf : Integrable f) {ω ω' : ℂ → ℝ} (h : ∀ x y, dist x y < φ.rOut → ω x ≤ ω' y) :
    weightedVariation ω (mollify φ f) ≤ weightedVariation ω' f

/-- (B3), localised multiplicative form: if `support f ⊆ L` and `ω x ≤ (1 + η) ω y` for
`x ∈ thickening (2 φ.rOut) L`, `dist x y < φ.rOut`, then `[f_φ]^ω ≤ (1 + η) [f]^ω`. -/
theorem weightedVariation_mollify_le_mul (φ : ContDiffBump (0 : ℂ)) {L : Set ℂ}
    (hL : IsCompact L) {f : ℂ → ℝ} (hf : Integrable f) (hfL : Function.support f ⊆ L)
    {ω : ℂ → ℝ} (hω : ∀ z, 0 ≤ ω z) {η : ℝ} (hη : 0 ≤ η)
    (h : ∀ x y, x ∈ thickening (2 * φ.rOut) L → dist x y < φ.rOut → ω x ≤ (1 + η) * ω y) :
    weightedVariation ω (mollify φ f) ≤ ENNReal.ofReal (1 + η) * weightedVariation ω f
```

### `CountingStatistics/BV/IBP.lean`

```lean
/-- Integration by parts: `∫ g div ψ = -∫ Dg(ψ)` for `g ∈ C¹_c` and `ψ ∈ C¹`. -/
theorem integral_mul_divergence {g : ℂ → ℝ} (hg : ContDiff ℝ 1 g) (hgc : HasCompactSupport g)
    {ψ : ℂ → ℂ} (hψ : ContDiff ℝ 1 ψ) :
    ∫ z, g z * divergence ψ z = -∫ z, fderiv ℝ g z (ψ z)

/-- The continuous field `-((ω - η)₊ / √(|∇g|² + δ)) ∇g` approximating `-ω ∇g / |∇g|`;
`gradient g z ∈ ℂ` is the gradient vector (`⟪∇g, v⟫ = Dg(v)`, `‖∇g‖ = ‖Dg‖`). -/
noncomputable def gradField (ω : ℂ → ℝ) (η δ : ℝ) (g : ℂ → ℝ) (z : ℂ) : ℂ :=
  -((max (ω z - η) 0 / √(‖fderiv ℝ g z‖ ^ 2 + δ)) • gradient g z)

theorem continuous_gradField {ω : ℂ → ℝ} (hω : Continuous ω) (η : ℝ) {δ : ℝ} (hδ : 0 < δ)
    {g : ℂ → ℝ} (hg : ContDiff ℝ 1 g) : Continuous (gradField ω η δ g)

theorem hasCompactSupport_gradField (ω : ℂ → ℝ) (η δ : ℝ) {g : ℂ → ℝ}
    (hgc : HasCompactSupport g) : HasCompactSupport (gradField ω η δ g)

theorem norm_gradField_le (ω : ℂ → ℝ) (η : ℝ) {δ : ℝ} (hδ : 0 < δ) (g : ℂ → ℝ) (z : ℂ) :
    ‖gradField ω η δ g z‖ ≤ max (ω z - η) 0

theorem fderiv_apply_gradField (ω : ℂ → ℝ) (η δ : ℝ) (g : ℂ → ℝ) (z : ℂ) :
    fderiv ℝ g z (gradField ω η δ g z) =
      -(max (ω z - η) 0 * ‖fderiv ℝ g z‖ ^ 2 / √(‖fderiv ℝ g z‖ ^ 2 + δ))

/-- Mollifications of a continuous compactly supported field with `‖Φ‖ ≤ (ω - η)₊` (`η > 0`)
are test fields for `ω` once the radius is small (uniform continuity of `ω`). -/
theorem exists_isTestField_mollify {ω : ℂ → ℝ} (hω : Continuous ω) (hω0 : ∀ z, 0 ≤ ω z)
    {Φ : ℂ → ℂ} (hΦ : Continuous Φ) (hΦc : HasCompactSupport Φ) {η : ℝ} (hη : 0 < η)
    (hΦω : ∀ z, ‖Φ z‖ ≤ max (ω z - η) 0) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ φ : ContDiffBump (0 : ℂ), φ.rOut ≤ ε₀ → IsTestField ω (mollify φ Φ)

/-- `∫ Dg(Φ_k) → ∫ Dg(Φ)` for the mollifications `Φ_k` of a continuous compactly supported
field (dominated convergence). -/
theorem tendsto_integral_fderiv_mollify {g : ℂ → ℝ} (hg : ContDiff ℝ 1 g)
    (hgc : HasCompactSupport g) {Φ : ℂ → ℂ} (hΦ : Continuous Φ) (hΦc : HasCompactSupport Φ) :
    Tendsto (fun k => ∫ z, fderiv ℝ g z (mollify (stdBump k) Φ z)) atTop
      (𝓝 (∫ z, fderiv ℝ g z (Φ z)))

/-- The smoothing step of (B2): a continuous compactly supported field `Φ` with
`‖Φ‖ ≤ (ω - η)₊` (`η > 0`) pairs with `Dg` to at most the weighted variation of `g`. -/
theorem ofReal_neg_integral_le_weightedVariation {ω : ℂ → ℝ} (hω : Continuous ω)
    (hω0 : ∀ z, 0 ≤ ω z) {g : ℂ → ℝ} (hg : ContDiff ℝ 1 g) (hgc : HasCompactSupport g)
    {Φ : ℂ → ℂ} (hΦ : Continuous Φ) (hΦc : HasCompactSupport Φ) {η : ℝ} (hη : 0 < η)
    (hΦω : ∀ z, ‖Φ z‖ ≤ max (ω z - η) 0) :
    ENNReal.ofReal (-∫ z, fderiv ℝ g z (Φ z)) ≤ weightedVariation ω g
```

### `CountingStatistics/BV.lean`

```lean
/-- (B1) `[g]^ω_BV ≤ ∫ |∇g| ω dx dy` for `g ∈ C¹_c`, by integration by parts (Section 3,
p. 12: "it is a simple exercise to verify that …"). -/
theorem weightedVariation_le_lintegral (ω : ℂ → ℝ) {g : ℂ → ℝ} (hg : ContDiff ℝ 1 g)
    (hgc : HasCompactSupport g) :
    weightedVariation ω g ≤ ∫⁻ z, ‖fderiv ℝ g z‖ₑ * ENNReal.ofReal (ω z)

/-- (B2) `∫ |∇g| ω dx dy ≤ [g]^ω_BV` for `g ∈ C¹_c` and a continuous weight `ω ≥ 0` (the smooth
case of the approximation property (23), p. 13).  (The pin originally assumed `0 < ω` only on
`tsupport g`, which is false: if `ω < 0` somewhere there is no test field.) -/
theorem lintegral_le_weightedVariation {ω : ℂ → ℝ} (hω : Continuous ω) (hω0 : ∀ z, 0 ≤ ω z)
    {g : ℂ → ℝ} (hg : ContDiff ℝ 1 g) (hgc : HasCompactSupport g) :
    ∫⁻ z, ‖fderiv ℝ g z‖ₑ * ENNReal.ofReal (ω z) ≤ weightedVariation ω g

/-- `[g]^ω_BV = ∫ |∇g| ω dx dy` for `g ∈ C¹_c` and a continuous weight `ω ≥ 0`. -/
theorem weightedVariation_eq_lintegral {ω : ℂ → ℝ} (hω : Continuous ω) (hω0 : ∀ z, 0 ≤ ω z)
    {g : ℂ → ℝ} (hg : ContDiff ℝ 1 g) (hgc : HasCompactSupport g) :
    weightedVariation ω g = ∫⁻ z, ‖fderiv ℝ g z‖ₑ * ENNReal.ofReal (ω z)

/-- (B7) The translation estimate `∫ |f(z + h) - f(z)| dx dy ≤ |h| [f]_BV` for `f ∈ L¹` (used on
p. 28 in the proof of Lemma 5.9), from Tau Ceti via `weightedVariation_one_eq_totalVariationOn`. -/
theorem lintegral_norm_sub_comp_add_le {f : ℂ → ℝ} (hf : Integrable f) (h : ℂ) :
    ∫⁻ z, ‖f (z + h) - f z‖ₑ ≤ ‖h‖ₑ * weightedVariation (fun _ => 1) f
```


## Review rv4 (applied by the coordinator)

`reviews/rv4_M02.md`: minor fixes, no blocker, no major; every statement true. For implementers:
- F1: smooth cutoff: use Tau Ceti's `IsCompact.exists_contDiff_cutoff_eventuallyEq_one` (two-line
  proof); ignore the mollifier fallback. `Perimeter.lean` lines ~128–159 are a template for the
  localisation proof.
- F2: `mul_le_mul_left'` does not exist (use `mul_le_mul_right` or `gcongr`); in §3.4 use
  `lintegral_mul_const`, not `lintegral_mul_const'`; give `z₀` explicitly in §3.3 and
  `μ := volume` in §3.9; §4.1's integration by parts lemma takes differentiability on the support.
- F3, F4 (authorised statement changes of non-pinned helpers): drop the unused `hψ` of
  `divergence_const_smul` (proof via `fderiv_const_smul_field`); `norm_mollify_le` may drop `hf`
  and `[CompleteSpace E]`; drop the redundant `hω` of `weightedVariation_mollify_le_mul` — and
  update every caller (M06 files included, `CountingStatistics/Bulk/*.lean`) in the same commit.
- F5: split §3.8 (duality), §5.3 ((B2)) and §4.1 as proposed in rv4; Tau Ceti's
  `MeasureTheory.integral_mul_convolution_eq_integral_mul_integral_comp_sub` covers steps 1–2 of §3.8.
- F6: `enorm_mollify_sub_mollify_le` is used by M06 (keep it public); add the named lemma
  `∫⁻ ofReal ρ = 1` for the mollifier proposed in rv4 (M06 cites "M02 3.4").

## Implementation notes

All 31 `sorry`s are replaced (no deviation from the mathematics of the blueprint).
- Statement changes (authorised by rv4 F3, F4): `divergence_const_smul` has no `hψ` (it is
  `fderiv_const_smul_field`); `norm_mollify_le` has no `hf` and no `[CompleteSpace E]` (direct proof
  via `norm_integral_le_of_norm_le`); `weightedVariation_mollify_le_mul` has no `hω` (if `ω` is
  negative somewhere the left side is `0`, since no test field exists). No other module called them.
- `exists_smooth_cutoff`: Tau Ceti's `IsCompact.exists_contDiff_cutoff_eventuallyEq_one` (F1);
  `BV/Basic.lean` imports `TauCeti.Analysis.Calculus.BumpFunction.Cutoff`.
- New helpers. `Basic`: `weightedVariation_const_mul_le` (the `c > 0` half of homogeneity).
  `Mollify`: `lintegral_ofReal_normed` (`∫⁻ ρ_φ = 1`, F6), `integrable_normed_smul_comp_sub`,
  `mollify_re`, `mollify_im`, `mollify_add`, `fderiv_mollify_apply`. `IBP`:
  `integral_smul_fderiv_eq` (integration by parts in a direction `v`). `BV`: `gradJ_bounds`,
  `tendsto_gradJ` (real-variable pointwise limit and bounds for (B2)).
- `integral_mollify_mul` uses Tau Ceti's `integral_mul_convolution_eq_integral_mul_integral_comp_sub`
  for the first Fubini step and a second explicit Fubini step with the reflection `ρ_φ(-t) = ρ_φ(t)`.
