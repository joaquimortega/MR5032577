# M12e — Theorem 1.2 (corrected), conditional (`CountingStatistics/EdgeTheorem.lean`, `EdgeTheorem/*.lean`)

> **Quality pass, second part (December 2026, `blueprint/QUALITY_PASS.md`).**
> `lintegral_dA_restrict` (`Near.lean`) was removed: it is `CS.setLIntegral_dA` (`Kernel.lean`).
> `qLap_ginibre_dilate` (`Disc.lean`) was removed too: it is `CS.qLap_dilatedGinibre`, moved from
> `GinibreEdge/Variance.lean` to `Ginibre/Basic.lean`. `tendsto_sqrt_log_div` now comes from
> Mathlib's `Real.tendsto_pow_log_div_mul_add_atTop`. `lemma63` and `tendsto_edgeNear` were split,
> with the new helpers `edgeFar_le_of_le`, `inv_sqrt_mul_edgeFar_bound_eq` (`Lemma63.lean`) and
> `tendsto_mul_of_le_mul_le`, `tendsto_mul_sqrt_log_div_sqrt` (`EdgeTheorem.lean`).

**Paper pages.** p. 6 ((11), (12): `h_n`, `S^δ_{Q,n}`, `A_n(δ)`, "by the inverse function
theorem"), p. 7 (Theorem 1.2), p. 8–9 (Lemmas 1.3, 1.4), pp. 29–33 (Section 6: `I_n`, the
Jacobian, Lemma 6.1, Lemma 6.2, the localization, `Ĩ_n`, Lemma 6.3, proof of Theorem 1.2).
Corrected version: `fixed-ref/counting_statistics_fixed.tex` (Section 6, lines 1118–1265;
Lemmas 1.3/1.4, lines 263–305), `CHANGES.md` items 9–17, 20–22, 110–137. NOTEBOOK N-05, N-07, N-08,
N-10, N-17, N-18, N-23.

**Depends on.**
* M00 `Defs.lean`: `qLap`, `erfc`, `edgeProfile`, `edgeTube`, `edgeDilation`, `dA`,
  `kernelVariance`, `numberVariance`, `corrKernel`, `IsOrthonormalPolys`.
* M01 `Kernel.lean`: `lintegral_dA` (`measurable_corrKernel` is proved here, F4 of rv9).
* M01b `Determinantal.lean`: `numberVariance_eq_kernelVariance` ((9)).
* M08 `Erfc.lean`: `norm_erfc_le`, `re_erfc_le_two`, `re_erfc_nonneg`, `continuous_erfc`,
  `erfc_conj`, `re_erfc_mul_erfc_neg_nonneg`, `integrable_re_erfc_mul_erfc_neg`.
* M09 `EdgeIntegrals.lean`: `lemma62`, `edge_constant`, `integral_exp_mul_norm_erfc_sq`,
  `integrable_exp_mul_norm_erfc_sq`, `edgeInner`, `integrable_edgeInner_integrand`,
  `lintegral_edgeInner`, `edgePhi_le`, `abs_mul_exp_neg_sq_le`.
* M07 `Ginibre.lean` (only `Disc.lean`): `qLap_ginibreQ`.
* Tau Ceti: `HasUnitSpeedOn.setLIntegral_euclideanHausdorffMeasure_image_eq`
  (`TauCeti/MeasureTheory/Function/AreaFormula/Curve.lean`),
  `MeasureTheory.Measure.euclideanHausdorffMeasure_one`,
  `TauCeti.hasConstantSpeedOnWith_iff_absolutelyContinuousOnInterval_metricDerivative_eq`,
  `BoundedVariationOn.ae_metricDerivative_eq_enorm_deriv`.

**Provides.** ★ `theorem12_corrected`, ★ `theorem12_corrected_uniform`,
★ `theorem12_corrected_szego`, ★ `theorem12_corrected_tendstoUniformlyOn`; the statement-level
definitions of `EdgeTheorem/Defs.lean` (`edgePoint`, `edgeDecay`, `IsEdgeParam`, `EdgeGeometry`,
`IsBoundaryAngle`, `EdgeKernelAsymptotics`, `EdgeOffDiagonalBound`, `edgeFarPart`,
`EdgeLocalization`, `szegoNorm`, `EdgeSzegoBound`; the file compiles when pasted at the end of
`Defs.lean`); `measurable_corrKernel`; `edgeGeometry_disc`, `isBoundaryAngle_disc` (non-vacuity
of (iv)).

**Review rv9** (`reviews/rv9_EdgeTheorem.md`): design approved with changes; applied here:
F1 (attribution of (iii)), F2 (`∀ δ, ∃ M` in (iii)), F3 (status of `φ`), F4 (`Measurable Q`),
F5 (`TendstoUniformlyOn` corollary), F8 (constants grow with `B`), F9 (`Complex.exp`,
`Complex.I` in the definitions).

**Status.** Scaffold builds (`scripts/lbuild CountingStatistics.EdgeTheorem`, only `sorry`
warnings). Already proved in the scaffold (modulo the `sorry`'d lemmas they invoke):
`theorem12_corrected`, `theorem12_corrected_uniform`,
`theorem12_corrected_szego`, `theorem12_corrected_tendstoUniformlyOn` (from the core theorem and
the bridges), `measurable_corrKernel`, `edgeFarPart_antitone`, `edgeProfile_nonneg`,
`continuous_edgeProfile`, `EdgeGeometry.lintegral_frontier_lt_top`, `edgeLimit_div_sqrt_two`,
`IsEdgeParam.lipschitzWith`, `norm_sub_le`, `norm_normal`, `isCompact_frontier`,
`hasUnitSpeedOn`, `lintegral_frontier` (Tau Ceti), `EdgeGeometry.periodic_qLap`,
`IsBoundaryAngle.continuous_deriv`, `length_pos`, `IsEdgeParam.differentiable`, `tubeMap_mk`,
`edgePoint_eq`,
`edgeTube_mono`, `measurableSet_edgeDilation`, `IsTubeRadius.mono`, `measurableSet_angleNear`,
`edgeKernelProfile_nonneg`.

Module number: README §3 uses "M12" for `Main.lean`; this module is called **M12e** here
(see Requests).

---

## 0. Design (for approval and pinning)

### 0.1 What is assumed, what is proved

| Ingredient | Paper | Here |
|---|---|---|
| `Var N_A = ∫_A ∫_{Aᶜ} |𝒦_n|² dA dA` (9) | p. 4 | proved (M01b) |
| Lemma 1.3, corrected (N-05, N-17) | p. 8 | **hypothesis (i)** `EdgeKernelAsymptotics`, literally (real `ξ, η`) |
| Lemma 1.4, corrected (N-07) | p. 9 | **hypothesis (ii)** `EdgeOffDiagonalBound` (base-point form); the literal form `EdgeSzegoBound` implies it (`edgeOffDiagonalBound_of_szego`, the "second fact" of p. 33, proved) |
| Near-edge localization (used without proof by the paper; attributed to [AHM2, Prop. 3.6] and [Ameur], but Prop. 3.6 gives only the exterior half, N-23) | p. 32–33 | **hypothesis (iii)** `EdgeLocalization`, literally (for every `δ`, with `M` depending on `δ`) |
| `S_Q` compact with smooth Jordan boundary, `ΔQ > 0` near `∂S_Q`, outward normal, description of `S_Q` near `∂S_Q` | p. 6–7 | **hypothesis (iv)** `EdgeGeometry` (`C²` boundary, arc length) |
| The conformal map `φ` on `∂S_Q`: `|φ| = 1`, `|φ'| > 0`, orientation | p. 6 | **data** `IsBoundaryAngle φ γ L τ` (`φ(γ s) = e^{iτ(s)}`) |
| `h_n` injective ("inverse function theorem", p. 6); tubular coordinates; Jacobian `(nΔQ)^{-1/2}(1 + κρ)` (p. 30) | p. 6, 30 | **proved** (`Tube.lean`) |
| `A_n(δ)` in coordinates, measurability | — | proved |
| `∫_{∂S} f dℋ¹ = ∫_0^L f(γ s) ds` | — | proved (Tau Ceti area formula) |
| Lemma 6.1 (corrected: arc length, additive error) | p. 30–31 | **proved** (`lemma61`) |
| Lemma 6.2 | p. 31–32 | proved (M09 `lemma62`); sequential form in `δ` (`tendsto_edgeTriple`) |
| Lemma 6.3 (corrected: threshold `√(log n/n)`, Lemma 1.4 corrected) | p. 32–33 | **proved** (`lemma63`) |
| Assembly, constant `f(δ)/(2π√π)`, uniformity in `δ` | p. 33 | **proved** |

Nothing about real analyticity of `Q`, the predroplet condition or simple connectivity is used
except through (i)–(iii) (they are the hypotheses under which the paper proves or quotes them).
`Q` measurable is used only for the measurability of `𝒦_n` (`measurable_corrKernel`).

### 0.2 Data and conventions

* `γ : ℝ → ℂ` is an `L`-periodic arc-length parametrisation of `∂S` (`‖γ'‖ = 1`), injective on
  `[0, L)`, of class `C²`. Orientation: `ν(γ s) = -i γ'(s)` is the outward normal, i.e. `γ` runs
  counterclockwise around the bounded droplet (`S` lies to the left: `iγ' = -ν`). For the disc
  `D̄(0,R)`: `γ(s) = R e^{is/R}`, `ν(z) = z/R`.
* `a(s) := ΔQ(γ s) = qLap Q (γ s)`; `0 < a₀ ≤ a ≤ a₁` (`EdgeGeometry.exists_qLap_bounds`).
* `τ : ℝ → ℝ`, `φ(γ s) = e^{iτ(s)}`, `τ' = |φ'∘γ| > 0` (`IsBoundaryAngle.norm_deriv_eq`),
  `τ(s+L) = τ(s) + 2π`; `0 < m ≤ τ' ≤ M_τ` (`exists_deriv_bounds`). Then
  `log(φ(γ s) conj φ(γ s')) = i(τ(s) - τ(s'))` for `|τ(s) - τ(s')| < π`, and the paper's
  `d(z₀, w₀) = |log(φ(z₀) conj φ(w₀))|` is `|τ(s) - τ(s')|` near the diagonal.
* `edgePoint Q ν n z₀ ξ = z₀ + ν(z₀) ξ / √(nΔQ(z₀))` is the point of Lemmas 1.3, 1.4 and of
  `I_n`. Since `h_n(z₀, t) = edgePoint Q ν n z₀ (t/√2)`, the dilation `A_n(δ)` corresponds to
  `ξ < δ/√2` (`edgePoint_mem_edgeDilation`); this is the paper's "`δ` replaced by `√2 δ`"
  (p. 29), and `edge_constant (δ/√2)` gives `f(δ)` (`edgeLimit_div_sqrt_two`).
* Tubular coordinates: `Ψ(s, ρ) = γ s + ρ ν(γ s)`, on `ℂ` as `tubeMap γ (s + iρ)`. The scaled
  coordinate is `ξ = ρ √(n a(s))`, so `edgePoint Q ν n (γ s) ξ = Ψ(s, ξ/√(n a(s)))`.
* Constants of the proof: `K` (bound for `|γ''|`, Lipschitz constant of `γ'`), `r₀` (tube radius,
  `IsTubeRadius`), `c` (chord-arc), `M` (localization), `E := M √a₁`, `ε_n := E √(log n)`,
  `r_n := √(log n / n)` (angular threshold), `κ_n := K ε_n / √(n a₀)`.
* Limits are in `ℝ≥0∞` with the normalisation `(ENNReal.ofReal √n)⁻¹ * …` (README §2.8).

### 0.3 The statement-level definitions (`EdgeTheorem/Defs.lean`, verbatim)

These import only `CountingStatistics.Defs` (hence only Mathlib), open exactly what `Defs.lean`
opens (`Complex.exp`, `Complex.I`, `Complex.log` are written qualified, rv9 F9), and compile when
pasted at the end of `Defs.lean` inside `namespace CS` (checked with `lake env lean` on a copy of
`Defs.lean` with the block appended). (They are in a separate file, not at the top of
`EdgeTheorem.lean`, only because the helper files `EdgeTheorem/*.lean` use them.)

```lean
noncomputable def edgePoint (Q : ℂ → ℝ) (ν : ℂ → ℂ) (n : ℕ) (z₀ : ℂ) (ξ : ℝ) : ℂ :=
  z₀ + ν z₀ * ((ξ / √(n * qLap Q z₀) : ℝ) : ℂ)

noncomputable def edgeDecay (g₁ g₂ ξ η : ℝ) : ℝ :=
  Real.exp (-(ξ ^ 2 + η ^ 2)) +
    ∫ t in Ioi (0 : ℝ), t * Real.exp (-((ξ + g₁ * t) ^ 2 + (η + g₂ * t) ^ 2))

structure IsEdgeParam (S : Set ℂ) (ν : ℂ → ℂ) (γ : ℝ → ℂ) (L : ℝ) : Prop where
  length_pos : 0 < L
  periodic : Function.Periodic γ L
  injOn : InjOn γ (Ico 0 L)
  contDiff : ContDiff ℝ 2 γ
  norm_deriv : ∀ s, ‖deriv γ s‖ = 1
  range_eq : range γ = frontier S
  normal_eq : ∀ s, ν (γ s) = -Complex.I * deriv γ s
  side : ∃ r : ℝ, 0 < r ∧ ∀ s ρ : ℝ, |ρ| < r → (γ s + (ρ : ℂ) * ν (γ s) ∈ S ↔ ρ ≤ 0)

structure EdgeGeometry (Q : ℂ → ℝ) (S : Set ℂ) (ν : ℂ → ℂ) (γ : ℝ → ℂ) (L : ℝ) : Prop
    extends IsEdgeParam S ν γ L where
  isClosed : IsClosed S
  continuousOn_qLap : ContinuousOn (qLap Q) (frontier S)
  qLap_pos : ∀ z ∈ frontier S, 0 < qLap Q z

structure IsBoundaryAngle (φ : ℂ → ℂ) (γ : ℝ → ℂ) (L : ℝ) (τ : ℝ → ℝ) : Prop where
  contDiff : ContDiff ℝ 1 τ
  deriv_pos : ∀ s, 0 < deriv τ s
  add_period : ∀ s, τ (s + L) = τ s + 2 * π
  map_eq : ∀ s, φ (γ s) = Complex.exp (τ s * Complex.I)
  differentiableAt : ∀ s, DifferentiableAt ℂ φ (γ s)

def EdgeKernelAsymptotics (Q : ℂ → ℝ) (S : Set ℂ) (ν φ : ℂ → ℂ) (K : ℕ → ℂ → ℂ → ℂ) : Prop :=
  ∀ B : ℝ, ∃ C : ℝ, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ z₀ ∈ frontier S, ∀ w₀ ∈ frontier S,
    ‖z₀ - w₀‖ ≤ B * √(Real.log n / n) → ∀ ξ η : ℝ, |ξ| ≤ B * √(Real.log n) →
      |η| ≤ B * √(Real.log n) →
        |‖K n (edgePoint Q ν n z₀ ξ) (edgePoint Q ν n w₀ η)‖ / (n * √(qLap Q z₀ * qLap Q w₀))
            - 1 / 2 * Real.exp (-‖((ξ - η : ℝ) : ℂ) + (√(n * qLap Q z₀) : ℂ) *
                Complex.log (φ z₀ * conj (φ w₀)) / (‖deriv φ z₀‖ : ℂ)‖ ^ 2 / 2) *
              ‖erfc (((ξ + η) / √2 : ℝ) + (√(n * qLap Q z₀) : ℂ) *
                Complex.log (φ z₀ * conj (φ w₀)) / ((√2 * ‖deriv φ z₀‖ : ℝ) : ℂ))‖| ≤
          C * Real.log n ^ 3 / √n

def EdgeOffDiagonalBound (Q : ℂ → ℝ) (S : Set ℂ) (ν φ : ℂ → ℂ) (K : ℕ → ℂ → ℂ → ℂ) : Prop :=
  ∀ A B : ℝ, 0 < A → ∃ C : ℝ, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ z₀ ∈ frontier S, ∀ w₀ ∈ frontier S,
    A * √(Real.log n / n) ≤ ‖φ z₀ * conj (φ w₀) - 1‖ → ∀ ξ η : ℝ, |ξ| ≤ B * √(Real.log n) →
      |η| ≤ B * √(Real.log n) →
        ‖K n (edgePoint Q ν n z₀ ξ) (edgePoint Q ν n w₀ η)‖ ≤
          C * √n / ‖φ z₀ * conj (φ w₀) - 1‖ *
            edgeDecay (‖deriv φ z₀‖ / (2 * √(qLap Q z₀))) (‖deriv φ w₀‖ / (2 * √(qLap Q w₀))) ξ η

noncomputable def edgeFarPart (Q : ℂ → ℝ) (S : Set ℂ) (ν : ℂ → ℂ) (K : ℕ → ℂ → ℂ → ℂ) (M : ℝ)
    (n : ℕ) (δ : ℝ) : ℝ≥0∞ :=
  ∫⁻ z in edgeDilation Q S ν n δ, ∫⁻ w in (edgeDilation Q S ν n δ)ᶜ,
    (if M * √(Real.log n / n) ≤ infDist z (frontier S) ∨
        M * √(Real.log n / n) ≤ infDist w (frontier S) then ‖K n z w‖ₑ ^ 2 else 0) ∂dA ∂dA

def EdgeLocalization (Q : ℂ → ℝ) (S : Set ℂ) (ν : ℂ → ℂ) (K : ℕ → ℂ → ℂ → ℂ) : Prop :=
  ∀ δ : ℝ, ∃ M : ℝ, 0 < M ∧
    Tendsto (fun n : ℕ => (ENNReal.ofReal √n)⁻¹ * edgeFarPart Q S ν K M n δ) atTop (𝓝 0)

noncomputable def szegoNorm (φ : ℂ → ℂ) (z w : ℂ) : ℝ :=
  √‖deriv φ z‖ * √‖deriv φ w‖ / (2 * π * ‖φ z * conj (φ w) - 1‖)

def EdgeSzegoBound (Q : ℂ → ℝ) (S : Set ℂ) (ν φ : ℂ → ℂ) (K : ℕ → ℂ → ℂ → ℂ) : Prop :=
  ∀ B : ℝ, ∃ C : ℝ, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ z₀ ∈ frontier S, ∀ w₀ ∈ frontier S, ∀ ξ η : ℝ,
    |ξ| ≤ B * √(Real.log n) → |η| ≤ B * √(Real.log n) →
      φ (edgePoint Q ν n z₀ ξ) * conj (φ (edgePoint Q ν n w₀ η)) ≠ 1 →
        ‖K n (edgePoint Q ν n z₀ ξ) (edgePoint Q ν n w₀ η)‖ / √n ≤
          C * szegoNorm φ (edgePoint Q ν n z₀ ξ) (edgePoint Q ν n w₀ η) *
            edgeDecay (‖deriv φ z₀‖ / (2 * √(qLap Q z₀))) (‖deriv φ w₀‖ / (2 * √(qLap Q w₀)))
              ξ η
```

(with the docstrings of the file). Fields and their consumers:

| Field | Used in |
|---|---|
| `length_pos`, `periodic`, `injOn` | `exists_mem_Ico`, `eq_iff`, `image_Ico`, chord-arc, injectivity of `Ψ`, window shift |
| `contDiff` (`C²`) | `exists_deriv2_bound` (curvature `K`), `hasFDerivAt_tubeMap` (Jacobian) |
| `norm_deriv` | arc length (`lintegral_frontier`), `norm_normal`, Jacobian `det = -(1 + ρκ)` |
| `range_eq` | `∂S = γ(ℝ)` everywhere |
| `normal_eq` | `tubeMap_mk`, nearest point, orientation in `deriv_mul_normal` |
| `side` | `exists_isTubeRadius` → `edgePoint_mem_edgeDilation` |
| `isClosed` | `measurableSet_edgeDilation` (needed by (9)) |
| `continuousOn_qLap`, `qLap_pos` | `continuous_qLap`, `exists_qLap_bounds` (uniform continuity in Lemma 6.1, scalings) |
| `IsBoundaryAngle.*` | `log_mul_conj_eq`, `norm_deriv_eq` (translate (i), (ii)), `norm_exp_sub_one_ge` (Lemma 6.3), substitution in Lemma 6.1 |

### 0.4 Faithfulness of the hypotheses

**(i) `EdgeKernelAsymptotics` is the corrected Lemma 1.3 literally** (corrected TeX, eq.
`HeWeGen`), restricted to real `ξ, η` (a weaker hypothesis; Section 6 uses only real ones), with
"uniformly for `|z₀ - w₀| = O(√(log n/n))` and `ξ, η = O(√(log n))`" read as: for every `B`
there are `C, n₀` that work for `|z₀ - w₀| ≤ B√(log n/n)`, `|ξ|, |η| ≤ B√(log n)`. It is used
only with `B = |E| + |D| + 1/m`. The conformal map enters only through `φ(z₀)`, `φ(w₀)` and
`|φ'(z₀)|` at points of `∂S`; `IsBoundaryAngle` records exactly what is used about these
boundary values: `φ(γ s) = e^{iτ(s)}` with a `C¹` angle `τ`, `τ' > 0` (then
`τ' = |φ'∘γ|`, proved), `τ(s + L) = τ(s) + 2π` (`φ` is a bijection `∂S → 𝕋`), and complex
differentiability of `φ` at boundary points (so that `|φ'(z₀)|` is meaningful). For the true
exterior map, `φ` extends holomorphically across the real-analytic curve `∂S` (Schwarz
reflection), `φ|_{∂S}` is an orientation-preserving `C^ω` diffeomorphism onto `𝕋`, and `τ` is a
continuous lift of its argument.

**(ii) `EdgeOffDiagonalBound`: the corrected Lemma 1.4 in base-point form.** The corrected
Lemma 1.4 reads `n^{-1/2}|𝒦_n(z,w)| ≤ C_Q |𝒮(z,w)| (e^{-q(0)} + ∫_0^∞ t e^{-q(t)} dt)` with
`q(t) = (Re ξ + γ(z₀)t)² + (Re η + γ(w₀)t)²`, `γ(z₀) = |φ'(z₀)|/(2√ΔQ(z₀))`, and
`|𝒮(z,w)| = |φ'(z)|^{1/2}|φ'(w)|^{1/2}/(2π|φ(z)conj φ(w) - 1|)` at the points `z, w` **off** the
boundary. Section 6 uses it only on the region of `Ĩ_n`, `d(z₀, w₀) ≥ √(log n/n)`, together with
the "second fact" of p. 33, `|φ(z)conj φ(w) - 1| ≳ |φ(z₀)conj φ(w₀) - 1|` there. We assume the
composite statement: `|𝒮(z,w)|` replaced by `|φ(z₀)conj φ(w₀) - 1|⁻¹` on
`|φ(z₀)conj φ(w₀) - 1| ≥ A √(log n/n)` (every `A > 0`). Justification that this is what the paper
gives, up to constants:
* `EdgeSzegoBound` (the literal lemma, `Conformal.lean`) implies `EdgeOffDiagonalBound`
  (`edgeOffDiagonalBound_of_szego`, proved in §8 for `φ` holomorphic on a neighbourhood of `∂S`):
  `|φ(z) conj φ(w) - 1| ≥ ¼|φ(z₀) conj φ(w₀) - 1|` and `|φ'| ≤ C` near `∂S`.
* Conversely on that range `|𝒮(z,w)| ≥ c |φ(z₀) conj φ(w₀) - 1|⁻¹` (same Taylor expansion:
  `|φ(z) conj φ(w) - 1| ≤ 2|φ(z₀) conj φ(w₀) - 1|` and `|φ'| ≥ c` near `∂S`), so the two forms
  are equivalent up to constants there.
* The literal form must exclude the singular set `φ(z) conj φ(w) = 1` (Lean's `x / 0 = 0` would
  otherwise assert `𝒦_n = 0` there, which is false: same issue as in `lemma14_printed_false`);
  `EdgeSzegoBound` has the guard `≠ 1`, and `EdgeOffDiagonalBound` avoids it by the threshold.
* `γ(z₀)` is the paper's `|φ'(z₀)|/(2√ΔQ(z₀))` literally (`edgeDecay` with `g = ‖deriv φ‖/(2√ΔQ)`).

**(iii) `EdgeLocalization` is the localization claim of p. 32–33**, which the paper uses
**without proof** (attributed there to [AHM2, Prop. 3.6] and [Ameur]; Prop. 3.6 gives only the
exterior decay `𝒦_n(w,w) ≤ Cn e^{-n(Q - Q̌)(w)}`, rv9 F1, NOTEBOOK N-23): "the contribution to the
integral defining the variance is negligible for any set of points `(z, w)` where at least one of
`z, w` has distance of order `ε_n/√n` to the edge", i.e. for every `δ` there is `M > 0` with
`n^{-1/2} ∫_{A_n(δ)} ∫_{A_n(δ)ᶜ} 𝟙[dist(z,∂S) ≥ M√(log n/n) or dist(w,∂S) ≥ M√(log n/n)] |𝒦_n|²
→ 0`. Since `edgeFarPart` decreases in `M` (`edgeFarPart_antitone`), `∀ δ, ∃ M` (adopted, rv9 F2)
is equivalent to the paper's `∃ M, ∀ δ` for our purposes and is the weaker hypothesis.

*What Prop. 3.6 gives and what is missing.* [AHM2, Prop. 3.6] is the one-point bound
`𝒦_n(w,w) ≤ Cn e^{-n(Q - Q̌)(w)}` (and its Cauchy–Schwarz consequence for `|𝒦_n(z,w)|²`); since
`Q = Q̌` on the droplet it says nothing inside `S`. With `Q - Q̌ ≥ c d(w,S)²` near a smooth
boundary and `∫_z |𝒦_n(z,w)|² dA(z) = 𝒦_n(w,w)`, it controls the **exterior half** (pairs with `w`
outside at distance `≥ M√(log n/n)`). The **interior half** (`z ∈ A_n(δ)` at depth
`d(z) ≥ M√(log n/n)` paired with `w ∈ A_n(δ)ᶜ` near the edge) needs a near-edge off-diagonal
estimate. Two sufficient routes (rv9 F1): either decay in `|z - w|` near `∂S`,
`|𝒦_n(z,w)| ≤ Cn e^{-c√n|z-w|}` (even exponential decay suffices: the interior far part is then
`O(√n polylog n · e^{-2cM√(log n)}) = o(√n)`), or Gaussian decay in the depth,
`|𝒦_n(z,w)| ≤ Cn e^{-cn d(z)²}` (far part `O(n^{1-cM²})`, hence `M` large). A bound of the form of
(17), `e^{-c√n min(d(z), |z-w|)}`, is **not** enough, even uniformly down to `d(z) ≍ √(log n/n)`:
it does not decay along `∂S`, and the far part is then only `O(√n)`.

It is stated pointwise in `δ`; the uniformity in `δ` on compact sets is *derived*: for `|δ| ≤ D`
the far part of `A_n(δ)` is at most the far parts of `A_n(-D)` and `A_n(D)` (`edgeFarPart_le`),
so the hypothesis is only used at the two values `±D`, with `M := max(M(-D), M(D))` (NOTEBOOK
candidate 4). It involves the Euclidean distance; the proof relates it to the normalised
coordinate `|ξ| < ε_n` of `I_n` by the nearest-point lemma (`mem_edgeTube_of_infDist_lt`):
a point outside the near-edge region `S^{√2 ε_n}_{Q,n}`, `ε_n = M√(a₁ log n)`, is at distance
`≥ M√(log n / n)` from `∂S`.

**Status of `φ` (rv9 F3).** `IsBoundaryAngle` constrains `φ` only on `∂S` (values `e^{iτ}`,
`|φ'| = τ'`); it does **not** identify `φ` with the exterior conformal map, and none should be
added. The theorems hold for *every* `φ` satisfying (i) and (ii) (a stronger statement). It is (i)
that pins `φ` down: (i) sees `φ` only through `(τ(s) - τ(s'))/τ'(s)`; if `τ'` is Lipschitz this is
`(s - s')(1 + O(|s - s'|))`, so any two such `τ` give the same main term up to
`O(log^{3/2} n/√n)` (the main term is Lipschitz in `θ` with a uniform constant); with only the
`C¹` regularity of `IsBoundaryAngle` the difference is `√(log n)·ω_{τ'}(B√(log n/n))`
(`ω_{τ'}` the modulus of continuity), not necessarily `O(log³n/√n)`. (ii) sees `φ` through
`γ(z₀) = τ'/(2√ΔQ)` and `|e^{i(τ(s)-τ(s'))} - 1| ≍ |z₀ - w₀|`. For the true (analytic) `φ` all of
this is moot.

**(iv) `EdgeGeometry`**: the droplet is closed (compactness is not needed), its boundary is a
`C²` Jordan curve parametrised by arc length (the paper assumes it smooth), `ν` is its outward unit
normal (fixed by `normal_eq` + `side`), `side` is the description of `S` near `∂S` in tubular
coordinates (for a compact `S` with `C²` Jordan boundary it follows from the Jordan curve
theorem; we assume it, as allowed), and `ΔQ` is continuous and positive on `∂S`. Injectivity of
the tubular coordinates on a thin tube, the Jacobian, the nearest-point projection, the
description of `A_n(δ)` and the arc-length integral are **proved**. `EdgeGeometry` admits
unbounded `S` (e.g. `{|z| ≥ 1}` with `ν(z) = -z`, `γ(s) = e^{-is}`); this is not a soundness
issue: for such `S` the conclusion would read `f(δ)` where the truth is `f(-δ)`
(`Var N_{Aᶜ} = Var N_A`), and indeed (i) fails for it (its main term is not invariant under
`(ξ, η) ↦ (-ξ, -η)`): the orientation is carried by (i) (rv9 F6).

### 0.5 Main statements (proposed pins)

```lean
-- ★
theorem theorem12_corrected {Q : ℂ → ℝ} (hQ : Measurable Q) {S : Set ℂ} {ν : ℂ → ℂ}
    {γ : ℝ → ℂ} {L : ℝ} (hS : EdgeGeometry Q S ν γ L) {φ : ℂ → ℂ} {τ : ℝ → ℝ}
    (hφ : IsBoundaryAngle φ γ L τ) {p : ℕ → ℕ → ℂ[X]} (hp : ∀ n, IsOrthonormalPolys Q n (p n))
    (h13 : EdgeKernelAsymptotics Q S ν φ (fun n => corrKernel Q n (p n)))
    (h14 : EdgeOffDiagonalBound Q S ν φ (fun n => corrKernel Q n (p n)))
    (hloc : EdgeLocalization Q S ν (fun n => corrKernel Q n (p n))) (δ : ℝ) :
    Tendsto (fun n : ℕ => (ENNReal.ofReal √n)⁻¹ * numberVariance Q n (edgeDilation Q S ν n δ))
      atTop (𝓝 (ENNReal.ofReal (edgeProfile δ / (2 * π * √π)) *
        ∫⁻ z in frontier S, ENNReal.ofReal √(qLap Q z) ∂μH[1]))

-- ★ (uniformly for δ in compact sets, sequential form)
theorem theorem12_corrected_uniform {Q : ℂ → ℝ} (hQ : Measurable Q) {S : Set ℂ} {ν : ℂ → ℂ}
    {γ : ℝ → ℂ} {L : ℝ} (hS : EdgeGeometry Q S ν γ L) {φ : ℂ → ℂ} {τ : ℝ → ℝ}
    (hφ : IsBoundaryAngle φ γ L τ) {p : ℕ → ℕ → ℂ[X]} (hp : ∀ n, IsOrthonormalPolys Q n (p n))
    (h13 : EdgeKernelAsymptotics Q S ν φ (fun n => corrKernel Q n (p n)))
    (h14 : EdgeOffDiagonalBound Q S ν φ (fun n => corrKernel Q n (p n)))
    (hloc : EdgeLocalization Q S ν (fun n => corrKernel Q n (p n)))
    {δ : ℕ → ℝ} {δ₀ : ℝ} (hδ : Tendsto δ atTop (𝓝 δ₀)) :
    Tendsto (fun n : ℕ => (ENNReal.ofReal √n)⁻¹ *
        numberVariance Q n (edgeDilation Q S ν n (δ n)))
      atTop (𝓝 (ENNReal.ofReal (edgeProfile δ₀ / (2 * π * √π)) *
        ∫⁻ z in frontier S, ENNReal.ofReal √(qLap Q z) ∂μH[1]))

-- ★ (uniformly for δ in compact sets, in the shape of `theorem12_ginibre_uniform`)
theorem theorem12_corrected_tendstoUniformlyOn {Q : ℂ → ℝ} (hQ : Measurable Q) {S : Set ℂ}
    {ν : ℂ → ℂ} {γ : ℝ → ℂ} {L : ℝ} (hS : EdgeGeometry Q S ν γ L) {φ : ℂ → ℂ} {τ : ℝ → ℝ}
    (hφ : IsBoundaryAngle φ γ L τ) {p : ℕ → ℕ → ℂ[X]} (hp : ∀ n, IsOrthonormalPolys Q n (p n))
    (h13 : EdgeKernelAsymptotics Q S ν φ (fun n => corrKernel Q n (p n)))
    (h14 : EdgeOffDiagonalBound Q S ν φ (fun n => corrKernel Q n (p n)))
    (hloc : EdgeLocalization Q S ν (fun n => corrKernel Q n (p n))) {K : Set ℝ}
    (hK : IsCompact K) :
    TendstoUniformlyOn (fun (n : ℕ) (δ : ℝ) =>
        (numberVariance Q n (edgeDilation Q S ν n δ)).toReal / √n)
      (fun δ => edgeProfile δ / (2 * π * √π) *
        (∫⁻ z in frontier S, ENNReal.ofReal √(qLap Q z) ∂μH[1]).toReal) atTop K

-- ★ (Lemma 1.4 literally, with the Szegő kernel)
theorem theorem12_corrected_szego {Q : ℂ → ℝ} (hQ : Measurable Q) {S : Set ℂ} {ν : ℂ → ℂ}
    {γ : ℝ → ℂ} {L : ℝ} (hS : EdgeGeometry Q S ν γ L) {φ : ℂ → ℂ} {τ : ℝ → ℝ}
    (hφ : IsBoundaryAngle φ γ L τ) {V : Set ℂ} (hV : IsOpen V) (hSV : frontier S ⊆ V)
    (hφV : DifferentiableOn ℂ φ V) {p : ℕ → ℕ → ℂ[X]} (hp : ∀ n, IsOrthonormalPolys Q n (p n))
    (h13 : EdgeKernelAsymptotics Q S ν φ (fun n => corrKernel Q n (p n)))
    (h14 : EdgeSzegoBound Q S ν φ (fun n => corrKernel Q n (p n)))
    (hloc : EdgeLocalization Q S ν (fun n => corrKernel Q n (p n))) (δ : ℝ) :
    Tendsto (fun n : ℕ => (ENNReal.ofReal √n)⁻¹ * numberVariance Q n (edgeDilation Q S ν n δ))
      atTop (𝓝 (ENNReal.ofReal (edgeProfile δ / (2 * π * √π)) *
        ∫⁻ z in frontier S, ENNReal.ofReal √(qLap Q z) ∂μH[1]))
```

The conclusion mentions neither `φ`, `τ` nor `γ`. The sequential version is the
characterisation of uniform convergence on compact sets (the limit `δ ↦ f(δ)` is continuous):
`f_n → f` uniformly on compacts iff `f_n(δ_n) → f(δ₀)` whenever `δ_n → δ₀`; it stays in `ℝ≥0∞`.
`theorem12_corrected_tendstoUniformlyOn` (rv9 F5) is the real-valued `TendstoUniformlyOn` form, in
the shape of `theorem12_ginibre_uniform`; it is derived from the sequential form
(`tendstoUniformlyOn_of_tendsto_comp`, `continuous_edgeProfile`, and the finiteness
`EdgeGeometry.lintegral_frontier_lt_top`), so that the general theorem visibly specialises to
both `theorem12_ginibre` and `theorem12_ginibre_uniform`. `Q` is only assumed measurable (rv9
F4). For Ginibre `Q_R = |z|²/R²`, `frontier (closedBall 0 R) = sphere 0 R`, so the conclusion of
`theorem12_corrected` is literally the pinned `theorem12_ginibre` (consistency check).
`theorem12_corrected_szego` uses the statement-level `szegoNorm` and `EdgeSzegoBound` (now in
`EdgeTheorem/Defs.lean`).

### 0.6 Satisfiability and non-vacuity (Ginibre `Q_R = |z|²/R²`)

* **(iv) and the `φ`-data hold, formally**: `edgeGeometry_disc`, `isBoundaryAngle_disc`
  (`Disc.lean`) with `S = D̄(0,R)`, `ν(z) = z/R`, `γ(s) = R e^{is/R}`, `L = 2πR`, `φ(z) = z/R`,
  `τ(s) = s/R`. This checks the sign conventions: `-iγ'(s) = e^{is/R} = ν(γ s)`;
  `γ s + ρν(γ s) = (R + ρ)e^{is/R} ∈ D̄(0,R) ⟺ ρ ≤ 0` for `|ρ| < R`; `ΔQ_R = 1/R²`.
* **(i)** By the dilation `z ↦ Rz` (as in `theorem12_printed_false`: the law is the dilation of the
  Ginibre law, `|𝒦^R_n(Rz, Rw)| = R^{-2}|𝒦_n(z,w)|`, and every quantity in (i) is invariant:
  `√(nΔQ_R) log(φ conj φ)/|φ'| = √n log(z₀' conj w₀')`, `|𝒦^R|/(nΔQ_R) = |𝒦|/n`) it suffices
  that `R = 1`. There `𝒦_n(z, w) = n e^{-n(|z|²+|w|²)/2} e_n(n z w̄)`, `e_n` the truncated
  exponential, and `e^{-x}e_n(x) = Q(n, x)` is the regularised incomplete Gamma function; Temme's
  uniform expansion `Q(n, n(1+u)) = ½ erfc(√(n/2) η(u)) + O(n^{-1/2} e^{-nη²/2})`
  (`η(u)² /2 = u - log(1+u)`, uniform for complex `u` near `0`) with
  `n z w̄ = n + √n(ξ + η) + i n ℓ + O(log n)`, `ℓ = arg(z₀ w̄₀) = O(√(log n/n))`, gives (i)
  (this is the paper's own derivation specialised to `φ = id`, `A_j` explicit). Numerically:
  NOTEBOOK N-17 (the additive error is needed near the zeros of `erfc`), rv0 §A3–A4, and rv9 §A.2
  (exact kernel on the Lean region: error `≈ 0.25–0.5 · log n/√n` for `B = 1, 2`, `n ≤ 6400`);
  rv9 §A.3 also confirms (i) for elliptic Ginibre (`τ = 0.5`, `|φ'| ≠ 1`) and that it
  discriminates `L/|φ'|` from `L·|φ'|`.
* **(ii)** For Ginibre the corrected Lemma 1.4 was checked numerically by the corrected-paper
  author (NOTEBOOK N-07: the constant stays near `5.5` for `n = 200, 800, 3200`, also deep inside
  the droplet); the base-point form follows by `edgeOffDiagonalBound_of_szego` (`φ(z) = z`,
  entire). Analytically it is the bound `|Q(n, x) - 𝟙[|x| < n]| ≲ e^{…}/(√n |1 - x/n|)` for
  the incomplete Gamma function away from `x = n` (the Szegő-curve asymptotics of `e_n`). rv9
  §A.4–A.5: the ratios (base-point and literal Szegő form) stay bounded and decrease in `n`.
* **(iii)** For Ginibre it follows from explicit bounds: `|𝒦_n(z,w)| ≤ n e^{-n(|z|-|w|)²/2}`
  (`|e_n(x)| ≤ e^{|x|}`), the reproducing property `∫|𝒦_n(z,w)|² dA(z) = 𝒦_n(w,w)`, the Poisson
  tail `𝒦_n(w,w) = n ℙ(Poi(n|w|²) < n) ≤ n e^{-c n (|w|-1)²}` for `|w| ≥ 1`, and, for `|z| ≤
  1 - M√(log n/n)` and `|w| ≥ 1 - D/√n`, `|𝒦_n(z,w)| ≤ n e^{-n|z-w|²/2} + n e^{-cn(1-|z|)²}`
  (bulk approximation `e_n(x) ≈ e^x` for `|x| ≤ n(1 - M√(log n/n))`); each part is
  `O(n^{1 - cM²})` after integration, hence `o(√n)` for `M` large. rv9 §A.6 (exact radial formula
  for the far part): `n^{-1/2} edgeFarPart → 0` for `M ≳ 1.5` and `δ ∈ {-3, 0, 3}`.
* **Sizes of the constants (rv9 F8).** The constants `C` and `n₀` in (i) and (ii) grow with `B`:
  for Ginibre, (ii) needs `n₀` growing with `B` (the cubic term `e^{O(B³ log^{3/2} n/√n)}` of
  `n log|z|²` outside the droplet, rv9 §A.4), and (i) has large constants at points of high
  curvature (elliptic Ginibre, vertex: error `0.2` at `n = 3200`, rv9 §A.3). Both are compatible
  with the `∀ B, ∃ C n₀` form; (i) and (ii) cannot be made uniform in `B`, and the proof never
  needs that (it uses one `B` depending on `M, D, m`).
* **Non-vacuity of the whole hypothesis set**: for Ginibre all hypotheses hold (above), and the
  conclusion is then `theorem12_ginibre`, which `GinibreEdge.lean` proves unconditionally; so the
  hypotheses are consistent with the true value, and `theorem12_printed_false` shows that they
  would be inconsistent with the printed statement. (Making (i)–(iii) formal for Ginibre is a
  separate, larger task: see Requests.)

### 0.7 Summary of the design choices

1. Hypotheses (i), (iii) literal ((iii) with `∀ δ, ∃ M`, rv9 F2, and attributed correctly: the
   paper uses it without proof, rv9 F1); (ii) in the base-point form allowed by the task ("or an
   equivalent bound"), with the literal form as a proved bridge (`EdgeSzegoBound`).
2. `φ` as data with exactly the properties used (`IsBoundaryAngle`); the substitution of Lemma 6.1
   is done in the angle `τ` (exactly the paper's `t, s` of p. 30), which makes Lemma 6.1 match
   `lemma62` with `c = √ΔQ(z₀)/|φ'(z₀)|` and needs no Lipschitz estimate of the main term in `θ`.
3. The near-edge region is the normalised tube `S^{√2 ε_n}_{Q,n}` (the domain of `I_n ∪ Ĩ_n`,
   `|ξ|, |η| < ε_n`); the localization (iii) in Euclidean distance controls its complement.
4. Uniformity in `δ`: sequential form, from a Lipschitz bound of Lemma 6.2's integral in `δ`
   (`edgeTriple_le_add`) and the localization at `±D`.

---

## 1. Overview of the proof and differences with the paper

Fix the data, `D ≥ sup |δ_n| + 1`, and the constants of §0.2. For `n ≥ n₀`:

1. **(9)**: `Var_n(A) = kernelVariance (𝒦_n) A`, `A = A_n(δ_n)` measurable
   (`measurableSet_edgeDilation`, `numberVariance_eq_kernelVariance`).
2. **Split** (`edgeNear_le_kernelVariance`, `kernelVariance_le_edgeNear_add`):
   `edgeNear ≤ Var ≤ edgeNear + edgeFarPart(M, δ_n)` with the near-edge region
   `N_n = S^{√2 ε_n}_{Q,n}` (`|ξ| < ε_n`).
3. **Localization**: with `M := max(M(-D), M(D))` from (iii) at `±D`,
   `edgeFarPart(M, δ_n) ≤ edgeFarPart(M, -D) + edgeFarPart(M, D)` (`edgeFarPart_le`), and each
   term is `≤ edgeFarPart(M(±D), ±D)` (`edgeFarPart_antitone`), whose `n^{-1/2}`-multiple → 0.
4. **Coordinates** (`edgeNear_bounds`): `(1 - κ_n)² X_n ≤ π² edgeNear ≤ (1 + κ_n)² X_n`,
   `X_n = edgeX(ε_n, δ_n/√2) = ∫_0^L ∫_{-ε_n}^{δ'} ∫_0^L ∫_{δ'}^{ε_n} Y_n`,
   `Y_n = (nΔQ(γ s))^{-1/2}(nΔQ(γ s'))^{-1/2}|𝒦_n(Φ_n(s,ξ), Φ_n(s',η))|²`. This uses the change of
   variables to tubular coordinates (two steps: `(s, ρ)` with Jacobian `|1 + ρκ(s)|`, then the
   fibrewise scaling `ρ = ξ/√(nΔQ(γ s))`, so `ΔQ∘γ` need not be differentiable).
5. **Split in `s'`** (`edgeX_eq`): `X_n = ∫_0^L (I_n(s) + Ĩ_n(s)) ds`, `I_n(s)` over
   `|τ(s') - τ(s)| ≤ r_n` (`edgeClose`), `Ĩ_n(s)` over the rest of the window
   `(s - L/2, s + L/2]` (`edgeFar`); the window comes from periodicity in `s'`.
6. **Lemma 6.1** (`lemma61`): `n^{-1/2} I_n(s) = (√a(s)/4) T_n(s) + o(1)` uniformly,
   `T_n(s) = edgeTriple(c(s)√(log n), ε_n, δ')`, `c(s) = √a(s)/τ'(s)`.
7. **Lemma 6.3** (`lemma63`): `n^{-1/2} Ĩ_n(s) ≤ C/√(log n)` uniformly.
8. **Lemma 6.2** (`tendsto_edgeTriple`): `T_n(s) → edgeLimit(δ₀/√2)` for each `s`; uniformly in
   `s` by monotonicity in `T` (`c(s) ∈ [c₀, c₁]`), so no dominated convergence in `s` is needed.
9. **Constant**: `π⁻² (1/4) edgeLimit(δ/√2) = f(δ)/(2π√π)` (`edgeLimit_div_sqrt_two`) and
   `∫_0^L √a = ∫_{∂S} √ΔQ dℋ¹` (`lintegral_frontier`).

Differences with the paper (all are NOTEBOOK candidates, §12):
* p. 6: injectivity of `h_n` is global, not a consequence of the inverse function theorem alone;
  we prove the standard tubular-neighbourhood statement (local estimate + chord-arc bound).
* p. 30: the Jacobian factor is `1 + κρ` (`κ > 0` for convex `S`), not `1 - κξ/√(2nΔQ)`.
* Lemma 6.1: the additive error of Lemma 1.3 is absorbed pointwise using `P ≤ 1`
  (`|(P+e)² - P²| ≤ 2|e| + e²`); no Cauchy–Schwarz.
* Lemma 6.3: the exact value `2π cot(r/2)` is not needed: `|e^{iα} - 1| ≥ (2/π) min(|α|, 2π-|α|)`
  and `∫_ℝ max(r, m|x|)^{-2} dx = 4/(mr)`.
* Uniformity in `δ` (claimed in Theorem 1.2) is proved via the Lipschitz bound
  `|T(δ) - T(δ')| ≤ 8π|δ - δ'|` (uniform in `n`) and the localization at `δ = ±D` only.

All lower integrals are in `ℝ≥0∞` (no integrability side conditions); real-valued Bochner
integrals appear only in `edgeDecay` (integrable: Gaussian) and in the conversion to `lemma62`.

---

## 2. `EdgeTheorem/Curve.lean`: the boundary curve and the boundary angle

Notation: `hγ : IsEdgeParam S ν γ L`, `hS : EdgeGeometry Q S ν γ L` (so `hS.toIsEdgeParam`),
`hφ : IsBoundaryAngle φ γ L τ`.

### 2.1 `lintegral_Ioc_eq_of_periodic`
`∫⁻ x in Ioc a (a+L), F x = ∫⁻ x in Ioc b (b+L), F x` for `F` `L`-periodic, `L > 0`.
`haveI : Fact (0 < L) := ⟨hL⟩`. Let `f := hF.lift : AddCircle L → ℝ≥0∞` (`Function.Periodic.lift`;
`AddCircle L` is `ℝ ⧸ zmultiples L` by definition), so `F x = f ↑x` (`Function.Periodic.lift_coe`).
Rewrite both sides with `funext` and apply `AddCircle.lintegral_preimage a f` and
`AddCircle.lintegral_preimage b f` (both equal `∫⁻ y : AddCircle L, f y`). ~8 lines.

### 2.2 `Periodic.exists_abs_sub_lt` (uniform continuity)
`f` is uniformly continuous on `Icc (-L) (2L)` (`isCompact_Icc.uniformContinuousOn_of_continuous
hc.continuousOn`); `Metric.uniformContinuousOn_iff` gives `η₁ > 0` with
`|x - y| < η₁ → |f x - f y| < ε` for `x, y ∈ [-L, 2L]`. Put `η := min η₁ L`. Given
`|s - s'| < η`: write `s = s₀ + kL`, `s₀ ∈ [0, L)` (`toIcoMod`, `toIcoMod_add_toIcoDiv_zsmul`,
`zsmul_eq_mul`), `s₀' := s' - kL ∈ (-L, 2L)` (as `|s' - s| < L`). Then `f s = f s₀`,
`f s' = f s₀'` (`hf.sub_int_mul_eq` / `hf.int_mul`), `|s₀ - s₀'| = |s - s'| < η₁`. ~20 lines.

### 2.3 `Periodic.exists_bounds`
`(hf.compact_of_continuous hL.ne' hc)` (`Function.Periodic.compact_of_continuous`) is a compact
nonempty subset of `ℝ`; `IsCompact.exists_isLeast` / `exists_isGreatest` give `y₀ = f s₀`,
`y₁ = f s₁` with `f s₀ ≤ f s ≤ f s₁`. ~8 lines.

### 2.4 Elementary facts (proved): `differentiable`, `lipschitzWith`, `norm_sub_le`, `norm_normal`.

### 2.5 `contDiff_deriv`, `periodic_deriv`
`contDiff_deriv`: `contDiff_succ_iff_deriv` with `2 = 1 + 1` gives `ContDiff ℝ 1 (deriv γ)`.
`periodic_deriv`: `deriv γ (s + L) = deriv (fun x => γ (x + L)) s` (`deriv_comp_add_const`, read
right to left) `= deriv γ s` (`funext hγ.periodic`).

### 2.6 `exists_deriv2_bound`
`g := deriv (deriv γ)` is continuous (`hγ.contDiff_deriv.continuous_deriv le_rfl`) and periodic
(2.5 applied to `deriv γ`, i.e. `deriv_comp_add_const` again with `hγ.periodic_deriv`). By 2.3 for
`fun s => ‖g s‖`, `‖g s‖ ≤ K₀`; put `K := K₀ + 1 > 0`. Lipschitz bound:
`norm_image_sub_le_of_norm_deriv_le` (`Mathlib/Analysis/Calculus/MeanValue.lean`, on `s = univ`,
`convex_univ`) for `deriv γ` (differentiable since `C¹`) gives
`‖deriv γ s - deriv γ s'‖ ≤ K ‖s - s'‖` (`Real.norm_eq_abs`). ~15 lines.

### 2.7 `norm_sub_sub_le` (second-order Taylor)
`g(u) := γ u - ((u - s : ℝ) : ℂ) * deriv γ s`, `deriv g u = deriv γ u - deriv γ s`, so
`‖deriv g u‖ ≤ K|u - s| ≤ K|s' - s|` for `u ∈ uIcc s s'`. `norm_image_sub_le_of_norm_deriv_le`
on the convex set `uIcc s s'` with `C = K|s' - s|` gives `‖g s' - g s‖ ≤ K|s' - s|·|s' - s|`,
and `g s = γ s`, `g s' - g s = γ s' - γ s - (s' - s)γ'(s)`. ~15 lines.

### 2.8 `exists_mem_Ico`, `eq_iff`, `image_Ico`, `image_Icc`, `isCompact_frontier`
* `exists_mem_Ico`: `s₀ := toIcoMod hγ.length_pos 0 s ∈ Ico 0 (0 + L)` (`toIcoMod_mem_Ico`),
  `k := toIcoDiv hγ.length_pos 0 s`, `toIcoMod_add_toIcoDiv_zsmul` and `zsmul_eq_mul`.
* `eq_iff`: (←) `hγ.periodic.int_mul k s` (`Function.Periodic.int_mul` gives period `k * L`;
  rewrite `s + k * L`). (→) write `s = s₀ + kL`, `s' = s₀' + k'L` (above);
  `γ s₀ = γ s = γ s' = γ s₀'`; `hγ.injOn` gives `s₀ = s₀'`, so `s' = s + (k' - k)L` (`push_cast;
  ring`).
* `image_Ico`: `⊆` from `range_eq`; `⊇`: `z = γ s`, `s = s₀ + kL`, `γ s = γ s₀`.
  `image_Icc`: `Ico ⊆ Icc` and `image_Ico` give `⊇`; `⊆` from `range_eq`.
* `isCompact_frontier`: proved.

### 2.9 `exists_chord_ge` (chord-arc bound)
`∃ c > 0, ∀ s s', |s - s'| ≤ L/2 → c|s - s'| ≤ ‖γ s - γ s'‖`.
1. Take `K` from 2.6 and `h₀ := min (1/(2K)) (L/2) > 0`.
2. *Local*: if `|s - s'| ≤ h₀`, by 2.7 (roles: base point `s`) and `‖γ'(s)‖ = 1`,
   `‖γ s' - γ s‖ ≥ ‖(s' - s)γ'(s)‖ - K(s'-s)² = |s'-s|(1 - K|s'-s|) ≥ ½|s' - s|`.
3. *Global*: `X := {p ∈ Icc 0 L ×ˢ Icc (-L) (2*L) | h₀ ≤ |p.1 - p.2| ∧ |p.1 - p.2| ≤ L/2}` is
   compact (closed subset of a compact: `IsCompact.inter_right` with `isClosed_le …`).
   `F p := ‖γ p.1 - γ p.2‖` is continuous and positive on `X`: if `F p = 0` then by `eq_iff`
   `p.2 = p.1 + kL`, so `|p.1 - p.2| = |k| L`, which is `0` or `≥ L`, contradicting
   `0 < h₀ ≤ |p.1-p.2| ≤ L/2`. `IsCompact.exists_forall_le'` (works also if `X = ∅`) gives
   `m₀ > 0` with `m₀ ≤ F` on `X`.
4. For general `s, s'` with `h₀ ≤ |s - s'| ≤ L/2`: shift both by the same `kL` so that
   `s ∈ [0, L)` (`exists_mem_Ico`); then `s' ∈ [-L/2, 3L/2] ⊆ [-L, 2L]`, so `(s, s') ∈ X` and
   `‖γ s - γ s'‖ ≥ m₀ ≥ (2m₀/L)|s - s'|`.
5. `c := min (1/2) (2 m₀ / L)`. ~45 lines; split 3 into a helper if needed.

### 2.10 `hasUnitSpeedOn`, `lintegral_frontier` (proved)
`hasUnitSpeedOn`: `γ` is `1`-Lipschitz, hence absolutely continuous on `[0, L]`
(`LipschitzOnWith.absolutelyContinuousOnInterval`), of bounded variation, with metric derivative
`‖γ'‖ₑ = 1` a.e. (`BoundedVariationOn.ae_metricDerivative_eq_enorm_deriv`), hence of constant speed
`1` (`TauCeti.hasConstantSpeedOnWith_iff_absolutelyContinuousOnInterval_metricDerivative_eq`).
`lintegral_frontier`: `frontier S = γ '' Icc 0 L`, `μH[1] = μHE[1]`
(`Measure.euclideanHausdorffMeasure_one`), Tau Ceti's
`HasUnitSpeedOn.setLIntegral_euclideanHausdorffMeasure_image_eq` (injective on `Ioo 0 L`, any
`f`, no measurability), and `Ico_ae_eq_Icc`.

### 2.11 `EdgeGeometry.continuous_qLap`, `periodic_qLap` (proved), `exists_qLap_bounds`
`continuous_qLap`: `hS.continuousOn_qLap.comp_continuous hS.differentiable.continuous
(fun s => hS.range_eq ▸ mem_range_self s)`. `exists_qLap_bounds`: 2.3 for `a`; `a₀ := a s₀ > 0`
by `qLap_pos` (`γ s₀ ∈ frontier S`), `a₁ := a s₁`.

### 2.12 `IsBoundaryAngle`
* `strictMono`: `strictMono_of_deriv_pos hφ.deriv_pos`.
* `length_pos` (proved): if `L ≤ 0`, `τ(0 + L) ≤ τ 0 < τ 0 + 2π`.
* `periodic_deriv`: `deriv τ (s + L) = deriv (fun x => τ (x + L)) s = deriv (fun x => τ x + 2π) s
  = deriv τ s` (`deriv_comp_add_const`, `funext hφ.add_period`, `deriv_add_const`).
* `exists_deriv_bounds`: 2.3 for `deriv τ` (continuous, periodic, `L > 0` by `length_pos`);
  `m := τ'(s₀) > 0`.
* `surjective`: `τ(s + kL) = τ s + 2πk` for `k : ℤ` (`Int.induction_on` from `add_period`); so
  `τ` is unbounded above and below; `intermediate_value_univ a b hφ.contDiff.continuous` gives
  `Icc (τ a) (τ b) ⊆ range τ`; choose `a, b` with `τ a ≤ y ≤ τ b`.
* `sub_mem_Icc`: `mul_sub_le_image_sub_of_le_deriv` and `image_sub_le_mul_sub_of_deriv_le`
  (`Mathlib/Analysis/Calculus/Deriv/MeanValue.lean`, global versions, `hφ.contDiff.differentiable
  le_rfl`).
* `mul_conj_eq`: `map_eq` at `s, s'`; `conj (cexp (↑x * I)) = cexp (-(↑x) * I)` (`← Complex.exp_conj`,
  `map_mul`, `Complex.conj_ofReal`, `Complex.conj_I`); `← Complex.exp_add`; `push_cast; ring_nf`.
* `log_mul_conj_eq`: `mul_conj_eq`, then `Complex.log_exp` with `im = τ s - τ s' ∈ (-π, π)`
  (from `abs_lt`).
* `norm_deriv_eq`: Let `d := deriv φ (γ s)`. (a) `HasDerivAt φ d (γ s)` (`differentiableAt
  .hasDerivAt`), so `HasFDerivAt φ (d • (1 : ℂ →L[ℝ] ℂ)) (γ s)` (`HasDerivAt.complexToReal_fderiv`);
  with `HasDerivAt γ (deriv γ s) s` (`hγ.differentiable s`), `HasFDerivAt.comp_hasDerivAt` gives
  `HasDerivAt (φ ∘ γ) (d * deriv γ s) s`. (b) `φ ∘ γ = fun u => cexp (τ u * I)` (`funext map_eq`);
  `HasDerivAt (fun u => cexp (↑(τ u) * I)) (cexp (τ s * I) * (deriv τ s * I)) s` from
  `((hφ.contDiff.differentiable le_rfl s).hasDerivAt.ofReal_comp.mul_const I).cexp`. (c)
  `HasDerivAt.unique`; take norms: `‖d‖·1 = 1·|τ'(s)| = τ'(s)` (`Complex.norm_exp_ofReal_mul_I`,
  `Complex.norm_I`, `hγ.norm_deriv`, `deriv_pos`). ~25 lines.
* `norm_exp_sub_one_ge`: `2/π · min |τ s - τ s'| (mL/2) ≤ ‖cexp((τ s - τ s') I) - 1‖` for
  `|s - s'| ≤ L/2`. If `m ≤ 0`: the left side is `≤ 0`. Assume `m > 0`. By symmetry
  (`‖cexp(-xI) - 1‖ = ‖cexp(xI) - 1‖` via `conj`, and `|τ s' - τ s| = |τ s - τ s'|`) assume
  `s' ≤ s`. `α := τ s - τ s' ≥ 0` (`strictMono`); `β := 2π - α = τ(s' + L) - τ s`
  (`add_period`) `≥ m(s' + L - s) ≥ mL/2` (`sub_mem_Icc`, `s ≤ s' + L/2`); so `α ∈ [0, 2π)`.
  `‖cexp(αI) - 1‖ = 2 |sin(α/2)|` (`Complex.norm_exp_I_mul_ofReal_sub_one`, after commuting
  `↑α * I = I * ↑α`). With `μ := min α β ≤ π`: `sin(α/2) = sin(μ/2)` (if `μ = β`:
  `sin(α/2) = sin(π - α/2)`, `Real.sin_pi_sub`), `μ/2 ∈ [0, π/2]`, so
  `sin(μ/2) ≥ (2/π)(μ/2)` (`Real.mul_le_sin`). Hence `‖…‖ ≥ (2/π) μ ≥ (2/π) min α (mL/2)`
  (`min_le_min le_rfl hβ`). ~30 lines.

---

## 3. `EdgeTheorem/Tube.lean`: tubular coordinates

`Ψ(s, ρ) = γ s + ρ ν(γ s)`; on `ℂ ≅ ℝ²`, `tubeMap γ x = γ x.re - I * x.im * deriv γ x.re`
(`tubeMap_mk`, proved, uses `normal_eq`).

### 3.1 `hasFDerivAt_tubeMap`, `continuous_tubeMap`
`tubeDeriv γ x = reCLM.smulRight (γ'(s) - iργ''(s)) + imCLM.smulRight (-iγ'(s))`, `s = x.re`,
`ρ = x.im`. Build the derivative from pieces:
* `HasFDerivAt (fun x => γ x.re) (reCLM.smulRight (γ' s)) x`: `(hγ.differentiable _).hasDerivAt
  .hasFDerivAt.comp x reCLM.hasFDerivAt` and `ContinuousLinearMap.ext` (`(smulRight 1 v).comp reCLM
  = reCLM.smulRight v`).
* likewise `fun x => deriv γ x.re` with `γ''` (`hγ.contDiff_deriv.differentiable le_rfl`);
* `fun x => ((x.im : ℝ) : ℂ)`: `ofRealCLM.comp imCLM` (a CLM: `ContinuousLinearMap.hasFDerivAt`);
* product rule `HasFDerivAt.mul` (ℂ-valued, ℝ-differentiable; `ℂ` is a normed `ℝ`-algebra), then
  `HasFDerivAt.sub`, `HasFDerivAt.const_mul`.
Finish with `convert … using 1; ext h; simp; ring` (evaluate both CLMs on `h`, compare re/im).
`continuous_tubeMap`: `hγ.differentiable.continuous`, `hγ.contDiff_deriv.continuous`,
`Complex.continuous_re/im`; `fun_prop`. ~35 lines.

### 3.2 `det_reCLM_smulRight_add_imCLM_smulRight`
`(reCLM.smulRight a + imCLM.smulRight b).det = a.re * b.im - a.im * b.re`.
`ContinuousLinearMap.det f = LinearMap.det (f : ℂ →ₗ[ℝ] ℂ)`; `← LinearMap.det_toMatrix
Complex.basisOneI`; the matrix entries are `(basisOneI.repr (f (basisOneI j))) i` with
`basisOneI 0 = 1`, `basisOneI 1 = I` (`Complex.coe_basisOneI`), `f 1 = a`, `f I = b`,
`Complex.coe_basisOneI_repr : ⇑(basisOneI.repr z) = ![z.re, z.im]`; so the matrix is
`!![a.re, b.re; a.im, b.im]` and `Matrix.det_fin_two` gives `a.re b.im - b.re a.im`. (Model:
`det_fderivPolarCoordSymm` in `Mathlib/Analysis/SpecialFunctions/PolarCoord.lean`.) ~15 lines.

### 3.3 `det_tubeDeriv`, `continuous_det_tubeDeriv`, `abs_det_tubeDeriv_mem`
With `a = γ' - iργ''`, `b = -iγ'`: `b.re = γ'.im`, `b.im = -γ'.re`, so 3.2 gives
`det = -(a.re γ'.re + a.im γ'.im) = -Re(conj γ' · a) = -(|γ'|² + ρ Im(conj γ' · γ''))`
(`Re(-i w) = Im w`), and `|γ'|² = 1` (`Complex.normSq_eq_norm_sq`, `hγ.norm_deriv`):
`det = -(1 + ρ κ(s))`, `κ = Im(conj γ'(s) γ''(s))` (the signed curvature; `κ = 1/R` for the
circle of radius `R`). Continuity: from 3.3's formula. Bounds: `|κ| ≤ ‖γ'‖‖γ''‖ ≤ K`
(`Complex.abs_im_le_norm`, `norm_mul`, `Complex.norm_conj`), so `|det| = |1 + ρκ|` lies in
`[1 - K|ρ|, 1 + K|ρ|]` (`abs_add`, `abs_sub_abs_le_abs_sub`). ~20 lines.

### 3.4 `IsTubeRadius`, `IsTubeRadius.mono` (proved)
`IsTubeRadius S ν γ L r`: `0 < r`, the side condition for `|ρ| < r`, and injectivity of `Ψ` on
`ℝ/Lℤ × (-r, r)` (`Ψ(s₁,ρ₁) = Ψ(s₂,ρ₂)`, `|ρᵢ| < r` ⟹ `ρ₁ = ρ₂ ∧ s₂ ∈ s₁ + Lℤ`).

### 3.5 `IsEdgeParam.norm_tube_sub_ge` (local estimate)
With `h = s₁ - s₂`, `T = γ'(s₂)`, `N = ν(γ s₂) = -iT`:
`Ψ(s₁,ρ₁) - Ψ(s₂,ρ₂) = [γ s₁ - γ s₂ - hT] + [hT + (ρ₁-ρ₂)N] + ρ₁[ν(γ s₁) - ν(γ s₂)]`.
* `‖γ s₁ - γ s₂ - hT‖ ≤ K h²` (2.7 with `s := s₂`, `s' := s₁`);
* `‖ν(γ s₁) - ν(γ s₂)‖ = ‖γ'(s₁) - γ'(s₂)‖ ≤ K|h|` (`normal_eq`, `norm_mul`, `Complex.norm_I`);
* `‖hT + (ρ₁-ρ₂)(-iT)‖ = ‖T‖·‖h - i(ρ₁-ρ₂)‖ = √(h² + (ρ₁-ρ₂)²) ≥ max(|h|, |ρ₁-ρ₂|)`
  (`hT + Δρ(-iT) = T * (h - Δρ I)`, `Complex.norm_add_mul_I` / `Complex.abs_re_le_norm`,
  `Complex.abs_im_le_norm`).
Triangle inequality (`norm_sub_norm_le`, `norm_add_le`): `‖Ψ₁ - Ψ₂‖ ≥ max(|h|,|Δρ|) - Kh² -
|ρ₁|K|h|`, which is the statement. ~25 lines.

### 3.6 `IsEdgeParam.exists_isTubeRadius`
Constants: `K` (2.6), `c` (2.9), `r_side` (`hγ.side`), `h₁ := min (1/(4K)) (L/2)`,
`r := min r_side (min (1/(4K)) (c * h₁ / 4))`. Side condition: `|ρ| < r ≤ r_side`.
Injectivity: suppose `Ψ(s₁,ρ₁) = Ψ(s₂,ρ₂)`, `|ρᵢ| < r`. Shift `s₂` by `kL` (`Ψ` is `L`-periodic
in `s`: `hγ.periodic`, `hγ.periodic_deriv`) to `s₂'` with `|s₁ - s₂'| ≤ L/2` (take
`s₂' := s₁ + toIocMod hL (-L/2) (s₂ - s₁)`, which lies in `s₂ + Lℤ`). Let `h := |s₁ - s₂'|`.
* If `h ≥ h₁`: `‖γ s₁ - γ s₂'‖ ≥ c h₁` (2.9), but `γ s₁ - γ s₂' = ρ₂ν(γ s₂') - ρ₁ν(γ s₁)` has norm
  `≤ |ρ₁| + |ρ₂| < 2r ≤ c h₁/2` (`norm_normal`): contradiction.
* If `h < h₁`: 3.5 gives `0 ≥ max(h,|Δρ|) - Kh(h + |ρ₁|) ≥ max(h,|Δρ|) - Kh·(1/(4K) + 1/(4K))
  = max(h,|Δρ|) - h/2 ≥ ½ max(h,|Δρ|)`, so `h = 0`, `ρ₁ = ρ₂`, and `s₂ = s₁ + (-k)L`.
~40 lines (helper: the shift to the window).

### 3.7 `IsEdgeParam.exists_coord` (nearest point)
`frontier S = γ '' Icc 0 L` is compact and nonempty; `IsCompact.exists_infDist_eq_dist` gives
`y ∈ frontier S` with `infDist z (frontier S) = dist z y`; `y = γ s₀`, `s₀ ∈ Ico 0 L`
(`image_Ico`). `f u := ‖z - γ u‖²` has a global minimum at `s₀` (`infDist_le_dist_of_mem` with
`γ u ∈ frontier S`), so `IsLocalMin f s₀` (`IsMinOn.isLocalMin` on `univ`) and
`HasDerivAt f (2 * ⟪z - γ s₀, -γ'(s₀)⟫_ℝ) s₀` (`HasDerivAt.norm_sq` of
`(hasDerivAt_const _ z).sub (hγ.differentiable s₀).hasDerivAt`), so
`⟪z - γ s₀, γ'(s₀)⟫_ℝ = 0` (`IsLocalMin.hasDerivAt_eq_zero`). With `w := z - γ s₀`,
`T := γ'(s₀)`, `|T| = 1`: `⟪w, T⟫_ℝ = Re(conj w · T) = 0` (`Complex.inner`), hence
`w · conj T = i Im(w conj T)`, and `w = (w conj T) T = i Im(w conj T) T = ρ (-iT)` with
`ρ := -Im(w · conj T)`. So `z = γ s₀ + ρ ν(γ s₀)` and `|ρ| = ‖w‖ = infDist` (`norm_mul`,
`norm_normal`). ~30 lines.

### 3.8 `lintegral_image_tubeMap` (change of variables)
`D := Ico 0 L ×ℂ Ioo (-r) r` (`Complex.reProdIm`, measurable as `re ⁻¹' _ ∩ im ⁻¹' _`).
1. `InjOn (tubeMap γ) D`: `tubeMap_mk` and `hr.2.2` give `x.im = y.im`, `y.re = x.re + kL`;
   both in `[0, L)` force `k = 0` (`Int` bound from `|kL| < L`); `Complex.ext`.
2. `lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hD (fun x _ => (hasFDerivAt_tubeMap
   hγ x).hasFDerivWithinAt) hinj g` gives `∫⁻ z in tubeMap γ '' D, g = ∫⁻ x in D,
   ofReal |det(tubeDeriv γ x)| * g (tubeMap γ x)`.
3. Transport to `ℝ × ℝ`: `Complex.volume_preserving_equiv_real_prod.symm` (a measurable
   equivalence, `MeasurePreserving.setLIntegral_comp_preimage_emb` or `lintegral_map_equiv`), the
   preimage of `D` is `Ico 0 L ×ˢ Ioo (-r) r`; then `setLIntegral_prod` (the integrand is
   measurable: `continuous_det_tubeDeriv`, `hg.comp continuous_tubeMap.measurable`).
`⟨s, ρ⟩ = measurableEquivRealProd.symm (s, ρ)` by `rfl` (`measurableEquivRealProd_symm_apply`).
~30 lines.

### 3.9 `lintegral_image_mul_left`
`lintegral_image_eq_lintegral_abs_deriv_mul hI (fun x _ => ((hasDerivAt_id x).const_mul c
).hasDerivWithinAt) (mul_right_injective₀ hc.ne').injOn f` gives
`∫⁻ ρ in (c * ·) '' I, f ρ = ∫⁻ ξ in I, ofReal |c * 1| * f (c * ξ)`; then `abs_of_pos`,
`lintegral_const_mul' _ _ ENNReal.ofReal_ne_top`. ~8 lines.

### 3.10 `edgeTube_eq`, `measurableSet_edgeTube`, `measurableSet_edgeDilation` (proved)
* `edgeTube_eq`: `frontier S = range γ` (`hγ.range_eq`); `ext w; constructor` and
  `rintro`/`exact` with `z = γ s`; `mul_comm` for the order of factors.
* `measurableSet_edgeTube`: `F (s, t) := γ s + ((t / √(2 n a(s)) : ℝ) : ℂ) * ν (γ s)` with
  `ν(γ s) = -I γ'(s)` is continuous on `ℝ × ℝ` (for `n = 0` it is `γ s` since `x / 0 = 0`;
  for `n > 0` use `Real.sqrt_pos` and `continuous_qLap`, `Continuous.div`). By `edgeTube_eq` and
  periodicity (`exists_mem_Ico`: replace `s` by `s₀ ∈ [0, L]`),
  `edgeTube = ⋃ k : ℕ, F '' (Icc 0 L ×ˢ Icc (-|δ| + 1/(k+1)) (|δ| - 1/(k+1)))`
  (for `|t| < |δ|` pick `k` with `1/(k+1) ≤ |δ| - |t|`, `exists_nat_one_div_lt`). Each image is
  compact (`(isCompact_Icc.prod isCompact_Icc).image hF`), hence closed, hence measurable
  (`IsCompact.measurableSet`); `MeasurableSet.iUnion`. ~30 lines.

### 3.11 `infDist_lt_of_mem_edgeTube`, `mem_edgeTube_of_infDist_lt`
* `infDist_lt_of_mem_edgeTube`: `z = γ s + ρν(γ s)`, `ρ = t/√(2n a(s))`, `|t| < |δ|`;
  `infDist z ∂S ≤ dist z (γ s) = |ρ|` (`infDist_le_dist_of_mem`, `norm_normal`) and
  `|ρ| = |t|/√(2na(s)) ≤ |t|/√(2na₀) < |δ|/√(2na₀)` (`div_le_div_of_nonneg_left`,
  `Real.sqrt_le_sqrt`, `a₀ ≤ a s`, `n > 0`).
* `mem_edgeTube_of_infDist_lt`: by `exists_coord`, `z = γ s + ρν(γ s)`, `|ρ| = infDist <
  ε/√(n a₁)` (so `ε > 0`). Put `t := ρ √(2 n a(s))`; `a(s) > 0` (`qLap_pos`), so
  `t / √(2na(s)) = ρ` and `|t| = |ρ| √2 √(n a(s)) ≤ |ρ| √2 √(n a₁) < √2 ε = |√2 ε|`
  (`Real.sqrt_mul`, `Real.sqrt_le_sqrt`). Conclude with `z₀ = γ s ∈ frontier S`. ~20 lines.

### 3.12 `mem_edgeTube_iff`
For `|ρ| < r`, `|δ|/√(2na₀) ≤ r`, `n > 0`:
`γ s + ρν(γ s) ∈ edgeTube Q S ν n δ ↔ |ρ| √(2 n a(s)) < |δ|`.
(←) `t := ρ √(2na(s))`, `|t| < |δ|`, `t/√(2na(s)) = ρ` (`a(s) > 0`).
(→) by `edgeTube_eq`, `γ s + ρν = γ s̃ + ρ̃ ν(γ s̃)` with `ρ̃ = t/√(2na(s̃))`, `|t| < |δ|`, hence
`|ρ̃| < |δ|/√(2na₀) ≤ r` (as in 3.11). `hr.2.2` gives `ρ = ρ̃` and `s̃ = s + kL`, so
`a(s̃) = a(s)` (`periodic_qLap`, `Function.Periodic.int_mul`) and
`|ρ| √(2na(s)) = |t| < |δ|`. ~25 lines.

### 3.13 `edgePoint_mem_edgeDilation`
Let `b := √(n a(s)) > 0`, `ρ := ξ / b`, `|ρ| < r` (`hξ`). `edgePoint Q ν n (γ s) ξ = γ s + ρν(γ s)`
(`edgePoint_eq`). Membership:
* in `S` ⟺ `ρ ≤ 0` ⟺ `ξ ≤ 0` (`hr.2.1`, `div_nonpos_iff`/`b > 0`);
* in `edgeTube … δ` ⟺ `|ρ|√(2na(s)) < |δ|` (3.12) ⟺ `√2 |ξ| < |δ|`
  (`|ρ|√(2na(s)) = |ξ|/b · √2 · b`, `Real.sqrt_mul`).
`edgeDilation` unfolds to `if 0 ≤ δ then S ∪ T else S \ T`.
* `ξ < δ/√2`: if `0 ≤ δ`: `ξ ≤ 0` gives `∈ S`; otherwise `0 < ξ < δ/√2` gives `√2|ξ| < δ = |δ|`,
  `∈ T`. If `δ < 0`: `ξ < δ/√2 < 0`, so `∈ S`, and `√2|ξ| = -√2 ξ > -δ = |δ|`, so `∉ T`.
* `δ/√2 < ξ`: if `0 ≤ δ`: `ξ > 0` so `∉ S`, and `√2|ξ| > δ = |δ|` so `∉ T`. If `δ < 0`: either
  `ξ > 0` (`∉ S`) or `δ/√2 < ξ ≤ 0`, where `√2|ξ| = -√2ξ < -δ = |δ|`, so `∈ T`, `∉ S \ T`.
(`Real.sqrt_pos`, `lt_div_iff₀`, `abs_of_nonpos`, `abs_of_pos`.) ~35 lines.

### 3.14 `lintegral_inter_edgeTube` (integrals over the near-edge region in coordinates)
Hypotheses: `IsTubeRadius … r`, `a₀ ≤ a`, `n > 0`, `ε > 0`, `ε/√(na₀) ≤ r`, `B, I` measurable,
`I ⊆ Ioo (-ε) ε`, and `hBI`: for `ξ ∈ Ioo (-ε) ε`, `ξ ≠ c`,
`edgePoint Q ν n (γ s) ξ ∈ B ↔ ξ ∈ I`; `G` measurable. Let `N := edgeTube Q S ν n (√2 ε)`,
`D := Ico 0 L ×ℂ Ioo (-r) r`, `b(s) := √(n a(s))`.
1. `N ⊆ tubeMap γ '' D`: `w ∈ N` gives (3.10) `w = γ s + ρ ν(γ s)`, `ρ = t/√(2na(s))`,
   `|t| < √2 ε`, so `|ρ| < √2ε/√(2na₀) = ε/√(na₀) ≤ r`; replace `s` by `s₀ ∈ [0, L)` (all terms
   are periodic); `w = tubeMap γ ⟨s₀, ρ⟩` (`tubeMap_mk`).
2. `∫⁻ z in B ∩ N, G = ∫⁻ z in tubeMap γ '' D, (B ∩ N).indicator G z`
   (`lintegral_indicator (hB.inter (measurableSet_edgeTube …))`, `Measure.restrict_restrict`,
   `inter_eq_left.2 (inter_subset_right.trans step1)`).
3. 3.8 with `g := (B ∩ N).indicator G` (measurable).
4. Fix `s`. For `|ρ| < r`: `tubeMap γ ⟨s,ρ⟩ ∈ N ↔ |ρ| √(2na(s)) < √2ε` (3.12; `|√2ε|/√(2na₀)
   = ε/√(na₀) ≤ r`) `↔ ρ ∈ (b(s)⁻¹ * ·) '' Ioo (-ε) ε` (`image_mul_left_Ioo`). The latter set is
   inside `Ioo (-r) r` (`ε/b(s) ≤ ε/√(na₀) ≤ r`). So the `ρ`-integral equals
   `∫⁻ ρ in (b(s)⁻¹ * ·) '' Ioo (-ε) ε, ofReal|det| * B.indicator G (tubeMap γ ⟨s, ρ⟩)`
   (`setLIntegral_congr_fun` + `lintegral_indicator`/`restrict_restrict`, or
   `Measure.restrict_congr_set` after rewriting the indicator).
5. 3.9 with `c := b(s)⁻¹`: `= ofReal b(s)⁻¹ * ∫⁻ ξ in Ioo (-ε) ε, ofReal|det ⟨s, b⁻¹ξ⟩| *
   B.indicator G (edgePoint Q ν n (γ s) ξ)` (`tubeMap_mk`, `edgePoint_eq`; `b⁻¹ * ξ = ξ / b`).
6. By `hBI`, the integrand equals `I.indicator (…) ξ` for `ξ ≠ c`; `{c}` is null
   (`Measure.ae_ne` / `measure_singleton`), so `setLIntegral_congr_fun_ae` and then
   `lintegral_indicator hI`, `Measure.restrict_restrict hI`, `inter_eq_left.2 hIε` give the
   integral over `I`. Move the constant inside (`lintegral_const_mul'`); `ofReal b⁻¹ =
   ofReal (1 / √(n a(s)))`.
~60 lines; split steps 1 and 4 into helpers (`edgeTube_subset_image_tubeMap`,
`lintegral_Ioo_tube_eq`) if longer.

---

## 4. `EdgeTheorem/Profile.lean`: the one-dimensional analysis

### 4.1 `tendsto_of_le_add_of_le_add`
`b n - e n ≤ a n ≤ b n + e n` eventually (`tsub_le_iff_right` from `h₂`); both bounds tend to
`B` (`ENNReal.Tendsto.sub hb he (Or.inr ENNReal.zero_ne_top)`, `tsub_zero`; `hb.add he`,
`add_zero`); `tendsto_of_tendsto_of_tendsto_of_le_of_le'`. ~10 lines.

### 4.2 `edgeKernelProfile`: `P(ξ,η,θ) = ½ e^{-(ξ-η)²/2 - θ²/2} |erfc((ξ+η+iθ)/√2)|`
* `edgeKernelProfile_eq`: `‖((ξ-η:ℝ):ℂ) + θ I‖² = (ξ-η)² + θ²` (`Complex.sq_norm`,
  `Complex.normSq_add_mul_I`), so `exp(-(…)/2) = exp(-(ξ-η)²/2 - θ²/2)` (`congr 1; ring`); the
  `erfc` arguments agree: `((ξ+η)/√2 : ℝ) + θ I/√2 = (ξ + η + θ I)/√2` (`push_cast; field_simp`).
* `edgeKernelProfile_nonneg` (proved).
* `edgeKernelProfile_le_one`: `norm_erfc_le ζ` with `ζ = (ξ+η+θI)/√2`, `ζ.im = θ/√2`,
  `ζ.re = (ξ+η)/√2`: `‖erfc ζ‖ ≤ e^{θ²/2} (erfc ζ.re).re ≤ 2 e^{θ²/2}` (`re_erfc_le_two`,
  `(θ/√2)² = θ²/2`). So `P ≤ ½ e^{-(ξ-η)²/2 - θ²/2}·2e^{θ²/2} = e^{-(ξ-η)²/2} ≤ 1`
  (`Real.exp_add`, `Real.exp_le_one_iff`). ~15 lines.
* `edgeKernelProfile_sq`: `(½ e^{x/2} N)² = ¼ e^x N²` with `x = -(ξ-η)² - θ²`
  (`← Real.exp_add` or `Real.exp_nat_mul`-free: `(e^{y})² = e^{2y}` via `← Real.exp_add`; `ring_nf`).
* `continuous_edgeKernelProfile`: `continuous_erfc.comp`, `Real.continuous_exp.comp`; `fun_prop`.

### 4.3 `edgeTriple T ε δ = ∫⁻_{ξ∈(-ε,δ)} ∫⁻_{η∈(δ,ε)} ∫⁻_{θ∈[-T,T]} ofReal(I₆₂(ξ,η,θ))`
with `I₆₂(ξ,η,θ) = e^{-(ξ-η)²-θ²}|erfc((ξ+η+iθ)/√2)|² = 4P²` (`edgeIntegrand62`), and
`edgeLimit δ = (π/√2) ∫_{√2δ}^∞ erfc(t)erfc(-t) dt`.
* `edgeLimit_nonneg`: `mul_nonneg` and `setIntegral_nonneg measurableSet_Ioi
  (fun t _ => re_erfc_mul_erfc_neg_nonneg t)`.
* `edgeLimit_antitone`: `δ ≤ δ'` ⟹ `Ioi (√2δ') ⊆ Ioi (√2δ)`; `setIntegral_mono_set
  integrable_re_erfc_mul_erfc_neg.integrableOn (ae of nonneg) (subset.eventuallyLE)`.
* `edgeTriple_mono`: `lintegral_mono` twice and `lintegral_mono_set (Icc_subset_Icc …)`.

**Two auxiliary bounds** (helpers, state them in the file):
(A) `∫⁻ θ in Icc (-T) T, ofReal(I₆₂ ξ η θ) ≤ ∫⁻ θ, ofReal(I₆₂ ξ η θ) =
ofReal(e^{-(ξ-η)²} · 2√π (erfc(ξ+η)).re) ≤ ofReal(4√π e^{-(ξ-η)²})`: split the exponential
(`Real.exp_sub`/`exp_add`), `ofReal_integral_eq_lintegral_ofReal` with
`(integrable_exp_mul_norm_erfc_sq (ξ+η)).const_mul _` and `integral_exp_mul_norm_erfc_sq`
(note `((ξ+η : ℝ) : ℂ) + θ I = ξ + η + θ I` by `push_cast`), `re_erfc_le_two`.
(B) `∫⁻ η, ofReal(e^{-(ξ-η)²}) = ofReal √π`: `ofReal_integral_eq_lintegral_ofReal` with
`(integrable_exp_neg_mul_sq one_pos).comp_sub_right ξ` (after `(ξ-η)² = (η-ξ)²`),
`integral_sub_right_eq_self`, `integral_gaussian 1`.

* `edgeTriple_le_edgeLimit`: enlarge the domains (`Ioo (-ε) δ ⊆ Iio δ ⊆ Iic δ`,
  `Ioo δ ε ⊆ Ioi δ`, `Icc ⊆ univ`, `lintegral_mono_set`, `setLIntegral_le_lintegral`); by (A) (the
  equality part) the `θ`-integral is `ofReal(e^{-(ξ-η)²}·2√π erfc(ξ+η))`; the `η`-integral over
  `Ioi δ` is `ofReal(edgeInner δ ξ)` (`edgeInner δ ξ = ∫_{η>δ} e^{-(η-ξ)²} 2√π erfc(η+ξ)`,
  `ofReal_integral_eq_lintegral_ofReal (integrable_edgeInner_integrand ξ).integrableOn` and
  `(ξ-η)² = (η-ξ)²`, `ξ+η = η+ξ`); and `∫⁻ ξ in Iic δ, ofReal(edgeInner δ ξ) = ofReal(edgeLimit δ)`
  is `lintegral_edgeInner δ`. ~25 lines.
* `edgeTriple_le_add` (`edgeTriple T ε δ ≤ edgeTriple T ε δ' + ofReal(8π|δ - δ'|)`):
  - If `δ ≤ δ'`: `Ioo δ ε ⊆ Ioo δ' ε ∪ Ioc δ δ'` and `Ioo (-ε) δ ⊆ Ioo (-ε) δ'`, so
    `edgeTriple T ε δ ≤ edgeTriple T ε δ' + ∫⁻ ξ, ∫⁻ η in Ioc δ δ', ∫⁻ θ … `
    (`lintegral_union_le`, `lintegral_mono_set`, `lintegral_add_left` with measurability of the
    inner integrals: the integrand is continuous in `(ξ, η, θ)`,
    `Measurable.lintegral_prod_right'`). Swap `ξ` and `η` (`lintegral_lintegral_swap`), bound the
    `θ`-integral by (A) and the `ξ`-integral by (B): `≤ ∫⁻ η in Ioc δ δ', ofReal(4√π·√π)
    = ofReal(4π(δ' - δ))` (`setLIntegral_const`, `Real.volume_Ioc`, `Real.mul_self_sqrt`).
  - If `δ' < δ`: `Ioo (-ε) δ ⊆ Ioo (-ε) δ' ∪ Ico δ' δ` and `Ioo δ ε ⊆ Ioo δ' ε`; the extra
    strip `ξ ∈ [δ', δ)` is bounded by `ofReal(4π(δ - δ'))` the same way, without swapping.
  `4π ≤ 8π`. ~45 lines; helper `lintegral_strip_le` for the strip bound.
* `edgeTriple_eq_ofReal` (for `T ≥ 0`, `-ε ≤ δ ≤ ε`): from inside out,
  `∫⁻ θ in Icc (-T) T, ofReal(I₆₂) = ofReal(∫ θ in -T..T, I₆₂)`
  (`intervalIntegral.integral_of_le`, `integral_Icc_eq_integral_Ioc`,
  `ofReal_integral_eq_lintegral_ofReal` with `Continuous.integrableOn_Icc`), and similarly for
  `η ∈ Ioo δ ε` and `ξ ∈ Ioo (-ε) δ` (the inner interval integrals are continuous in the outer
  variable: `intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'`, and
  nonnegative: `intervalIntegral.integral_nonneg`; `Ioo` vs `Ioc`: `integral_Ioc_eq_integral_Ioo`).
  Finally rename: in `lemma62` the outer variable `η` runs over `(-ε, δ)` and the inner `ξ` over
  `(δ, ε)`; the integrand `e^{-(ξ-η)²-θ²}|erfc((ξ+η+iθ)/√2)|²` is symmetric in `(ξ, η)`
  (`(ξ-η)² = (η-ξ)²`, `add_comm`), so it is our expression. ~35 lines.
* `tendsto_edgeTriple` (sequential Lemma 6.2): `T_n := c√(log n) ≥ 0` for every `n`.
  Eventually `-ε n ≤ δ₀ ≤ ε n` (`hε.eventually_ge_atTop`), so
  `edgeTriple T_n (ε n) δ₀ = ofReal(lemma62 expression)` and
  `ENNReal.tendsto_ofReal (lemma62 δ₀ c hc ε hε)` gives the limit `ofReal(edgeLimit δ₀)`
  (`edgeLimit` unfolds to the limit of `lemma62`). Then `edgeTriple_le_add` both ways with
  `e n := ofReal(8π|δ n - δ₀|) → 0` (`ENNReal.ofReal_zero`, `hδ.sub_const`, `continuous_abs`) and
  4.1. ~20 lines.

### 4.4 The decay factor of Lemma 1.4
`edgeDecay g₁ g₂ ξ η = e^{-(ξ²+η²)} + ∫_0^∞ t e^{-q(t)} dt`, `q(t) = (ξ+g₁t)² + (η+g₂t)²`.

**`edgeDecay_sq_le`** (`g₀ ≤ g₁, g₂ ≤ G`, `|δ| ≤ D`, `ξ < δ < η`): `edgeDecay² ≤ C e^{-c(δ-ξ)}
e^{-c(η-δ)}` with `c = g₀/(2G)`. Proof (constants depend only on `g₀, G, D`):
1. `Γ := g₁² + g₂² ∈ [2g₀², 2G²]`, `t₀ := -(g₁ξ + g₂η)/Γ`, `u := (g₂ξ - g₁η)/√Γ`. Then
   `q(t) = Γ(t - t₀)² + u²` for all `t` (`field_simp`, `Real.sq_sqrt`, `ring`); in particular
   `ξ² + η² = q(0) ≥ u²`, so `e^{-(ξ²+η²)} ≤ e^{-u²}`.
2. `∫_0^∞ t e^{-q(t)} dt = e^{-u²} ∫_0^∞ t e^{-Γ(t-t₀)²} dt` (`integral_mul_left` after
   `Real.exp_add`) and, for `t ≥ 0`, `t ≤ |t - t₀| + |t₀|`, so the integral is
   `≤ ∫_ℝ (|v| + |t₀|) e^{-Γv²} dv ≤ A₁ + A₂|t₀|` with `A₁ = √(2π)/(2g₀²)`, `A₂ = √π/(√2 g₀)`:
   `|v| e^{-Γv²} ≤ Γ^{-1/2} e^{-Γv²/2}` (`abs_mul_exp_neg_sq_le` at `√Γ v`), `integral_gaussian`,
   `setIntegral_le_integral` (integrability: `integrable_exp_neg_mul_sq`, `Integrable.mono'`).
   (Bochner integrals: integrability of `t ↦ t e^{-q(t)}` on `Ioi 0` from the same bound.)
3. `|t₀| ≤ G(|ξ| + |η|)/(2g₀²)`. Hence `edgeDecay ≤ e^{-u²}(B₁ + B₂(|ξ| + |η|))`,
   `B₁ = 1 + A₁`, `B₂ = A₂ G/(2g₀²)`.
4. With `a := δ - ξ > 0`, `b := η - δ > 0`: `-√Γ u = g₂a + g₁b - (g₂ - g₁)δ ≥ g₀(a+b) - GD`
   (`|g₂ - g₁| ≤ G`), and `√Γ ≤ √2 G`; so `2u² ≥ (((g₀(a+b) - GD)₊)/G)²` and, by
   `y₊² ≥ y - 1/4`, `e^{-2u²} ≤ e^{1/4 + D} e^{-(g₀/G)(a+b)}`.
5. `|ξ| + |η| ≤ a + b + 2D`, and `(B₁ + B₂(2D + x))² ≤ C₃ e^{(g₀/(2G)) x}` for `x ≥ 0`
   (`x ≤ (2/λ) e^{λx/2}` from `Real.add_one_le_exp`, `λ = g₀/(2G)`).
6. Multiply: `edgeDecay² ≤ C₃ e^{1/4+D} e^{-(g₀/(2G))(a+b)}`; `Real.exp_add`.
~60 lines; split 1–3 (`edgeDecay_le_exp_neg_sq`) and 4–6.

**`lintegral_edgeDecay_sq_le`**: `∫⁻ ξ in Iio δ, ∫⁻ η in Ioi δ, ofReal(edgeDecay²) ≤
∫⁻ ξ in Iio δ, ∫⁻ η in Ioi δ, ofReal(C e^{-c(δ-ξ)}) ofReal(e^{-c(η-δ)}) = ofReal(C/c²)`
(`setLIntegral_mono'`, `ENNReal.ofReal_mul`, `lintegral_mul_const'`, `lintegral_const_mul'`;
`∫_{ξ<δ} e^{-c(δ-ξ)} = 1/c` by `integral_exp_mul_Iic` after `e^{-c(δ-ξ)} = e^{-cδ} e^{cξ}`, and
`∫_{η>δ} e^{-c(η-δ)} = 1/c` by `integral_exp_mul_Ioi` (`a = -c < 0`); convert with
`ofReal_integral_eq_lintegral_ofReal`). ~25 lines.

---

## 5. `EdgeTheorem/Near.lean`: the near part in coordinates, and the split of `s'`

Definitions (implemented): `edgeNear K n A N = ∫_{A∩N} ∫_{Aᶜ∩N} |K_n|² dA dA`;
`edgeIntegrand Q ν γ K n s ξ s' η = (n a(s))^{-1/2} (n a(s'))^{-1/2} |K_n(Φ_n(s,ξ), Φ_n(s',η))|²`
(`Φ_n(s,ξ) = edgePoint Q ν n (γ s) ξ`); `edgeX = ∫_0^L ∫_{-ε}^{δ'} ∫_0^L ∫_{δ'}^{ε} edgeIntegrand`;
`angleNear τ s r = τ⁻¹[τ s - r, τ s + r]`; `edgeClose` (`s' ∈ angleNear`) and `edgeFar`
(`s' ∈ (s - L/2, s + L/2] \ angleNear`), both with `ξ, η` outside and `s'` innermost.

### 5.1 `measurable_edgeIntegrand`, `edgeIntegrand_periodic`, `abs_sub_le_of_mem_angleNear`
* Measurability: `s ↦ a(s)` is continuous (`EdgeGeometry.continuous_qLap`); by `edgePoint_eq` and
  `normal_eq`, `Φ_n(s, ξ) = γ s - I ((ξ/√(n a(s)) : ℝ) : ℂ) γ'(s)` is measurable in `(s, ξ)` (real
  division is measurable everywhere: `Measurable.div`); compose with `hK n`
  (`(hK n).comp (Measurable.prodMk …)`), `Measurable.ennreal_ofReal`, `.enorm.pow_const 2`,
  products. `fun_prop`/`measurability` should do most of it.
* `edgeIntegrand_periodic`: `simp only [edgeIntegrand, hS.periodic s']` (all dependence on `s'`
  is through `γ s'`).
* `abs_sub_le_of_mem_angleNear`: `|τ s' - τ s| ≤ r` and `m |s' - s| ≤ |τ s' - τ s|`
  (`IsBoundaryAngle.sub_mem_Icc` in the two orders), so `|s' - s| ≤ r/m` (`le_div_iff₀`).

### 5.2 `edgeNear_bounds`
Let `A = A_n(δ)`, `N = S^{√2 ε}_{Q,n}`, `δ' = δ/√2`, `κ = K ε/√(n a₀)`.
1. `dA = (ofReal π)⁻¹ • volume`: `π² edgeNear = ∫_{A∩N} ∫_{Aᶜ∩N} |K|² (volume)`
   (`Measure.restrict_smul`, `lintegral_smul_measure` twice, `ENNReal.mul_inv_cancel`).
2. Inner integral (fixed `z`): `lintegral_inter_edgeTube` with `B = Aᶜ`, `I = Ioo δ' ε`,
   `c = δ'`, `G = fun w => ‖K n z w‖ₑ^2` (measurable by `hK`). `hBI`: for `ξ ∈ (-ε, ε)`,
   `ξ ≠ δ'`, `edgePoint_mem_edgeDilation` (its `hξ`: `|ξ|/√(n a(s)) ≤ |ξ|/√(n a₀) < ε/√(na₀) ≤ r`)
   gives `Φ ∈ Aᶜ ↔ δ' < ξ`, i.e. `↔ ξ ∈ Ioo δ' ε`. `I ⊆ Ioo (-ε) ε` since `-ε < δ'` (`hδε`).
3. Outer integral: `lintegral_inter_edgeTube` with `B = A`, `I = Ioo (-ε) δ'`, `c = δ'`, and
   `G z = ∫⁻ s' in Ico 0 L, ∫⁻ η in Ioo δ' ε, …` (measurable in `z`:
   `Measurable.lintegral_prod_right'` twice, jointly measurable integrand).
4. Result: `π² edgeNear = ∫_s ∫_{ξ<δ'} ofReal(1/√(na(s))) J(s,ξ) ∫_{s'} ∫_{η>δ'}
   ofReal(1/√(na(s'))) J(s',η) |K|²` with `J(s, ξ) = ofReal |det(tubeDeriv γ ⟨s, ξ/√(na(s))⟩)|`.
   For `|ξ| < ε`: `|ξ/√(na(s))| < ε/√(na₀)`, so `ofReal(1 - κ) ≤ J ≤ ofReal(1 + κ)`
   (`abs_det_tubeDeriv_mem`, `ENNReal.ofReal_le_ofReal`).
5. Pull the `J`-bounds out of the integrals (`lintegral_mono`, `lintegral_const_mul'`,
   `ENNReal.ofReal_mul` with `1 - κ ≥ 0` by `hκ`, `sq`) and move `ofReal(1/√(na(s)))` inside the
   `s'`-integral; what remains is `edgeX Q ν γ L K n ε δ'`. ~50 lines (helper for 2–3:
   `edgeNear_eq_coord` stating the equality of step 4).

### 5.3 `edgeX_eq` (split of the `s'`-integral)
For fixed `s, ξ`:
1. `∫⁻ s' in Ico 0 L, ∫⁻ η in Ioo δ' ε, Y = ∫⁻ η in Ioo δ' ε, ∫⁻ s' in Ico 0 L, Y`
   (`lintegral_lintegral_swap`, measurable by 5.1).
2. `Ico 0 L =ᵐ Ioc 0 (0 + L)` (`Ico_ae_eq_Ioc`, `Measure.restrict_congr_set`) and
   `lintegral_Ioc_eq_of_periodic hL (edgeIntegrand_periodic …) 0 (s - L/2)`; `s - L/2 + L =
   s + L/2`.
3. With `W = Ioc (s - L/2) (s + L/2)`, `C = angleNear τ s r` (measurable), `C ⊆ W` (5.1 and
   `r/m < L/2`): `∫_W = ∫_C + ∫_{W \ C}` (`lintegral_inter_add_sdiff`, `inter_eq_right.2`).
4. `∫⁻ η, (f η + g η) = ∫⁻ η, f η + ∫⁻ η, g η` and then the same in `ξ` (`lintegral_add_left`,
   measurability from 5.1 via `Measurable.lintegral_prod_right'`).
So `edgeX = ∫⁻ s in Ico 0 L, (edgeClose + edgeFar)`. ~35 lines.

---

## 6. `EdgeTheorem/Lemma61.lean`: the region of `I_n`

Notation: `b = b(s) = √(n a(s))`, `θ(s') = b (τ s - τ s')/τ'(s)` (the paper's
`θ = √(nΔQ(z₀))(t - s)/|φ'(z₀)|`, p. 30–31), `T = b r_n/τ'(s) = c(s)√(log n)`,
`P = edgeKernelProfile`, `E_n = C log³n/√n`.

### 6.1 `lemma13_coord`
From `h13` with `B' := max B (1/m)`: constants `C, n₀`. Let `n ≥ max n₀ 1`, `s, s'` with
`|τ s - τ s'| ≤ r_n`, `|ξ|, |η| ≤ B√(log n)`. Then:
* `z₀ = γ s, w₀ = γ s' ∈ frontier S` (`range_eq`); `‖z₀ - w₀‖ ≤ |s - s'| ≤ r_n/m ≤ B' r_n`
  (`norm_sub_le`, `sub_mem_Icc`);
* `r_n ≤ 1 < π` (`Real.log_le_sub_one_of_pos`: `log n ≤ n - 1`), so
  `log(φ z₀ conj φ w₀) = (τ s - τ s') I` (`log_mul_conj_eq`) and `‖deriv φ z₀‖ = τ'(s)`
  (`norm_deriv_eq`);
* the main term of `h13` becomes `½ exp(-‖(ξ-η) + θ I‖²/2) ‖erfc((ξ+η)/√2 + θ I/√2)‖`
  (`push_cast`, `field_simp`; `τ'(s) > 0`) `= P(ξ, η, θ)` (`edgeKernelProfile_eq`). ~25 lines.

### 6.2 `edgeIntegrand_mem_of_abs_sub_le`
Let `X = ‖K‖/(n√(aa'))`, `w := n√(a(s)a(s')) > 0` (`qLap_pos`, `n > 0`). Then
`edgeIntegrand = ofReal(w X²)`: `ofReal(1/√(na))·ofReal(1/√(na')) = ofReal(1/w)`
(`ENNReal.ofReal_mul`, `Real.sqrt_mul`, `Real.sqrt_mul_self`), `‖K‖ₑ^2 = ofReal(‖K‖^2)`
(`ofReal_norm`, `ENNReal.ofReal_pow`), `‖K‖ = wX`. From `|X - P| ≤ E`:
upper: `0 ≤ X ≤ P + E`, so `X² ≤ (P+E)² ≤ P² + 2E + E²` (`P ≤ 1`);
lower: if `P ≥ E`, `X ≥ P - E ≥ 0` and `X² ≥ (P-E)² ≥ P² - 2E`; if `P < E`,
`P² - 2E < 0 ≤ X²` (`P² ≤ P E ≤ E`). `ENNReal.ofReal_le_ofReal`, `mul_le_mul_of_nonneg_left`.
~25 lines.

### 6.3 `lintegral_angleNear_subst`
`f(s') := b(τ s - τ s')/τ'(s)` (`b > 0`, `τ'(s) > 0`). `HasDerivAt f (-b τ'(s')/τ'(s)) s'`;
`f` is strictly antitone (`hφ.strictMono`), hence injective. `lintegral_image_eq_lintegral_abs_deriv_mul
(measurableSet_angleNear hφ s r) (fun x _ => (hf x).hasDerivWithinAt) hinj.injOn H` gives
`∫⁻ θ in f '' angleNear, H = ∫⁻ s' in angleNear, ofReal |f'(s')| * H (f s')`, and
`|f'(s')| = b τ'(s')/τ'(s)`. Image: `f '' angleNear τ s r = Icc (-(b r/τ'(s))) (b r/τ'(s))`:
`⊆` since `τ s - τ s' ∈ [-r, r]`; `⊇`: for `θ` in the interval, `y := τ s - θ τ'(s)/b ∈
[τ s - r, τ s + r]` and `y = τ s'` for some `s'` (`hφ.surjective`), `f s' = θ`. ~25 lines.

### 6.4 `lemma61`
Fix `E > 0`, `D`, `e > 0`. Constants: `a₀, a₁` (`exists_qLap_bounds`), `m, M_τ`
(`exists_deriv_bounds`); `Λ := edgeLimit (-|D|)`; then for `|δ'| ≤ D`,
`edgeTriple T ε δ' ≤ ofReal(edgeLimit δ') ≤ ofReal Λ` (`edgeTriple_le_edgeLimit`,
`edgeLimit_antitone`). Ratio: `R(s,s') := √(a(s')) τ'(s) / (√(a(s)) τ'(s'))`; by
`Periodic.exists_abs_sub_lt` for `√a` and `τ'` (continuous, periodic) there is `h_ω > 0` with
`|R(s,s') - 1| ≤ ω` whenever `|s - s'| < h_ω`, where `ω > 0` is chosen with
`ω (√a₁/4) Λ ≤ e/2` and `ω ≤ 1/2` (estimate:
`|R - 1| ≤ (|√a(s') - √a(s)| τ'(s) + √a(s)|τ'(s) - τ'(s')|)/(√a(s) τ'(s'))`).
`B := E + |D|`; `C, n₁` from `lemma13_coord … B`. Choose `n₀ ≥ n₁` such that for `n ≥ n₀`:
`log n ≥ 1`, `r_n/m < h_ω`, `-ε_n < -|D|` (so `|ξ| ≤ B√(log n)` on the ranges), and
`err_n := (2 a₁/m) √(log n) η_n (ε_n + |D|)² ≤ e/2` with `η_n = 2E_n + E_n²` (possible since
`√(log n)·(log³n/√n)·log n → 0`).

Fix `n ≥ n₀`, `s`, `|δ'| ≤ D`, and `ξ ∈ (-ε_n, δ')`, `η ∈ (δ', ε_n)`. For `s' ∈ angleNear τ s r_n`
(`|s - s'| ≤ r_n/m`, `|R - 1| ≤ ω`): by 6.1 and 6.2 with `P = P(ξ,η,θ(s'))`, `E = E_n`, and
`n√(a(s)a(s')) = |f'(s')|·√n√a(s)·R(s,s')`:
`edgeIntegrand ≤ ofReal(|f'| √n√a(s)(1+ω) P²) + ofReal(n a₁ η_n)`,
`ofReal(|f'| √n√a(s)(1-ω) P²) ≤ edgeIntegrand + ofReal(2 n a₁ E_n)`.
Integrate over `angleNear` (`setLIntegral_mono'`, `lintegral_add_right`, `setLIntegral_const`,
volume `≤ 2r_n/m`: `measure_mono` into `Icc (s - r_n/m) (s + r_n/m)`, `Real.volume_Icc`) and use
6.3 with `H θ = ofReal(P(ξ,η,θ)²) = ofReal(I₆₂(ξ,η,θ)/4)` (`edgeKernelProfile_sq`):
`∫_{angleNear} edgeIntegrand ≤ ofReal(√n√a(s)(1+ω)/4) ∫_{Icc(-T,T)} ofReal(I₆₂) + ofReal(2 n a₁ η_n r_n/m)`
and the lower bound with `(1-ω)` and `2E_n`. Integrate over `η ∈ (δ', ε_n)`, `ξ ∈ (-ε_n, δ')`
(area `≤ (ε_n + |D|)²`): the triple integral becomes `edgeTriple T ε_n δ'`. Multiply by
`(ofReal √n)⁻¹` (`√n r_n = √(log n)`):
`n^{-1/2} I_n ≤ (√a(s)/4)(1+ω) edgeTriple + err_n ≤ (√a(s)/4) edgeTriple + e/2 + e/2`,
and symmetrically for the lower bound (`(1-ω)·X ≥ X - ω X`, `X ≤ (√a₁/4)Λ`). In `ℝ≥0∞` keep
everything as `ofReal` of nonnegative reals and use `ENNReal.ofReal_add`, `ENNReal.ofReal_mul`,
`ENNReal.mul_le_mul`. ~90 lines: split into
`closeInner_le` / `closeInner_ge` (the bounds for the `s'`-integral at fixed `ξ, η`),
`edgeClose_le` / `edgeClose_ge` (after `ξ, η` integration, with explicit errors), and `lemma61`
(choice of `ω`, `n₀`).

---

## 7. `EdgeTheorem/Lemma63.lean`: the region of `Ĩ_n`

### 7.1 `lintegral_inv_max_sq_le`
Translate `s' = s + x` (`lintegral_add_left_eq_self`/`map_add_left_eq_self`) and bound
`max(r, m|x|)^{-2} ≤ r^{-2} 𝟙_{|x| ≤ r/m} + (m|x|)^{-2} 𝟙_{|x| > r/m}`; the first part integrates to
`r^{-2}·2r/m`; the second to `2 ∫_{r/m}^∞ (mx)^{-2} dx = 2/(mr)` (`integral_Ioi_rpow_of_lt` with
exponent `-2`, symmetry `x ↦ -x`: `lintegral_comp_neg`/`Measure.IsNegInvariant`). Total `4/(mr)`.
~30 lines.

### 7.2 `norm_exp_sub_one_ge_max`
`s' ∈ Ioc (s - L/2) (s + L/2)` gives `|s - s'| ≤ L/2`; `s' ∉ angleNear τ s r` gives
`r < |τ s - τ s'|`; `m|s - s'| ≤ |τ s - τ s'|` (`sub_mem_Icc`); `m|s - s'| ≤ mL/2` and
`r ≤ mL/2`. Hence `max r (m|s-s'|) ≤ min |τ s - τ s'| (mL/2)` and `norm_exp_sub_one_ge` applies.

### 7.3 `edgeIntegrand_le_far`
`a₀` from `exists_qLap_bounds`; `C₁, n₁` from `h14 (2/π) B`; `n₀ ≥ n₁` with `n ≥ 1` and
`r_n ≤ mL/2`. For `s'` in the region: `φ(γ s) conj φ(γ s') = cexp((τ s - τ s') I)`
(`mul_conj_eq`), whose distance to `1` is `≥ (2/π) max(r_n, m|s-s'|) ≥ (2/π) r_n` (7.2): the
threshold of `h14` holds, and with `‖deriv φ (γ s)‖ = τ'(s)` (`norm_deriv_eq`),
`‖K‖ ≤ C₁ √n / ‖…‖ · edgeDecay(g(s), g(s'), ξ, η)`, `g = τ'/(2√a)`. Since `edgeDecay ≥ 0`
(`Real.exp_pos`, `setIntegral_nonneg`), squaring and `edgeIntegrand = ofReal(‖K‖²/(n√(aa')))`
(6.2), `n√(aa') ≥ n a₀`: `edgeIntegrand ≤ ofReal(C max(r_n, m|s-s'|)^{-2} edgeDecay²)` with
`C = C₁² π²/(4 a₀)` (use `max C₁ 0`). ~30 lines.

### 7.4 `lemma63`
Constants `a₀, a₁, m, M_τ`; `g₀ = m/(2√a₁)`, `G = M_τ/(2√a₀)` (so `g(s) ∈ [g₀, G]`);
`C₂` from `lintegral_edgeDecay_sq_le` (`g₀, G, |D|`); `C, n₁` from 7.3 with `B = |E| + |D|`.
For `n ≥ n₀` (`n ≥ n₁`, `log n ≥ 1`, `n ≥ 2` so `r_n > 0`), `s`, `|δ'| ≤ D`:
`edgeFar ≤ ∫_{ξ<δ'} ∫_{η>δ'} ofReal(C edgeDecay²) · ∫⁻ s', ofReal(max(r_n, m|s-s'|)^{-2})`
(`lintegral_mono_set` to `Iio δ'`, `Ioi δ'`, `univ`; `ENNReal.ofReal_mul`, `lintegral_const_mul'`)
`≤ ofReal(C·4/(m r_n))·ofReal C₂` (7.1, `lintegral_edgeDecay_sq_le`). Multiply by
`(ofReal √n)⁻¹`: `√n r_n = √(log n)` gives `≤ ofReal((4 C C₂/m)/√(log n))`. ~30 lines.

---

## 8. `EdgeTheorem/Conformal.lean`: Lemma 1.4 with the Szegő kernel (bridge)

`szegoNorm φ z w = √‖φ'(z)‖ √‖φ'(w)‖ / (2π ‖φ(z) conj φ(w) - 1‖)` (`= |𝒮(z, w)|`, p. 9);
`EdgeSzegoBound` is the corrected Lemma 1.4 literally (real `ξ, η`; guard `φ(z) conj φ(w) ≠ 1`).

### 8.1 `IsBoundaryAngle.deriv_comp_eq` (in `Curve.lean`) and `deriv_mul_normal`
`deriv_comp_eq`: steps (a)–(c) of `norm_deriv_eq` (§2.12) give
`φ'(γ s) γ'(s) = cexp(τ s I)·τ'(s) I = τ'(s) I φ(γ s)`. Then `norm_deriv_eq` takes norms, and
`deriv_mul_normal`: `φ'(γ s) ν(γ s) = φ'(γ s)(-I γ'(s)) = -I·τ'(s) I φ(γ s) = τ'(s) φ(γ s)`
(`normal_eq`, `Complex.I_mul_I`).

### 8.2 `exists_taylor_bound_of_differentiableOn`
`frontier S` is compact (`isCompact_frontier`), `V` open: `IsCompact.exists_cthickening_subset_open`
gives `r > 0` with `cthickening r (frontier S) ⊆ V`; `Kc := cthickening r (frontier S)` is compact
(`IsCompact.cthickening`). `φ` is `C^∞` on `V` (`DifferentiableOn.contDiffOn hφV hV`), so
`deriv φ` and `deriv (deriv φ)` are continuous on `V` (holomorphic: `DifferentiableOn.deriv`
with `hV`) and bounded on `Kc` by some `C` (`IsCompact.exists_bound_of_continuousOn`). For
`z₀ ∈ frontier S`, `‖h‖ ≤ r`: the segment `[z₀, z₀ + h] ⊆ closedBall z₀ r ⊆ Kc`
(`Metric.closedBall_subset_cthickening`). `‖deriv φ (z₀ + h)‖ ≤ C`, and for
`g(v) = φ(z₀ + v) - φ'(z₀) v`: `‖deriv g v‖ = ‖φ'(z₀ + v) - φ'(z₀)‖ ≤ C‖v‖` (mean value for
`deriv φ` with `‖φ''‖ ≤ C`, `Convex.norm_image_sub_le_of_norm_deriv_le` on `closedBall z₀ r`,
`convex_closedBall`), and again on the segment: `‖g h - g 0‖ ≤ C‖h‖·‖h‖`. ~35 lines.

### 8.3 `norm_mul_ofReal_sub_one_ge`
`‖u t - 1‖² = (t - 1)² + t ‖u - 1‖²` for `‖u‖ = 1`, `t` real (`Complex.sq_norm`,
`Complex.normSq_apply`, `u.re² + u.im² = 1`; `ring`), so `t‖u - 1‖² ≤ ‖ut - 1‖²` and
`√t‖u - 1‖ ≤ ‖ut - 1‖` (`Real.sqrt_le_sqrt`, `Real.sqrt_sq`, `Real.sqrt_mul'`). ~12 lines.

### 8.4 `norm_mul_conj_sub_one_ge` (the second fact, p. 33)
Constants: `a₀` (`exists_qLap_bounds`), `M_τ`, `r, C` (8.2). Put `ϱ_n := B√(log n)/√(n a₀) → 0`.
For `z₀ = γ s`, `w₀ = γ s'` (`range_eq`), `ρ_z = ξ/√(na(s))`, `ρ_w = η/√(na(s'))`,
`|ρ_z|, |ρ_w| ≤ ϱ_n ≤ r` for `n` large:
* `φ(z) = φ(z₀)(1 + τ'(s) ρ_z) + R_z` with `‖R_z‖ ≤ C ϱ_n²` (8.2 with `h = ρ_z ν(z₀)`, `‖ν‖ = 1`,
  and 8.1: `φ'(z₀) ν(z₀) ρ_z = τ'(s) ρ_z φ(z₀)`); likewise for `w`.
* `u := φ(z₀) conj φ(w₀)`, `‖u‖ = 1` (`mul_conj_eq`, `Complex.norm_exp_ofReal_mul_I`);
  `t := (1 + τ'(s)ρ_z)(1 + τ'(s')ρ_w) ≥ (1 - M_τ ϱ_n)² ≥ 1/4`;
  `φ(z) conj φ(w) = u t + R'` with `‖R'‖ ≤ C' ϱ_n²` (`C' = 2C(1 + M_τ r) + C² r²`).
* By 8.3: `‖φ(z) conj φ(w) - 1‖ ≥ √t ‖u - 1‖ - C'ϱ_n² ≥ ½‖u - 1‖ - C'ϱ_n²`, and
  `C' ϱ_n² = C' B² log n/(n a₀) ≤ (A/4) √(log n/n) ≤ ¼ ‖u - 1‖` for `n` large
  (`(log n / n)/√(log n/n) = √(log n/n) → 0`). ~45 lines; helper for the expansion of `φ(z)`.

### 8.5 `edgeOffDiagonalBound_of_szego`
Given `A > 0`, `B`: `C₁, n₁` from `h B`; `n₂` from 8.4; `r, C_T` from 8.2 and `n₃` with
`ϱ_n ≤ r`. For `n ≥ max`: `φ(z) conj φ(w) ≠ 1` (its distance to `1` is `≥ ¼‖u - 1‖ ≥ ¼ A r_n > 0`),
so `h` applies; `szegoNorm φ z w ≤ C_T/(2π · ¼‖u - 1‖)` (`‖φ'(z)‖, ‖φ'(w)‖ ≤ C_T`,
`Real.sqrt_mul_self`, `div_le_div`); hence
`‖K‖ ≤ (2 max C₁ 0 · C_T/π) √n/‖u - 1‖ · edgeDecay(…)` (`edgeDecay ≥ 0`). ~30 lines.

---

## 9. `EdgeTheorem/Disc.lean`: the geometry of the dilated Ginibre droplet

* `qLap_ginibre_dilate`: `(fun z => ‖z‖^2/R^2) = (R^2)⁻¹ • ginibreQ` (`funext`, `div_eq_inv_mul`,
  `smul_eq_mul`); `InnerProductSpace.laplacian_smul` (needs `ContDiffAt ℝ 2 ginibreQ`:
  `contDiff_norm_sq ℝ`), then `qLap_ginibreQ`. ~10 lines.
* `edgeGeometry_disc` (`γ s = R e^{is/R}`, `L = 2πR`): `length_pos` (`Real.pi_pos`);
  `periodic` (`Complex.exp_add`, `Complex.exp_two_pi_mul_I`); `injOn` (from
  `Complex.exp_eq_exp_iff_exists_int`: `(s - s')/R = 2πk`, and `|s - s'| < 2πR` forces `k = 0`);
  `contDiff` (`fun_prop` / `Complex.contDiff_exp.comp`); `norm_deriv`
  (`HasDerivAt`: `deriv γ s = I e^{is/R}`, norm `1`); `range_eq` (`frontier_closedBall 0 hR.ne'`,
  `range = sphere 0 R` via `Complex.norm_mul_exp_arg_mul_I`); `normal_eq`
  (`-I · I e^{is/R} = e^{is/R} = γ s / R`); `side` with `r = R` (`γ s + ρ ν = (R+ρ) e^{is/R}`,
  norm `R + ρ`; `mem_closedBall_zero_iff`); `isClosed_closedBall`; `continuousOn_const` and
  `1/R² > 0` via `qLap_ginibre_dilate`. ~50 lines; one helper per nontrivial field.
* `isBoundaryAngle_disc` (`φ z = z/R`, `τ s = s/R`): `contDiff` (linear), `deriv τ = 1/R > 0`,
  `τ (s + 2πR) = τ s + 2π` (`field_simp`), `φ (γ s) = e^{i s/R}` (`mul_div_cancel_left₀`),
  `differentiableAt_id.div_const`. ~15 lines.

---

## 10. `EdgeTheorem.lean`: assembly

### 10.1 `edgeNear_le_kernelVariance`
`lintegral_mono_set inter_subset_left` (outer) and, inside, `lintegral_mono` +
`lintegral_mono_set inter_subset_left` (for the `dA`-restricted measures). No measurability needed.

### 10.2 `kernelVariance_le_edgeNear_add`
Let `ε = M √(a₁ log n)`, `N = edgeTube Q S ν n (√2 ε)`, `far z :↔ M √(log n/n) ≤ infDist z ∂S`.
`a₁ > 0` (`a₁ ≥ a(0) > 0`). Identity `ε / √(n a₁) = M √(log n / n)` (`Real.sqrt_mul`,
`Real.sqrt_div'`, `field_simp`). Hence (contrapositive of `mem_edgeTube_of_infDist_lt`):
`z ∉ N → far z`. Pointwise, for all `z, w`:
`‖K z w‖ₑ² ≤ N.indicator (fun z => N.indicator (fun w => ‖K z w‖ₑ²) w) z +
(if far z ∨ far w then ‖K z w‖ₑ² else 0)`. Integrate over `z ∈ A`, `w ∈ Aᶜ` (`dA`):
`lintegral_mono`, `lintegral_add_left` (inner, measurable in `w` by `hK` and
`measurableSet_edgeTube`), `lintegral_add_left` (outer, measurable in `z` by
`Measurable.lintegral_prod_right'`), and `lintegral_indicator` + `Measure.restrict_restrict` to
turn the indicators into `A ∩ N`, `Aᶜ ∩ N`. ~35 lines.

### 10.3 `edgeFarPart_le`
`0 ≤ D` (from `|δ| ≤ D`). Write `T_D = edgeTube Q S ν n D`; `edgeDilation … (-D) = S \ T_D` and
`edgeDilation … D = S ∪ T_D` (if `D = 0`, `T_0 = ∅`: `|t| < 0` is impossible; `unfold
edgeDilation; split_ifs`). For `A = A_n(δ)`: `A ⊆ S ∪ T_D`, `S \ T_D ⊆ A` (`edgeTube_mono` with
`|δ| ≤ D = |D|`). `far z → z ∉ T_D` (`infDist_lt_of_mem_edgeTube` and `hDn`). Pointwise, with
`F(z,w) := if far z ∨ far w then ‖K‖ₑ² else 0`:
`𝟙_A(z) 𝟙_{Aᶜ}(w) F ≤ 𝟙_{S\T_D}(z) 𝟙_{(S\T_D)ᶜ}(w) F + 𝟙_{S∪T_D}(z) 𝟙_{(S∪T_D)ᶜ}(w) F`:
if `far z`: `z ∈ A, z ∉ T_D ⇒ z ∈ S \ T_D`, and `w ∉ A ⊇ S \ T_D`; otherwise `far w`:
`w ∉ T_D`, `w ∉ S` (else `w ∈ S \ T_D ⊆ A`), so `w ∉ S ∪ T_D`, and `z ∈ A ⊆ S ∪ T_D`.
Integrate (indicator form of the set integrals: `lintegral_indicator` with
`measurableSet_edgeDilation`, `MeasurableSet.compl`; `lintegral_add_left` with measurability from
`hK`). ~40 lines.

### 10.4 `tendsto_edgeX`
Let `δ' n = δ n/√2 → δ₀/√2` (`hδ.div_const`), `D := (sup_n |δ n|)/√2 + 1` (bounded:
`hδ.isBoundedUnder_le`/`Metric.isBounded_range_of_tendsto`). Constants `a₀, a₁, m, M_τ`;
`c₀ = √a₀/M_τ`, `c₁ = √a₁/m`, so `c(s) = √a(s)/τ'(s) ∈ [c₀, c₁]`.
1. (`tendsto_edgeW`, helper) `W_n := ∫⁻ s in Ico 0 L, ofReal(√a(s)/4) · edgeTriple(c(s)√(log n),
   ε_n, δ' n)` tends to `ofReal(edgeLimit(δ₀/√2)) · I_a`, `I_a := ∫⁻ s in Ico 0 L,
   ofReal(√a(s)/4) < ⊤` (bounded by `ofReal(√a₁/4)·ofReal L`): squeeze
   `lo_n I_a ≤ W_n ≤ hi_n I_a` with `lo_n = edgeTriple(c₀√(log n), ε_n, δ' n)`,
   `hi_n = edgeTriple(c₁√(log n), …)` (`edgeTriple_mono`, `lintegral_mono`,
   `lintegral_mul_const'`), both `→ ofReal(edgeLimit(δ₀/√2))` (`tendsto_edgeTriple`,
   `ε_n = E√(log n) → ∞`), `ENNReal.Tendsto.mul_const` (`I_a ≠ ⊤`),
   `tendsto_of_tendsto_of_tendsto_of_le_of_le`.
2. For `n` large, `edgeX = ∫⁻ s in Ico 0 L, (I_n(s) + Ĩ_n(s))` (`edgeX_eq`, `r_n/m < L/2`), so
   `(ofReal √n)⁻¹ edgeX = ∫⁻ s in Ico 0 L, (ofReal √n)⁻¹ (I_n + Ĩ_n)` (`lintegral_const_mul'`).
3. Given `e > 0`: by `lemma61 … D e` and `lemma63 … E D`, for `n` large and all `s`:
   `(ofReal √n)⁻¹(I_n + Ĩ_n) ≤ ofReal(√a/4) edgeTriple + ofReal e + ofReal(C/√(log n))` and
   `ofReal(√a/4) edgeTriple ≤ (ofReal √n)⁻¹(I_n + Ĩ_n) + ofReal e`. Integrating over `Ico 0 L`
   (`lintegral_mono`, `lintegral_add_right`, `setLIntegral_const`, `Real.volume_Ico`):
   `|(ofReal √n)⁻¹ edgeX - W_n| ≤ ofReal(L(e + C/√(log n)))` (two inequalities).
4. Conclude with 1 and `ENNReal.tendsto_nhds` (finite limit), or with `tendsto_of_le_add_of_le_add`
   applied for each `e` via `ENNReal.tendsto_nhds_zero`-style `ε`-arguments. ~55 lines (helpers
   `tendsto_edgeW`, `edgeX_sub_le`).

### 10.5 `tendsto_kernelVariance_edgeDilation`
Constants: `a₀, a₁` (`exists_qLap_bounds`), `Kc` (`exists_deriv2_bound`), `r`
(`exists_isTubeRadius`), `D := sup|δ n| + 1`, `M₋, M₊` from `hloc (-D)`, `hloc D`,
`M := max M₋ M₊ > 0`, `E := M√a₁ > 0`, `ε_n = E√(log n)`, `κ_n = Kc ε_n/√(n a₀) → 0`. Eventually (all `→ ∞`/`→ 0` arguments, `n ≥ 2`):
`ε_n/√(n a₀) ≤ r`, `κ_n ≤ 1`, `|δ n|/√2 < ε_n`, `|δ n|/√(2 n a₀) ≤ r`,
`D/√(2 n a₀) ≤ M √(log n/n)`. With `V_n := kernelVariance (K n) (A_n(δ n))`,
`N_n := edgeNear K n (A_n(δ n)) (edgeTube … (√2 ε_n))` (note `√2 (M √(a₁ log n)) = √2 ε_n`):
* `N_n ≤ V_n ≤ N_n + edgeFarPart(M, δ n) ≤ N_n + edgeFarPart(M, -D) + edgeFarPart(M, D)`
  (10.1–10.3); `edgeFarPart(M, ±D) ≤ edgeFarPart(M_±, ±D)` (`edgeFarPart_antitone`,
  `le_max_left/right`), and `(ofReal √n)⁻¹ edgeFarPart(M_±, ±D) → 0` (`hloc`); squeeze with
  `tendsto_of_tendsto_of_tendsto_of_le_of_le` (lower bound `0`).
* `(ofReal π)² N_n ∈ [(1-κ_n)² X_n, (1+κ_n)² X_n]` (`edgeNear_bounds`), and
  `(ofReal √n)⁻¹ X_n → ofReal(edgeLimit(δ₀/√2)) I_a` (10.4); `ofReal((1 ± κ_n)²) → 1`; so
  `(ofReal √n)⁻¹ N_n → (ofReal π)⁻² ofReal(edgeLimit(δ₀/√2)) I_a` (`ENNReal.Tendsto.mul`,
  `ENNReal.Tendsto.const_mul`, squeeze).
* Squeeze `V_n` (`tendsto_of_tendsto_of_tendsto_of_le_of_le'`, `ENNReal.Tendsto.add`).
* Constant: `I_a = ofReal(1/4) ∫⁻ s in Ico 0 L, ofReal √a(s)` (`ENNReal.ofReal_mul`,
  `lintegral_const_mul'`), `∫⁻ s in Ico 0 L, ofReal √a(s) = ∫⁻ z in frontier S, ofReal √(qLap Q z)
  ∂μH[1]` (`lintegral_frontier`), and `(ofReal π)⁻² · ofReal(edgeLimit(δ₀/√2)) · ofReal(1/4) =
  ofReal(1/π² · (1/4) · edgeLimit(δ₀/√2)) = ofReal(edgeProfile δ₀/(2π√π))`
  (`ENNReal.ofReal_inv_of_pos`, `ENNReal.ofReal_pow`, `ENNReal.ofReal_mul`,
  `edgeLimit_div_sqrt_two`, `edgeLimit_nonneg`). ~60 lines (helpers: the eventual conditions;
  `tendsto_edgeNear`; the constant).

### 10.6 Main theorems (proved in the scaffold)
`measurable_corrKernel` (proved): from `Measurable Q` (`Real.measurable_exp`,
`Complex.measurable_ofReal`, `Finset.measurable_sum`, continuity of polynomial evaluation).
`edgeFarPart_antitone` (proved): `M ≤ M'` makes the condition `M'√(log n/n) ≤ infDist` stronger.
`theorem12_corrected_uniform`: `measurable_corrKernel` gives measurability;
`numberVariance_eq_kernelVariance (hp n) (measurableSet_edgeDilation hS n (δ n))` and 10.5.
`theorem12_corrected`: constant sequence. `theorem12_corrected_szego`: `edgeOffDiagonalBound_of_szego`.

### 10.7 `TendstoUniformlyOn` corollary (rv9 F5)
* `edgeProfile_nonneg`, `continuous_edgeProfile` (proved; closed form `edgeProfile_eq`,
  `continuous_re_erfc`, `continuous_re_erfc_mul_erfc_neg`, `continuous_erfc`).
* `EdgeGeometry.lintegral_frontier_lt_top` (proved): `lintegral_frontier` and `√a ≤ √a₁` on
  `Ico 0 L` of finite measure.
* `tendstoUniformlyOn_of_tendsto_comp` (to prove; ~45 lines): `Metric.tendstoUniformlyOn_iff`;
  by contradiction there are `ε > 0` and (`Filter.extraction_of_frequently_atTop`) a strictly
  increasing `n_k` and `x_k ∈ K` with `dist (f x_k) (F n_k x_k) ≥ ε`; by compactness
  (`IsCompact.tendsto_subseq`) `x_{ψ k} → x₀ ∈ K`. Define `δ n := x_{ψ k}` if `n = n_{ψ k}`
  (unique `k` since `n ∘ ψ` is injective; `Function.extend` or `Classical.choose`), and `x₀`
  otherwise; then `δ → x₀` (`tendsto_atTop` with the two cases), so `F n (δ n) → f x₀`, hence along
  `n_{ψ k}`: `F (n_{ψ k}) x_{ψ k} → f x₀` (`StrictMono.tendsto_atTop` composed), while
  `f x_{ψ k} → f x₀` (continuity): `dist → 0`, contradiction.
* `theorem12_corrected_tendstoUniformlyOn` (proved from the above): `ENNReal.tendsto_toReal` at the
  finite limit, `ENNReal.toReal_mul`, `ENNReal.toReal_inv`, `ENNReal.toReal_ofReal`.

---

## 11. Lean statements (verbatim from the scaffold; proofs elided as `…`)

Each helper file opens `MeasureTheory Metric Set Filter Complex Function` (and `Polynomial` in
`EdgeTheorem.lean`) with `open scoped ENNReal NNReal Topology Real ComplexConjugate`
(`EdgeTheorem/Defs.lean` opens exactly what `Defs.lean` opens), and declares
`variable {Q : ℂ → ℝ} {S : Set ℂ} {ν : ℂ → ℂ} {γ : ℝ → ℂ} {L : ℝ} {φ : ℂ → ℂ} {τ : ℝ → ℝ}
{K : ℕ → ℂ → ℂ → ℂ}` (the subset it uses). Estimated size of the implementation: Curve ~350
lines, Tube ~450, Profile ~350, Near ~200, Lemma61 ~250, Lemma63 ~150, Conformal ~200, Disc ~120,
EdgeTheorem ~250 (total ≈ 2300).

```lean

-- CountingStatistics/EdgeTheorem/Defs.lean

/-- The point `z₀ + n⃗(z₀) ξ / √(n ΔQ(z₀))` of Lemmas 1.3 and 1.4 (p. 8–9); for `z₀ ∈ ∂S` it is
`h_n(z₀, √2 ξ)` in the notation (11) of `edgeTube`. -/
noncomputable def edgePoint (Q : ℂ → ℝ) (ν : ℂ → ℂ) (n : ℕ) (z₀ : ℂ) (ξ : ℝ) : ℂ :=
  z₀ + ν z₀ * ((ξ / √(n * qLap Q z₀) : ℝ) : ℂ)

/-- The decay factor of the corrected Lemma 1.4 (p. 9; NOTEBOOK N-07):
`e^{-q(0)} + ∫_0^∞ t e^{-q(t)} dt` with `q(t) = (ξ + g₁ t)² + (η + g₂ t)²`, where
`g₁ = γ(z₀) = |φ'(z₀)| / (2 √ΔQ(z₀))` and `g₂ = γ(w₀)`. -/
noncomputable def edgeDecay (g₁ g₂ ξ η : ℝ) : ℝ :=
  Real.exp (-(ξ ^ 2 + η ^ 2)) +
    ∫ t in Ioi (0 : ℝ), t * Real.exp (-((ξ + g₁ * t) ^ 2 + (η + g₂ * t) ^ 2))

/-- (iv) The boundary of `S` is a `C²` simple closed curve of length `L`, parametrised by arc
length by the `L`-periodic map `γ`, injective on `[0, L)`; `ν (γ s) = -i γ'(s)` is the outward
unit normal (so `γ` runs counterclockwise around `S`); near `∂S`, the point `γ s + ρ ν(γ s)` lies
in `S` exactly when `ρ ≤ 0` (the description of `S` in tubular coordinates). -/
structure IsEdgeParam (S : Set ℂ) (ν : ℂ → ℂ) (γ : ℝ → ℂ) (L : ℝ) : Prop where
  length_pos : 0 < L
  periodic : Function.Periodic γ L
  injOn : InjOn γ (Ico 0 L)
  contDiff : ContDiff ℝ 2 γ
  norm_deriv : ∀ s, ‖deriv γ s‖ = 1
  range_eq : range γ = frontier S
  normal_eq : ∀ s, ν (γ s) = -Complex.I * deriv γ s
  side : ∃ r : ℝ, 0 < r ∧ ∀ s ρ : ℝ, |ρ| < r → (γ s + (ρ : ℂ) * ν (γ s) ∈ S ↔ ρ ≤ 0)

/-- (iv) The geometric hypotheses of the corrected Theorem 1.2 (p. 7): `S` is closed, `∂S` is
the curve `γ` (`IsEdgeParam`), and `ΔQ` is continuous and positive on `∂S`. -/
structure EdgeGeometry (Q : ℂ → ℝ) (S : Set ℂ) (ν : ℂ → ℂ) (γ : ℝ → ℂ) (L : ℝ) : Prop
    extends IsEdgeParam S ν γ L where
  isClosed : IsClosed S
  continuousOn_qLap : ContinuousOn (qLap Q) (frontier S)
  qLap_pos : ∀ z ∈ frontier S, 0 < qLap Q z

/-- The boundary values of the exterior conformal map `φ : S_Qᶜ → D̄ᶜ` of p. 6, as used in
Section 6: `φ` is complex differentiable at the points of `∂S`, and `φ(γ s) = e^{iτ(s)}` for a
`C¹` angle function `τ` with `τ' > 0` (then `τ' = |φ' ∘ γ|`, `IsBoundaryAngle.norm_deriv_eq`) and
`τ(s + L) = τ(s) + 2π` (`φ` maps `∂S` bijectively onto the unit circle). This does not tie `φ`
to the conformal map (only its boundary values enter); it is the hypothesis (i) that pins `φ`
down (`blueprint/M12_EdgeTheorem.md` §0.4). -/
structure IsBoundaryAngle (φ : ℂ → ℂ) (γ : ℝ → ℂ) (L : ℝ) (τ : ℝ → ℝ) : Prop where
  contDiff : ContDiff ℝ 1 τ
  deriv_pos : ∀ s, 0 < deriv τ s
  add_period : ∀ s, τ (s + L) = τ s + 2 * π
  map_eq : ∀ s, φ (γ s) = Complex.exp (τ s * Complex.I)
  differentiableAt : ∀ s, DifferentiableAt ℂ φ (γ s)

/-- (i) **The corrected Lemma 1.3** (p. 8, (13); NOTEBOOK N-05, N-17), for real `ξ, η`: with
`z = z₀ + n⃗(z₀) ξ/√(nΔQ(z₀))`, `w = w₀ + n⃗(w₀) η/√(nΔQ(w₀))` and `𝓛 = log(φ(z₀) conj φ(w₀))`,
`(n √(ΔQ(z₀)ΔQ(w₀)))⁻¹ |𝒦_n(z, w)| =
  ½ exp(-½ |ξ - η + √(nΔQ(z₀)) 𝓛/|φ'(z₀)||²) |erfc((ξ + η)/√2 + √(nΔQ(z₀)) 𝓛/(√2 |φ'(z₀)|))|
  + O(log³ n / √n)`,
uniformly for `z₀, w₀ ∈ ∂S` with `|z₀ - w₀| = O(√(log n / n))` and `ξ, η = O(√(log n))`. -/
def EdgeKernelAsymptotics (Q : ℂ → ℝ) (S : Set ℂ) (ν φ : ℂ → ℂ) (K : ℕ → ℂ → ℂ → ℂ) : Prop :=
  ∀ B : ℝ, ∃ C : ℝ, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ z₀ ∈ frontier S, ∀ w₀ ∈ frontier S,
    ‖z₀ - w₀‖ ≤ B * √(Real.log n / n) → ∀ ξ η : ℝ, |ξ| ≤ B * √(Real.log n) →
      |η| ≤ B * √(Real.log n) →
        |‖K n (edgePoint Q ν n z₀ ξ) (edgePoint Q ν n w₀ η)‖ / (n * √(qLap Q z₀ * qLap Q w₀))
            - 1 / 2 * Real.exp (-‖((ξ - η : ℝ) : ℂ) + (√(n * qLap Q z₀) : ℂ) *
                Complex.log (φ z₀ * conj (φ w₀)) / (‖deriv φ z₀‖ : ℂ)‖ ^ 2 / 2) *
              ‖erfc (((ξ + η) / √2 : ℝ) + (√(n * qLap Q z₀) : ℂ) *
                Complex.log (φ z₀ * conj (φ w₀)) / ((√2 * ‖deriv φ z₀‖ : ℝ) : ℂ))‖| ≤
          C * Real.log n ^ 3 / √n

/-- (ii) **The corrected Lemma 1.4** (p. 9; NOTEBOOK N-07) on the range used in Lemma 6.3:
`n^{-1/2} |𝒦_n(z, w)| ≤ C |φ(z₀) conj φ(w₀) - 1|⁻¹ (e^{-q(0)} + ∫_0^∞ t e^{-q(t)} dt)`, with `q`
as in `edgeDecay` and `γ(z₀) = |φ'(z₀)|/(2√ΔQ(z₀))`, uniformly for `z₀, w₀ ∈ ∂S` with
`|φ(z₀) conj φ(w₀) - 1| ≥ A √(log n / n)` and `ξ, η = O(√(log n))`. On this range the Szegő
kernel `|𝒮(z, w)|` of the printed lemma is comparable to `|φ(z₀) conj φ(w₀) - 1|⁻¹` (the
"second fact" of the proof of Lemma 6.3, p. 33). -/
def EdgeOffDiagonalBound (Q : ℂ → ℝ) (S : Set ℂ) (ν φ : ℂ → ℂ) (K : ℕ → ℂ → ℂ → ℂ) : Prop :=
  ∀ A B : ℝ, 0 < A → ∃ C : ℝ, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ z₀ ∈ frontier S, ∀ w₀ ∈ frontier S,
    A * √(Real.log n / n) ≤ ‖φ z₀ * conj (φ w₀) - 1‖ → ∀ ξ η : ℝ, |ξ| ≤ B * √(Real.log n) →
      |η| ≤ B * √(Real.log n) →
        ‖K n (edgePoint Q ν n z₀ ξ) (edgePoint Q ν n w₀ η)‖ ≤
          C * √n / ‖φ z₀ * conj (φ w₀) - 1‖ *
            edgeDecay (‖deriv φ z₀‖ / (2 * √(qLap Q z₀))) (‖deriv φ w₀‖ / (2 * √(qLap Q w₀))) ξ η

/-- The part of the variance integral `∫_{A_n(δ)} ∫_{A_n(δ)ᶜ} |K_n(z, w)|² dA dA` (9) where `z`
or `w` is at distance `≥ M √(log n / n)` from `∂S` (p. 32–33). -/
noncomputable def edgeFarPart (Q : ℂ → ℝ) (S : Set ℂ) (ν : ℂ → ℂ) (K : ℕ → ℂ → ℂ → ℂ) (M : ℝ)
    (n : ℕ) (δ : ℝ) : ℝ≥0∞ :=
  ∫⁻ z in edgeDilation Q S ν n δ, ∫⁻ w in (edgeDilation Q S ν n δ)ᶜ,
    (if M * √(Real.log n / n) ≤ infDist z (frontier S) ∨
        M * √(Real.log n / n) ≤ infDist w (frontier S) then ‖K n z w‖ₑ ^ 2 else 0) ∂dA ∂dA

/-- (iii) **Near-edge localization**: the localization claim of p. 32–33, which the paper uses
without proof (attributed there to [AHM2, Prop. 3.6] and [Ameur]; Prop. 3.6 gives only the
exterior decay `𝒦_n(w,w) ≤ Cn e^{-n(Q - Q̌)(w)}`, NOTEBOOK N-23): for every `δ` there is `M > 0`
such that the part of the variance integral of `A_n(δ)` where `z` or `w` is at distance
`≥ M √(log n / n)` from `∂S` is `o(√n)`. -/
def EdgeLocalization (Q : ℂ → ℝ) (S : Set ℂ) (ν : ℂ → ℂ) (K : ℕ → ℂ → ℂ → ℂ) : Prop :=
  ∀ δ : ℝ, ∃ M : ℝ, 0 < M ∧
    Tendsto (fun n : ℕ => (ENNReal.ofReal √n)⁻¹ * edgeFarPart Q S ν K M n δ) atTop (𝓝 0)

/-- The modulus of the Szegő kernel of `∂S` (p. 9):
`|𝒮(z, w)| = |φ'(z)|^{1/2} |φ'(w)|^{1/2} / (2π |φ(z) conj φ(w) - 1|)`. -/
noncomputable def szegoNorm (φ : ℂ → ℂ) (z w : ℂ) : ℝ :=
  √‖deriv φ z‖ * √‖deriv φ w‖ / (2 * π * ‖φ z * conj (φ w) - 1‖)

/-- **The corrected Lemma 1.4** (p. 9; NOTEBOOK N-07), literally, for real `ξ, η`:
`n^{-1/2} |𝒦_n(z, w)| ≤ C |𝒮(z, w)| (e^{-q(0)} + ∫_0^∞ t e^{-q(t)} dt)`, uniformly for
`z₀, w₀ ∈ ∂S` and `ξ, η = O(√(log n))`, at the points where `φ(z) conj φ(w) ≠ 1` (Lean's
`x / 0 = 0` would otherwise force `𝒦_n = 0` there). -/
def EdgeSzegoBound (Q : ℂ → ℝ) (S : Set ℂ) (ν φ : ℂ → ℂ) (K : ℕ → ℂ → ℂ → ℂ) : Prop :=
  ∀ B : ℝ, ∃ C : ℝ, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ z₀ ∈ frontier S, ∀ w₀ ∈ frontier S, ∀ ξ η : ℝ,
    |ξ| ≤ B * √(Real.log n) → |η| ≤ B * √(Real.log n) →
      φ (edgePoint Q ν n z₀ ξ) * conj (φ (edgePoint Q ν n w₀ η)) ≠ 1 →
        ‖K n (edgePoint Q ν n z₀ ξ) (edgePoint Q ν n w₀ η)‖ / √n ≤
          C * szegoNorm φ (edgePoint Q ν n z₀ ξ) (edgePoint Q ν n w₀ η) *
            edgeDecay (‖deriv φ z₀‖ / (2 * √(qLap Q z₀))) (‖deriv φ w₀‖ / (2 * √(qLap Q w₀)))
              ξ η


-- CountingStatistics/EdgeTheorem/Curve.lean

/-- Shifting the window of integration of a periodic function. -/
theorem lintegral_Ioc_eq_of_periodic {F : ℝ → ℝ≥0∞} {L : ℝ} (hL : 0 < L) (hF : Periodic F L)
    (a b : ℝ) : ∫⁻ x in Ioc a (a + L), F x = ∫⁻ x in Ioc b (b + L), F x := …

/-- A continuous periodic function is uniformly continuous. -/
theorem Periodic.exists_abs_sub_lt {f : ℝ → ℝ} {L : ℝ} (hL : 0 < L) (hf : Periodic f L)
    (hc : Continuous f) {ε : ℝ} (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ s s' : ℝ, |s - s'| < η → |f s - f s'| < ε := …

/-- A continuous periodic function attains its bounds. -/
theorem Periodic.exists_bounds {f : ℝ → ℝ} {L : ℝ} (hL : 0 < L) (hf : Periodic f L)
    (hc : Continuous f) : ∃ s₀ s₁ : ℝ, ∀ s, f s₀ ≤ f s ∧ f s ≤ f s₁ := …

-- in namespace IsEdgeParam
theorem differentiable (hγ : IsEdgeParam S ν γ L) : Differentiable ℝ γ := …

-- in namespace IsEdgeParam
/-- `γ` is `1`-Lipschitz (unit speed). -/
theorem lipschitzWith (hγ : IsEdgeParam S ν γ L) : LipschitzWith 1 γ := …

-- in namespace IsEdgeParam
theorem norm_sub_le (hγ : IsEdgeParam S ν γ L) (s s' : ℝ) : ‖γ s - γ s'‖ ≤ |s - s'| := …

-- in namespace IsEdgeParam
theorem contDiff_deriv (hγ : IsEdgeParam S ν γ L) : ContDiff ℝ 1 (deriv γ) := …

-- in namespace IsEdgeParam
theorem periodic_deriv (hγ : IsEdgeParam S ν γ L) : Periodic (deriv γ) L := …

-- in namespace IsEdgeParam
theorem norm_normal (hγ : IsEdgeParam S ν γ L) (s : ℝ) : ‖ν (γ s)‖ = 1 := …

-- in namespace IsEdgeParam
/-- A bound `K` for `|γ''|` (the curvature), and the resulting Lipschitz bound for `γ'`. -/
theorem exists_deriv2_bound (hγ : IsEdgeParam S ν γ L) :
    ∃ K : ℝ, 0 < K ∧ (∀ s, ‖deriv (deriv γ) s‖ ≤ K) ∧
      ∀ s s', ‖deriv γ s - deriv γ s'‖ ≤ K * |s - s'| := …

-- in namespace IsEdgeParam
/-- Second-order Taylor bound: `|γ(s') - γ(s) - (s' - s) γ'(s)| ≤ K (s' - s)²`. -/
theorem norm_sub_sub_le (hγ : IsEdgeParam S ν γ L) {K : ℝ}
    (hK : ∀ s s', ‖deriv γ s - deriv γ s'‖ ≤ K * |s - s'|) (s s' : ℝ) :
    ‖γ s' - γ s - ((s' - s : ℝ) : ℂ) * deriv γ s‖ ≤ K * (s' - s) ^ 2 := …

-- in namespace IsEdgeParam
/-- Every real number is congruent modulo `L` to a point of `[0, L)`. -/
theorem exists_mem_Ico (hγ : IsEdgeParam S ν γ L) (s : ℝ) :
    ∃ s₀ ∈ Ico 0 L, ∃ k : ℤ, s = s₀ + k * L := …

-- in namespace IsEdgeParam
/-- The parametrisation is injective modulo `L`. -/
theorem eq_iff (hγ : IsEdgeParam S ν γ L) {s s' : ℝ} :
    γ s = γ s' ↔ ∃ k : ℤ, s' = s + k * L := …

-- in namespace IsEdgeParam
theorem image_Ico (hγ : IsEdgeParam S ν γ L) : γ '' Ico 0 L = frontier S := …

-- in namespace IsEdgeParam
theorem image_Icc (hγ : IsEdgeParam S ν γ L) : γ '' Icc 0 L = frontier S := …

-- in namespace IsEdgeParam
theorem isCompact_frontier (hγ : IsEdgeParam S ν γ L) : IsCompact (frontier S) := …

-- in namespace IsEdgeParam
/-- Chord-arc bound: `c |s - s'| ≤ |γ s - γ s'|` for `|s - s'| ≤ L/2`. -/
theorem exists_chord_ge (hγ : IsEdgeParam S ν γ L) :
    ∃ c : ℝ, 0 < c ∧ ∀ s s' : ℝ, |s - s'| ≤ L / 2 → c * |s - s'| ≤ ‖γ s - γ s'‖ := …

-- in namespace IsEdgeParam
/-- `γ` has unit speed on `[0, L]` (in the sense of the variation). -/
theorem hasUnitSpeedOn (hγ : IsEdgeParam S ν γ L) : HasUnitSpeedOn γ (Icc 0 L) := …

-- in namespace IsEdgeParam
/-- `∫_{∂S} f dℋ¹ = ∫_0^L f(γ s) ds` (area formula for the unit-speed curve `γ`, Tau Ceti). -/
theorem lintegral_frontier (hγ : IsEdgeParam S ν γ L) (f : ℂ → ℝ≥0∞) :
    ∫⁻ z in frontier S, f z ∂μH[1] = ∫⁻ s in Ico 0 L, f (γ s) := …

-- in namespace EdgeGeometry
theorem continuous_qLap (hS : EdgeGeometry Q S ν γ L) : Continuous fun s => qLap Q (γ s) := …

-- in namespace EdgeGeometry
theorem periodic_qLap (hS : EdgeGeometry Q S ν γ L) : Periodic (fun s => qLap Q (γ s)) L := …

-- in namespace EdgeGeometry
/-- `0 < a₀ ≤ ΔQ(γ s) ≤ a₁`. -/
theorem exists_qLap_bounds (hS : EdgeGeometry Q S ν γ L) :
    ∃ a₀ a₁ : ℝ, 0 < a₀ ∧ ∀ s, a₀ ≤ qLap Q (γ s) ∧ qLap Q (γ s) ≤ a₁ := …

-- in namespace IsBoundaryAngle
theorem continuous_deriv (hφ : IsBoundaryAngle φ γ L τ) : Continuous (deriv τ) := …

-- in namespace IsBoundaryAngle
theorem strictMono (hφ : IsBoundaryAngle φ γ L τ) : StrictMono τ := …

-- in namespace IsBoundaryAngle
/-- The period is positive (`τ` increases by `2π` over a period). -/
theorem length_pos (hφ : IsBoundaryAngle φ γ L τ) : 0 < L := …

-- in namespace IsBoundaryAngle
theorem periodic_deriv (hφ : IsBoundaryAngle φ γ L τ) : Periodic (deriv τ) L := …

-- in namespace IsBoundaryAngle
/-- `0 < m ≤ τ' ≤ M`. -/
theorem exists_deriv_bounds (hφ : IsBoundaryAngle φ γ L τ) :
    ∃ m M : ℝ, 0 < m ∧ ∀ s, m ≤ deriv τ s ∧ deriv τ s ≤ M := …

-- in namespace IsBoundaryAngle
theorem surjective (hφ : IsBoundaryAngle φ γ L τ) : Surjective τ := …

-- in namespace IsBoundaryAngle
/-- `m (s - s') ≤ τ s - τ s' ≤ M (s - s')` for `s' ≤ s`. -/
theorem sub_mem_Icc (hφ : IsBoundaryAngle φ γ L τ) {m M : ℝ}
    (hmM : ∀ s, m ≤ deriv τ s ∧ deriv τ s ≤ M) {s s' : ℝ} (h : s' ≤ s) :
    m * (s - s') ≤ τ s - τ s' ∧ τ s - τ s' ≤ M * (s - s') := …

-- in namespace IsBoundaryAngle
theorem mul_conj_eq (hφ : IsBoundaryAngle φ γ L τ) (s s' : ℝ) :
    φ (γ s) * conj (φ (γ s')) = cexp (((τ s - τ s' : ℝ) : ℂ) * I) := …

-- in namespace IsBoundaryAngle
/-- `log(φ(γ s) conj φ(γ s')) = i(τ s - τ s')` when `|τ s - τ s'| < π`. -/
theorem log_mul_conj_eq (hφ : IsBoundaryAngle φ γ L τ) {s s' : ℝ} (h : |τ s - τ s'| < π) :
    Complex.log (φ (γ s) * conj (φ (γ s'))) = ((τ s - τ s' : ℝ) : ℂ) * I := …

-- in namespace IsBoundaryAngle
/-- The chain rule on the boundary: `φ'(γ s) γ'(s) = i τ'(s) φ(γ s)`. -/
theorem deriv_comp_eq (hφ : IsBoundaryAngle φ γ L τ) (hγ : IsEdgeParam S ν γ L) (s : ℝ) :
    deriv φ (γ s) * deriv γ s = ((deriv τ s : ℝ) : ℂ) * I * φ (γ s) := …

-- in namespace IsBoundaryAngle
/-- `|φ'(γ s)| = τ'(s)`. -/
theorem norm_deriv_eq (hφ : IsBoundaryAngle φ γ L τ) (hγ : IsEdgeParam S ν γ L) (s : ℝ) :
    ‖deriv φ (γ s)‖ = deriv τ s := …

-- in namespace IsBoundaryAngle
/-- `|e^{i(τ s - τ s')} - 1| ≥ (2/π) min(|τ s - τ s'|, m L/2)` for `|s - s'| ≤ L/2`. -/
theorem norm_exp_sub_one_ge (hφ : IsBoundaryAngle φ γ L τ) {m : ℝ} (hm : ∀ s, m ≤ deriv τ s)
    {s s' : ℝ} (h : |s - s'| ≤ L / 2) :
    2 / π * min |τ s - τ s'| (m * L / 2) ≤ ‖cexp (((τ s - τ s' : ℝ) : ℂ) * I) - 1‖ := …


-- CountingStatistics/EdgeTheorem/Tube.lean

/-- Tubular coordinates on `ℂ ≅ ℝ²`: `x ↦ γ(Re x) - i (Im x) γ'(Re x)`, which is
`γ s + ρ ν(γ s)` for `x = s + iρ` (`tubeMap_mk`). -/
noncomputable def tubeMap (γ : ℝ → ℂ) (x : ℂ) : ℂ :=
  γ x.re - I * (x.im : ℂ) * deriv γ x.re

/-- The derivative of `tubeMap γ` at `x = s + iρ`:
`h ↦ (Re h) (γ'(s) - iρ γ''(s)) + (Im h) (-i γ'(s))`. -/
noncomputable def tubeDeriv (γ : ℝ → ℂ) (x : ℂ) : ℂ →L[ℝ] ℂ :=
  reCLM.smulRight (deriv γ x.re - I * (x.im : ℂ) * deriv (deriv γ) x.re) +
    imCLM.smulRight (-I * deriv γ x.re)

theorem tubeMap_mk (hγ : IsEdgeParam S ν γ L) (s ρ : ℝ) :
    tubeMap γ ⟨s, ρ⟩ = γ s + (ρ : ℂ) * ν (γ s) := …

theorem hasFDerivAt_tubeMap (hγ : IsEdgeParam S ν γ L) (x : ℂ) :
    HasFDerivAt (tubeMap γ) (tubeDeriv γ x) x := …

theorem continuous_tubeMap (hγ : IsEdgeParam S ν γ L) : Continuous (tubeMap γ) := …

/-- The determinant of `h ↦ (Re h) a + (Im h) b` is `Re a Im b - Im a Re b`. -/
theorem det_reCLM_smulRight_add_imCLM_smulRight (a b : ℂ) :
    (reCLM.smulRight a + imCLM.smulRight b : ℂ →L[ℝ] ℂ).det = a.re * b.im - a.im * b.re := …

/-- `det DΨ(s, ρ) = -(1 + ρ Im(conj γ'(s) γ''(s)))`. -/
theorem det_tubeDeriv (hγ : IsEdgeParam S ν γ L) (x : ℂ) :
    (tubeDeriv γ x).det = -(1 + x.im * (conj (deriv γ x.re) * deriv (deriv γ) x.re).im) := …

theorem continuous_det_tubeDeriv (hγ : IsEdgeParam S ν γ L) :
    Continuous fun x => (tubeDeriv γ x).det := …

/-- `1 - K|ρ| ≤ |det DΨ(s, ρ)| ≤ 1 + K|ρ|` when `|γ''| ≤ K`. -/
theorem abs_det_tubeDeriv_mem (hγ : IsEdgeParam S ν γ L) {K : ℝ}
    (hK : ∀ s, ‖deriv (deriv γ) s‖ ≤ K) (x : ℂ) :
    1 - K * |x.im| ≤ |(tubeDeriv γ x).det| ∧ |(tubeDeriv γ x).det| ≤ 1 + K * |x.im| := …

/-- `r` is an admissible radius for tubular coordinates: `S` lies on the side `ρ ≤ 0` of the
normal segments of length `r`, and `(s, ρ) ↦ γ s + ρ ν(γ s)` is injective on
`ℝ/Lℤ × (-r, r)`. -/
def IsTubeRadius (S : Set ℂ) (ν : ℂ → ℂ) (γ : ℝ → ℂ) (L r : ℝ) : Prop :=
  0 < r ∧ (∀ s ρ : ℝ, |ρ| < r → (γ s + (ρ : ℂ) * ν (γ s) ∈ S ↔ ρ ≤ 0)) ∧
    ∀ s₁ s₂ ρ₁ ρ₂ : ℝ, |ρ₁| < r → |ρ₂| < r →
      γ s₁ + (ρ₁ : ℂ) * ν (γ s₁) = γ s₂ + (ρ₂ : ℂ) * ν (γ s₂) →
        ρ₁ = ρ₂ ∧ ∃ k : ℤ, s₂ = s₁ + k * L

theorem IsTubeRadius.mono {r r' : ℝ} (h : IsTubeRadius S ν γ L r) (hr' : 0 < r')
    (hle : r' ≤ r) : IsTubeRadius S ν γ L r' := …

/-- The local estimate behind injectivity: with `h = |s₁ - s₂|`,
`|Ψ(s₁, ρ₁) - Ψ(s₂, ρ₂)| ≥ max(h, |ρ₁ - ρ₂|) - K h (h + |ρ₁|)`. -/
theorem IsEdgeParam.norm_tube_sub_ge (hγ : IsEdgeParam S ν γ L) {K : ℝ}
    (hK : ∀ s s', ‖deriv γ s - deriv γ s'‖ ≤ K * |s - s'|) (s₁ s₂ ρ₁ ρ₂ : ℝ) :
    max |s₁ - s₂| |ρ₁ - ρ₂| - K * |s₁ - s₂| * (|s₁ - s₂| + |ρ₁|) ≤
      ‖(γ s₁ + (ρ₁ : ℂ) * ν (γ s₁)) - (γ s₂ + (ρ₂ : ℂ) * ν (γ s₂))‖ := …

/-- Tubular coordinates are injective on a thin tube (p. 6: "`h_n` is a diffeomorphism"). -/
theorem IsEdgeParam.exists_isTubeRadius (hγ : IsEdgeParam S ν γ L) :
    ∃ r : ℝ, IsTubeRadius S ν γ L r := …

/-- Nearest point: every `z` is `γ s + ρ ν(γ s)` with `s ∈ [0, L)` and `|ρ| = dist(z, ∂S)`. -/
theorem IsEdgeParam.exists_coord (hγ : IsEdgeParam S ν γ L) (z : ℂ) :
    ∃ s ∈ Ico 0 L, ∃ ρ : ℝ, |ρ| = infDist z (frontier S) ∧ z = γ s + (ρ : ℂ) * ν (γ s) := …

/-- Change of variables to tubular coordinates. -/
theorem lintegral_image_tubeMap (hγ : IsEdgeParam S ν γ L) {r : ℝ}
    (hr : IsTubeRadius S ν γ L r) {g : ℂ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ z in tubeMap γ '' (Ico 0 L ×ℂ Ioo (-r) r), g z =
      ∫⁻ s in Ico 0 L, ∫⁻ ρ in Ioo (-r) r,
        ENNReal.ofReal |(tubeDeriv γ ⟨s, ρ⟩).det| * g (tubeMap γ ⟨s, ρ⟩) := …

/-- One-dimensional linear change of variables. -/
theorem lintegral_image_mul_left {c : ℝ} (hc : 0 < c) {I : Set ℝ} (hI : MeasurableSet I)
    (f : ℝ → ℝ≥0∞) :
    ∫⁻ ρ in (c * ·) '' I, f ρ = ENNReal.ofReal c * ∫⁻ ξ in I, f (c * ξ) := …

theorem edgePoint_eq (n : ℕ) (z₀ : ℂ) (ξ : ℝ) :
    edgePoint Q ν n z₀ ξ = z₀ + ((ξ / √(n * qLap Q z₀) : ℝ) : ℂ) * ν z₀ := …

/-- `edgeTube` parametrised by arc length. -/
theorem edgeTube_eq (hγ : IsEdgeParam S ν γ L) (n : ℕ) (δ : ℝ) :
    edgeTube Q S ν n δ = {w | ∃ s t : ℝ, |t| < |δ| ∧
      w = γ s + ((t / √(2 * n * qLap Q (γ s)) : ℝ) : ℂ) * ν (γ s)} := …

theorem edgeTube_mono {n : ℕ} {δ δ' : ℝ} (h : |δ| ≤ |δ'|) :
    edgeTube Q S ν n δ ⊆ edgeTube Q S ν n δ' := …

theorem measurableSet_edgeTube (hS : EdgeGeometry Q S ν γ L) (n : ℕ) (δ : ℝ) :
    MeasurableSet (edgeTube Q S ν n δ) := …

theorem measurableSet_edgeDilation (hS : EdgeGeometry Q S ν γ L) (n : ℕ) (δ : ℝ) :
    MeasurableSet (edgeDilation Q S ν n δ) := …

/-- Points of `S^δ_{Q,n}` are at distance `< |δ| / √(2 n a₀)` from `∂S`. -/
theorem infDist_lt_of_mem_edgeTube (hS : EdgeGeometry Q S ν γ L) {a₀ : ℝ} (ha₀ : 0 < a₀)
    (ha : ∀ s, a₀ ≤ qLap Q (γ s)) {n : ℕ} (hn : 0 < n) {δ : ℝ} {z : ℂ}
    (hz : z ∈ edgeTube Q S ν n δ) : infDist z (frontier S) < |δ| / √(2 * n * a₀) := …

/-- Points at distance `< ε / √(n a₁)` from `∂S` lie in `S^{√2 ε}_{Q,n}`. -/
theorem mem_edgeTube_of_infDist_lt (hS : EdgeGeometry Q S ν γ L) {a₁ : ℝ}
    (ha : ∀ s, qLap Q (γ s) ≤ a₁) {n : ℕ} (hn : 0 < n) {ε : ℝ} {z : ℂ}
    (hz : infDist z (frontier S) < ε / √(n * a₁)) : z ∈ edgeTube Q S ν n (√2 * ε) := …

/-- Membership in `S^δ_{Q,n}` in tubular coordinates. -/
theorem mem_edgeTube_iff (hS : EdgeGeometry Q S ν γ L) {r : ℝ} (hr : IsTubeRadius S ν γ L r)
    {a₀ : ℝ} (ha₀ : 0 < a₀) (ha : ∀ s, a₀ ≤ qLap Q (γ s)) {n : ℕ} (hn : 0 < n) {δ : ℝ}
    (hδ : |δ| / √(2 * n * a₀) ≤ r) {s ρ : ℝ} (hρ : |ρ| < r) :
    γ s + (ρ : ℂ) * ν (γ s) ∈ edgeTube Q S ν n δ ↔ |ρ| * √(2 * n * qLap Q (γ s)) < |δ| := …

/-- Membership in `A_n(δ)` in the coordinates `ξ` of Lemma 1.3: `ξ < δ/√2` inside,
`ξ > δ/√2` outside (the value `ξ = δ/√2` is a null set). -/
theorem edgePoint_mem_edgeDilation (hS : EdgeGeometry Q S ν γ L) {r : ℝ}
    (hr : IsTubeRadius S ν γ L r) {a₀ : ℝ} (ha₀ : 0 < a₀) (ha : ∀ s, a₀ ≤ qLap Q (γ s)) {n : ℕ}
    (hn : 0 < n) {δ : ℝ} (hδ : |δ| / √(2 * n * a₀) ≤ r) {s ξ : ℝ}
    (hξ : |ξ| / √(n * qLap Q (γ s)) < r) :
    (ξ < δ / √2 → edgePoint Q ν n (γ s) ξ ∈ edgeDilation Q S ν n δ) ∧
      (δ / √2 < ξ → edgePoint Q ν n (γ s) ξ ∉ edgeDilation Q S ν n δ) := …

/-- **Integrals over the near-edge region in the coordinates `(s, ξ)`.** If `B` is described by
`ξ ∈ I` in the coordinates `ξ` of Lemma 1.3 (up to the point `ξ = c`), then
`∫_{B ∩ S^{√2 ε}_{Q,n}} G = ∫_0^L ∫_I (n ΔQ(γ s))^{-1/2} |det DΨ| G(z₀ + n⃗ ξ/√(nΔQ)) dξ ds`. -/
theorem lintegral_inter_edgeTube (hS : EdgeGeometry Q S ν γ L) {r : ℝ}
    (hr : IsTubeRadius S ν γ L r) {a₀ : ℝ} (ha₀ : 0 < a₀) (ha : ∀ s, a₀ ≤ qLap Q (γ s)) {n : ℕ}
    (hn : 0 < n) {ε : ℝ} (hε : 0 < ε) (hεr : ε / √(n * a₀) ≤ r) {B : Set ℂ}
    (hB : MeasurableSet B) {I : Set ℝ} (hI : MeasurableSet I) (hIε : I ⊆ Ioo (-ε) ε) {c : ℝ}
    (hBI : ∀ s ξ, ξ ∈ Ioo (-ε) ε → ξ ≠ c → (edgePoint Q ν n (γ s) ξ ∈ B ↔ ξ ∈ I))
    {G : ℂ → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ z in B ∩ edgeTube Q S ν n (√2 * ε), G z =
      ∫⁻ s in Ico 0 L, ∫⁻ ξ in I,
        ENNReal.ofReal (1 / √(n * qLap Q (γ s))) *
          ENNReal.ofReal |(tubeDeriv γ ⟨s, ξ / √(n * qLap Q (γ s))⟩).det| *
            G (edgePoint Q ν n (γ s) ξ) := …


-- CountingStatistics/EdgeTheorem/Profile.lean

/-- If `a_n ≤ b_n + e_n`, `b_n ≤ a_n + e_n` eventually, `b_n → B` and `e_n → 0`, then
`a_n → B`. -/
theorem tendsto_of_le_add_of_le_add {a b e : ℕ → ℝ≥0∞} {B : ℝ≥0∞} (hb : Tendsto b atTop (𝓝 B))
    (he : Tendsto e atTop (𝓝 0)) (h₁ : ∀ᶠ n in atTop, a n ≤ b n + e n)
    (h₂ : ∀ᶠ n in atTop, b n ≤ a n + e n) : Tendsto a atTop (𝓝 B) := …

/-- `P(ξ, η, θ) = ½ e^{-(ξ-η)²/2 - θ²/2} |erfc((ξ + η + iθ)/√2)|`. -/
noncomputable def edgeKernelProfile (ξ η θ : ℝ) : ℝ :=
  1 / 2 * Real.exp (-(ξ - η) ^ 2 / 2 - θ ^ 2 / 2) * ‖erfc ((ξ + η + θ * I) / √2)‖

/-- The main term of `EdgeKernelAsymptotics` with `𝓛 / |φ'(z₀)| = i θ / √(n ΔQ(z₀))` is
`edgeKernelProfile ξ η θ`. -/
theorem edgeKernelProfile_eq (ξ η θ : ℝ) :
    1 / 2 * Real.exp (-‖((ξ - η : ℝ) : ℂ) + (θ : ℂ) * I‖ ^ 2 / 2) *
        ‖erfc (((ξ + η) / √2 : ℝ) + (θ : ℂ) * I / (√2 : ℂ))‖ = edgeKernelProfile ξ η θ := …

theorem edgeKernelProfile_nonneg (ξ η θ : ℝ) : 0 ≤ edgeKernelProfile ξ η θ := …

/-- `P ≤ 1`, from `|erfc ζ| ≤ e^{(Im ζ)²} erfc(Re ζ) ≤ 2 e^{(Im ζ)²}` (`norm_erfc_le`). -/
theorem edgeKernelProfile_le_one (ξ η θ : ℝ) : edgeKernelProfile ξ η θ ≤ 1 := …

/-- `P² = ¼ e^{-(ξ-η)² - θ²} |erfc((ξ+η+iθ)/√2)|²`. -/
theorem edgeKernelProfile_sq (ξ η θ : ℝ) :
    edgeKernelProfile ξ η θ ^ 2 =
      1 / 4 * (Real.exp (-(ξ - η) ^ 2 - θ ^ 2) * ‖erfc ((ξ + η + θ * I) / √2)‖ ^ 2) := …

theorem continuous_edgeKernelProfile :
    Continuous fun p : ℝ × ℝ × ℝ => edgeKernelProfile p.1 p.2.1 p.2.2 := …

/-- The integrand of Lemma 6.2, `e^{-(ξ-η)² - θ²} |erfc((ξ+η+iθ)/√2)|²`. -/
noncomputable def edgeIntegrand62 (ξ η θ : ℝ) : ℝ :=
  Real.exp (-(ξ - η) ^ 2 - θ ^ 2) * ‖erfc ((ξ + η + θ * I) / √2)‖ ^ 2

/-- The triple integral of Lemma 6.2 over `ξ ∈ (-ε, δ)`, `η ∈ (δ, ε)`, `θ ∈ [-T, T]`, as a lower
integral. -/
noncomputable def edgeTriple (T ε δ : ℝ) : ℝ≥0∞ :=
  ∫⁻ ξ in Ioo (-ε) δ, ∫⁻ η in Ioo δ ε, ∫⁻ θ in Icc (-T) T, ENNReal.ofReal (edgeIntegrand62 ξ η θ)

/-- The limit in Lemma 6.2: `(π/√2) ∫_{√2δ}^∞ erfc(t) erfc(-t) dt`. -/
noncomputable def edgeLimit (δ : ℝ) : ℝ :=
  π / √2 * ∫ t in Ioi (√2 * δ), (erfc t * erfc (-t)).re

theorem edgeLimit_nonneg (δ : ℝ) : 0 ≤ edgeLimit δ := …

/-- `δ ↦ edgeLimit δ` is antitone. -/
theorem edgeLimit_antitone : Antitone edgeLimit := …

theorem edgeTriple_mono {T T' ε : ℝ} (h : T ≤ T') (δ : ℝ) :
    edgeTriple T ε δ ≤ edgeTriple T' ε δ := …

/-- `edgeTriple T ε δ ≤ edgeLimit δ` (the full integral over `ξ < δ < η`, `θ ∈ ℝ`; by (31) and
`lintegral_edgeInner`). -/
theorem edgeTriple_le_edgeLimit (T ε δ : ℝ) : edgeTriple T ε δ ≤ ENNReal.ofReal (edgeLimit δ) := …

/-- Lipschitz bound in `δ`, uniform in `T, ε`: moving `δ` changes the region by two strips of
width `|δ - δ'|`, on each of which the integral is at most `4π |δ - δ'|`. -/
theorem edgeTriple_le_add (T ε δ δ' : ℝ) :
    edgeTriple T ε δ ≤ edgeTriple T ε δ' + ENNReal.ofReal (8 * π * |δ - δ'|) := …

/-- `edgeTriple` is the expression of the pinned `lemma62` (variables renamed). -/
theorem edgeTriple_eq_ofReal {T ε δ : ℝ} (hT : 0 ≤ T) (hδ : -ε ≤ δ) (hδ' : δ ≤ ε) :
    edgeTriple T ε δ = ENNReal.ofReal (∫ η in -ε..δ, ∫ ξ in δ..ε, ∫ θ in -T..T,
      Real.exp (-(ξ - η) ^ 2 - θ ^ 2) * ‖erfc ((ξ + η + θ * I) / √2)‖ ^ 2) := …

/-- **Lemma 6.2, sequential form** (uniformity in `δ` on compact sets, p. 7 and p. 32). -/
theorem tendsto_edgeTriple {c : ℝ} (hc : 0 < c) {ε : ℕ → ℝ} (hε : Tendsto ε atTop atTop)
    {δ : ℕ → ℝ} {δ₀ : ℝ} (hδ : Tendsto δ atTop (𝓝 δ₀)) :
    Tendsto (fun n : ℕ => edgeTriple (c * √(Real.log n)) (ε n) (δ n)) atTop
      (𝓝 (ENNReal.ofReal (edgeLimit δ₀))) := …

/-- Pointwise bound for the decay factor on `ξ < δ < η`: exponential decay in `δ - ξ` and
`η - δ`, uniformly for `g₁, g₂ ∈ [g₀, G]` and `|δ| ≤ D`. -/
theorem edgeDecay_sq_le {g₀ G D : ℝ} (hg₀ : 0 < g₀) :
    ∃ C c : ℝ, 0 < c ∧ ∀ g₁ g₂ : ℝ, g₀ ≤ g₁ → g₁ ≤ G → g₀ ≤ g₂ → g₂ ≤ G → ∀ δ : ℝ, |δ| ≤ D →
      ∀ ξ η : ℝ, ξ < δ → δ < η →
        edgeDecay g₁ g₂ ξ η ^ 2 ≤ C * Real.exp (-(c * (δ - ξ))) * Real.exp (-(c * (η - δ))) := …

/-- **First fact of the proof of Lemma 6.3** (p. 33): `∫_{ξ<δ<η} (e^{-q(0)} + ∫_0^∞ t e^{-q})² ≤ C`
uniformly for `γ(z₀), γ(w₀) ∈ [g₀, G]` and `|δ| ≤ D`. -/
theorem lintegral_edgeDecay_sq_le {g₀ G D : ℝ} (hg₀ : 0 < g₀) :
    ∃ C : ℝ, ∀ g₁ g₂ : ℝ, g₀ ≤ g₁ → g₁ ≤ G → g₀ ≤ g₂ → g₂ ≤ G → ∀ δ : ℝ, |δ| ≤ D →
      ∫⁻ ξ in Iio δ, ∫⁻ η in Ioi δ, ENNReal.ofReal (edgeDecay g₁ g₂ ξ η ^ 2) ≤
        ENNReal.ofReal C := …


-- CountingStatistics/EdgeTheorem/Near.lean

/-- The part of the variance integral where both points lie in `N`. -/
noncomputable def edgeNear (K : ℕ → ℂ → ℂ → ℂ) (n : ℕ) (A N : Set ℂ) : ℝ≥0∞ :=
  ∫⁻ z in A ∩ N, ∫⁻ w in Aᶜ ∩ N, ‖K n z w‖ₑ ^ 2 ∂dA ∂dA

/-- The integrand of `I_n`, `Ĩ_n` in the coordinates `(s, ξ, s', η)`, including the Jacobians
`(nΔQ)^{-1/2}` of the scalings `ρ = ξ / √(nΔQ(γ s))`, `ρ' = η / √(nΔQ(γ s'))`. -/
noncomputable def edgeIntegrand (Q : ℂ → ℝ) (ν : ℂ → ℂ) (γ : ℝ → ℂ) (K : ℕ → ℂ → ℂ → ℂ)
    (n : ℕ) (s ξ s' η : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (1 / √(n * qLap Q (γ s))) * ENNReal.ofReal (1 / √(n * qLap Q (γ s'))) *
    ‖K n (edgePoint Q ν n (γ s) ξ) (edgePoint Q ν n (γ s') η)‖ₑ ^ 2

/-- `∫_0^L ∫_{-ε}^{δ'} ∫_0^L ∫_{δ'}^{ε} edgeIntegrand dη ds' dξ ds`. -/
noncomputable def edgeX (Q : ℂ → ℝ) (ν : ℂ → ℂ) (γ : ℝ → ℂ) (L : ℝ) (K : ℕ → ℂ → ℂ → ℂ)
    (n : ℕ) (ε δ' : ℝ) : ℝ≥0∞ :=
  ∫⁻ s in Ico 0 L, ∫⁻ ξ in Ioo (-ε) δ', ∫⁻ s' in Ico 0 L, ∫⁻ η in Ioo δ' ε,
    edgeIntegrand Q ν γ K n s ξ s' η

/-- The parameters `s'` at angular distance `|τ(s') - τ(s)| ≤ r` from `s`, i.e.
`d(γ s, γ s') = |log(φ(γ s) conj φ(γ s'))| ≤ r` (p. 30). -/
def angleNear (τ : ℝ → ℝ) (s r : ℝ) : Set ℝ :=
  τ ⁻¹' Icc (τ s - r) (τ s + r)

/-- The region of `I_n` (Lemma 6.1): `d(z₀, w₀) ≤ r`. -/
noncomputable def edgeClose (Q : ℂ → ℝ) (ν : ℂ → ℂ) (γ : ℝ → ℂ) (K : ℕ → ℂ → ℂ → ℂ)
    (τ : ℝ → ℝ) (n : ℕ) (ε δ' r s : ℝ) : ℝ≥0∞ :=
  ∫⁻ ξ in Ioo (-ε) δ', ∫⁻ η in Ioo δ' ε, ∫⁻ s' in angleNear τ s r,
    edgeIntegrand Q ν γ K n s ξ s' η

/-- The region of `Ĩ_n` (Lemma 6.3): `d(z₀, w₀) > r`, `s'` in the window `(s - L/2, s + L/2]`. -/
noncomputable def edgeFar (Q : ℂ → ℝ) (ν : ℂ → ℂ) (γ : ℝ → ℂ) (L : ℝ) (K : ℕ → ℂ → ℂ → ℂ)
    (τ : ℝ → ℝ) (n : ℕ) (ε δ' r s : ℝ) : ℝ≥0∞ :=
  ∫⁻ ξ in Ioo (-ε) δ', ∫⁻ η in Ioo δ' ε, ∫⁻ s' in Ioc (s - L / 2) (s + L / 2) \ angleNear τ s r,
    edgeIntegrand Q ν γ K n s ξ s' η

theorem measurable_edgeIntegrand (hS : EdgeGeometry Q S ν γ L)
    (hK : ∀ n, Measurable fun x : ℂ × ℂ => K n x.1 x.2) (n : ℕ) :
    Measurable fun p : ℝ × ℝ × ℝ × ℝ => edgeIntegrand Q ν γ K n p.1 p.2.1 p.2.2.1 p.2.2.2 := …

theorem edgeIntegrand_periodic (hS : EdgeGeometry Q S ν γ L) (n : ℕ) (s ξ η : ℝ) :
    Periodic (fun s' => edgeIntegrand Q ν γ K n s ξ s' η) L := …

/-- `|τ(s') - τ(s)| ≤ r` forces `|s' - s| ≤ r / m`. -/
theorem abs_sub_le_of_mem_angleNear (hφ : IsBoundaryAngle φ γ L τ) {m : ℝ} (hm : 0 < m)
    (hτm : ∀ s, m ≤ deriv τ s) {s r s' : ℝ} (hs' : s' ∈ angleNear τ s r) :
    |s' - s| ≤ r / m := …

theorem measurableSet_angleNear (hφ : IsBoundaryAngle φ γ L τ) (s r : ℝ) :
    MeasurableSet (angleNear τ s r) := …

/-- **The near part in coordinates**, with the curvature factor of the Jacobian:
`(1 - κ)² edgeX ≤ π² edgeNear ≤ (1 + κ)² edgeX`, `κ = K ε / √(n a₀)`, for `A = A_n(δ)` and
`N = S^{√2 ε}_{Q,n}`. -/
theorem edgeNear_bounds (hS : EdgeGeometry Q S ν γ L)
    (hK : ∀ n, Measurable fun x : ℂ × ℂ => K n x.1 x.2) {r : ℝ} (hr : IsTubeRadius S ν γ L r)
    {a₀ : ℝ} (ha₀ : 0 < a₀) (ha : ∀ s, a₀ ≤ qLap Q (γ s)) {Kc : ℝ}
    (hKc : ∀ s, ‖deriv (deriv γ) s‖ ≤ Kc) {n : ℕ} (hn : 0 < n) {ε : ℝ} (hε : 0 < ε)
    (hεr : ε / √(n * a₀) ≤ r) (hκ : Kc * (ε / √(n * a₀)) ≤ 1) {δ : ℝ} (hδε : |δ| / √2 < ε)
    (hδr : |δ| / √(2 * n * a₀) ≤ r) :
    ENNReal.ofReal ((1 - Kc * (ε / √(n * a₀))) ^ 2) * edgeX Q ν γ L K n ε (δ / √2) ≤
        ENNReal.ofReal π ^ 2 *
          edgeNear K n (edgeDilation Q S ν n δ) (edgeTube Q S ν n (√2 * ε)) ∧
      ENNReal.ofReal π ^ 2 * edgeNear K n (edgeDilation Q S ν n δ) (edgeTube Q S ν n (√2 * ε)) ≤
        ENNReal.ofReal ((1 + Kc * (ε / √(n * a₀))) ^ 2) * edgeX Q ν γ L K n ε (δ / √2) := …

/-- **The split of `edgeX`** into the regions of `I_n` and `Ĩ_n` (p. 30, 32; with the threshold
`√(log n / n)` on both sides, NOTEBOOK N-10). -/
theorem edgeX_eq (hS : EdgeGeometry Q S ν γ L) (hφ : IsBoundaryAngle φ γ L τ)
    (hK : ∀ n, Measurable fun x : ℂ × ℂ => K n x.1 x.2) {m : ℝ} (hm : 0 < m)
    (hτm : ∀ s, m ≤ deriv τ s) (n : ℕ) {ε δ' r : ℝ} (hr : r / m < L / 2) :
    edgeX Q ν γ L K n ε δ' =
      ∫⁻ s in Ico 0 L, (edgeClose Q ν γ K τ n ε δ' r s + edgeFar Q ν γ L K τ n ε δ' r s) := …


-- CountingStatistics/EdgeTheorem/Lemma61.lean

/-- The corrected Lemma 1.3 in the coordinates of Section 6: for `s'` in the region of `I_n`,
`|K_n(z, w)| / (n √(ΔQ(γ s) ΔQ(γ s'))) = P(ξ, η, θ) + O(log³ n / √n)` with
`θ = √(n ΔQ(γ s)) (τ(s) - τ(s')) / τ'(s)`. -/
theorem lemma13_coord (hS : EdgeGeometry Q S ν γ L) (hφ : IsBoundaryAngle φ γ L τ)
    (h13 : EdgeKernelAsymptotics Q S ν φ K) {m : ℝ} (hm : 0 < m) (hτm : ∀ s, m ≤ deriv τ s)
    (B : ℝ) :
    ∃ C : ℝ, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ s s' : ℝ, |τ s - τ s'| ≤ √(Real.log n / n) →
      ∀ ξ η : ℝ, |ξ| ≤ B * √(Real.log n) → |η| ≤ B * √(Real.log n) →
        |‖K n (edgePoint Q ν n (γ s) ξ) (edgePoint Q ν n (γ s') η)‖ /
              (n * √(qLap Q (γ s) * qLap Q (γ s')))
            - edgeKernelProfile ξ η (√(n * qLap Q (γ s)) * (τ s - τ s') / deriv τ s)| ≤
          C * Real.log n ^ 3 / √n := …

/-- Pointwise two-sided bound for the integrand of `I_n`:
`n√(aa') (P² - 2E) ≤ edgeIntegrand ≤ n√(aa') (P² + 2E + E²)` when `|‖K‖/(n√(aa')) - P| ≤ E`. -/
theorem edgeIntegrand_mem_of_abs_sub_le (hS : EdgeGeometry Q S ν γ L) {n : ℕ} (hn : 0 < n)
    {s ξ s' η P E : ℝ} (hP0 : 0 ≤ P) (hP1 : P ≤ 1) (hE : 0 ≤ E)
    (h : |‖K n (edgePoint Q ν n (γ s) ξ) (edgePoint Q ν n (γ s') η)‖ /
        (n * √(qLap Q (γ s) * qLap Q (γ s'))) - P| ≤ E) :
    ENNReal.ofReal (n * √(qLap Q (γ s) * qLap Q (γ s')) * (P ^ 2 - 2 * E)) ≤
        edgeIntegrand Q ν γ K n s ξ s' η ∧
      edgeIntegrand Q ν γ K n s ξ s' η ≤
        ENNReal.ofReal (n * √(qLap Q (γ s) * qLap Q (γ s')) * (P ^ 2 + 2 * E + E ^ 2)) := …

/-- The substitution `θ = √(nΔQ(γ s)) (τ(s) - τ(s'))/τ'(s)` on `angleNear τ s r`
(one-dimensional change of variables): for every `H ≥ 0`, with `T = √(nΔQ(γ s)) r / τ'(s)`,
`∫_{[-T, T]} H = ∫_{angleNear} √(nΔQ(γ s)) τ'(s')/τ'(s) · H(θ(s')) ds'`. -/
theorem lintegral_angleNear_subst (hφ : IsBoundaryAngle φ γ L τ) {s r b : ℝ} (hb : 0 < b)
    (H : ℝ → ℝ≥0∞) :
    ∫⁻ θ in Icc (-(b * r / deriv τ s)) (b * r / deriv τ s), H θ =
      ∫⁻ s' in angleNear τ s r,
        ENNReal.ofReal (b * deriv τ s' / deriv τ s) * H (b * (τ s - τ s') / deriv τ s) := …

/-- **Lemma 6.1** (p. 30, corrected: arc length, additive error; NOTEBOOK N-08, N-17), in the
normalised form: uniformly in `s` and in `|δ'| ≤ D`,
`n^{-1/2} I_n(s) = (√ΔQ(γ s)/4) · edgeTriple(c(s) √(log n), ε_n, δ') + o(1)`, with
`ε_n = E √(log n)` and `c(s) = √ΔQ(γ s) / τ'(s) = √ΔQ(z₀)/|φ'(z₀)|`. -/
theorem lemma61 (hS : EdgeGeometry Q S ν γ L) (hφ : IsBoundaryAngle φ γ L τ)
    (h13 : EdgeKernelAsymptotics Q S ν φ K) {E : ℝ} (hE : 0 < E) (D : ℝ) {e : ℝ} (he : 0 < e) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ s δ' : ℝ, |δ'| ≤ D →
      (ENNReal.ofReal √n)⁻¹ *
            edgeClose Q ν γ K τ n (E * √(Real.log n)) δ' (√(Real.log n / n)) s ≤
          ENNReal.ofReal (√(qLap Q (γ s)) / 4) *
              edgeTriple (√(qLap Q (γ s)) / deriv τ s * √(Real.log n)) (E * √(Real.log n)) δ' +
            ENNReal.ofReal e ∧
        ENNReal.ofReal (√(qLap Q (γ s)) / 4) *
            edgeTriple (√(qLap Q (γ s)) / deriv τ s * √(Real.log n)) (E * √(Real.log n)) δ' ≤
          (ENNReal.ofReal √n)⁻¹ *
              edgeClose Q ν γ K τ n (E * √(Real.log n)) δ' (√(Real.log n / n)) s +
            ENNReal.ofReal e := …


-- CountingStatistics/EdgeTheorem/Lemma63.lean

/-- `∫_ℝ max(r, m|x|)⁻² dx = 4/(m r)`; we only need `≤`. -/
theorem lintegral_inv_max_sq_le {r m : ℝ} (hr : 0 < r) (hm : 0 < m) (s : ℝ) :
    ∫⁻ s' : ℝ, ENNReal.ofReal ((max r (m * |s - s'|))⁻¹ ^ 2) ≤ ENNReal.ofReal (4 / (m * r)) := …

/-- On the region of `Ĩ_n` (and in the window `|s - s'| ≤ L/2`):
`|φ(γ s) conj φ(γ s') - 1| ≥ (2/π) max(r, m |s - s'|)` when `r ≤ m L / 2`. -/
theorem norm_exp_sub_one_ge_max (hφ : IsBoundaryAngle φ γ L τ) {m : ℝ} (hm : 0 < m)
    (hτm : ∀ s, m ≤ deriv τ s) {r : ℝ} (hrL : r ≤ m * L / 2) {s s' : ℝ}
    (hs' : s' ∈ Ioc (s - L / 2) (s + L / 2) \ angleNear τ s r) :
    2 / π * max r (m * |s - s'|) ≤ ‖cexp (((τ s - τ s' : ℝ) : ℂ) * I) - 1‖ := …

/-- The corrected Lemma 1.4 in the coordinates of Section 6, on the region of `Ĩ_n`:
`edgeIntegrand ≤ C max(r_n, m|s - s'|)⁻² edgeDecay(g(s), g(s'), ξ, η)²`, with
`g(s) = τ'(s) / (2√ΔQ(γ s)) ∈ [g₀, G]`. -/
theorem edgeIntegrand_le_far (hS : EdgeGeometry Q S ν γ L) (hφ : IsBoundaryAngle φ γ L τ)
    (h14 : EdgeOffDiagonalBound Q S ν φ K) {m : ℝ} (hm : 0 < m) (hτm : ∀ s, m ≤ deriv τ s)
    (B : ℝ) :
    ∃ C : ℝ, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ s s' : ℝ,
      s' ∈ Ioc (s - L / 2) (s + L / 2) \ angleNear τ s (√(Real.log n / n)) →
      ∀ ξ η : ℝ, |ξ| ≤ B * √(Real.log n) → |η| ≤ B * √(Real.log n) →
        edgeIntegrand Q ν γ K n s ξ s' η ≤
          ENNReal.ofReal (C * (max (√(Real.log n / n)) (m * |s - s'|))⁻¹ ^ 2 *
            edgeDecay (deriv τ s / (2 * √(qLap Q (γ s))))
              (deriv τ s' / (2 * √(qLap Q (γ s')))) ξ η ^ 2) := …

/-- **Lemma 6.3** (p. 32–33, corrected: Lemma 1.4 in its corrected form and the threshold
`√(log n / n)`; NOTEBOOK N-07, N-10, N-18): `n^{-1/2} Ĩ_n(s) = O(1/√(log n))`, uniformly in `s`
and in `|δ'| ≤ D`. -/
theorem lemma63 (hS : EdgeGeometry Q S ν γ L) (hφ : IsBoundaryAngle φ γ L τ)
    (h14 : EdgeOffDiagonalBound Q S ν φ K) (E D : ℝ) :
    ∃ C : ℝ, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ s δ' : ℝ, |δ'| ≤ D →
      (ENNReal.ofReal √n)⁻¹ *
          edgeFar Q ν γ L K τ n (E * √(Real.log n)) δ' (√(Real.log n / n)) s ≤
        ENNReal.ofReal (C / √(Real.log n)) := …


-- CountingStatistics/EdgeTheorem/Conformal.lean

/-- `φ'(γ s) ν(γ s) = τ'(s) φ(γ s)`: the outward normal is mapped to the outward radial
direction (used in the second fact, p. 33). -/
theorem IsBoundaryAngle.deriv_mul_normal (hφ : IsBoundaryAngle φ γ L τ)
    (hγ : IsEdgeParam S ν γ L) (s : ℝ) :
    deriv φ (γ s) * ν (γ s) = ((deriv τ s : ℝ) : ℂ) * φ (γ s) := …

/-- Taylor bound for `φ` near `∂S`: `|φ(z₀ + h) - φ(z₀) - φ'(z₀) h| ≤ C |h|²` and `|φ'| ≤ C` for
`z₀ ∈ ∂S`, `|h| ≤ r`. -/
theorem exists_taylor_bound_of_differentiableOn (hγ : IsEdgeParam S ν γ L) {V : Set ℂ}
    (hV : IsOpen V) (hSV : frontier S ⊆ V) (hφV : DifferentiableOn ℂ φ V) :
    ∃ r C : ℝ, 0 < r ∧ ∀ z₀ ∈ frontier S, ∀ h : ℂ, ‖h‖ ≤ r →
      ‖φ (z₀ + h) - φ z₀ - deriv φ z₀ * h‖ ≤ C * ‖h‖ ^ 2 ∧ ‖deriv φ (z₀ + h)‖ ≤ C := …

/-- `|u t - 1| ≥ √t |u - 1|` for `|u| = 1`, `t ≥ 0`. -/
theorem norm_mul_ofReal_sub_one_ge {u : ℂ} (hu : ‖u‖ = 1) {t : ℝ} (ht : 0 ≤ t) :
    √t * ‖u - 1‖ ≤ ‖u * t - 1‖ := …

/-- **The second fact** of the proof of Lemma 6.3 (p. 33): for `|ξ|, |η| ≤ B √(log n)` and
`|φ(z₀) conj φ(w₀) - 1| ≥ A √(log n / n)`, `|φ(z) conj φ(w) - 1| ≥ ¼ |φ(z₀) conj φ(w₀) - 1|`. -/
theorem norm_mul_conj_sub_one_ge (hS : EdgeGeometry Q S ν γ L) (hφ : IsBoundaryAngle φ γ L τ)
    {V : Set ℂ} (hV : IsOpen V) (hSV : frontier S ⊆ V) (hφV : DifferentiableOn ℂ φ V)
    {A B : ℝ} (hA : 0 < A) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ z₀ ∈ frontier S, ∀ w₀ ∈ frontier S,
      A * √(Real.log n / n) ≤ ‖φ z₀ * conj (φ w₀) - 1‖ → ∀ ξ η : ℝ,
        |ξ| ≤ B * √(Real.log n) → |η| ≤ B * √(Real.log n) →
          ‖φ z₀ * conj (φ w₀) - 1‖ / 4 ≤
            ‖φ (edgePoint Q ν n z₀ ξ) * conj (φ (edgePoint Q ν n w₀ η)) - 1‖ := …

/-- The literal corrected Lemma 1.4 implies its base-point form on the range of Lemma 6.3. -/
theorem edgeOffDiagonalBound_of_szego (hS : EdgeGeometry Q S ν γ L)
    (hφ : IsBoundaryAngle φ γ L τ) {V : Set ℂ} (hV : IsOpen V) (hSV : frontier S ⊆ V)
    (hφV : DifferentiableOn ℂ φ V) (h : EdgeSzegoBound Q S ν φ K) :
    EdgeOffDiagonalBound Q S ν φ K := …


-- CountingStatistics/EdgeTheorem/Disc.lean

/-- The Laplacian of the dilated Ginibre potential: `ΔQ_R = 1/R²` (also for `R = 0`, where both
sides are `0`). -/
theorem qLap_ginibre_dilate (R : ℝ) (z : ℂ) :
    qLap (fun z => ‖z‖ ^ 2 / R ^ 2) z = 1 / R ^ 2 := …

/-- (iv) for `Q_R = |z|²/R²`: `S = D̄(0, R)`, `ν(z) = z/R`, `γ(s) = R e^{is/R}`, `L = 2πR`. -/
theorem edgeGeometry_disc {R : ℝ} (hR : 0 < R) :
    EdgeGeometry (fun z => ‖z‖ ^ 2 / R ^ 2) (closedBall 0 R) (fun z => z / R)
      (fun s => (R : ℂ) * cexp ((s / R : ℝ) * I)) (2 * π * R) := …

/-- The boundary angle of `φ(z) = z/R` along `γ(s) = R e^{is/R}` is `τ(s) = s/R`. -/
theorem isBoundaryAngle_disc {R : ℝ} (hR : 0 < R) :
    IsBoundaryAngle (fun z => z / R) (fun s => (R : ℂ) * cexp ((s / R : ℝ) * I)) (2 * π * R)
      (fun s => s / R) := …


-- CountingStatistics/EdgeTheorem.lean

/-- The correlation kernel of a measurable potential is jointly measurable. -/
theorem measurable_corrKernel {Q : ℂ → ℝ} (hQ : Measurable Q) (n : ℕ) (p : ℕ → ℂ[X]) :
    Measurable fun x : ℂ × ℂ => corrKernel Q n p x.1 x.2 := …

/-- `edgeFarPart` decreases when `M` increases (the far region shrinks). -/
theorem edgeFarPart_antitone {M M' : ℝ} (h : M ≤ M') (n : ℕ) (δ : ℝ) :
    edgeFarPart Q S ν K M' n δ ≤ edgeFarPart Q S ν K M n δ := …

theorem edgeNear_le_kernelVariance (K : ℕ → ℂ → ℂ → ℂ) (n : ℕ) (A N : Set ℂ) :
    edgeNear K n A N ≤ kernelVariance (K n) A := …

/-- `Var_n(A_n(δ)) ≤ edgeNear + edgeFarPart`: a pair `(z, w)` with `z` or `w` outside the
near-edge region `S^{√2 ε_n}_{Q,n}`, `ε_n = M √(a₁ log n)`, has `z` or `w` at distance
`≥ M √(log n / n)` from `∂S` (`mem_edgeTube_of_infDist_lt`). -/
theorem kernelVariance_le_edgeNear_add (hS : EdgeGeometry Q S ν γ L)
    (hK : ∀ n, Measurable fun x : ℂ × ℂ => K n x.1 x.2) {a₁ : ℝ}
    (ha : ∀ s, qLap Q (γ s) ≤ a₁) {n : ℕ} (hn : 0 < n) (M δ : ℝ) :
    kernelVariance (K n) (edgeDilation Q S ν n δ) ≤
      edgeNear K n (edgeDilation Q S ν n δ)
          (edgeTube Q S ν n (√2 * (M * √(a₁ * Real.log n)))) +
        edgeFarPart Q S ν K M n δ := …

/-- The localization for `A_n(δ)`, `|δ| ≤ D`, follows from the localization for `A_n(±D)` (this
gives the uniformity in `δ`). -/
theorem edgeFarPart_le (hS : EdgeGeometry Q S ν γ L)
    (hK : ∀ n, Measurable fun x : ℂ × ℂ => K n x.1 x.2) {a₀ : ℝ} (ha₀ : 0 < a₀)
    (ha : ∀ s, a₀ ≤ qLap Q (γ s)) {M D δ : ℝ} (hδ : |δ| ≤ D) {n : ℕ} (hn : 0 < n)
    (hDn : D / √(2 * n * a₀) ≤ M * √(Real.log n / n)) :
    edgeFarPart Q S ν K M n δ ≤ edgeFarPart Q S ν K M n (-D) + edgeFarPart Q S ν K M n D := …

/-- Lemmas 6.1, 6.2 and 6.3 together:
`n^{-1/2} edgeX(ε_n, δ_n/√2) → edgeLimit(δ₀/√2) ∫_0^L √ΔQ(γ s)/4 ds`. -/
theorem tendsto_edgeX (hS : EdgeGeometry Q S ν γ L) (hφ : IsBoundaryAngle φ γ L τ)
    (hK : ∀ n, Measurable fun x : ℂ × ℂ => K n x.1 x.2) (h13 : EdgeKernelAsymptotics Q S ν φ K)
    (h14 : EdgeOffDiagonalBound Q S ν φ K) {E : ℝ} (hE : 0 < E) {δ : ℕ → ℝ} {δ₀ : ℝ}
    (hδ : Tendsto δ atTop (𝓝 δ₀)) :
    Tendsto (fun n : ℕ => (ENNReal.ofReal √n)⁻¹ *
        edgeX Q ν γ L K n (E * √(Real.log n)) (δ n / √2)) atTop
      (𝓝 (ENNReal.ofReal (edgeLimit (δ₀ / √2)) *
        ∫⁻ s in Ico 0 L, ENNReal.ofReal (√(qLap Q (γ s)) / 4))) := …

/-- The constant of the proof of Theorem 1.2 (p. 33), from `edge_constant`. -/
theorem edgeLimit_div_sqrt_two (δ : ℝ) :
    1 / π ^ 2 * (1 / 4) * edgeLimit (δ / √2) = edgeProfile δ / (2 * π * √π) := …

/-- **Theorem 1.2 (corrected) for an abstract kernel family**, sequential form. -/
theorem tendsto_kernelVariance_edgeDilation (hS : EdgeGeometry Q S ν γ L)
    (hφ : IsBoundaryAngle φ γ L τ) (hK : ∀ n, Measurable fun x : ℂ × ℂ => K n x.1 x.2)
    (h13 : EdgeKernelAsymptotics Q S ν φ K) (h14 : EdgeOffDiagonalBound Q S ν φ K)
    (hloc : EdgeLocalization Q S ν K) {δ : ℕ → ℝ} {δ₀ : ℝ} (hδ : Tendsto δ atTop (𝓝 δ₀)) :
    Tendsto (fun n : ℕ => (ENNReal.ofReal √n)⁻¹ *
        kernelVariance (K n) (edgeDilation Q S ν n (δ n))) atTop
      (𝓝 (ENNReal.ofReal (edgeProfile δ₀ / (2 * π * √π)) *
        ∫⁻ z in frontier S, ENNReal.ofReal √(qLap Q z) ∂μH[1])) := …

/-- **Theorem 1.2, corrected** (p. 7; NOTEBOOK N-08), conditional on the corrected Lemmas 1.3
(`h13`) and 1.4 (`h14`) and on the near-edge localization (`hloc`), **uniformly for `δ` in
compact sets** in the sequential form: if `δ_n → δ₀`, then
`n^{-1/2} Var N_{A_n(δ_n)} → f(δ₀)/(2π√π) ∫_{∂S_Q} √ΔQ dℋ¹`. (Since `f` is continuous, this is
equivalent to uniform convergence on compact sets of `δ`.) -/
theorem theorem12_corrected_uniform {Q : ℂ → ℝ} (hQ : Measurable Q) {S : Set ℂ} {ν : ℂ → ℂ}
    {γ : ℝ → ℂ} {L : ℝ} (hS : EdgeGeometry Q S ν γ L) {φ : ℂ → ℂ} {τ : ℝ → ℝ}
    (hφ : IsBoundaryAngle φ γ L τ) {p : ℕ → ℕ → ℂ[X]} (hp : ∀ n, IsOrthonormalPolys Q n (p n))
    (h13 : EdgeKernelAsymptotics Q S ν φ (fun n => corrKernel Q n (p n)))
    (h14 : EdgeOffDiagonalBound Q S ν φ (fun n => corrKernel Q n (p n)))
    (hloc : EdgeLocalization Q S ν (fun n => corrKernel Q n (p n)))
    {δ : ℕ → ℝ} {δ₀ : ℝ} (hδ : Tendsto δ atTop (𝓝 δ₀)) :
    Tendsto (fun n : ℕ => (ENNReal.ofReal √n)⁻¹ *
        numberVariance Q n (edgeDilation Q S ν n (δ n)))
      atTop (𝓝 (ENNReal.ofReal (edgeProfile δ₀ / (2 * π * √π)) *
        ∫⁻ z in frontier S, ENNReal.ofReal √(qLap Q z) ∂μH[1])) := …

/-- **Theorem 1.2, corrected** (p. 7; NOTEBOOK N-08), conditional on the corrected Lemmas 1.3
(`h13`) and 1.4 (`h14`) and on the near-edge localization (`hloc`):
`n^{-1/2} Var N_{A_n(δ)} → f(δ)/(2π√π) ∫_{∂S_Q} √ΔQ dℋ¹`. -/
theorem theorem12_corrected {Q : ℂ → ℝ} (hQ : Measurable Q) {S : Set ℂ} {ν : ℂ → ℂ}
    {γ : ℝ → ℂ} {L : ℝ} (hS : EdgeGeometry Q S ν γ L) {φ : ℂ → ℂ} {τ : ℝ → ℝ}
    (hφ : IsBoundaryAngle φ γ L τ) {p : ℕ → ℕ → ℂ[X]} (hp : ∀ n, IsOrthonormalPolys Q n (p n))
    (h13 : EdgeKernelAsymptotics Q S ν φ (fun n => corrKernel Q n (p n)))
    (h14 : EdgeOffDiagonalBound Q S ν φ (fun n => corrKernel Q n (p n)))
    (hloc : EdgeLocalization Q S ν (fun n => corrKernel Q n (p n))) (δ : ℝ) :
    Tendsto (fun n : ℕ => (ENNReal.ofReal √n)⁻¹ * numberVariance Q n (edgeDilation Q S ν n δ))
      atTop (𝓝 (ENNReal.ofReal (edgeProfile δ / (2 * π * √π)) *
        ∫⁻ z in frontier S, ENNReal.ofReal √(qLap Q z) ∂μH[1])) := …

/-- `f(δ) ≥ 0`. -/
theorem edgeProfile_nonneg (δ : ℝ) : 0 ≤ edgeProfile δ := …

/-- `δ ↦ f(δ)` is continuous (closed form `edgeProfile_eq`). -/
theorem continuous_edgeProfile : Continuous edgeProfile := …

/-- The right side of Theorem 1.2 is finite: `∫_{∂S} √ΔQ dℋ¹ ≤ L √(max ΔQ) < ∞`. -/
theorem EdgeGeometry.lintegral_frontier_lt_top (hS : EdgeGeometry Q S ν γ L) :
    ∫⁻ z in frontier S, ENNReal.ofReal √(qLap Q z) ∂μH[1] < ⊤ := …

/-- Continuous convergence along sequences gives uniform convergence on compact sets: if
`F n (δ n) → f δ₀` whenever `δ n → δ₀`, and `f` is continuous, then `F n → f` uniformly on every
compact `K`. -/
theorem tendstoUniformlyOn_of_tendsto_comp {F : ℕ → ℝ → ℝ} {f : ℝ → ℝ} (hf : Continuous f)
    (h : ∀ (δ : ℕ → ℝ) (δ₀ : ℝ), Tendsto δ atTop (𝓝 δ₀) →
      Tendsto (fun n => F n (δ n)) atTop (𝓝 (f δ₀)))
    {K : Set ℝ} (hK : IsCompact K) : TendstoUniformlyOn F f atTop K := …

/-- **Theorem 1.2, corrected, uniformly for `δ` in compact sets** (as claimed on p. 7), in the
shape of `theorem12_ginibre_uniform`: `n^{-1/2} Var N_{A_n(δ)} → f(δ)/(2π√π) ∫_{∂S_Q} √ΔQ dℋ¹`
uniformly on every compact `K ⊆ ℝ`. -/
theorem theorem12_corrected_tendstoUniformlyOn {Q : ℂ → ℝ} (hQ : Measurable Q) {S : Set ℂ}
    {ν : ℂ → ℂ} {γ : ℝ → ℂ} {L : ℝ} (hS : EdgeGeometry Q S ν γ L) {φ : ℂ → ℂ} {τ : ℝ → ℝ}
    (hφ : IsBoundaryAngle φ γ L τ) {p : ℕ → ℕ → ℂ[X]} (hp : ∀ n, IsOrthonormalPolys Q n (p n))
    (h13 : EdgeKernelAsymptotics Q S ν φ (fun n => corrKernel Q n (p n)))
    (h14 : EdgeOffDiagonalBound Q S ν φ (fun n => corrKernel Q n (p n)))
    (hloc : EdgeLocalization Q S ν (fun n => corrKernel Q n (p n))) {K : Set ℝ}
    (hK : IsCompact K) :
    TendstoUniformlyOn (fun (n : ℕ) (δ : ℝ) =>
        (numberVariance Q n (edgeDilation Q S ν n δ)).toReal / √n)
      (fun δ => edgeProfile δ / (2 * π * √π) *
        (∫⁻ z in frontier S, ENNReal.ofReal √(qLap Q z) ∂μH[1]).toReal) atTop K := …

/-- **Theorem 1.2, corrected**, with the corrected Lemma 1.4 in its literal form (the Szegő kernel
`𝒮(z, w)` at the points off the boundary, `EdgeSzegoBound`), for a conformal map `φ` that is
holomorphic on a neighbourhood `V` of `∂S`. -/
theorem theorem12_corrected_szego {Q : ℂ → ℝ} (hQ : Measurable Q) {S : Set ℂ} {ν : ℂ → ℂ}
    {γ : ℝ → ℂ} {L : ℝ} (hS : EdgeGeometry Q S ν γ L) {φ : ℂ → ℂ} {τ : ℝ → ℝ}
    (hφ : IsBoundaryAngle φ γ L τ) {V : Set ℂ} (hV : IsOpen V) (hSV : frontier S ⊆ V)
    (hφV : DifferentiableOn ℂ φ V) {p : ℕ → ℕ → ℂ[X]} (hp : ∀ n, IsOrthonormalPolys Q n (p n))
    (h13 : EdgeKernelAsymptotics Q S ν φ (fun n => corrKernel Q n (p n)))
    (h14 : EdgeSzegoBound Q S ν φ (fun n => corrKernel Q n (p n)))
    (hloc : EdgeLocalization Q S ν (fun n => corrKernel Q n (p n))) (δ : ℝ) :
    Tendsto (fun n : ℕ => (ENNReal.ofReal √n)⁻¹ * numberVariance Q n (edgeDilation Q S ν n δ))
      atTop (𝓝 (ENNReal.ofReal (edgeProfile δ / (2 * π * √π)) *
        ∫⁻ z in frontier S, ENNReal.ofReal √(qLap Q z) ∂μH[1])) := …
```

---

## 12. NOTEBOOK candidates

1. **(T) p. 30, the Jacobian display.** Printed: `|∂(Re z, Im z)/∂(z₀, ξ)| =
   (|φ'(z₀)|/√(2nΔQ(z₀)))(1 - κ(z₀)ξ/√(2nΔQ(z₀)))`. Besides the `|φ'|` (N-08) and the `√2`
   (N-16), the curvature factor has the wrong sign: with the outward normal and `κ > 0` where
   `S_Q` is convex, the area element is `(1 + κρ) ds dρ`. Check: for `D̄(0,R)`,
   `Ψ(s,ρ) = (R+ρ)e^{is/R}` has Jacobian `1 + ρ/R`. (Formal: `det_tubeDeriv`,
   `det = -(1 + ρ Im(conj γ' γ''))`.) The corrected TeX already has `+`; harmless for the limit.
2. **(C) p. 6, "by an application of the inverse function theorem, `h_n` is a diffeomorphism".**
   The inverse function theorem gives local injectivity only; global injectivity of `h_n` on
   `∂S_Q × (-|δ|, |δ|)` for large `n` is the tubular-neighbourhood theorem, which needs in
   addition the injectivity of the boundary parametrisation (a chord-arc bound
   `|γ(s) - γ(s')| ≥ c|s - s'|` on `|s - s'| ≤ L/2`). Formal: `exists_chord_ge`,
   `exists_isTubeRadius`.
3. **(S) Lemma 6.1, the additive error (corrected proof, p. 31).** Since `b ≤ 1`
   (`|erfc(x+iy)| ≤ 2e^{y²}`), `|(b+e)² - b²| ≤ 2|e| + e²` pointwise, so the error of Lemma 1.3
   contributes `O(log³n/√n · log^{3/2} n)` directly; the Cauchy–Schwarz step and the bound on
   `∫b²` are not needed. Formal: `edgeKernelProfile_le_one`, `edgeIntegrand_mem_of_abs_sub_le`.
4. **(C/G) Uniformity in `δ` (Theorem 1.2: "uniformly for `δ` in compact sets"; p. 32).** The
   paper asserts uniformity in Lemma 6.2 and in the localization without argument. (a) The
   triple integral of Lemma 6.2 is Lipschitz in `δ` uniformly in `n` (`|T_n(δ) - T_n(δ')| ≤
   8π|δ - δ'|`: the region changes by strips of width `|δ - δ'|`, on which `∫_θ ≤ 4√π e^{-(ξ-η)²}`).
   (b) The localization is needed only for `A_n(±D)`: for `|δ| ≤ D`, the far part of the variance
   of `A_n(δ)` is at most those of `A_n(-D)` and `A_n(D)` (monotonicity of `S^δ_{Q,n}` in `|δ|`).
   Formal: `edgeTriple_le_add`, `tendsto_edgeTriple`, `edgeFarPart_le`,
   `theorem12_corrected_uniform`.
5. **(S) Lemma 6.3, the last integral (p. 33).** The exact value `2π cot(r/2)`
   (`lemma63_integral`) is not needed: `|e^{iα} - 1| ≥ (2/π) min(|α|, 2π - |α|)` and
   `|τ(s) - τ(s')| ≥ m|s - s'|` give `|φ(z₀) conj φ(w₀) - 1| ≥ (2/π) max(r, m|s - s'|)` on the region,
   and `∫_ℝ max(r, m|x|)^{-2} dx = 4/(mr)`. Formal: `norm_exp_sub_one_ge`, `lemma63`.
6. **(C) Two notions of "near the edge" (p. 29, 32).** `I_n` and `Ĩ_n` are defined in the
   normalised coordinate `|ξ|, |η| < ε_n = M√(log n)`, while the localization (iii) is in
   Euclidean distance `M√(log n/n)`. They are compatible after enlarging `ε_n` to
   `M√(max_{∂S} ΔQ · log n)`: by the nearest-point projection, a point outside the normalised tube
   is at distance `≥ M√(log n/n)` from `∂S_Q`. Formal: `exists_coord`,
   `mem_edgeTube_of_infDist_lt`, `kernelVariance_le_edgeNear_add`.
7. **(C) The form of Lemma 1.4 used in Section 6 (reformulated hypothesis).** Section 6 uses the
   corrected Lemma 1.4 only on `d(z₀, w₀) ≥ √(log n/n)` and only through `|𝒮(z, w)| ≲
   |φ(z₀) conj φ(w₀) - 1|⁻¹` (the "second fact", p. 33); on `|φ(z₀) conj φ(w₀) - 1| ≥ A√(log n/n)`
   the two are equivalent up to constants. The formalization assumes this base-point form
   (`EdgeOffDiagonalBound`) and proves that the literal form implies it
   (`edgeOffDiagonalBound_of_szego`). The literal form must exclude `φ(z) conj φ(w) = 1` (in Lean
   `x/0 = 0`). Lemma 1.3 is assumed literally (`EdgeKernelAsymptotics`, real `ξ, η`).
8. **(C) The angular substitution of Lemma 6.1 (corrected proof, p. 30–31).** With
   `φ(γ(s)) = e^{iτ(s)}`, `τ' = |φ'∘γ|`, the region `d(z₀, w₀) ≤ √(log n/n)` is exactly
   `|τ(s) - τ(s')| ≤ √(log n/n)`, and `θ = √(nΔQ(z₀))(τ(s) - τ(s'))/τ'(s)` maps it onto
   `|θ| ≤ c√(log n)`, `c = √ΔQ(z₀)/|φ'(z₀)|` — Lemma 6.2's range — with Jacobian
   `√(nΔQ(z₀)) τ'(s')/τ'(s) = √(nΔQ(z₀))(1 + o(1))` uniformly. (Consistent with the corrected
   text; recorded because the arc-length reading "θ = √(nΔQ) × arc length" holds only up to
   `1 + o(1)`.) Formal: `lintegral_angleNear_subst`, `lemma61`.
9. **(G) p. 32–33, the localization (rv9 F1; recorded in N-23 by the coordinator).** "There is a
   version of (17) (Proposition 3.6 in [AmHeMa2]) that essentially tells us that points at distance
   `M√(log n/n)` from the boundary are negligible": [AHM2, Prop. 3.6] is the one-point bound
   `𝒦_n(z,z) ≤ Cn e^{-n(Q - Q̌)(z)}` and its Cauchy–Schwarz consequence, not a version of (17); it
   controls only points outside the droplet. The interior half needs decay in `|z - w|` near `∂S`
   (exponential suffices) or Gaussian decay in the depth; a bound `e^{-c√n min(d(z), |z-w|)}` gives
   only `O(√n)`. The formalization assumes the localization as hypothesis (iii) and documents its
   status (§0.4).

---

## 13. Requests

1. **Coordinator**: approve §0; move `EdgeTheorem/Defs.lean` (it now contains `szegoNorm` and
   `EdgeSzegoBound` as well) into `Defs.lean`; pin the ★ statements of §0.5; update README §1 (row "Theorem 1.2
   (corrected) … not formalized" → conditional, hypotheses (i)–(iv)), §3 (module
   `EdgeTheorem.lean` + `EdgeTheorem/*.lean`; README already uses "M12" for `Main.lean` — this
   document calls the module M12e), §4 (pins). `CountingStatistics.lean` already imports
   `EdgeTheorem`, which imports all files of the module (including `Disc.lean`, `Conformal.lean`).
2. **Optional follow-up (non-vacuity made formal)**: proving (i)–(iii) for Ginibre would make
   `theorem12_corrected` applicable unconditionally to Ginibre (it would then reprove
   `theorem12_ginibre`). Rough cost: (iii) moderate (rv9 F7: the far part has the radial
   structure of M13's exact variance formula, each summand `≤ e^{-cM² log n}` by the Gamma/Poisson
   tails of M13, so `edgeFarPart ≤ n^{1 - cM²}`; about 300–500 lines);
   (ii) harder (uniform bounds for the incomplete Gamma function off `x = n`); (i) hardest
   (Temme's uniform asymptotics of `Q(n, x)` for complex `x`). Not requested here.
3. No changes requested in M09 (`lemma62` is used as pinned; the sequential form is derived here).

---

## 14. Implementation notes

All `sorry`s of `EdgeTheorem.lean` and `EdgeTheorem/{Curve,Tube,Profile,Near,Lemma61,Lemma63,
Conformal,Disc}.lean` are proved; no statement changed (`check_statements.py e9bc5fb .`: no change).
`#print axioms CS.theorem12_corrected` (and `_szego`, `_tendstoUniformlyOn`, `edgeGeometry_disc`):
`propext, Classical.choice, Quot.sound`. Deviations from the blueprint and added helpers:

* `Curve`: `exists_chord_ge` split into `chord_ge_local` (the local bound) and
  `exists_chord_ge_far` (compactness); `norm_exp_sub_one_ge` into `norm_exp_ofReal_mul_I_sub_one`,
  `two_div_pi_mul_min_le`, `norm_exp_sub_one_ge_of_le`. `add_int_mul` (`τ(s + kL) = τ s + 2πk`).
* `Tube`: `exists_shift`, `tube_injective_near`, `norm_ge_of_add_three`, `sqrt_two_mul_pos`,
  `abs_div_sqrt_lt`, `abs_div_mul_sqrt`, `abs_sqrt_two_mul_div`, `edgeTube_subset_image_tubeMap`,
  `lintegral_Ioo_tube_eq` (steps 4–6 of §3.14).
* `Profile`: the decay-factor bound is proved by completing the square (`decay_quad`) and a
  pointwise Gaussian majorant (`decay_pointwise`, `decay_integral_le`, `edgeDecay_le_aux`,
  `decay_U_ge`, `poly_sq_le_exp`) instead of computing the shifted Gaussian integrals exactly.
  Helpers `edgeI1`, `edgeTriple_eq_ofReal'`, the strip bounds (`edgeInnerL`, `lintegral_strip_xi/eta`),
  `lintegral_exp_neg_Iio/Ioi`, and the asymptotics `tendsto_log_pow_div_sqrt`, `tendsto_sqrt_log_div`.
* `Near`: `edgeNear_eq_lintegral`, `edgeNear_eq_coord` (exact form with the Jacobian factors
  `edgeDet`), `edgeDet_mem`, `edgePoint_mem_dilation_iff`, `edgeIntegrand_eq`.
* `Lemma63`: `lemma63` does not use `lintegral_edgeDecay_sq_le`: the exponential bound of
  `edgeDecay_sq_le` is separable in `(ξ, η)` and independent of `s'`, so the triple integral factors
  (`lintegral_triple_mul`) and no Tonelli swap with the (non-obviously measurable) `edgeDecay` is
  needed. `lintegral_edgeDecay_sq_le` is nevertheless proved (statement kept).
* `Lemma61`: the error terms are handled pointwise (as in the blueprint); structure
  `closeInner_le/ge` → `edgeClose_le/ge_aux` → `edgeClose_bounds` → `lemma61_step`,
  `lemma61_g_le`, `lemma61_finish`; uniform ratio modulus `exists_ratio_modulus`.
* `Conformal`: `phi_edgePoint_expansion`, `conj_sub_one_ge_aux`, `exists_small_params`,
  `abs_div_sqrt_le`, `second_fact_combine`, `norm_deriv_edgePoint_le`.
* `EdgeTheorem.lean`: `kernelVariance_le_of_far`/`lintegral_compl_le_of_far`,
  `farPart_le_of_sandwich`, `tendsto_of_eventually_close` (replaces the `ε`-argument of §10.4),
  `tendsto_edgeW`, `tendsto_edgeNear`, `edge_constant_enn`, `lintegral_sqrt_qLap_ne_top`.
* No NOTEBOOK candidates found (no mistakes in the paper met in these parts).
