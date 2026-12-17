/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import CountingStatistics.EdgeTheorem.Lemma61
import CountingStatistics.EdgeTheorem.Lemma63
import CountingStatistics.EdgeTheorem.Conformal
import CountingStatistics.EdgeTheorem.Disc
import CountingStatistics.Determinantal

/-!
# Theorem 1.2 (corrected), conditional on the corrected Lemmas 1.3 and 1.4

J. Marzo, L. Molag, J. Ortega-Cerdà, *Universality for fluctuations of counting statistics of
random normal matrices*, J. London Math. Soc. 2026, Section 6 (pp. 29–33).
Blueprint: `blueprint/M12_EdgeTheorem.md`.

Under the hypotheses of `Defs.lean` (last section) — (i) the corrected Lemma 1.3
(`EdgeKernelAsymptotics`), (ii) the corrected Lemma 1.4 (`EdgeOffDiagonalBound`), (iii) the
near-edge localization claim of p. 32–33, which the paper uses without proof (attributed there to
[AHM2, Prop. 3.6] and [Ameur]; Prop. 3.6 gives only the exterior decay, NOTEBOOK N-23)
(`EdgeLocalization`), (iv) the geometry of the droplet (`EdgeGeometry`) and the boundary values of
the conformal map (`IsBoundaryAngle`) —

`n^{-1/2} Var N_{A_n(δ)} → f(δ)/(2π√π) ∫_{∂S_Q} √ΔQ dℋ¹`

(NOTEBOOK N-08: arc length, not the harmonic measure), uniformly for `δ` in compact sets: in the
sequential form `δ_n → δ₀` (`theorem12_corrected_uniform`) and as `TendstoUniformlyOn` on compact
sets (`theorem12_corrected_tendstoUniformlyOn`, the shape of `theorem12_ginibre_uniform`).

The proof: `Var = ∫_A ∫_{Aᶜ} |𝒦_n|²` (9); the part where `z` or `w` is far from `∂S` is `o(√n)`
(iii); on the near-edge region the variance is `π⁻² (1 + o(1))` times the integral `edgeX` in the
tubular coordinates `(s, ξ, s', η)` (`edgeNear_bounds`); `edgeX` splits into the regions of
`I_n` and `Ĩ_n` (`edgeX_eq`); Lemma 6.1 (`lemma61`) and Lemma 6.3 (`lemma63`) reduce
`n^{-1/2} edgeX` to `∫_0^L (√ΔQ(γ s)/4) edgeTriple(c(s)√(log n), ε_n, δ_n/√2) ds`, which tends
to `(1/4) edgeLimit(δ₀/√2) ∫_{∂S} √ΔQ dℋ¹` by Lemma 6.2 (`tendsto_edgeTriple`); `edge_constant`
gives the constant.
-/

open MeasureTheory Metric Set Filter Complex Function Polynomial
open scoped ENNReal NNReal Topology Real ComplexConjugate

namespace CS

variable {Q : ℂ → ℝ} {S : Set ℂ} {ν : ℂ → ℂ} {γ : ℝ → ℂ} {L : ℝ} {φ : ℂ → ℂ} {τ : ℝ → ℝ}
  {K : ℕ → ℂ → ℂ → ℂ}

/-! ## Measurability of the kernel -/

/-- The correlation kernel of a measurable potential is jointly measurable. -/
theorem measurable_corrKernel {Q : ℂ → ℝ} (hQ : Measurable Q) (n : ℕ) (p : ℕ → ℂ[X]) :
    Measurable fun x : ℂ × ℂ => corrKernel Q n p x.1 x.2 := by
  unfold corrKernel
  have hc : ∀ j, Continuous fun x : ℂ × ℂ => (p j).eval x.1 * conj ((p j).eval x.2) :=
    fun j => ((p j).continuous.comp continuous_fst).mul
      (Complex.continuous_conj.comp ((p j).continuous.comp continuous_snd))
  refine Measurable.mul ?_ (Finset.measurable_sum _ fun j _ => (hc j).measurable)
  exact Complex.measurable_ofReal.comp (Real.measurable_exp.comp
    (((measurable_const.mul ((hQ.comp measurable_fst).add (hQ.comp measurable_snd))).neg).div_const
      _))

/-! ## Splitting the variance -/

/-- `edgeFarPart` decreases when `M` increases (the far region shrinks). -/
theorem edgeFarPart_antitone {M M' : ℝ} (h : M ≤ M') (n : ℕ) (δ : ℝ) :
    edgeFarPart Q S ν K M' n δ ≤ edgeFarPart Q S ν K M n δ := by
  have h1 : M * √(Real.log n / n) ≤ M' * √(Real.log n / n) :=
    mul_le_mul_of_nonneg_right h (Real.sqrt_nonneg _)
  refine lintegral_mono fun z => lintegral_mono fun w => ?_
  split_ifs with h2 h3 h3
  · exact le_rfl
  · exact absurd (h2.imp (fun h4 => h1.trans h4) (fun h4 => h1.trans h4)) h3
  · exact zero_le
  · exact le_rfl

theorem edgeNear_le_kernelVariance (K : ℕ → ℂ → ℂ → ℂ) (n : ℕ) (A N : Set ℂ) :
    edgeNear K n A N ≤ kernelVariance (K n) A := by
  sorry

/-- `Var_n(A_n(δ)) ≤ edgeNear + edgeFarPart`: a pair `(z, w)` with `z` or `w` outside the
near-edge region `S^{√2 ε_n}_{Q,n}`, `ε_n = M √(a₁ log n)`, has `z` or `w` at distance
`≥ M √(log n / n)` from `∂S` (`mem_edgeTube_of_infDist_lt`). -/
theorem kernelVariance_le_edgeNear_add (hS : EdgeGeometry Q S ν γ L)
    (hK : ∀ n, Measurable fun x : ℂ × ℂ => K n x.1 x.2) {a₁ : ℝ}
    (ha : ∀ s, qLap Q (γ s) ≤ a₁) {n : ℕ} (hn : 0 < n) (M δ : ℝ) :
    kernelVariance (K n) (edgeDilation Q S ν n δ) ≤
      edgeNear K n (edgeDilation Q S ν n δ)
          (edgeTube Q S ν n (√2 * (M * √(a₁ * Real.log n)))) +
        edgeFarPart Q S ν K M n δ := by
  sorry

/-- The localization for `A_n(δ)`, `|δ| ≤ D`, follows from the localization for `A_n(±D)` (this
gives the uniformity in `δ`). -/
theorem edgeFarPart_le (hS : EdgeGeometry Q S ν γ L)
    (hK : ∀ n, Measurable fun x : ℂ × ℂ => K n x.1 x.2) {a₀ : ℝ} (ha₀ : 0 < a₀)
    (ha : ∀ s, a₀ ≤ qLap Q (γ s)) {M D δ : ℝ} (hδ : |δ| ≤ D) {n : ℕ} (hn : 0 < n)
    (hDn : D / √(2 * n * a₀) ≤ M * √(Real.log n / n)) :
    edgeFarPart Q S ν K M n δ ≤ edgeFarPart Q S ν K M n (-D) + edgeFarPart Q S ν K M n D := by
  sorry

/-! ## The limit of the near part -/

/-- Lemmas 6.1, 6.2 and 6.3 together:
`n^{-1/2} edgeX(ε_n, δ_n/√2) → edgeLimit(δ₀/√2) ∫_0^L √ΔQ(γ s)/4 ds`. -/
theorem tendsto_edgeX (hS : EdgeGeometry Q S ν γ L) (hφ : IsBoundaryAngle φ γ L τ)
    (hK : ∀ n, Measurable fun x : ℂ × ℂ => K n x.1 x.2) (h13 : EdgeKernelAsymptotics Q S ν φ K)
    (h14 : EdgeOffDiagonalBound Q S ν φ K) {E : ℝ} (hE : 0 < E) {δ : ℕ → ℝ} {δ₀ : ℝ}
    (hδ : Tendsto δ atTop (𝓝 δ₀)) :
    Tendsto (fun n : ℕ => (ENNReal.ofReal √n)⁻¹ *
        edgeX Q ν γ L K n (E * √(Real.log n)) (δ n / √2)) atTop
      (𝓝 (ENNReal.ofReal (edgeLimit (δ₀ / √2)) *
        ∫⁻ s in Ico 0 L, ENNReal.ofReal (√(qLap Q (γ s)) / 4))) := by
  sorry

/-- The constant of the proof of Theorem 1.2 (p. 33), from `edge_constant`. -/
theorem edgeLimit_div_sqrt_two (δ : ℝ) :
    1 / π ^ 2 * (1 / 4) * edgeLimit (δ / √2) = edgeProfile δ / (2 * π * √π) := by
  have h := edge_constant (δ / √2)
  rw [mul_div_cancel₀ δ (by positivity : (√2 : ℝ) ≠ 0)] at h
  rw [edgeLimit, mul_div_cancel₀ δ (by positivity : (√2 : ℝ) ≠ 0)]
  exact h

/-- **Theorem 1.2 (corrected) for an abstract kernel family**, sequential form. -/
theorem tendsto_kernelVariance_edgeDilation (hS : EdgeGeometry Q S ν γ L)
    (hφ : IsBoundaryAngle φ γ L τ) (hK : ∀ n, Measurable fun x : ℂ × ℂ => K n x.1 x.2)
    (h13 : EdgeKernelAsymptotics Q S ν φ K) (h14 : EdgeOffDiagonalBound Q S ν φ K)
    (hloc : EdgeLocalization Q S ν K) {δ : ℕ → ℝ} {δ₀ : ℝ} (hδ : Tendsto δ atTop (𝓝 δ₀)) :
    Tendsto (fun n : ℕ => (ENNReal.ofReal √n)⁻¹ *
        kernelVariance (K n) (edgeDilation Q S ν n (δ n))) atTop
      (𝓝 (ENNReal.ofReal (edgeProfile δ₀ / (2 * π * √π)) *
        ∫⁻ z in frontier S, ENNReal.ofReal √(qLap Q z) ∂μH[1])) := by
  sorry

/-! ## Theorem 1.2 (corrected) -/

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
        ∫⁻ z in frontier S, ENNReal.ofReal √(qLap Q z) ∂μH[1])) := by
  have hK : ∀ n, Measurable fun x : ℂ × ℂ => corrKernel Q n (p n) x.1 x.2 :=
    fun n => measurable_corrKernel hQ n (p n)
  refine (tendsto_kernelVariance_edgeDilation hS hφ hK h13 h14 hloc hδ).congr fun n => ?_
  rw [numberVariance_eq_kernelVariance (hp n) (measurableSet_edgeDilation hS n (δ n))]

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
        ∫⁻ z in frontier S, ENNReal.ofReal √(qLap Q z) ∂μH[1])) :=
  theorem12_corrected_uniform hQ hS hφ hp h13 h14 hloc tendsto_const_nhds

/-! ## Uniform convergence on compact sets -/

/-- `f(δ) ≥ 0`. -/
theorem edgeProfile_nonneg (δ : ℝ) : 0 ≤ edgeProfile δ :=
  mul_nonneg (Real.sqrt_nonneg _) (setIntegral_nonneg measurableSet_Ioi fun t _ =>
    div_nonneg (re_erfc_mul_erfc_neg_nonneg t) (by norm_num))

/-- `δ ↦ f(δ)` is continuous (closed form `edgeProfile_eq`). -/
theorem continuous_edgeProfile : Continuous edgeProfile := by
  have h2 : Continuous fun t : ℝ => (erfc (-t)).re := continuous_re_erfc.comp continuous_neg
  have hA : Continuous edgeAntideriv := by
    unfold edgeAntideriv
    exact (continuous_id.mul continuous_re_erfc_mul_erfc_neg).sub
      (((Real.continuous_exp.comp (continuous_pow 2).neg).mul (h2.sub continuous_re_erfc)).div_const
        _)
  have h3 : Continuous fun δ : ℝ => (erfc (√2 * δ)).re :=
    Complex.continuous_re.comp (continuous_erfc.comp (by fun_prop))
  rw [show edgeProfile = fun δ => √(2 * π) / 4 * (-edgeAntideriv δ + √2 / √π * (erfc (√2 * δ)).re)
    from funext edgeProfile_eq]
  exact continuous_const.mul (hA.neg.add (continuous_const.mul h3))

/-- The right side of Theorem 1.2 is finite: `∫_{∂S} √ΔQ dℋ¹ ≤ L √(max ΔQ) < ∞`. -/
theorem EdgeGeometry.lintegral_frontier_lt_top (hS : EdgeGeometry Q S ν γ L) :
    ∫⁻ z in frontier S, ENNReal.ofReal √(qLap Q z) ∂μH[1] < ⊤ := by
  obtain ⟨a₀, a₁, -, ha⟩ := hS.exists_qLap_bounds
  rw [hS.toIsEdgeParam.lintegral_frontier]
  calc ∫⁻ s in Ico 0 L, ENNReal.ofReal √(qLap Q (γ s))
      ≤ ∫⁻ _ in Ico 0 L, ENNReal.ofReal √a₁ :=
        lintegral_mono fun s => ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt (ha s).2)
    _ < ⊤ := by
        rw [setLIntegral_const, Real.volume_Ico]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top

/-- Continuous convergence along sequences gives uniform convergence on compact sets: if
`F n (δ n) → f δ₀` whenever `δ n → δ₀`, and `f` is continuous, then `F n → f` uniformly on every
compact `K`. -/
theorem tendstoUniformlyOn_of_tendsto_comp {F : ℕ → ℝ → ℝ} {f : ℝ → ℝ} (hf : Continuous f)
    (h : ∀ (δ : ℕ → ℝ) (δ₀ : ℝ), Tendsto δ atTop (𝓝 δ₀) →
      Tendsto (fun n => F n (δ n)) atTop (𝓝 (f δ₀)))
    {K : Set ℝ} (hK : IsCompact K) : TendstoUniformlyOn F f atTop K := by
  sorry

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
        (∫⁻ z in frontier S, ENNReal.ofReal √(qLap Q z) ∂μH[1]).toReal) atTop K := by
  have hI := (hS.lintegral_frontier_lt_top).ne
  refine tendstoUniformlyOn_of_tendsto_comp
    ((continuous_edgeProfile.div_const _).mul continuous_const) (fun δ δ₀ hδ => ?_) hK
  have h := theorem12_corrected_uniform hQ hS hφ hp h13 h14 hloc hδ
  have hfin : ENNReal.ofReal (edgeProfile δ₀ / (2 * π * √π)) *
      ∫⁻ z in frontier S, ENNReal.ofReal √(qLap Q z) ∂μH[1] ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hI
  convert (ENNReal.tendsto_toReal hfin).comp h using 1
  · funext n
    simp only [Function.comp_apply, ENNReal.toReal_mul, ENNReal.toReal_inv,
      ENNReal.toReal_ofReal (Real.sqrt_nonneg _)]
    ring
  · rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (div_nonneg (edgeProfile_nonneg δ₀)
      (by positivity))]
    rfl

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
        ∫⁻ z in frontier S, ENNReal.ofReal √(qLap Q z) ∂μH[1])) :=
  theorem12_corrected hQ hS hφ hp h13 (edgeOffDiagonalBound_of_szego hS hφ hV hSV hφV h14) hloc δ

end CS
