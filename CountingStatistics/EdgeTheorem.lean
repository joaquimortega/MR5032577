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
  unfold edgeNear kernelVariance
  exact (lintegral_mono_set inter_subset_left).trans
    (lintegral_mono fun z => lintegral_mono_set inter_subset_left)

/-- Pointwise (in `z`) form of `kernelVariance_le_of_far`. -/
theorem lintegral_compl_le_of_far {K : ℂ → ℂ → ℂ} (hK : Measurable fun x : ℂ × ℂ => K x.1 x.2)
    {A N : Set ℂ} (hN : MeasurableSet N) (T : ℝ) (E : Set ℂ)
    (hfar : ∀ z, z ∉ N → T ≤ infDist z E) (z : ℂ) :
    ∫⁻ w in Aᶜ, ‖K z w‖ₑ ^ 2 ∂dA ≤
      N.indicator (fun z => ∫⁻ w in Aᶜ ∩ N, ‖K z w‖ₑ ^ 2 ∂dA) z +
        ∫⁻ w in Aᶜ, (if T ≤ infDist z E ∨ T ≤ infDist w E then ‖K z w‖ₑ ^ 2 else 0) ∂dA := by
  have hg : Measurable fun w : ℂ => ((z, w) : ℂ × ℂ) := by fun_prop
  have hKz : Measurable fun w : ℂ => K z w := hK.comp hg
  have hfz : Measurable fun w : ℂ => ‖K z w‖ₑ ^ 2 := hKz.eNorm.pow_const 2
  by_cases hz : z ∈ N
  · rw [indicator_of_mem hz]
    have h1 : ∀ w, ‖K z w‖ₑ ^ 2 ≤ N.indicator (fun w => ‖K z w‖ₑ ^ 2) w +
        (if T ≤ infDist z E ∨ T ≤ infDist w E then ‖K z w‖ₑ ^ 2 else 0) := fun w => by
      by_cases hw : w ∈ N
      · rw [indicator_of_mem hw]; exact le_self_add
      · rw [indicator_of_notMem hw, zero_add]
        simp only [Or.inr (hfar w hw), ↓reduceIte, le_refl]
    refine (lintegral_mono h1).trans ?_
    rw [lintegral_add_left (hfz.indicator hN), lintegral_indicator hN, Measure.restrict_restrict hN,
      inter_comm]
  · rw [indicator_of_notMem hz, zero_add]
    refine le_of_eq (lintegral_congr fun w => ?_)
    simp only [Or.inl (hfar z hz), ↓reduceIte]

/-- Splitting the variance integral according to whether both points lie in `N` or one of them
is far from `E` (the abstract form of the localization step). -/
theorem kernelVariance_le_of_far {K : ℂ → ℂ → ℂ} (hK : Measurable fun x : ℂ × ℂ => K x.1 x.2)
    {A N : Set ℂ} (hN : MeasurableSet N) (T : ℝ) (E : Set ℂ)
    (hfar : ∀ z, z ∉ N → T ≤ infDist z E) :
    ∫⁻ z in A, ∫⁻ w in Aᶜ, ‖K z w‖ₑ ^ 2 ∂dA ∂dA ≤
      (∫⁻ z in A ∩ N, ∫⁻ w in Aᶜ ∩ N, ‖K z w‖ₑ ^ 2 ∂dA ∂dA) +
        ∫⁻ z in A, ∫⁻ w in Aᶜ,
          (if T ≤ infDist z E ∨ T ≤ infDist w E then ‖K z w‖ₑ ^ 2 else 0) ∂dA ∂dA := by
  have hHm : Measurable fun z => ∫⁻ w in Aᶜ ∩ N, ‖K z w‖ₑ ^ 2 ∂dA :=
    (hK.eNorm.pow_const 2 : Measurable fun p : ℂ × ℂ => ‖K p.1 p.2‖ₑ ^ 2).lintegral_prod_right'
      (ν := dA.restrict (Aᶜ ∩ N))
  refine (lintegral_mono (lintegral_compl_le_of_far hK hN T E hfar)).trans ?_
  rw [lintegral_add_left (hHm.indicator hN), lintegral_indicator hN, Measure.restrict_restrict hN,
    inter_comm]

/-- The sandwich step of the uniformity in `δ`: if `B ⊆ A ⊆ C` and `c`-points of `C` lie in `B`,
the far part for `A` is bounded by those for `B` and `C`. -/
theorem farPart_le_of_sandwich {g : ℂ → ℂ → ℝ≥0∞} (hg : Measurable fun p : ℂ × ℂ => g p.1 p.2)
    (c : ℂ → Prop) [DecidablePred c] (hc : MeasurableSet {z | c z})
    {A B C : Set ℂ} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hC : MeasurableSet C) (hBA : B ⊆ A) (hAC : A ⊆ C) (hPC : ∀ z, c z → z ∈ C → z ∈ B) :
    ∫⁻ z in A, ∫⁻ w in Aᶜ, (if c z ∨ c w then g z w else 0) ∂dA ∂dA ≤
      (∫⁻ z in B, ∫⁻ w in Bᶜ, (if c z ∨ c w then g z w else 0) ∂dA ∂dA) +
        ∫⁻ z in C, ∫⁻ w in Cᶜ, (if c z ∨ c w then g z w else 0) ∂dA ∂dA := by
  set F : ℂ → ℂ → ℝ≥0∞ := fun z w => if c z ∨ c w then g z w else 0 with hF
  have hFm : Measurable fun p : ℂ × ℂ => F p.1 p.2 := by
    refine Measurable.ite ?_ hg measurable_const
    exact (hc.preimage measurable_fst).union (hc.preimage measurable_snd)
  have hΦ : ∀ X : Set ℂ, MeasurableSet X → Measurable fun z => X.indicator
      (fun z => ∫⁻ w in Xᶜ, F z w ∂dA) z := fun X hX =>
    (hFm.lintegral_prod_right' (ν := dA.restrict Xᶜ)).indicator hX
  have hconv : ∀ X : Set ℂ, MeasurableSet X → ∫⁻ z in X, ∫⁻ w in Xᶜ, F z w ∂dA ∂dA =
      ∫⁻ z, X.indicator (fun z => ∫⁻ w in Xᶜ, F z w ∂dA) z ∂dA := fun X hX =>
    (lintegral_indicator hX _).symm
  rw [hconv A hA, hconv B hB, hconv C hC, ← lintegral_add_left (hΦ B hB)]
  refine lintegral_mono fun z => ?_
  have hinner : ∀ X : Set ℂ, MeasurableSet X → ∫⁻ w in Xᶜ, F z w ∂dA =
      ∫⁻ w, Xᶜ.indicator (F z) w ∂dA := fun X hX => (lintegral_indicator hX.compl _).symm
  by_cases hz : z ∈ A
  · rw [indicator_of_mem hz]
    by_cases hcz : c z
    · have hzB : z ∈ B := hPC z hcz (hAC hz)
      rw [indicator_of_mem hzB]
      refine le_add_right (lintegral_mono_set (compl_subset_compl.2 hBA))
    · rw [indicator_of_mem (hAC hz), hinner A hA, hinner C hC]
      refine le_add_left (lintegral_mono fun w => ?_)
      by_cases hw : w ∈ Aᶜ
      · rw [indicator_of_mem hw]
        by_cases hwC : w ∈ Cᶜ
        · rw [indicator_of_mem hwC]
        · have hcw : ¬ c w := fun hcw => hw (hBA (hPC w hcw (not_not.1 hwC)))
          simp only [hF, hcz, hcw, or_self, ↓reduceIte]
          exact zero_le
      · rw [indicator_of_notMem hw]; exact zero_le
  · rw [indicator_of_notMem hz]; exact zero_le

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
  have ha₁ : 0 < a₁ := (hS.qLap_pos (γ 0) (hS.range_eq ▸ mem_range_self 0)).trans_le (ha 0)
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hlog : 0 ≤ Real.log n := Real.log_natCast_nonneg n
  have hε : M * √(a₁ * Real.log n) / √(n * a₁) = M * √(Real.log n / n) := by
    rw [show (n : ℝ) * a₁ = a₁ * n by ring, Real.sqrt_mul ha₁.le, Real.sqrt_mul ha₁.le,
      Real.sqrt_div hlog]
    have : 0 < √a₁ := Real.sqrt_pos.2 ha₁
    have : 0 < √(n : ℝ) := Real.sqrt_pos.2 hnR
    field_simp
  have hfar : ∀ z, z ∉ edgeTube Q S ν n (√2 * (M * √(a₁ * Real.log n))) →
      M * √(Real.log n / n) ≤ infDist z (frontier S) := fun z hz => by
    by_contra hcon
    exact hz (mem_edgeTube_of_infDist_lt hS ha hn (by rw [hε]; exact not_le.1 hcon))
  exact kernelVariance_le_of_far (hK n) (measurableSet_edgeTube hS n _)
    (M * √(Real.log n / n)) (frontier S) hfar

/-- The localization for `A_n(δ)`, `|δ| ≤ D`, follows from the localization for `A_n(±D)` (this
gives the uniformity in `δ`). -/
theorem edgeFarPart_le (hS : EdgeGeometry Q S ν γ L)
    (hK : ∀ n, Measurable fun x : ℂ × ℂ => K n x.1 x.2) {a₀ : ℝ} (ha₀ : 0 < a₀)
    (ha : ∀ s, a₀ ≤ qLap Q (γ s)) {M D δ : ℝ} (hδ : |δ| ≤ D) {n : ℕ} (hn : 0 < n)
    (hDn : D / √(2 * n * a₀) ≤ M * √(Real.log n / n)) :
    edgeFarPart Q S ν K M n δ ≤ edgeFarPart Q S ν K M n (-D) + edgeFarPart Q S ν K M n D := by
  have hD : 0 ≤ D := (abs_nonneg δ).trans hδ
  have hTD : edgeTube Q S ν n (-D) = edgeTube Q S ν n D := by simp [edgeTube, abs_neg]
  have hC : edgeDilation Q S ν n D = S ∪ edgeTube Q S ν n D := by
    simp [edgeDilation, hD]
  have hB : edgeDilation Q S ν n (-D) = S \ edgeTube Q S ν n D := by
    unfold edgeDilation
    rw [hTD]
    split_ifs with h
    · have h0 : D = 0 := le_antisymm (by linarith) hD
      subst h0
      have : edgeTube Q S ν n 0 = ∅ := by
        ext z; simp [edgeTube]
      simp [this]
    · rfl
  have hTδ : edgeTube Q S ν n δ ⊆ edgeTube Q S ν n D :=
    edgeTube_mono (hδ.trans (le_abs_self D))
  have hBA : edgeDilation Q S ν n (-D) ⊆ edgeDilation Q S ν n δ := by
    rw [hB]; unfold edgeDilation
    split_ifs with h
    · exact fun z hz => Or.inl hz.1
    · exact fun z hz => ⟨hz.1, fun hz' => hz.2 (hTδ hz')⟩
  have hAC : edgeDilation Q S ν n δ ⊆ edgeDilation Q S ν n D := by
    rw [hC]; unfold edgeDilation
    split_ifs with h
    · exact Set.union_subset_union_right _ hTδ
    · exact fun z hz => Or.inl hz.1
  have hPC : ∀ z, M * √(Real.log n / n) ≤ infDist z (frontier S) →
      z ∈ edgeDilation Q S ν n D → z ∈ edgeDilation Q S ν n (-D) := fun z hz hzC => by
    rw [hB]; rw [hC] at hzC
    have hzT : z ∉ edgeTube Q S ν n D := fun hzT =>
      absurd ((infDist_lt_of_mem_edgeTube hS ha₀ ha hn hzT).trans_le (by
        rw [abs_of_nonneg hD]; exact hDn)) (not_lt.2 hz)
    exact ⟨hzC.resolve_right hzT, hzT⟩
  unfold edgeFarPart
  exact farPart_le_of_sandwich (g := fun z w => ‖K n z w‖ₑ ^ 2) ((hK n).eNorm.pow_const 2)
    (fun z => M * √(Real.log n / n) ≤ infDist z (frontier S))
    (measurableSet_le measurable_const (continuous_infDist_pt _).measurable)
    (measurableSet_edgeDilation hS n δ) (measurableSet_edgeDilation hS n (-D))
    (measurableSet_edgeDilation hS n D) hBA hAC hPC

/-! ## The limit of the near part -/

/-- A sequence that is eventually within `e` of a convergent sequence, for every `e > 0`, has the
same (finite) limit. -/
theorem tendsto_of_eventually_close {X W : ℕ → ℝ≥0∞} {B : ℝ≥0∞} (hB : B ≠ ⊤)
    (hW : Tendsto W atTop (𝓝 B))
    (h : ∀ e : ℝ, 0 < e → ∃ N : ℕ, ∀ n ≥ N,
      X n ≤ W n + ENNReal.ofReal e ∧ W n ≤ X n + ENNReal.ofReal e) :
    Tendsto X atTop (𝓝 B) := by
  rw [ENNReal.tendsto_nhds hB]
  intro ε hε
  by_cases hεt : ε = ⊤
  · exact Eventually.of_forall fun n => by simp [hεt]
  have hε2 : ε / 2 ≠ 0 := (ENNReal.div_pos hε.ne' (by norm_num)).ne'
  have hε2t : ε / 2 ≠ ⊤ := ENNReal.div_ne_top hεt (by norm_num)
  obtain ⟨N, hN⟩ := h (ε / 2).toReal (ENNReal.toReal_pos hε2 hε2t)
  rw [ENNReal.tendsto_nhds hB] at hW
  filter_upwards [hW (ε / 2) (pos_iff_ne_zero.2 hε2), eventually_ge_atTop N] with n hn hnN
  rw [ENNReal.ofReal_toReal hε2t] at hN
  obtain ⟨h1, h2⟩ := hN n hnN
  obtain ⟨hn1, hn2⟩ := hn
  constructor
  · calc B - ε ≤ B - ε / 2 - ε / 2 := by
          rw [tsub_tsub, ENNReal.add_halves]
      _ ≤ W n - ε / 2 := tsub_le_tsub_right hn1 _
      _ ≤ X n := tsub_le_iff_right.2 h2
  · calc X n ≤ W n + ε / 2 := h1
      _ ≤ B + ε / 2 + ε / 2 := add_le_add hn2 le_rfl
      _ = B + ε := by rw [add_assoc, ENNReal.add_halves]

theorem lintegral_sqrt_qLap_ne_top (hS : EdgeGeometry Q S ν γ L) :
    ∫⁻ s in Ico 0 L, ENNReal.ofReal (√(qLap Q (γ s)) / 4) ≠ ⊤ := by
  obtain ⟨_, a₁, -, ha⟩ := hS.exists_qLap_bounds
  refine ne_top_of_le_ne_top (b := ∫⁻ _ in Ico 0 L, ENNReal.ofReal (√a₁ / 4)) ?_ ?_
  · rw [setLIntegral_const, Real.volume_Ico]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  · exact lintegral_mono fun s => ENNReal.ofReal_le_ofReal
      (div_le_div_of_nonneg_right (Real.sqrt_le_sqrt (ha s).2) (by norm_num))

/-- The leading term `W_n` of `n^{-1/2} edgeX`: the integral over `s` of
`(√ΔQ(γ s)/4) · edgeTriple(c(s) √(log n), ε_n, δ'_n)`. -/
theorem tendsto_edgeW (hS : EdgeGeometry Q S ν γ L) (hφ : IsBoundaryAngle φ γ L τ) {E : ℝ}
    (hE : 0 < E) {δ : ℕ → ℝ} {δ₀ : ℝ} (hδ : Tendsto δ atTop (𝓝 δ₀)) :
    Tendsto (fun n : ℕ => ∫⁻ s in Ico 0 L, ENNReal.ofReal (√(qLap Q (γ s)) / 4) *
        edgeTriple (√(qLap Q (γ s)) / deriv τ s * √(Real.log n)) (E * √(Real.log n))
          (δ n / √2)) atTop
      (𝓝 (ENNReal.ofReal (edgeLimit (δ₀ / √2)) *
        ∫⁻ s in Ico 0 L, ENNReal.ofReal (√(qLap Q (γ s)) / 4))) := by
  obtain ⟨a₀, a₁, ha₀, ha⟩ := hS.exists_qLap_bounds
  obtain ⟨m, Mτ, hm, hmM⟩ := hφ.exists_deriv_bounds
  have hMτ : 0 < Mτ := lt_of_lt_of_le hm ((hmM 0).1.trans (hmM 0).2)
  have ha₁ : 0 < a₁ := ha₀.trans_le ((ha 0).1.trans (ha 0).2)
  set Ia := ∫⁻ s in Ico 0 L, ENNReal.ofReal (√(qLap Q (γ s)) / 4)
  have hIa_top : Ia ≠ ⊤ := lintegral_sqrt_qLap_ne_top hS
  have hcm : ∀ s, √a₀ / Mτ ≤ √(qLap Q (γ s)) / deriv τ s ∧
      √(qLap Q (γ s)) / deriv τ s ≤ √a₁ / m := fun s => by
    have h1 : √a₀ ≤ √(qLap Q (γ s)) := Real.sqrt_le_sqrt (ha s).1
    have h2 : √(qLap Q (γ s)) ≤ √a₁ := Real.sqrt_le_sqrt (ha s).2
    exact ⟨div_le_div₀ (Real.sqrt_nonneg _) h1 (hφ.deriv_pos s) (hmM s).2,
      div_le_div₀ (Real.sqrt_nonneg _) h2 hm (hmM s).1⟩
  have hεt : Tendsto (fun n : ℕ => E * √(Real.log n)) atTop atTop :=
    (Real.tendsto_sqrt_atTop.comp (Real.tendsto_log_atTop.comp
      tendsto_natCast_atTop_atTop)).const_mul_atTop hE
  have hδ' : Tendsto (fun n => δ n / √2) atTop (𝓝 (δ₀ / √2)) := hδ.div_const _
  have hlo := tendsto_edgeTriple (c := √a₀ / Mτ) (by positivity) hεt hδ'
  have hhi := tendsto_edgeTriple (c := √a₁ / m) (by positivity) hεt hδ'
  have hlo' := ENNReal.Tendsto.mul_const hlo (Or.inr hIa_top)
  have hhi' := ENNReal.Tendsto.mul_const hhi (Or.inr hIa_top)
  have hmeas : Measurable fun s : ℝ => ENNReal.ofReal (√(qLap Q (γ s)) / 4) :=
    ENNReal.measurable_ofReal.comp ((Real.continuous_sqrt.comp hS.continuous_qLap).div_const
      4).measurable
  have key : ∀ r : ℝ≥0∞, ∫⁻ s in Ico 0 L, ENNReal.ofReal (√(qLap Q (γ s)) / 4) * r = r * Ia :=
    fun r => by rw [lintegral_mul_const _ hmeas, mul_comm]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlo' hhi' (fun n => ?_) (fun n => ?_)
  · rw [← key]
    exact lintegral_mono fun s => mul_le_mul_right (edgeTriple_mono
      (mul_le_mul_of_nonneg_right (hcm s).1 (Real.sqrt_nonneg _)) _) _
  · rw [← key]
    exact lintegral_mono fun s => mul_le_mul_right (edgeTriple_mono
      (mul_le_mul_of_nonneg_right (hcm s).2 (Real.sqrt_nonneg _)) _) _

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
  have hL := hS.length_pos
  obtain ⟨m, Mτ, hm, hmM⟩ := hφ.exists_deriv_bounds
  refine tendsto_of_eventually_close (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (lintegral_sqrt_qLap_ne_top hS)) (tendsto_edgeW hS hφ hE hδ) fun e he => ?_
  set D : ℝ := |δ₀ / √2| + 1
  set e₁ : ℝ := e / (2 * L) with he₁
  have he₁0 : 0 < e₁ := by positivity
  obtain ⟨n₁, h₁⟩ := lemma61 hS hφ h13 hE D he₁0
  obtain ⟨C, n₂, h₂⟩ := lemma63 hS hφ h14 E D
  have hδ' : Tendsto (fun n => δ n / √2) atTop (𝓝 (δ₀ / √2)) := hδ.div_const _
  have e3 : ∀ᶠ n : ℕ in atTop, √(Real.log n / n) / m < L / 2 := by
    filter_upwards [tendsto_sqrt_log_div.eventually_lt_const (by positivity :
      (0 : ℝ) < m * (L / 2))] with n hn
    rw [div_lt_iff₀ hm]; linarith
  have e4 : ∀ᶠ n : ℕ in atTop, |δ n / √2| ≤ D := by
    filter_upwards [(Metric.tendsto_nhds.1 hδ') 1 one_pos] with n hn
    rw [Real.dist_eq] at hn
    have := abs_sub_abs_le_abs_sub (δ n / √2) (δ₀ / √2)
    linarith
  have hlogt : Tendsto (fun n : ℕ => √(Real.log n)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have e5 : ∀ᶠ n : ℕ in atTop, C / √(Real.log n) ≤ e₁ :=
    ((tendsto_const_nhds.div_atTop hlogt).eventually (gt_mem_nhds he₁0)).mono fun n hn => hn.le
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((e3.and (e4.and e5)).and
    (eventually_ge_atTop (max n₁ (max n₂ 1))))
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨⟨h3, h4, h5⟩, h6⟩ := hN n hn
  have hn1 : n₁ ≤ n := (le_max_left _ _).trans h6
  have hn2 : n₂ ≤ n := ((le_max_left _ _).trans (le_max_right _ _)).trans h6
  have hn0 : 0 < n :=
    lt_of_lt_of_le one_pos (((le_max_right _ _).trans (le_max_right _ _)).trans h6)
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn0
  have hinv : (ENNReal.ofReal √n)⁻¹ ≠ ⊤ :=
    ENNReal.inv_ne_top.2 (by simpa using Real.sqrt_pos.2 hnR)
  have hX : (ENNReal.ofReal √n)⁻¹ * edgeX Q ν γ L K n (E * √(Real.log n)) (δ n / √2) =
      ∫⁻ s in Ico 0 L, ((ENNReal.ofReal √n)⁻¹ * edgeClose Q ν γ K τ n (E * √(Real.log n))
        (δ n / √2) (√(Real.log n / n)) s + (ENNReal.ofReal √n)⁻¹ *
          edgeFar Q ν γ L K τ n (E * √(Real.log n)) (δ n / √2) (√(Real.log n / n)) s) := by
    rw [edgeX_eq hS hφ hK hm (fun s => (hmM s).1) n h3, ← lintegral_const_mul' _ _ hinv]
    exact lintegral_congr fun s => mul_add _ _ _
  have hup : ∀ s, (ENNReal.ofReal √n)⁻¹ * edgeClose Q ν γ K τ n (E * √(Real.log n))
        (δ n / √2) (√(Real.log n / n)) s + (ENNReal.ofReal √n)⁻¹ *
          edgeFar Q ν γ L K τ n (E * √(Real.log n)) (δ n / √2) (√(Real.log n / n)) s ≤
      ENNReal.ofReal (√(qLap Q (γ s)) / 4) * edgeTriple (√(qLap Q (γ s)) / deriv τ s *
        √(Real.log n)) (E * √(Real.log n)) (δ n / √2) + ENNReal.ofReal (2 * e₁) := fun s => by
    have l1 := (h₁ n hn1 s (δ n / √2) h4).1
    have l2 := h₂ n hn2 s (δ n / √2) h4
    calc _ ≤ (ENNReal.ofReal (√(qLap Q (γ s)) / 4) * edgeTriple (√(qLap Q (γ s)) /
          deriv τ s * √(Real.log n)) (E * √(Real.log n)) (δ n / √2) + ENNReal.ofReal e₁) +
          ENNReal.ofReal (C / √(Real.log n)) := add_le_add l1 l2
      _ ≤ (ENNReal.ofReal (√(qLap Q (γ s)) / 4) * edgeTriple (√(qLap Q (γ s)) /
          deriv τ s * √(Real.log n)) (E * √(Real.log n)) (δ n / √2) + ENNReal.ofReal e₁) +
          ENNReal.ofReal e₁ := add_le_add le_rfl (ENNReal.ofReal_le_ofReal h5)
      _ = _ := by
          rw [add_assoc, ← ENNReal.ofReal_add he₁0.le he₁0.le]; congr 3; ring
  have hdown : ∀ s, ENNReal.ofReal (√(qLap Q (γ s)) / 4) * edgeTriple (√(qLap Q (γ s)) /
        deriv τ s * √(Real.log n)) (E * √(Real.log n)) (δ n / √2) ≤
      ((ENNReal.ofReal √n)⁻¹ * edgeClose Q ν γ K τ n (E * √(Real.log n))
        (δ n / √2) (√(Real.log n / n)) s + (ENNReal.ofReal √n)⁻¹ *
          edgeFar Q ν γ L K τ n (E * √(Real.log n)) (δ n / √2) (√(Real.log n / n)) s) +
        ENNReal.ofReal e₁ := fun s => by
    have l1 := (h₁ n hn1 s (δ n / √2) h4).2
    exact l1.trans (add_le_add le_self_add le_rfl)
  have hvol : ∀ c : ℝ, 0 ≤ c → ∫⁻ _ in Ico 0 L, ENNReal.ofReal c = ENNReal.ofReal (c * L) := by
    intro c hc
    rw [setLIntegral_const, Real.volume_Ico, sub_zero, ← ENNReal.ofReal_mul hc]
  constructor
  · rw [hX]
    calc _ ≤ ∫⁻ s in Ico 0 L, (ENNReal.ofReal (√(qLap Q (γ s)) / 4) * edgeTriple
          (√(qLap Q (γ s)) / deriv τ s * √(Real.log n)) (E * √(Real.log n)) (δ n / √2) +
            ENNReal.ofReal (2 * e₁)) := lintegral_mono hup
      _ = _ + ∫⁻ _ in Ico 0 L, ENNReal.ofReal (2 * e₁) := lintegral_add_right _ measurable_const
      _ = _ := by
          rw [hvol _ (by positivity)]; congr 2
          rw [he₁]; field_simp
  · rw [hX]
    calc _ ≤ ∫⁻ s in Ico 0 L, (((ENNReal.ofReal √n)⁻¹ * edgeClose Q ν γ K τ n (E * √(Real.log n))
          (δ n / √2) (√(Real.log n / n)) s + (ENNReal.ofReal √n)⁻¹ *
            edgeFar Q ν γ L K τ n (E * √(Real.log n)) (δ n / √2) (√(Real.log n / n)) s) +
              ENNReal.ofReal e₁) := lintegral_mono hdown
      _ = _ + ∫⁻ _ in Ico 0 L, ENNReal.ofReal e₁ := lintegral_add_right _ measurable_const
      _ ≤ _ := by
          rw [hvol _ he₁0.le]
          refine add_le_add le_rfl (ENNReal.ofReal_le_ofReal ?_)
          rw [he₁]; field_simp; linarith

/-- The constant of the proof of Theorem 1.2 (p. 33), from `edge_constant`. -/
theorem edgeLimit_div_sqrt_two (δ : ℝ) :
    1 / π ^ 2 * (1 / 4) * edgeLimit (δ / √2) = edgeProfile δ / (2 * π * √π) := by
  have h := edge_constant (δ / √2)
  rw [mul_div_cancel₀ δ (by positivity : (√2 : ℝ) ≠ 0)] at h
  rw [edgeLimit, mul_div_cancel₀ δ (by positivity : (√2 : ℝ) ≠ 0)]
  exact h

/-- `n^{-1/2}` times the near part of the variance. -/
theorem tendsto_edgeNear (hS : EdgeGeometry Q S ν γ L) (hφ : IsBoundaryAngle φ γ L τ)
    (hK : ∀ n, Measurable fun x : ℂ × ℂ => K n x.1 x.2) (h13 : EdgeKernelAsymptotics Q S ν φ K)
    (h14 : EdgeOffDiagonalBound Q S ν φ K) {E : ℝ} (hE : 0 < E) {δ : ℕ → ℝ} {δ₀ : ℝ}
    (hδ : Tendsto δ atTop (𝓝 δ₀)) :
    Tendsto (fun n : ℕ => (ENNReal.ofReal √n)⁻¹ *
        edgeNear K n (edgeDilation Q S ν n (δ n)) (edgeTube Q S ν n (√2 * (E * √(Real.log n)))))
      atTop (𝓝 ((ENNReal.ofReal π ^ 2)⁻¹ * (ENNReal.ofReal (edgeLimit (δ₀ / √2)) *
        ∫⁻ s in Ico 0 L, ENNReal.ofReal (√(qLap Q (γ s)) / 4)))) := by
  have hγ := hS.toIsEdgeParam
  obtain ⟨a₀, a₁, ha₀, ha⟩ := hS.exists_qLap_bounds
  have ha' : ∀ s, a₀ ≤ qLap Q (γ s) := fun s => (ha s).1
  obtain ⟨Kc, -, hKc, -⟩ := hγ.exists_deriv2_bound
  obtain ⟨r, hr⟩ := hγ.exists_isTubeRadius
  have hr0 := hr.1
  have hX := tendsto_edgeX hS hφ hK h13 h14 hE hδ
  have hπ2 : ENNReal.ofReal π ^ 2 ≠ 0 := pow_ne_zero _ (by simpa using Real.pi_pos)
  have hπ2t : ENNReal.ofReal π ^ 2 ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofReal_ne_top
  have hlogt : Tendsto (fun n : ℕ => √(Real.log n)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  -- `ε_n / √(n a₀) → 0`
  set g : ℕ → ℝ := fun n => E * √(Real.log n) / √(n * a₀) with hg
  have hgeq : ∀ n : ℕ, 0 < n → g n = E / √a₀ * √(Real.log n / n) := fun n hn => by
    have hnR : (0 : ℝ) < n := by exact_mod_cast hn
    have hlog : 0 ≤ Real.log n := Real.log_natCast_nonneg n
    rw [hg]; simp only
    rw [Real.sqrt_mul hnR.le, Real.sqrt_div hlog]
    have : 0 < √(n : ℝ) := Real.sqrt_pos.2 hnR
    field_simp
  have hg0 : Tendsto g atTop (𝓝 0) := by
    have := tendsto_sqrt_log_div.const_mul (E / √a₀)
    rw [mul_zero] at this
    refine this.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn using (hgeq n hn).symm
  set κ : ℕ → ℝ := fun n => Kc * g n
  have hκ0 : Tendsto κ atTop (𝓝 0) := by
    simpa using hg0.const_mul Kc
  have hlo : Tendsto (fun n => ENNReal.ofReal ((1 - κ n) ^ 2)) atTop (𝓝 1) := by
    have := ENNReal.tendsto_ofReal (((tendsto_const_nhds (x := (1 : ℝ))).sub hκ0).pow 2)
    simpa using this
  have hhi : Tendsto (fun n => ENNReal.ofReal ((1 + κ n) ^ 2)) atTop (𝓝 1) := by
    have := ENNReal.tendsto_ofReal (((tendsto_const_nhds (x := (1 : ℝ))).add hκ0).pow 2)
    simpa using this
  have hlo' := ENNReal.Tendsto.const_mul
    (ENNReal.Tendsto.mul hlo (Or.inl one_ne_zero) hX (Or.inr ENNReal.one_ne_top) |>.congr
      fun n => rfl) (Or.inr (ENNReal.inv_ne_top.2 hπ2))
  have hhi' := ENNReal.Tendsto.const_mul
    (ENNReal.Tendsto.mul hhi (Or.inl one_ne_zero) hX (Or.inr ENNReal.one_ne_top) |>.congr
      fun n => rfl) (Or.inr (ENNReal.inv_ne_top.2 hπ2))
  rw [one_mul] at hlo' hhi'
  have hsq2 : Tendsto (fun n : ℕ => 2 * (n : ℝ) * a₀) atTop atTop :=
    (tendsto_natCast_atTop_atTop.const_mul_atTop two_pos).atTop_mul_const ha₀
  have hg2 : Tendsto (fun n : ℕ => (|δ₀| + 1) / √(2 * (n : ℝ) * a₀)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp hsq2)
  have hεt : Tendsto (fun n : ℕ => E * √(Real.log n)) atTop atTop :=
    hlogt.const_mul_atTop hE
  have e1 : ∀ᶠ n : ℕ in atTop, g n < r := hg0.eventually (gt_mem_nhds hr0)
  have e2 : ∀ᶠ n : ℕ in atTop, κ n < 1 := hκ0.eventually (gt_mem_nhds one_pos)
  have e3 : ∀ᶠ n : ℕ in atTop, |δ n| < |δ₀| + 1 := by
    filter_upwards [(Metric.tendsto_nhds.1 hδ) 1 one_pos] with n hn
    rw [Real.dist_eq] at hn
    have := abs_sub_abs_le_abs_sub (δ n) δ₀
    linarith
  have e4 : ∀ᶠ n : ℕ in atTop, (|δ₀| + 1) / √2 < E * √(Real.log n) := hεt.eventually_gt_atTop _
  have e5 : ∀ᶠ n : ℕ in atTop, (|δ₀| + 1) / √(2 * (n : ℝ) * a₀) < r :=
    hg2.eventually (gt_mem_nhds hr0)
  obtain ⟨N, hN⟩ := eventually_atTop.1 (((e1.and e2).and (e3.and (e4.and e5))).and
    (eventually_ge_atTop 2))
  have hbn : ∀ n ≥ N, ENNReal.ofReal ((1 - κ n) ^ 2) *
        edgeX Q ν γ L K n (E * √(Real.log n)) (δ n / √2) ≤ ENNReal.ofReal π ^ 2 *
        edgeNear K n (edgeDilation Q S ν n (δ n)) (edgeTube Q S ν n (√2 * (E * √(Real.log n)))) ∧
      ENNReal.ofReal π ^ 2 *
        edgeNear K n (edgeDilation Q S ν n (δ n)) (edgeTube Q S ν n (√2 * (E * √(Real.log n)))) ≤
        ENNReal.ofReal ((1 + κ n) ^ 2) * edgeX Q ν γ L K n (E * √(Real.log n)) (δ n / √2) := by
    intro n hn
    obtain ⟨⟨⟨h1, h2⟩, h3, h4, h5⟩, h6⟩ := hN n hn
    have hn0 : 0 < n := by omega
    have hlog : 0 < Real.log n := Real.log_pos (by exact_mod_cast h6)
    have hε : 0 < E * √(Real.log n) := by positivity
    have h2' : (0 : ℝ) < √2 := by positivity
    have h7 : |δ n| / √2 < E * √(Real.log n) :=
      (div_lt_div_of_pos_right h3 h2').trans h4
    have h8 : |δ n| / √(2 * (n : ℝ) * a₀) ≤ r :=
      (div_le_div_of_nonneg_right h3.le (Real.sqrt_nonneg _)).trans h5.le
    exact edgeNear_bounds hS hK hr ha₀ ha' hKc hn0 hε h1.le h2.le h7 h8
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo' hhi' ?_ ?_
  · filter_upwards [eventually_ge_atTop N] with n hn
    have hb := (hbn n hn).1
    calc (ENNReal.ofReal π ^ 2)⁻¹ * (ENNReal.ofReal ((1 - κ n) ^ 2) * ((ENNReal.ofReal √n)⁻¹ *
          edgeX Q ν γ L K n (E * √(Real.log n)) (δ n / √2)))
        = (ENNReal.ofReal π ^ 2)⁻¹ * ((ENNReal.ofReal √n)⁻¹ *
          (ENNReal.ofReal ((1 - κ n) ^ 2) * edgeX Q ν γ L K n (E * √(Real.log n)) (δ n / √2))) :=
          by ring
      _ ≤ (ENNReal.ofReal π ^ 2)⁻¹ * ((ENNReal.ofReal √n)⁻¹ * (ENNReal.ofReal π ^ 2 *
          edgeNear K n (edgeDilation Q S ν n (δ n))
            (edgeTube Q S ν n (√2 * (E * √(Real.log n)))))) :=
          mul_le_mul_right (mul_le_mul_right hb _) _
      _ = ((ENNReal.ofReal π ^ 2)⁻¹ * ENNReal.ofReal π ^ 2) * ((ENNReal.ofReal √n)⁻¹ *
          edgeNear K n (edgeDilation Q S ν n (δ n))
            (edgeTube Q S ν n (√2 * (E * √(Real.log n))))) := by ring
      _ = _ := by rw [ENNReal.inv_mul_cancel hπ2 hπ2t, one_mul]
  · filter_upwards [eventually_ge_atTop N] with n hn
    have hb := (hbn n hn).2
    calc (ENNReal.ofReal √n)⁻¹ * edgeNear K n (edgeDilation Q S ν n (δ n))
          (edgeTube Q S ν n (√2 * (E * √(Real.log n))))
        = ((ENNReal.ofReal π ^ 2)⁻¹ * ENNReal.ofReal π ^ 2) * ((ENNReal.ofReal √n)⁻¹ *
          edgeNear K n (edgeDilation Q S ν n (δ n))
            (edgeTube Q S ν n (√2 * (E * √(Real.log n))))) := by
          rw [ENNReal.inv_mul_cancel hπ2 hπ2t, one_mul]
      _ = (ENNReal.ofReal π ^ 2)⁻¹ * ((ENNReal.ofReal √n)⁻¹ * (ENNReal.ofReal π ^ 2 *
          edgeNear K n (edgeDilation Q S ν n (δ n))
            (edgeTube Q S ν n (√2 * (E * √(Real.log n)))))) := by ring
      _ ≤ (ENNReal.ofReal π ^ 2)⁻¹ * ((ENNReal.ofReal √n)⁻¹ *
          (ENNReal.ofReal ((1 + κ n) ^ 2) * edgeX Q ν γ L K n (E * √(Real.log n)) (δ n / √2))) :=
          mul_le_mul_right (mul_le_mul_right hb _) _
      _ = _ := by ring

/-- The constant of Theorem 1.2 in `ℝ≥0∞`. -/
theorem edge_constant_enn (hS : EdgeGeometry Q S ν γ L) (δ₀ : ℝ) :
    (ENNReal.ofReal π ^ 2)⁻¹ * (ENNReal.ofReal (edgeLimit (δ₀ / √2)) *
        ∫⁻ s in Ico 0 L, ENNReal.ofReal (√(qLap Q (γ s)) / 4)) =
      ENNReal.ofReal (edgeProfile δ₀ / (2 * π * √π)) *
        ∫⁻ z in frontier S, ENNReal.ofReal √(qLap Q z) ∂μH[1] := by
  have hπ := Real.pi_pos
  rw [hS.toIsEdgeParam.lintegral_frontier]
  have h1 : ∀ s : ℝ, ENNReal.ofReal (√(qLap Q (γ s)) / 4) =
      ENNReal.ofReal (1 / 4) * ENNReal.ofReal √(qLap Q (γ s)) := fun s => by
    rw [← ENNReal.ofReal_mul (by norm_num)]; congr 1; ring
  simp_rw [h1]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have h2 : (ENNReal.ofReal π ^ 2)⁻¹ = ENNReal.ofReal (1 / π ^ 2) := by
    rw [← ENNReal.ofReal_pow hπ.le, ← ENNReal.ofReal_inv_of_pos (by positivity), one_div]
  have hc : ENNReal.ofReal (1 / π ^ 2) * (ENNReal.ofReal (edgeLimit (δ₀ / √2)) *
      ENNReal.ofReal (1 / 4)) = ENNReal.ofReal (edgeProfile δ₀ / (2 * π * √π)) := by
    rw [← ENNReal.ofReal_mul (edgeLimit_nonneg _), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [← edgeLimit_div_sqrt_two]; ring
  rw [h2, ← hc]
  ring

/-- **Theorem 1.2 (corrected) for an abstract kernel family**, sequential form. -/
theorem tendsto_kernelVariance_edgeDilation (hS : EdgeGeometry Q S ν γ L)
    (hφ : IsBoundaryAngle φ γ L τ) (hK : ∀ n, Measurable fun x : ℂ × ℂ => K n x.1 x.2)
    (h13 : EdgeKernelAsymptotics Q S ν φ K) (h14 : EdgeOffDiagonalBound Q S ν φ K)
    (hloc : EdgeLocalization Q S ν K) {δ : ℕ → ℝ} {δ₀ : ℝ} (hδ : Tendsto δ atTop (𝓝 δ₀)) :
    Tendsto (fun n : ℕ => (ENNReal.ofReal √n)⁻¹ *
        kernelVariance (K n) (edgeDilation Q S ν n (δ n))) atTop
      (𝓝 (ENNReal.ofReal (edgeProfile δ₀ / (2 * π * √π)) *
        ∫⁻ z in frontier S, ENNReal.ofReal √(qLap Q z) ∂μH[1])) := by
  obtain ⟨a₀, a₁, ha₀, ha⟩ := hS.exists_qLap_bounds
  have ha₁ : 0 < a₁ := ha₀.trans_le ((ha 0).1.trans (ha 0).2)
  have ha' : ∀ s, a₀ ≤ qLap Q (γ s) := fun s => (ha s).1
  have ha1' : ∀ s, qLap Q (γ s) ≤ a₁ := fun s => (ha s).2
  set D : ℝ := |δ₀| + 1 with hD
  obtain ⟨M₁, hM₁, h₁⟩ := hloc (-D)
  obtain ⟨M₂, -, h₂⟩ := hloc D
  set M := max M₁ M₂
  have hM0 : 0 < M := lt_max_of_lt_left hM₁
  set E : ℝ := M * √a₁ with hEdef
  have hE : 0 < E := by positivity
  have hNn := tendsto_edgeNear hS hφ hK h13 h14 hE hδ
  rw [edge_constant_enn hS] at hNn
  have hlogt : Tendsto (fun n : ℕ => √(Real.log n)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have hF := (h₁.add h₂)
  rw [add_zero] at hF
  have hup := hNn.add hF
  rw [add_zero] at hup
  have e1 : ∀ᶠ n : ℕ in atTop, |δ n| < D := by
    filter_upwards [(Metric.tendsto_nhds.1 hδ) 1 one_pos] with n hn
    rw [Real.dist_eq] at hn
    have := abs_sub_abs_le_abs_sub (δ n) δ₀
    rw [hD]; linarith
  have e2 : ∀ᶠ n : ℕ in atTop, D / √(2 * a₀) < M * √(Real.log n) :=
    (hlogt.const_mul_atTop hM0).eventually_gt_atTop _
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((e1.and e2).and (eventually_ge_atTop 1))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hNn hup ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with n _
    exact mul_le_mul_right (edgeNear_le_kernelVariance K n _ _) _
  · filter_upwards [eventually_ge_atTop N] with n hn
    obtain ⟨⟨h1, h2⟩, h3⟩ := hN n hn
    have hn0 : 0 < n := h3
    have hnR : (0 : ℝ) < n := by exact_mod_cast hn0
    have hlog : 0 ≤ Real.log n := Real.log_natCast_nonneg n
    have hid : √2 * (M * √(a₁ * Real.log n)) = √2 * (E * √(Real.log n)) := by
      rw [hEdef, Real.sqrt_mul ha₁.le]; ring
    have hV := kernelVariance_le_edgeNear_add hS hK ha1' hn0 M (δ n)
    rw [hid] at hV
    have hDn : D / √(2 * n * a₀) ≤ M * √(Real.log n / n) := by
      have hs : √(2 * n * a₀) = √(2 * a₀) * √n := by
        rw [show (2 : ℝ) * n * a₀ = 2 * a₀ * n by ring, Real.sqrt_mul (by positivity)]
      have h0 : 0 < √(2 * a₀) := Real.sqrt_pos.2 (by positivity)
      have h00 : 0 < √(n : ℝ) := Real.sqrt_pos.2 hnR
      rw [hs, Real.sqrt_div hlog, div_le_iff₀ (by positivity)]
      rw [div_lt_iff₀ h0] at h2
      calc D ≤ M * √(Real.log n) * √(2 * a₀) := h2.le
        _ = M * (√(Real.log n) / √n) * (√(2 * a₀) * √n) := by field_simp
    have hfar := edgeFarPart_le hS hK ha₀ ha' (M := M) (D := D) (δ := δ n) h1.le hn0 hDn
    have hfar1 : edgeFarPart Q S ν K M n (-D) ≤ edgeFarPart Q S ν K M₁ n (-D) :=
      edgeFarPart_antitone (le_max_left _ _) n _
    have hfar2 : edgeFarPart Q S ν K M n D ≤ edgeFarPart Q S ν K M₂ n D :=
      edgeFarPart_antitone (le_max_right _ _) n _
    calc (ENNReal.ofReal √n)⁻¹ * kernelVariance (K n) (edgeDilation Q S ν n (δ n))
        ≤ (ENNReal.ofReal √n)⁻¹ * (edgeNear K n (edgeDilation Q S ν n (δ n))
          (edgeTube Q S ν n (√2 * (E * √(Real.log n)))) +
            (edgeFarPart Q S ν K M₁ n (-D) + edgeFarPart Q S ν K M₂ n D)) :=
          mul_le_mul_right (hV.trans (add_le_add le_rfl
            (hfar.trans (add_le_add hfar1 hfar2)))) _
      _ = _ := by rw [mul_add, mul_add]
  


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
  classical
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  by_contra hcon
  have hfreq : ∃ᶠ n in atTop, ∃ x ∈ K, ε ≤ dist (f x) (F n x) :=
    (Filter.not_eventually.1 hcon).mono fun n hn => by simpa [not_lt] using hn
  obtain ⟨φ₁, hφ₁, hbad⟩ := Filter.extraction_of_frequently_atTop hfreq
  choose xs hxsK hxs using hbad
  obtain ⟨x₀, -, φ₂, hφ₂, hlim⟩ := hK.tendsto_subseq hxsK
  have hψm : StrictMono (φ₁ ∘ φ₂) := hφ₁.comp hφ₂
  set δ : ℕ → ℝ := fun n => if h : ∃ k, (φ₁ ∘ φ₂) k = n then xs (φ₂ h.choose) else x₀ with hδ
  have hδψ : ∀ k, δ ((φ₁ ∘ φ₂) k) = xs (φ₂ k) := fun k => by
    have h : ∃ j, (φ₁ ∘ φ₂) j = (φ₁ ∘ φ₂) k := ⟨k, rfl⟩
    simp only [hδ, h, dite_true]
    rw [hψm.injective h.choose_spec]
  have hδlim : Tendsto δ atTop (𝓝 x₀) := by
    rw [Metric.tendsto_atTop]
    intro ε' hε'
    obtain ⟨k₀, hk₀⟩ := Metric.tendsto_atTop.1 hlim ε' hε'
    refine ⟨(φ₁ ∘ φ₂) k₀, fun n hn => ?_⟩
    by_cases h : ∃ k, (φ₁ ∘ φ₂) k = n
    · simp only [hδ, h, dite_true]
      have h5 : (φ₁ ∘ φ₂) k₀ ≤ (φ₁ ∘ φ₂) h.choose := by rw [h.choose_spec]; exact hn
      have : k₀ ≤ h.choose := hψm.le_iff_le.1 h5
      exact hk₀ _ this
    · simp only [hδ, h, dite_false, dist_self]; exact hε'
  have h1 := (h δ x₀ hδlim).comp hψm.tendsto_atTop
  have h2 : Tendsto (fun k => F ((φ₁ ∘ φ₂) k) (xs (φ₂ k))) atTop (𝓝 (f x₀)) := by
    refine h1.congr fun k => ?_
    change F ((φ₁ ∘ φ₂) k) (δ ((φ₁ ∘ φ₂) k)) = F ((φ₁ ∘ φ₂) k) (xs (φ₂ k))
    rw [hδψ]
  have h3 : Tendsto (fun k => f (xs (φ₂ k))) atTop (𝓝 (f x₀)) := (hf.tendsto x₀).comp hlim
  have h4 := h3.dist h2
  rw [dist_self] at h4
  have := ge_of_tendsto' h4 fun k => hxs (φ₂ k)
  linarith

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
