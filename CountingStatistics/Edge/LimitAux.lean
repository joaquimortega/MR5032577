/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import CountingStatistics.Edge.Indicator
import CountingStatistics.Edge.MassOne
import CountingStatistics.EdgeTheorem
import CountingStatistics.Gaussian
import TauCeti.MeasureTheory.Measure.Lebesgue.Complex

/-!
# The inner integral of the variance at a boundary point

`blueprint/M19_EdgeKernel.md`, §8.4; `reviews/rv20_edge_B.md`, §2, S1. If the rescaled kernels
converge pointwise, then so do the inner integrals `J_n(z) = ∫_{A_nᶜ} |K_n(z, w)|² dA(w)` at the
points `z = z₀ + ν(z₀) ξ / √(n ΔQ(z₀))` (`CS.Edge.tendsto_edgeJ`). No bound on the kernel is used:
the total mass `K_n(z, z)` converges to the mass of the limit, so Scheffé's lemma applies.
-/

open MeasureTheory Metric Set Filter Complex Polynomial
open scoped ENNReal NNReal Topology Real ComplexConjugate

namespace CS
namespace Edge

/-! ## Scheffé's lemma on moving sets -/

section Scheffe

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {X : ℕ → α → ℝ≥0∞} {Y : α → ℝ≥0∞}
  {B : ℕ → Set α} {E : Set α}

/-- Fatou's lemma on moving sets. -/
theorem setLIntegral_le_liminf (hX : ∀ n, Measurable (X n)) (hB : ∀ n, MeasurableSet (B n))
    (hE : MeasurableSet E) (hlim : ∀ᵐ x ∂μ, Tendsto (fun n => X n x) atTop (𝓝 (Y x)))
    (hBE : ∀ᵐ x ∂μ, ∀ᶠ n in atTop, (x ∈ B n ↔ x ∈ E)) :
    ∫⁻ x in E, Y x ∂μ ≤ liminf (fun n => ∫⁻ x in B n, X n x ∂μ) atTop := by
  have h := lintegral_liminf_le (μ := μ) (u := atTop) fun n => (hX n).indicator (hB n)
  simp only [lintegral_indicator (hB _)] at h
  refine le_trans (le_of_eq ?_) h
  rw [← lintegral_indicator hE]
  refine lintegral_congr_ae ?_
  filter_upwards [hlim, hBE] with x hx hxE
  refine (Tendsto.liminf_eq ?_).symm
  by_cases hxe : x ∈ E
  · rw [indicator_of_mem hxe]
    refine hx.congr' (hxE.mono fun n hn => ?_)
    exact (indicator_of_mem (hn.2 hxe) _).symm
  · rw [indicator_of_notMem hxe]
    refine tendsto_const_nhds.congr' (hxE.mono fun n hn => ?_)
    exact (indicator_of_notMem (mt hn.1 hxe) _).symm

/-- If `a ≤ liminf a_n`, `b ≤ liminf b_n` and `a_n + b_n → a + b < ∞`, then `a_n → a`. -/
theorem tendsto_of_add_tendsto {u v : ℕ → ℝ≥0∞} {a b : ℝ≥0∞} (hu : a ≤ liminf u atTop)
    (hv : b ≤ liminf v atTop) (huv : Tendsto (fun n => u n + v n) atTop (𝓝 (a + b)))
    (hb : b ≠ ⊤) : Tendsto u atTop (𝓝 a) := by
  refine tendsto_order.2 ⟨fun c hc => eventually_lt_of_lt_liminf (hc.trans_le hu), fun c hc => ?_⟩
  rcases eq_or_ne b 0 with rfl | hb0
  · rw [add_zero] at huv
    exact (huv.eventually_lt_const hc).mono fun n hn => (le_self_add).trans_lt hn
  have h1 : a + b < c + b := ENNReal.add_lt_add_right hb hc
  have h2 : Tendsto (fun x => c + x) (𝓝[<] b) (𝓝 (c + b)) :=
    ((continuous_const.add continuous_id).tendsto b).mono_left nhdsWithin_le_nhds
  have : (𝓝[<] b).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, pos_iff_ne_zero.2 hb0⟩
  obtain ⟨b', hb', hbb⟩ := ((h2.eventually_const_lt h1).and self_mem_nhdsWithin).exists
  filter_upwards [huv.eventually_lt_const hb',
    eventually_lt_of_lt_liminf (lt_of_lt_of_le hbb hv)] with n h3 h4
  by_contra hcn
  exact absurd (add_le_add (not_lt.1 hcn) h4.le) (not_le.2 h3)

/-- **Scheffé's lemma on moving sets**: if `X_n → Y` a.e., `∫ X_n → ∫ Y < ∞` and the indicators
of `B_n` converge a.e. to that of `E`, then `∫_{B_n} X_n → ∫_E Y`. -/
theorem tendsto_setLIntegral_of_tendsto_lintegral (hX : ∀ n, Measurable (X n))
    (hB : ∀ n, MeasurableSet (B n)) (hE : MeasurableSet E)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun n => X n x) atTop (𝓝 (Y x)))
    (hBE : ∀ᵐ x ∂μ, ∀ᶠ n in atTop, (x ∈ B n ↔ x ∈ E))
    (hint : Tendsto (fun n => ∫⁻ x, X n x ∂μ) atTop (𝓝 (∫⁻ x, Y x ∂μ)))
    (hfin : ∫⁻ x, Y x ∂μ ≠ ⊤) :
    Tendsto (fun n => ∫⁻ x in B n, X n x ∂μ) atTop (𝓝 (∫⁻ x in E, Y x ∂μ)) := by
  refine tendsto_of_add_tendsto (v := fun n => ∫⁻ x in (B n)ᶜ, X n x ∂μ)
    (b := ∫⁻ x in Eᶜ, Y x ∂μ) (setLIntegral_le_liminf hX hB hE hlim hBE)
    (setLIntegral_le_liminf hX (fun n => (hB n).compl) hE.compl hlim ?_) ?_ ?_
  · filter_upwards [hBE] with x hx
    exact hx.mono fun n hn => not_congr hn
  · rw [lintegral_add_compl _ hE]
    exact hint.congr fun n => (lintegral_add_compl _ (hB n)).symm
  · exact ne_top_of_le_ne_top hfin (setLIntegral_le_lintegral _ _)

end Scheffe

/-! ## The affine coordinate at a boundary point -/

/-- The change of variables `w = z₀ + u (η / √m)`, `|u| = 1`. -/
theorem lintegral_affine_dA (z₀ : ℂ) {u : ℂ} (hu : ‖u‖ = 1) {m : ℝ} (hm : 0 < m)
    {f : ℂ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ η, f (z₀ + u * (η / (√m : ℂ))) ∂dA = ENNReal.ofReal m * ∫⁻ w, f w ∂dA := by
  have hr : 0 < √m := Real.sqrt_pos.2 hm
  have h1 : ∫⁻ η : ℂ, f (z₀ + u * (η / (√m : ℂ))) =
      ENNReal.ofReal m * ∫⁻ w : ℂ, f (z₀ + u * w) := by
    have hg : Measurable fun w : ℂ => f (z₀ + u * w) := hf.comp (by fun_prop)
    have h2 := lintegral_map (μ := volume) hg (measurable_const_smul (α := ℂ) ((√m)⁻¹))
    rw [Measure.map_addHaar_smul volume (inv_ne_zero hr.ne'), lintegral_smul_measure] at h2
    have h3 : |((√m)⁻¹ ^ Module.finrank ℝ ℂ)⁻¹| = m := by
      rw [finrank_real_complex, ← inv_pow, inv_inv, Real.sq_sqrt hm.le, abs_of_pos hm]
    rw [h3, smul_eq_mul] at h2
    rw [h2]
    refine lintegral_congr fun η => ?_
    rw [real_smul, ofReal_inv, div_eq_inv_mul]
  rw [lintegral_dA, lintegral_dA, h1,
    lintegral_comp_mul_left_of_norm_eq_one hu (fun w => f (z₀ + w)),
    lintegral_add_left_eq_self f z₀]
  ring

/-- Vertical lines are null for `dA`. -/
theorem ae_re_ne (a : ℝ) : ∀ᵐ η : ℂ ∂dA, η.re ≠ a := by
  rw [ae_dA, ae_iff]
  simpa only [ne_eq, not_not] using Complex.volume_setOf_re_eq a

variable {Q : ℂ → ℝ} {S : Set ℂ} {ν : ℂ → ℂ} {γ : ℝ → ℂ} {L : ℝ}

/-- The inner integral `J(z) = ∫_{Aᶜ} |K(z, w)|² dA(w)` of the variance. -/
noncomputable def edgeJ (K : ℂ → ℂ → ℂ) (A : Set ℂ) (z : ℂ) : ℝ≥0∞ :=
  ∫⁻ w in Aᶜ, ‖K z w‖ₑ ^ 2 ∂dA

/-- For real `ξ` the complex coordinate gives `edgePoint`. -/
theorem edgePointC_ofReal (n : ℕ) (z₀ : ℂ) (ξ : ℝ) :
    edgePointC Q ν n z₀ ξ = edgePoint Q ν n z₀ ξ := by
  rw [edgePointC, edgePoint, ofReal_div]

/-- The integral of `|K(z, ·)|²` over `E` in the affine coordinate at `z₀`. -/
theorem lintegral_preimage_edgePointC {n : ℕ} (hn : 0 < n) {z₀ : ℂ} (hu : ‖ν z₀‖ = 1)
    (hq : 0 < qLap Q z₀) {g : ℂ → ℂ} (hg : Measurable g) {E : Set ℂ} (hE : MeasurableSet E) :
    ∫⁻ η in edgePointC Q ν n z₀ ⁻¹' E,
        ENNReal.ofReal ((‖g (edgePointC Q ν n z₀ η)‖ / (n * qLap Q z₀)) ^ 2) ∂dA =
      ENNReal.ofReal (1 / (n * qLap Q z₀)) * ∫⁻ w in E, ‖g w‖ₑ ^ 2 ∂dA := by
  have hm : 0 < n * qLap Q z₀ := by positivity
  have hc : Measurable (edgePointC Q ν n z₀) := by unfold edgePointC; fun_prop
  have hf : Measurable (E.indicator fun w => ‖g w‖ₑ ^ 2) := (hg.eNorm.pow_const 2).indicator hE
  have h1 := lintegral_affine_dA z₀ hu hm hf
  rw [lintegral_indicator hE] at h1
  have h2 : ENNReal.ofReal (1 / (n * qLap Q z₀)) =
      ENNReal.ofReal ((1 / (n * qLap Q z₀)) ^ 2) * ENNReal.ofReal (n * qLap Q z₀) := by
    rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; field_simp
  rw [h2, mul_assoc, ← h1, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_indicator (hc hE)]
  refine lintegral_congr fun η => ?_
  change _ = _ * E.indicator _ (edgePointC Q ν n z₀ η)
  by_cases hη : edgePointC Q ν n z₀ η ∈ E
  · rw [indicator_of_mem hη, indicator_of_mem (show η ∈ edgePointC Q ν n z₀ ⁻¹' E from hη),
      ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1; ring
  · rw [indicator_of_notMem hη,
      indicator_of_notMem (show η ∉ edgePointC Q ν n z₀ ⁻¹' E from hη), mul_zero]

/-- **The inner limit** (M19, 8.4): at `z = z₀ + ν(z₀) ξ / √(n ΔQ(z₀))`, `z₀ = γ s`,
`J_n(z) / (n ΔQ(z₀)) → ∫_{Re η > δ₀/√2} G(ξ, η)² dA(η)`. -/
theorem tendsto_edgeJ (hQ : Continuous Q) (hS : EdgeGeometry Q S ν γ L) {p : ℕ → ℕ → ℂ[X]}
    (hp : ∀ n, IsOrthonormalPolys Q n (p n)) (s ξ : ℝ)
    (hL : ∀ η : ℂ, Tendsto (fun n : ℕ => ‖corrKernel Q n (p n) (edgePointC Q ν n (γ s) ξ)
      (edgePointC Q ν n (γ s) η)‖ / (n * qLap Q (γ s))) atTop (𝓝 (edgeKer ξ η)))
    {δ : ℕ → ℝ} {δ₀ : ℝ} (hδ : Tendsto δ atTop (𝓝 δ₀)) :
    Tendsto (fun n : ℕ => ENNReal.ofReal (1 / (n * qLap Q (γ s))) *
        edgeJ (corrKernel Q n (p n)) (edgeDilation Q S ν n (δ n)) (edgePoint Q ν n (γ s) ξ))
      atTop (𝓝 (∫⁻ η in re ⁻¹' Ioi (δ₀ / √2), edgeSq ξ η ∂dA)) := by
  have hz₀ : γ s ∈ frontier S := hS.range_eq ▸ mem_range_self s
  have hq := hS.qLap_pos _ hz₀
  have hu := hS.toIsEdgeParam.norm_normal s
  have hKm : ∀ n z, Measurable (corrKernel Q n (p n) z) := fun n z =>
    ((continuous_corrKernel hQ n (p n)).comp (continuous_const.prodMk continuous_id)).measurable
  have hc : ∀ n, Measurable (edgePointC Q ν n (γ s)) := fun n => by unfold edgePointC; fun_prop
  have hA := fun n => (measurableSet_edgeDilation hS n (δ n)).compl
  have key := tendsto_setLIntegral_of_tendsto_lintegral (μ := dA) (Y := edgeSq ξ)
    (E := re ⁻¹' Ioi (δ₀ / √2))
    (X := fun n η => ENNReal.ofReal ((‖corrKernel Q n (p n) (edgePointC Q ν n (γ s) ξ)
      (edgePointC Q ν n (γ s) η)‖ / (n * qLap Q (γ s))) ^ 2))
    (B := fun n => edgePointC Q ν n (γ s) ⁻¹' (edgeDilation Q S ν n (δ n))ᶜ)
    (fun n => ENNReal.measurable_ofReal.comp
      ((((hKm n _).comp (hc n)).norm.div_const _).pow_const 2))
    (fun n => hc n (hA n)) (measurable_re measurableSet_Ioi)
    (Eventually.of_forall fun η =>
      (ENNReal.continuous_ofReal.tendsto _).comp ((hL η).pow 2)) ?_ ?_ ?_
  · refine key.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [lintegral_preimage_edgePointC hn hu hq (hKm n _) (hA n), edgePointC_ofReal]
    rfl
  · filter_upwards [ae_re_ne (δ₀ / √2)] with η hη
    filter_upwards [eventually_edgePointC_mem_edgeDilation_iff hS hδ s hη] with n hn
    exact (not_congr hn).trans (by rw [not_lt, le_iff_lt_or_eq, or_iff_left hη.symm]; rfl)
  · rw [lintegral_edgeSq]
    refine ((ENNReal.continuous_ofReal.tendsto _).comp (hL ξ)).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have h1 := lintegral_preimage_edgePointC hn hu hq
      (hKm n (edgePointC Q ν n (γ s) ξ)) MeasurableSet.univ
    rw [preimage_univ, Measure.restrict_univ] at h1
    rw [h1]
    have h2 : ∀ w, ‖corrKernel Q n (p n) (edgePointC Q ν n (γ s) ξ) w‖ₑ =
        ‖corrKernel Q n (p n) w (edgePointC Q ν n (γ s) ξ)‖ₑ := fun w => by
      rw [← ofReal_norm, ← ofReal_norm, norm_corrKernel_swap]
    simp_rw [h2]
    rw [lintegral_sq_enorm_corrKernel (hp n), ← ofReal_norm, Function.comp_apply,
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1; ring
  · rw [lintegral_edgeSq]; exact ENNReal.ofReal_ne_top

end Edge
end CS
