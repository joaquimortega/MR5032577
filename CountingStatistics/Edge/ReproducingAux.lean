/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import CountingStatistics.BulkKernel.FirstOrder
import CountingStatistics.BulkKernel.Minorant
import CountingStatistics.Edge.ChartBasic
import CountingStatistics.Edge.Density
import CountingStatistics.Edge.PolyDbar
import CountingStatistics.Edge.StripAux

/-!
# Polynomials close to the functions `χ F_k`

Blueprint: `blueprint/M19_EdgeKernel.md`, 6.2; reviews `reviews/rv20_edge_B.md` (R1, R3) and
`reviews/rv21_M19_B.md`. The function `χ F_k`, transported to the plane by the inverse `φ` of the
exterior chart, is holomorphic off a compact subset `L` of the interior of the droplet, where
`|F_k|² e^{-nQ}` is `O(n⁻⁴)` (it is exponentially small). Hörmander's estimate gives a polynomial of
degree `< n` at distance `O(n⁻²)` of it in `L²(e^{-nQ})`.

* `CS.IsExteriorChart.exists_cutoff`: the cutoff `χ(log |φ|)` in the plane.
* `CS.Edge.IsEdgeModel.exists_norm_sq_edgeF_le_inv_pow`: the bound of `F_k` on `L`.
* `CS.Edge.IsEdgeModel.exists_polynomial_edgeF`: the polynomials.
-/

open MeasureTheory Metric Set Filter Complex Polynomial AnalysisToolkit Bornology
open scoped Topology ComplexConjugate Real ENNReal

namespace CS

variable {Q : ℂ → ℝ} {S : Set ℂ} {ν ψ Qh Eh Gh : ℂ → ℂ} {ρ₀ R v₁ c₀ C a₀ a₂ : ℝ} {a : ℝ → ℝ}

/-- A closed annulus is compact. -/
theorem isCompact_norm_mem_Icc (r s : ℝ) : IsCompact {ζ : ℂ | r ≤ ‖ζ‖ ∧ ‖ζ‖ ≤ s} := by
  have : {ζ : ℂ | r ≤ ‖ζ‖ ∧ ‖ζ‖ ≤ s} = closedBall 0 s ∩ {ζ | r ≤ ‖ζ‖} := by
    ext ζ; simp [and_comm]
  rw [this]
  exact (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const continuous_norm)

/-- `|ζ|² ≤ C (1 + |ψ ζ|²)`. -/
theorem IsExteriorChart.exists_norm_sq_le (h : IsExteriorChart S ν ψ ρ₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ ζ : ℂ, ‖ζ‖ ^ 2 ≤ C * (1 + ‖ψ ζ‖ ^ 2) := by
  obtain ⟨c, hc, ht⟩ := h.tendsto_div
  have hc0 : 0 < ‖c‖ := norm_pos_iff.2 hc
  have he : ∀ᶠ ζ in cobounded ℂ, ‖c‖ / 2 < ‖ψ ζ / ζ‖ :=
    ht.norm.eventually_const_lt (half_lt_self hc0)
  obtain ⟨R, -, hR⟩ := hasBasis_cobounded_norm.eventually_iff.1 he
  have h1 : 0 < (2 / ‖c‖) ^ 2 := by positivity
  refine ⟨R ^ 2 + (2 / ‖c‖) ^ 2, by positivity, fun ζ => ?_⟩
  have h3 : 0 ≤ R ^ 2 * ‖ψ ζ‖ ^ 2 := by positivity
  by_cases hζR : ‖ζ‖ ≤ R
  · have h4 : ‖ζ‖ ^ 2 ≤ R ^ 2 := by gcongr
    have h5 : 0 ≤ (2 / ‖c‖) ^ 2 * ‖ψ ζ‖ ^ 2 := by positivity
    linarith
  · have h4 : ‖c‖ / 2 < ‖ψ ζ / ζ‖ := hR (show R ≤ ‖ζ‖ from (not_le.1 hζR).le)
    have hζ : ζ ≠ 0 := fun h0 => by
      rw [h0, div_zero, norm_zero] at h4; linarith
    have hζ0 := norm_pos_iff.2 hζ
    rw [norm_div, lt_div_iff₀ hζ0] at h4
    have h5 : ‖ζ‖ ≤ 2 / ‖c‖ * ‖ψ ζ‖ := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hc0]; linarith
    have h6 : ‖ζ‖ ^ 2 ≤ (2 / ‖c‖) ^ 2 * ‖ψ ζ‖ ^ 2 := by
      rw [← mul_pow]; gcongr
    have h7 : 0 ≤ R ^ 2 := by positivity
    linarith

/-- The outer region is open. -/
theorem IsExteriorChart.isOpen_outer (h : IsExteriorChart S ν ψ ρ₀)
    (hv₁ : ρ₀ < Real.exp (-v₁)) : IsOpen (Edge.outer ψ v₁) :=
  h.isOpen_image (isOpen_lt continuous_const continuous_norm) fun _ hζ => hv₁.trans hζ

/-- **The cutoff `χ(log |φ z|)` in the plane**, where `φ` is the inverse of the chart. -/
theorem IsExteriorChart.exists_cutoff (h : IsExteriorChart S ν ψ ρ₀) {φ : ℂ → ℂ}
    (hφ : ∀ ζ, ρ₀ < ‖ζ‖ → φ (ψ ζ) = ζ ∧ DifferentiableAt ℂ φ (ψ ζ))
    (hv₁ : ρ₀ < Real.exp (-v₁)) {χ : ℝ → ℝ} {v₂ v₃ : ℝ} (hχ : Edge.IsStripCutoff χ v₁ v₂ v₃)
    (hχs : ContDiff ℝ (⊤ : ℕ∞) χ) :
    ∃ τ : ℂ → ℂ, ContDiff ℝ 1 τ ∧ tsupport τ ⊆ ψ '' {ζ | Real.exp (-v₃) ≤ ‖ζ‖} ∧
      (∀ ζ, Real.exp (-v₁) < ‖ζ‖ → τ (ψ ζ) = (χ (Real.log ‖ζ‖) : ℂ)) ∧
      ∀ z ∉ ψ '' {ζ | Real.exp (-v₃) ≤ ‖ζ‖ ∧ ‖ζ‖ ≤ Real.exp (-v₂)}, dbar τ z = 0 := by
  classical
  have hv₃₁ := hχ.v₃_lt
  have hv₂₃ := hχ.v₂_lt
  have hρ : ∀ ζ : ℂ, Real.exp (-v₁) < ‖ζ‖ → ρ₀ < ‖ζ‖ := fun ζ hζ => hv₁.trans hζ
  have h13 : Real.exp (-v₁) < Real.exp (-v₃) := Real.exp_lt_exp.2 (by linarith)
  have h12 : Real.exp (-v₁) < Real.exp (-v₂) := Real.exp_lt_exp.2 (by linarith)
  have hop := h.isOpen_outer hv₁
  have hcl := h.isClosed_image_le_norm (hv₁.trans h13)
  have hTV : ψ '' {ζ : ℂ | Real.exp (-v₃) ≤ ‖ζ‖} ⊆ Edge.outer ψ v₁ :=
    image_mono fun ζ (hζ : Real.exp (-v₃) ≤ ‖ζ‖) => h13.trans_le hζ
  set τ : ℂ → ℂ := fun z => if z ∈ Edge.outer ψ v₁ then (χ (Real.log ‖φ z‖) : ℂ) else 0 with hτ
  have hτ1 : ∀ ζ, Real.exp (-v₁) < ‖ζ‖ → τ (ψ ζ) = (χ (Real.log ‖ζ‖) : ℂ) := fun ζ hζ => by
    have : ψ ζ ∈ Edge.outer ψ v₁ := ⟨ζ, hζ, rfl⟩
    simp only [hτ, ite_eq_left this, (hφ ζ (hρ ζ hζ)).1]
  have hsupp : tsupport τ ⊆ ψ '' {ζ | Real.exp (-v₃) ≤ ‖ζ‖} := by
    refine closure_minimal (fun z hz => ?_) hcl
    by_contra hzT
    refine hz ?_
    by_cases hzV : z ∈ Edge.outer ψ v₁
    · obtain ⟨ζ, hζ, rfl⟩ := hzV
      have h1 : ‖ζ‖ < Real.exp (-v₃) := not_le.1 fun hc => hzT ⟨ζ, hc, rfl⟩
      rw [hτ1 ζ hζ, hχ.eq_zero, ofReal_zero]
      exact (Real.log_le_iff_le_exp ((Real.exp_pos _).trans hζ)).2 h1.le
    · simp only [hτ, ite_eq_right hzV]
  refine ⟨τ, ?_, hsupp, hτ1, fun z hz => ?_⟩
  · refine ContDiffOn.contDiff_of_tsupport_subset ?_ hop (hsupp.trans hTV)
    have h1 : DifferentiableOn ℂ φ (Edge.outer ψ v₁) := by
      rintro _ ⟨ζ, hζ, rfl⟩
      exact (hφ ζ (hρ ζ hζ)).2.differentiableWithinAt
    have h2 : ContDiffOn ℝ 1 φ (Edge.outer ψ v₁) := (h1.contDiffOn hop).restrict_scalars ℝ
    have h3 : ∀ z ∈ Edge.outer ψ v₁, φ z ≠ 0 := by
      rintro _ ⟨ζ, hζ, rfl⟩
      rw [(hφ ζ (hρ ζ hζ)).1]
      exact norm_pos_iff.1 ((Real.exp_pos _).trans hζ)
    have h4 : ContDiffOn ℝ 1 (fun z => Real.log ‖φ z‖) (Edge.outer ψ v₁) :=
      (h2.norm ℝ h3).log fun z hz => (norm_pos_iff.2 (h3 z hz)).ne'
    have h5 : ContDiff ℝ 1 χ := hχs.of_le (by exact_mod_cast le_top)
    exact (ofRealCLM.contDiff.comp_contDiffOn (h5.comp_contDiffOn h4)).congr fun z hz => by
      simp only [hτ, ite_eq_left hz, Function.comp_apply, ofRealCLM_apply]
  · by_cases hzs : z ∈ tsupport τ
    · obtain ⟨ζ, hζ, rfl⟩ := hsupp hzs
      have h1 : Real.exp (-v₂) < ‖ζ‖ := not_le.1 fun hc => hz ⟨ζ, ⟨hζ, hc⟩, rfl⟩
      have h2 : τ =ᶠ[𝓝 (ψ ζ)] fun _ => 1 := by
        filter_upwards [(h.isOpen_outer (hv₁.trans h12)).mem_nhds
          (show ψ ζ ∈ Edge.outer ψ v₂ from ⟨ζ, h1, rfl⟩)]
        rintro _ ⟨ω, hω, rfl⟩
        rw [hτ1 ω (h12.trans hω), hχ.eq_one, ofReal_one]
        exact ((Real.lt_log_iff_exp_lt ((Real.exp_pos _).trans hω)).2 hω).le
      rw [dbar_congr h2, dbar_const]
    · exact dbar_eq_zero_of_notMem_tsupport hzs

/-- A function of growth `O(|z|^{n-1})` satisfies the hypothesis of
`CS.exists_polynomial_dbar_of_growth`. -/
theorem lintegral_lt_top_of_growth {g : ℂ → ℂ} {n : ℕ} (hn : 1 ≤ n) {A : ℝ}
    (hg : ∀ z, ‖g z‖ ^ 2 ≤ A * (1 + ‖z‖ ^ 2) ^ (n - 1)) :
    ∫⁻ z, ENNReal.ofReal (‖g z‖ ^ 2 *
      Real.exp (-((n + 1 / 2) * Real.log (1 + ‖z‖ ^ 2)))) < ∞ := by
  have h3 : (Module.finrank ℝ ℂ : ℝ) < 3 := by
    rw [Complex.finrank_real_complex]; norm_num
  have hi : Integrable (fun z : ℂ => A * (1 + ‖z‖ ^ 2) ^ (-(3 : ℝ) / 2)) :=
    (integrable_rpow_neg_one_add_norm_sq (μ := volume) h3).const_mul A
  refine (lintegral_mono fun z => ENNReal.ofReal_le_ofReal ?_).trans_lt hi.lintegral_lt_top
  have ht : 0 < 1 + ‖z‖ ^ 2 := by positivity
  have e : Real.exp (-((n + 1 / 2) * Real.log (1 + ‖z‖ ^ 2))) =
      (1 + ‖z‖ ^ 2) ^ (-((n : ℝ) + 1 / 2)) := by
    rw [Real.rpow_def_of_pos ht]; congr 1; ring
  calc _ ≤ A * (1 + ‖z‖ ^ 2) ^ (n - 1) *
        Real.exp (-((n + 1 / 2) * Real.log (1 + ‖z‖ ^ 2))) := by gcongr; exact hg z
    _ = A * (1 + ‖z‖ ^ 2) ^ (-(3 : ℝ) / 2) := by
        rw [e, ← Real.rpow_natCast, mul_assoc, ← Real.rpow_add ht, Nat.cast_sub hn]
        congr 2; push_cast; ring

namespace Edge

/-- The density is `O(n⁻⁴)` for `v₂ ≤ |v| ≤ v₃`, uniformly for `k ≤ M √n`. -/
theorem IsStripData.exists_stripW_le_inv_pow {D L G : ℝ → ℝ → ℝ}
    (h : IsStripData D L G a v₁ c₀ C a₀ a₂) (M : ℝ) {v₂ v₃ : ℝ} (hv₂ : 0 < v₂)
    (hv₂₃ : v₂ ≤ v₃) (hM : 0 ≤ M) :
    ∃ K : ℝ, 0 < K ∧ ∀ n : ℕ, 1 ≤ n → ∀ k : ℕ, (k : ℝ) ≤ M * √n → ∀ v θ, -v₁ ≤ v →
      v₂ ≤ |v| → |v| ≤ v₃ → stripW D L G n k v θ ≤ K / n ^ 4 := by
  have hc₀ := h.c₀_pos
  have hv₃ : 0 < v₃ := hv₂.trans_le hv₂₃
  set β := c₀ * (v₂ ^ 2 / (1 + v₃)) with hβ
  have hβ0 : 0 < β := by positivity
  set A := 2 * M ^ 2 * v₃ ^ 2 / β + 2 * v₃ + C * (1 + M ^ 2) with hA
  refine ⟨Real.exp A * (120 / (β / 2) ^ 5), by positivity, fun n hn k hk v θ hv h2 h3 => ?_⟩
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hs2 : √(n : ℝ) ^ 2 = n := Real.sq_sqrt hn0.le
  have hsn : √(n : ℝ) ≤ n := Real.sqrt_le_iff.2 ⟨hn0.le, by nlinarith⟩
  have e1 : β * n ≤ c₀ * n * (v ^ 2 / (1 + |v|)) := by
    have : v₂ ^ 2 / (1 + v₃) ≤ v ^ 2 / (1 + |v|) := by rw [← sq_abs v]; gcongr
    calc _ = c₀ * n * (v₂ ^ 2 / (1 + v₃)) := by rw [hβ]; ring
      _ ≤ _ := by gcongr
  have e2 : 2 * M * √n * |v| ≤ β / 2 * n + 2 * M ^ 2 * v₃ ^ 2 / β := by
    have e3 : β / 2 * (√n - 2 * M * v₃ / β) ^ 2 =
        β / 2 * √n ^ 2 - 2 * M * v₃ * √n + 2 * M ^ 2 * v₃ ^ 2 / β := by
      field_simp; ring
    have e4 : 0 ≤ β / 2 * (√n - 2 * M * v₃ / β) ^ 2 := by positivity
    have e5 : 2 * M * √n * |v| ≤ 2 * M * √n * v₃ := by gcongr
    rw [e3, hs2] at e4
    linarith
  refine (h.stripW_le hn hk hv).trans ?_
  calc _ ≤ n * Real.exp (A + -(β / 2 * n)) := by
        refine mul_le_mul hsn (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le hn0.le
        rw [hA]; linarith
    _ = Real.exp A * n * Real.exp (-(β / 2 * n)) := by rw [Real.exp_add]; ring
    _ ≤ Real.exp A * n * (120 / (β / 2) ^ 5 / n ^ 5) := by
        gcongr; exact exp_neg_le_inv_pow (by positivity) hn
    _ = _ := by field_simp

namespace IsEdgeModel

/-- `F_k` is holomorphic for `|ζ| > e^{-v₁}`. -/
theorem differentiableAt_edgeF (h : IsEdgeModel Q ψ ρ₀ Qh Eh Gh a R v₁ c₀ C a₀ a₂) (n k : ℕ)
    {ζ : ℂ} (hζ : Real.exp (-v₁) < ‖ζ‖) : DifferentiableAt ℂ (edgeF Qh Eh Gh n k) ζ := by
  have h1 : DifferentiableAt ℂ (fun ζ : ℂ => ζ⁻¹) ζ :=
    differentiableAt_inv (norm_pos_iff.1 ((Real.exp_pos _).trans hζ))
  have h2 : DifferentiableAt ℂ (edgeE Qh Eh Gh n k) ζ⁻¹ :=
    (h.differentiableOn_edgeE n k).differentiableAt (isOpen_ball.mem_nhds (h.inv_mem_ball hζ))
  exact ((differentiableAt_id.pow n).mul (h1.pow k)).mul (h2.comp ζ h1)

/-- `|F_k|² e^{-nQ} = O(n⁻⁴)` for `e^{-v₃} ≤ |ζ| ≤ e^{-v₂}`, uniformly for `k ≤ M √n`. -/
theorem exists_norm_sq_edgeF_le_inv_pow (h : IsEdgeModel Q ψ ρ₀ Qh Eh Gh a R v₁ c₀ C a₀ a₂)
    (hψ : IsExteriorChart S ν ψ ρ₀) {M v₂ v₃ : ℝ} (hM : 0 ≤ M) (hv₂ : 0 < v₂) (hv₂₃ : v₂ ≤ v₃)
    (hv₃ : v₃ < v₁) :
    ∃ K : ℝ, 0 < K ∧ ∀ n : ℕ, 1 ≤ n → ∀ k : ℕ, (k : ℝ) ≤ M * √n → ∀ ζ : ℂ,
      Real.exp (-v₃) ≤ ‖ζ‖ → ‖ζ‖ ≤ Real.exp (-v₂) →
        ‖edgeF Qh Eh Gh n k ζ‖ ^ 2 * weight Q n (ψ ζ) ≤ K / n ^ 4 := by
  have h13 : Real.exp (-v₁) < Real.exp (-v₃) := Real.exp_lt_exp.2 (by linarith)
  have hAρ : ∀ ζ ∈ {ζ : ℂ | Real.exp (-v₃) ≤ ‖ζ‖ ∧ ‖ζ‖ ≤ Real.exp (-v₂)}, ρ₀ < ‖ζ‖ :=
    fun ζ hζ => (h.radius_lt.trans h13).trans_le hζ.1
  have hne : {ζ : ℂ | Real.exp (-v₃) ≤ ‖ζ‖ ∧ ‖ζ‖ ≤ Real.exp (-v₂)}.Nonempty :=
    ⟨(Real.exp (-v₂) : ℂ), by
      rw [mem_ofPred_eq, norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
      exact ⟨Real.exp_le_exp.2 (by linarith), le_rfl⟩⟩
  obtain ⟨ζ₁, hζ₁, hmin⟩ := (isCompact_norm_mem_Icc _ _).exists_isMinOn hne
    ((hψ.differentiableOn.deriv hψ.isOpen_domain).continuousOn.mono hAρ).norm
  set m := ‖deriv ψ ζ₁‖
  have hm0 : 0 < m := norm_pos_iff.2 (hψ.deriv_ne_zero (hAρ ζ₁ hζ₁))
  obtain ⟨K, hK, H⟩ := h.stripData.exists_stripW_le_inv_pow M hv₂ hv₂₃ hM
  set κ := m ^ 2 * Real.exp (2 * -v₃) * π⁻¹ with hκ
  have hκ0 : 0 < κ := by positivity
  refine ⟨K / κ, by positivity, fun n hn k hk ζ h1 h2 => ?_⟩
  have hζ0 : ζ ≠ 0 := norm_pos_iff.1 ((Real.exp_pos _).trans_le h1)
  have hζ0' := norm_pos_iff.2 hζ0
  obtain ⟨θ, hθ, he⟩ := exists_eexp hζ0
  set v := Real.log ‖ζ‖
  have hv1 : -v₃ ≤ v := (Real.le_log_iff_exp_le hζ0').2 h1
  have hv2 : v ≤ -v₂ := (Real.log_le_iff_le_exp hζ0').2 h2
  have habs : |v| = -v := abs_of_nonpos (by linarith)
  have hp : ((v, θ) : ℝ × ℝ) ∈ strip v₁ := ⟨by simp only [mem_Ioi]; linarith, hθ⟩
  have key := h.norm_sq_mul_edgeDens (fun ζ hζ => hψ.deriv_ne_zero hζ) n k hp
  simp only [edgeDens] at key
  rw [← he] at key
  have hW := H n hn k hk v θ (by linarith) (by rw [habs]; linarith) (by rw [habs]; linarith)
  have hmζ : m ≤ ‖deriv ψ ζ‖ := hmin (show ζ ∈ _ from ⟨h1, h2⟩)
  set X := ‖edgeF Qh Eh Gh n k ζ‖ ^ 2 * weight Q n (ψ ζ) with hX
  have hX0 : 0 ≤ X := by rw [hX]; unfold weight; positivity
  have h6 : X * κ ≤ K / n ^ 4 := by
    calc X * κ ≤ X * (‖deriv ψ ζ‖ ^ 2 * Real.exp (2 * v) * π⁻¹) := by rw [hκ]; gcongr
      _ = stripW (edgeD Q ψ Qh) (edgeL ψ Eh) (edgeG Gh) n k v θ := by rw [← key, hX]; ring
      _ ≤ _ := hW
  calc X ≤ K / n ^ 4 / κ := (le_div_iff₀ hκ0).2 h6
    _ = _ := by ring

/-- `F_k(φ z) = O(|z|^{n-1})` for `k ≥ 1`. -/
theorem exists_norm_sq_edgeF_growth (h : IsEdgeModel Q ψ ρ₀ Qh Eh Gh a R v₁ c₀ C a₀ a₂)
    (hψ : IsExteriorChart S ν ψ ρ₀) {v₃ : ℝ} (hv₃ : v₃ < v₁) {n k : ℕ} (hn : 1 ≤ n)
    (hk : 1 ≤ k) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ ζ : ℂ, Real.exp (-v₃) ≤ ‖ζ‖ →
      ‖edgeF Qh Eh Gh n k ζ‖ ^ 2 ≤ A * (1 + ‖ψ ζ‖ ^ 2) ^ (n - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
  obtain ⟨C₁, hC₁, H⟩ := hψ.exists_norm_sq_le
  have hsub : closedBall (0 : ℂ) (Real.exp v₃) ⊆ ball 0 R :=
    closedBall_subset_ball ((Real.exp_lt_exp.2 hv₃).trans h.exp_lt)
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : ℂ) (Real.exp v₃)).exists_bound_of_continuousOn
    ((h.differentiableOn_edgeE (m + 1) (j + 1)).continuousOn.mono hsub)
  refine ⟨C₁ ^ m * (Real.exp v₃ ^ j * B) ^ 2, by positivity, fun ζ hζ => ?_⟩
  have hζ0 : ζ ≠ 0 := norm_pos_iff.1 ((Real.exp_pos _).trans_le hζ)
  have h1 : ‖ζ⁻¹‖ ≤ Real.exp v₃ := by
    rw [norm_inv, ← inv_inv (Real.exp v₃), ← Real.exp_neg]
    exact inv_anti₀ (Real.exp_pos _) hζ
  have h2 := hB ζ⁻¹ (mem_closedBall_zero_iff.2 h1)
  have e : edgeF Qh Eh Gh (m + 1) (j + 1) ζ =
      ζ ^ m * (ζ⁻¹ ^ j * edgeE Qh Eh Gh (m + 1) (j + 1) ζ⁻¹) := by
    rw [edgeF, pow_succ, pow_succ]
    field_simp
  rw [e, norm_mul, mul_pow, Nat.add_sub_cancel]
  calc _ ≤ (C₁ * (1 + ‖ψ ζ‖ ^ 2)) ^ m * (Real.exp v₃ ^ j * B) ^ 2 := by
        rw [norm_pow, ← pow_mul, mul_comm m 2, pow_mul, norm_mul, norm_pow]
        gcongr
        exact H ζ
    _ = _ := by rw [mul_pow]; ring

/-- **The polynomials close to `χ F_k`** (M19, 6.2). -/
theorem exists_polynomial_edgeF (h : IsEdgeModel Q ψ ρ₀ Qh Eh Gh a R v₁ c₀ C a₀ a₂)
    (hP : EdgePotential Q ν ψ ρ₀) {φ : ℂ → ℂ}
    (hφ : ∀ ζ, ρ₀ < ‖ζ‖ → φ (ψ ζ) = ζ ∧ DifferentiableAt ℂ φ (ψ ζ)) {v₂ v₃ : ℝ}
    (hv₂ : 0 < v₂) (hv₂₃ : v₂ < v₃) (hv₃ : v₃ < v₁) {τ : ℂ → ℂ} (hτ : ContDiff ℝ 1 τ)
    (hτs : tsupport τ ⊆ ψ '' {ζ | Real.exp (-v₃) ≤ ‖ζ‖}) (hτ1 : ∀ z, ‖τ z‖ ≤ 1)
    (hτL : ∀ z ∉ ψ '' {ζ | Real.exp (-v₃) ≤ ‖ζ‖ ∧ ‖ζ‖ ≤ Real.exp (-v₂)}, dbar τ z = 0)
    {M : ℝ} (hM : 0 ≤ M) :
    ∃ K : ℝ, 0 < K ∧ ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ n ≥ n₀, ∀ k : ℕ, 1 ≤ k → (k : ℝ) ≤ M * √n →
      Continuous (fun z => τ z * edgeF Qh Eh Gh n k (φ z)) ∧ ∃ P : ℂ[X], P.degree < n ∧
        Integrable (fun z => ‖τ z * edgeF Qh Eh Gh n k (φ z) - P.eval z‖ ^ 2 * weight Q n z) ∧
        ∫ z, ‖τ z * edgeF Qh Eh Gh n k (φ z) - P.eval z‖ ^ 2 * weight Q n z ≤ K / n ^ 4 := by
  have hψ := hP.chart
  have h13 : Real.exp (-v₁) < Real.exp (-v₃) := Real.exp_lt_exp.2 (by linarith)
  have hop := hψ.isOpen_outer h.radius_lt
  have hTV : ψ '' {ζ : ℂ | Real.exp (-v₃) ≤ ‖ζ‖} ⊆ outer ψ v₁ :=
    image_mono fun ζ (hζ : Real.exp (-v₃) ≤ ‖ζ‖) => h13.trans_le hζ
  set L := ψ '' {ζ | Real.exp (-v₃) ≤ ‖ζ‖ ∧ ‖ζ‖ ≤ Real.exp (-v₂)}
  have hLT : L ⊆ ψ '' {ζ : ℂ | Real.exp (-v₃) ≤ ‖ζ‖} := image_mono fun ζ hζ => hζ.1
  have hLc : IsCompact L := (isCompact_norm_mem_Icc _ _).image_of_continuousOn
    (hψ.differentiableOn.continuousOn.mono
      fun ζ hζ => (h.radius_lt.trans h13).trans_le hζ.1)
  have hLU : L ⊆ interior (droplet Q) := by
    rintro _ ⟨ζ, hζ, rfl⟩
    refine hψ.apply_mem_interior ((h.radius_lt.trans h13).trans_le hζ.1) (hζ.2.trans_lt ?_)
    rw [Real.exp_lt_one_iff]; linarith
  -- the constants
  obtain ⟨c, B, hc, n₁, Hmin⟩ := exists_isSmoothMinorant hP.contDiff hP.growth isOpen_interior
    (interior_subset.trans hP.predroplet_eq.ge) (fun z hz => hP.qLap_pos z (interior_subset hz))
    hLc hLU
  have hτc : HasCompactSupport (dbar τ) := HasCompactSupport.intro hLc hτL
  obtain ⟨D, hD⟩ := hτc.exists_bound_of_continuous (continuous_dbar hτ)
  obtain ⟨K₁, hK₁, H₁⟩ := h.exists_norm_sq_edgeF_le_inv_pow hψ hM hv₂ hv₂₃.le hv₃
  set K₂ := 2 * Real.exp (2 * B) / c * (D ^ 2 * K₁ * volume.real L) with hK₂
  refine ⟨K₂ + 1, by positivity, max n₁ 1, le_max_right _ _, fun n hn k hk hkM => ?_⟩
  have hn1 : 1 ≤ n := (le_max_right _ _).trans hn
  have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  obtain ⟨Φ, hΦ, -⟩ := Hmin n ((le_max_left _ _).trans hn)
  set f : ℂ → ℂ := fun z => edgeF Qh Eh Gh n k (φ z) with hf
  have hfψ : ∀ ζ, Real.exp (-v₁) < ‖ζ‖ → f (ψ ζ) = edgeF Qh Eh Gh n k ζ := fun ζ hζ => by
    simp only [hf, (hφ ζ (h.radius_lt.trans hζ)).1]
  have hfd : ∀ z ∈ outer ψ v₁, DifferentiableAt ℂ f z := by
    rintro _ ⟨ζ, hζ, rfl⟩
    obtain ⟨e1, e2⟩ := hφ ζ (h.radius_lt.trans hζ)
    have e3 : DifferentiableAt ℂ (edgeF Qh Eh Gh n k) (φ (ψ ζ)) := by
      rw [e1]; exact h.differentiableAt_edgeF n k hζ
    exact e3.comp (ψ ζ) e2
  set g : ℂ → ℂ := fun z => τ z * f z with hg
  have hgs : tsupport g ⊆ ψ '' {ζ | Real.exp (-v₃) ≤ ‖ζ‖} :=
    tsupport_mul_subset_left.trans hτs
  have hfd' : DifferentiableOn ℂ f (outer ψ v₁) := fun z hz =>
    (hfd z hz).differentiableWithinAt
  have hf1 : ContDiffOn ℝ 1 f (outer ψ v₁) := (hfd'.contDiffOn hop).restrict_scalars ℝ
  have hg1 : ContDiff ℝ 1 g :=
    ContDiffOn.contDiff_of_tsupport_subset (hτ.contDiffOn.mul hf1) hop (hgs.trans hTV)
  -- its derivative
  have hdg : ∀ z ∈ outer ψ v₁, dbar g z = dbar τ z * f z := fun z hz => by
    rw [hg, dbar_mul (hτ.differentiable one_ne_zero z) ((hfd z hz).restrictScalars ℝ),
      dbar_eq_zero_of_differentiableAt (hfd z hz), mul_zero, add_zero]
  have hgL : ∀ z ∉ L, dbar g z = 0 := fun z hz => by
    by_cases hzV : z ∈ outer ψ v₁
    · rw [hdg z hzV, hτL z hz, zero_mul]
    · exact dbar_eq_zero_of_notMem_tsupport fun hc => hzV (hTV (hgs hc))
  have hI : ∫ z, ‖dbar g z‖ ^ 2 * weight Q n z ≤ D ^ 2 * (K₁ / n ^ 4) * volume.real L := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := L)
      fun z hz => by rw [hgL z hz]; simp]
    refine (Real.le_norm_self _).trans
      (norm_setIntegral_le_of_norm_le_const hLc.measure_lt_top fun z hz => ?_)
    have hw : 0 < weight Q n z := Real.exp_pos _
    rw [Real.norm_of_nonneg (by positivity), hdg z (hTV (hLT hz)), norm_mul, mul_pow, mul_assoc]
    obtain ⟨ζ, hζ, rfl⟩ := hz
    rw [hfψ ζ (h13.trans_le hζ.1)]
    exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hD _) 2) (H₁ n hn1 k hkM ζ hζ.1 hζ.2)
      (by positivity) (by positivity)
  -- its growth
  obtain ⟨A, hA0, hA⟩ := h.exists_norm_sq_edgeF_growth hψ hv₃ hn1 hk
  have hgA : ∀ z, ‖g z‖ ^ 2 ≤ A * (1 + ‖z‖ ^ 2) ^ (n - 1) := fun z => by
    by_cases hz : z ∈ ψ '' {ζ | Real.exp (-v₃) ≤ ‖ζ‖}
    · obtain ⟨ζ, hζ, rfl⟩ := hz
      refine le_trans ?_ (hA ζ hζ)
      rw [← hfψ ζ (h13.trans_le hζ), hg, norm_mul]
      gcongr
      exact mul_le_of_le_one_left (norm_nonneg _) (hτ1 _)
    · have : g z = 0 := image_eq_zero_of_notMem_tsupport fun hc => hz (hgs hc)
      rw [this, norm_zero, zero_pow two_ne_zero]
      positivity
  obtain ⟨P, hPd, hPi, hPI⟩ := exists_polynomial_dbar_of_growth hn1 hc hP.contDiff.continuous hΦ
    hg1 (HasCompactSupport.intro hLc hgL) hgL (lintegral_lt_top_of_growth hn1 hgA)
  refine ⟨hg1.continuous, P, hPd, hPi, hPI.trans ?_⟩
  calc _ ≤ 2 * Real.exp (2 * B) / (c * n) * (D ^ 2 * (K₁ / n ^ 4) * volume.real L) := by gcongr
    _ = K₂ / n ^ 4 / n := by rw [hK₂]; field_simp
    _ ≤ K₂ / n ^ 4 := div_le_self (by positivity) hn1'
    _ ≤ _ := by gcongr; linarith

end IsEdgeModel
end Edge
end CS
