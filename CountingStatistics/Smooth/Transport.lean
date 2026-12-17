/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import CountingStatistics.Gaussian

/-!
# The smooth case, part 1: transport along segments (module M05)

J. Marzo, L. Molag, J. Ortega-Cerdà, *Universality for fluctuations of counting statistics of
random normal matrices*, J. London Math. Soc. (2) **113** (2026), e70462, proof of Lemma 5.6
(pp. 24–26).

For `g ∈ C¹`, `|g(w+h) - g(w)| ≤ ∫_0^1 |Dg(w + th) h| dt`; after Tonelli and the substitution
`v = w + th` (translation invariance of `dA`), the Gaussian energy of `g` is bounded by an
integral of `|Dg(v) h|` against a majorant of the model kernel at `v - th`
(`gaussEnergyW_le_transport`, `gaussEnergyW_le_majKernel`).  The coefficient `a` is first
replaced by a measurable surrogate (`exists_measurable_eqOn`), which does not change the energy
(`gaussEnergy_congr`).
See `blueprint/M05_Smooth.md`.
-/

open MeasureTheory Metric Set Filter Polynomial Complex
open scoped ENNReal NNReal Topology Real ComplexConjugate

namespace CS

/-- The Gaussian energy with a weight `ρ(z - w)`, in the variables `(w, h)`, `z = w + h`:
`∫∫_{|h|<r} |f(w+h) - f(w)| ρ(h) n² a(w)² e^{-n a(w)|h|²} dA(h) dA(w)`.  For `ρ = 1` this is
`gaussEnergy`, for `ρ(h) = |h| + n|h|³ + 1/n` it is `gaussEnergy3`. -/
noncomputable def gaussEnergyW (ρ : ℂ → ℝ≥0∞) (a : ℂ → ℝ) (n : ℕ) (r : ℝ) (f : ℂ → ℝ) :
    ℝ≥0∞ :=
  ∫⁻ w, ∫⁻ h in ball (0 : ℂ) r,
    ‖f (w + h) - f w‖ₑ * (ρ h * ENNReal.ofReal (modelKernel a n w (w + h))) ∂dA ∂dA

/-- `gaussEnergy` is the weighted energy with weight `1`. -/
theorem gaussEnergy_eq_gaussEnergyW (a : ℂ → ℝ) (n : ℕ) (r : ℝ) (f : ℂ → ℝ) :
    gaussEnergy a n r f = gaussEnergyW (fun _ => 1) a n r f := by
  simp only [gaussEnergy_eq, gaussEnergyW, one_mul]

/-- `gaussEnergy3` is the weighted energy with weight `|h| + n|h|³ + 1/n`. -/
theorem gaussEnergy3_eq_gaussEnergyW (a : ℂ → ℝ) (n : ℕ) (r : ℝ) (f : ℂ → ℝ) :
    gaussEnergy3 a n r f =
      gaussEnergyW (fun h => ENNReal.ofReal (‖h‖ + n * ‖h‖ ^ 3 + 1 / n)) a n r f := by
  rw [gaussEnergy3_eq, gaussEnergyW]
  refine lintegral_congr fun w => lintegral_congr fun h => ?_
  rw [ENNReal.ofReal_mul (by positivity)]

/-- A continuous positive function on a compact set `K` agrees on `K` with a measurable function
with global bounds `0 < a₀ ≤ ã ≤ a₁`. -/
theorem exists_measurable_eqOn {a : ℂ → ℝ} {K : Set ℂ} (hK : IsCompact K)
    (ha : ContinuousOn a K) (hpos : ∀ z ∈ K, 0 < a z) :
    ∃ a₀ a₁ : ℝ, 0 < a₀ ∧ ∃ ã : ℂ → ℝ, Measurable ã ∧ (∀ z, a₀ ≤ ã z ∧ ã z ≤ a₁) ∧
      EqOn ã a K := by
  classical
  obtain ⟨a₀, ha₀, hlow⟩ := hK.exists_forall_le' ha hpos
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn ha
  refine ⟨a₀, max a₀ C, ha₀, K.piecewise a (fun _ => a₀), ?_, fun z => ?_, fun z hz => ?_⟩
  · exact ha.measurable_piecewise continuousOn_const hK.measurableSet
  · by_cases hz : z ∈ K
    · rw [piecewise_eq_of_mem _ _ _ hz]
      exact ⟨hlow z hz, (le_abs_self _).trans ((hC z hz).trans (le_max_right _ _))⟩
    · rw [piecewise_eq_of_notMem _ _ _ hz]
      exact ⟨le_rfl, le_max_left _ _⟩
  · exact piecewise_eq_of_mem _ _ _ hz

/-- Changing the coefficient outside a `δ`-neighbourhood of `L ⊇ tsupport g` does not change the
Gaussian energy at radius `r ≤ δ`. -/
theorem gaussEnergy_eq_of_eqOn_cthickening {a ã : ℂ → ℝ} {L : Set ℂ} {δ r : ℝ} (hr : r ≤ δ)
    (hã : EqOn ã a (cthickening δ L)) {g : ℂ → ℝ} (hgL : tsupport g ⊆ L) (n : ℕ) :
    gaussEnergy a n r g = gaussEnergy ã n r g := by
  refine gaussEnergy_congr (S := cthickening δ L) hã.symm (fun w hw z hz => ?_) n
  exact apply_eq_of_support_subset_of_notMem_thickening ((subset_tsupport g).trans hgL)
    (fun hw' => hw (thickening_subset_cthickening_of_le hr L hw')) hz

/-- `gaussEnergy3` version of `gaussEnergy_eq_of_eqOn_cthickening`. -/
theorem gaussEnergy3_eq_of_eqOn_cthickening {a ã : ℂ → ℝ} {L : Set ℂ} {δ r : ℝ} (hr : r ≤ δ)
    (hã : EqOn ã a (cthickening δ L)) {g : ℂ → ℝ} (hgL : tsupport g ⊆ L) (n : ℕ) :
    gaussEnergy3 a n r g = gaussEnergy3 ã n r g := by
  refine gaussEnergy3_congr (S := cthickening δ L) hã.symm (fun w hw z hz => ?_) n
  exact apply_eq_of_support_subset_of_notMem_thickening ((subset_tsupport g).trans hgL)
    (fun hw' => hw (thickening_subset_cthickening_of_le hr L hw')) hz

/-- The limit integral `∫ |∇g| √a` only depends on `a` on `tsupport g`. -/
theorem lintegral_enorm_fderiv_congr {g : ℂ → ℝ} {a a' : ℂ → ℝ} (h : EqOn a a' (tsupport g))
    (μ : Measure ℂ) :
    ∫⁻ z, ‖fderiv ℝ g z‖ₑ * ENNReal.ofReal √(a z) ∂μ =
      ∫⁻ z, ‖fderiv ℝ g z‖ₑ * ENNReal.ofReal √(a' z) ∂μ := by
  refine lintegral_congr fun z => ?_
  by_cases hz : z ∈ tsupport g
  · rw [h hz]
  · rw [fderiv_of_notMem_tsupport ℝ hz, ← ofReal_norm, norm_zero, ENNReal.ofReal_zero,
      zero_mul, zero_mul]

/-- The limit integral `∫ |∇g| √a dx dy` is finite for `g ∈ C¹_c` and `a` bounded above on
`tsupport g`. -/
theorem lintegral_enorm_fderiv_mul_sqrt_lt_top {g : ℂ → ℝ} (hg : ContDiff ℝ 1 g)
    (hgc : HasCompactSupport g) {a : ℂ → ℝ} {a₁ : ℝ} (ha : ∀ z ∈ tsupport g, a z ≤ a₁) :
    ∫⁻ z, ‖fderiv ℝ g z‖ₑ * ENNReal.ofReal √(a z) < ∞ := by
  obtain ⟨C, hC⟩ := (hgc.fderiv ℝ).exists_bound_of_continuous (hg.continuous_fderiv one_ne_zero)
  calc ∫⁻ z, ‖fderiv ℝ g z‖ₑ * ENNReal.ofReal √(a z)
      ≤ ∫⁻ z, (tsupport g).indicator (fun _ => ENNReal.ofReal (C * √a₁)) z := by
        refine lintegral_mono fun z => ?_
        by_cases hz : z ∈ tsupport g
        · rw [indicator_of_mem hz, ← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _)]
          refine ENNReal.ofReal_le_ofReal ?_
          exact mul_le_mul (hC z) (Real.sqrt_le_sqrt (ha z hz)) (Real.sqrt_nonneg _)
            ((norm_nonneg _).trans (hC z))
        · rw [fderiv_of_notMem_tsupport ℝ hz, ← ofReal_norm, norm_zero, ENNReal.ofReal_zero,
            zero_mul]
          exact zero_le
    _ < ∞ := by
        rw [lintegral_indicator_const (isClosed_tsupport g).measurableSet]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hgc.isCompact.measure_lt_top

/-- Fundamental theorem of calculus along a segment:
`|g(w+h) - g(w)| ≤ ∫_0^1 |Dg(w + th) h| dt`. -/
theorem enorm_sub_le_lintegral_fderiv {g : ℂ → ℝ} (hg : ContDiff ℝ 1 g) (w h : ℂ) :
    ‖g (w + h) - g w‖ₑ ≤ ∫⁻ t in Ioc (0 : ℝ) 1, ‖fderiv ℝ g (w + t • h) h‖ₑ := by
  have hcont : Continuous fun t : ℝ => fderiv ℝ g (w + t • h) h :=
    ((hg.continuous_fderiv one_ne_zero).comp (by fun_prop)).clm_apply continuous_const
  have hderiv : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun t : ℝ => g (w + t • h))
      (fderiv ℝ g (w + t • h) h) t := by
    intro t _
    have h1 : HasDerivAt (fun t : ℝ => w + t • h) h t := by
      simpa using ((hasDerivAt_id t).smul_const h).const_add w
    exact ((hg.differentiable one_ne_zero) _).hasFDerivAt.comp_hasDerivAt t h1
  have := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (hcont.intervalIntegrable 0 1)
  simp only [one_smul, zero_smul, add_zero] at this
  rw [← this, intervalIntegral.integral_of_le zero_le_one]
  exact eNorm_integral_le_lintegral_eNorm _

/-- First order Taylor bound from below: `|Dg(w) h| ≤ |g(w+h) - g(w)| + B |h|²` if `Dg` is
`B`-Lipschitz. -/
theorem abs_fderiv_apply_le {g : ℂ → ℝ} (hg : ContDiff ℝ 1 g) {B : ℝ≥0}
    (hB : LipschitzWith B (fderiv ℝ g)) (w h : ℂ) :
    |fderiv ℝ g w h| ≤ |g (w + h) - g w| + B * ‖h‖ ^ 2 := by
  have key : ‖g (w + h) - g w - fderiv ℝ g w ((w + h) - w)‖ ≤ (B * ‖h‖) * ‖(w + h) - w‖ := by
    refine (convex_closedBall w ‖h‖).norm_image_sub_le_of_norm_fderiv_le'
      (fun x _ => (hg.differentiable one_ne_zero) x) (fun x hx => ?_)
      (mem_closedBall_self (norm_nonneg h)) (by simp)
    have := hB.dist_le_mul x w
    rw [dist_eq_norm, dist_eq_norm] at this
    exact this.trans (by gcongr; simpa [dist_eq_norm] using hx)
  simp only [add_sub_cancel_left, Real.norm_eq_abs] at key
  rw [show (B : ℝ) * ‖h‖ * ‖h‖ = B * ‖h‖ ^ 2 by ring] at key
  have := abs_sub_abs_le_abs_sub (fderiv ℝ g w h) (g (w + h) - g w)
  rw [abs_sub_comm (fderiv ℝ g w h)] at this
  linarith

/-- Tonelli for three variables: `∫∫∫ G(x,y,z) dκ dν dμ = ∫∫∫ G(x,y,z) dμ dν dκ`. -/
theorem lintegral_lintegral_lintegral_swap {α β γ : Type*} [MeasurableSpace α]
    [MeasurableSpace β] [MeasurableSpace γ] {μ : Measure α} {ν : Measure β} {κ : Measure γ}
    [SFinite μ] [SFinite ν] [SFinite κ] {G : α → β → γ → ℝ≥0∞}
    (hG : Measurable fun p : α × β × γ => G p.1 p.2.1 p.2.2) :
    ∫⁻ x, ∫⁻ y, ∫⁻ z, G x y z ∂κ ∂ν ∂μ = ∫⁻ z, ∫⁻ y, ∫⁻ x, G x y z ∂μ ∂ν ∂κ := by
  have h1 : ∀ x, ∫⁻ y, ∫⁻ z, G x y z ∂κ ∂ν = ∫⁻ z, ∫⁻ y, G x y z ∂ν ∂κ := fun x =>
    lintegral_lintegral_swap ((hG.comp (measurable_const.prodMk measurable_id)).aemeasurable)
  simp_rw [h1]
  rw [lintegral_lintegral_swap]
  · congr 1; ext z
    exact lintegral_lintegral_swap
      ((hG.comp (measurable_fst.prodMk (measurable_snd.prodMk measurable_const))).aemeasurable)
  · refine Measurable.aemeasurable ?_
    exact Measurable.lintegral_prod_right' (f := fun q : (α × γ) × β => G q.1.1 q.2 q.1.2)
      (hG.comp (f := fun q : (α × γ) × β => (q.1.1, q.2, q.1.2)) (by fun_prop))

/-- Transport along segments (proof of Lemma 5.6, p. 25): if `Φ v h` dominates the model kernel
at the points `v - th` of the segment, then the weighted energy of `g ∈ C¹` is at most
`∫∫_{|h|<r} |Dg(v) h| ρ(h) Φ(v, h) dA(h) dA(v)`. -/
theorem gaussEnergyW_le_transport {g : ℂ → ℝ} (hg : ContDiff ℝ 1 g) {a : ℂ → ℝ}
    (ha : Measurable a) {ρ : ℂ → ℝ≥0∞} (hρ : Measurable ρ) {Φ : ℂ → ℂ → ℝ≥0∞}
    (hΦ : Measurable (Function.uncurry Φ)) (n : ℕ) (r : ℝ)
    (hcomp : ∀ v ∈ tsupport g, ∀ t ∈ Ioc (0 : ℝ) 1, ∀ h ∈ ball (0 : ℂ) r,
      ENNReal.ofReal (modelKernel a n (v - t • h) (v - t • h + h)) ≤ Φ v h) :
    gaussEnergyW ρ a n r g ≤
      ∫⁻ v, ∫⁻ h in ball (0 : ℂ) r, ‖fderiv ℝ g v h‖ₑ * (ρ h * Φ v h) ∂dA ∂dA := by
  have hc : Continuous (fderiv ℝ g) := hg.continuous_fderiv one_ne_zero
  set D : ℂ → ℂ → ℝ → ℝ≥0∞ := fun w h t =>
    ‖fderiv ℝ g (w + t • h) h‖ₑ * (ρ h * ENNReal.ofReal (modelKernel a n w (w + h))) with hD
  have hDm : Measurable fun p : ℂ × ℂ × ℝ => D p.1 p.2.1 p.2.2 := by
    have h1 : Measurable fun p : ℂ × ℂ × ℝ => ‖fderiv ℝ g (p.1 + p.2.2 • p.2.1) p.2.1‖ₑ :=
      ((hc.comp (by fun_prop)).clm_apply (by fun_prop)).eNorm.measurable
    have h2 : Measurable fun p : ℂ × ℂ × ℝ => modelKernel a n p.1 (p.1 + p.2.1) :=
      (measurable_modelKernel ha n).comp (f := fun p : ℂ × ℂ × ℝ => (p.1, p.1 + p.2.1))
        (by fun_prop)
    exact h1.mul ((hρ.comp (by fun_prop)).mul h2.ennreal_ofReal)
  -- Step 1-2: FTC
  have step2 : gaussEnergyW ρ a n r g ≤
      ∫⁻ w, ∫⁻ h in ball (0 : ℂ) r, ∫⁻ t in Ioc (0 : ℝ) 1, D w h t ∂volume ∂dA ∂dA := by
    refine lintegral_mono fun w => lintegral_mono fun h => ?_
    have hm : Measurable fun t : ℝ => ‖fderiv ℝ g (w + t • h) h‖ₑ :=
      ((hc.comp (by fun_prop)).clm_apply continuous_const).eNorm.measurable
    rw [hD, lintegral_mul_const _ hm]
    exact mul_le_mul_left (enorm_sub_le_lintegral_fderiv hg w h) _
  -- Step 3: Tonelli
  rw [lintegral_lintegral_lintegral_swap hDm] at step2
  refine step2.trans ?_
  -- Step 4: translation and comparison
  set Ψ : ℂ → ℂ → ℝ≥0∞ := fun v h => ‖fderiv ℝ g v h‖ₑ * (ρ h * Φ v h) with hΨ
  have step4 : ∀ t ∈ Ioc (0 : ℝ) 1, ∀ h ∈ ball (0 : ℂ) r,
      ∫⁻ w, D w h t ∂dA ≤ ∫⁻ v, Ψ v h ∂dA := by
    intro t ht h hh
    rw [← lintegral_sub_right_eq_self (fun w => D w h t) (t • h)]
    refine lintegral_mono fun v => ?_
    simp only [hD, hΨ, sub_add_cancel]
    by_cases hv : v ∈ tsupport g
    · gcongr
      exact hcomp v hv t ht h hh
    · rw [fderiv_of_notMem_tsupport ℝ hv]
      simp
  calc ∫⁻ t in Ioc (0 : ℝ) 1, ∫⁻ h in ball (0 : ℂ) r, ∫⁻ w, D w h t ∂dA ∂dA
      ≤ ∫⁻ _ in Ioc (0 : ℝ) 1, ∫⁻ h in ball (0 : ℂ) r, ∫⁻ v, Ψ v h ∂dA ∂dA :=
        setLIntegral_mono' measurableSet_Ioc fun t ht =>
          setLIntegral_mono' measurableSet_ball fun h hh => step4 t ht h hh
    _ = ∫⁻ h in ball (0 : ℂ) r, ∫⁻ v, Ψ v h ∂dA ∂dA := by
        rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioc]; simp
    _ = ∫⁻ v, ∫⁻ h in ball (0 : ℂ) r, Ψ v h ∂dA ∂dA := by
        refine lintegral_lintegral_swap (Measurable.aemeasurable ?_)
        have h1 : Measurable fun p : ℂ × ℂ => ‖fderiv ℝ g p.2 p.1‖ₑ :=
          ((hc.comp (by fun_prop)).clm_apply (by fun_prop)).eNorm.measurable
        exact h1.mul ((hρ.comp measurable_fst).mul (hΦ.comp measurable_swap))


/-- Transport with the majorant `majKernel`: if `|a(w) - a(v)| ≤ e(h)` whenever `v ∈ tsupport g`
and `|w - v| ≤ |h| < r`, then
`G_ρ(g) ≤ ∫∫_{|h|<r} |Dg(v) h| ρ(h) majKernel a₀ (a v) (e h) n h dA(h) dA(v)`. -/
theorem gaussEnergyW_le_majKernel {g : ℂ → ℝ} (hg : ContDiff ℝ 1 g) {a : ℂ → ℝ}
    (ha : Measurable a) {a₀ : ℝ} (ha₀ : 0 < a₀) (hbd : ∀ z ∈ tsupport g, a₀ ≤ a z)
    {e : ℂ → ℝ} (he : Measurable e) (he0 : ∀ h, 0 ≤ e h) {r : ℝ}
    (hae : ∀ v ∈ tsupport g, ∀ h ∈ ball (0 : ℂ) r, ∀ w, dist w v ≤ ‖h‖ → |a w - a v| ≤ e h)
    {ρ : ℂ → ℝ≥0∞} (hρ : Measurable ρ) (n : ℕ) :
    gaussEnergyW ρ a n r g ≤
      ∫⁻ v, ∫⁻ h in ball (0 : ℂ) r,
        ‖fderiv ℝ g v h‖ₑ * (ρ h * ENNReal.ofReal (majKernel a₀ (a v) (e h) n h)) ∂dA ∂dA := by
  refine gaussEnergyW_le_transport hg ha hρ (Φ := fun v h => ENNReal.ofReal
    (majKernel a₀ (a v) (e h) n h)) ?_ n r ?_
  · change Measurable fun p : ℂ × ℂ => ENNReal.ofReal (majKernel a₀ (a p.1) (e p.2) n p.2)
    unfold majKernel
    fun_prop
  · intro v hv t ht h hh
    refine ENNReal.ofReal_le_ofReal (modelKernel_le_majKernel ha₀ (he0 h) (hbd v hv) ?_ n h)
    refine hae v hv h hh _ ?_
    rw [dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg ht.1.le]
    exact mul_le_of_le_one_left (norm_nonneg h) ht.2


end CS
