/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import CountingStatistics.Edge.StripRegion

/-!
# Almost orthogonality in the strip

Blueprint: `blueprint/M19_EdgeKernel.md`, 3.5, 4.3. The mass of the density `CS.Edge.stripW` in the
strip is `1 + O(n^{-1/2})`, and the mean with respect to it of `g(1/ζ)`, `g` holomorphic in a disc
with `g(0) = 0`, is `O(n^{-1/2})` times its `L²` norm.
-/

open MeasureTheory Metric Set Filter
open scoped Topology Real

namespace CS
namespace Edge

variable {D L G : ℝ → ℝ → ℝ} {a : ℝ → ℝ} {v₁ c₀ C a₀ a₂ : ℝ}

/-- The region is a part of the strip. -/
theorem stripRegion_subset {n k : ℕ} {U v₂ : ℝ} (hv₂₁ : v₂ < v₁)
    (hV : ∀ p ∈ stripRegion a n k U, |p.1| ≤ v₂) : stripRegion a n k U ⊆ strip v₁ :=
  fun p hp => ⟨mem_Ioi.2 (by linarith [(abs_le.1 (hV p hp)).1]), hp.1⟩

/-- The mass of the tail. -/
theorem setIntegral_tail_le {ρ : ℝ × ℝ → ℝ} {T : Set (ℝ × ℝ)} (hT : MeasurableSet T)
    (hTs : T ⊆ strip v₁) (hρ : IntegrableOn ρ T) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ p ∈ T, ρ p ≤ B * Real.exp (-|p.1|)) :
    ∫ p in T, ρ p ≤ B * ∫ p in strip v₁, Real.exp (-|p.1|) := by
  have h1 : IntegrableOn (fun p : ℝ × ℝ => B * Real.exp (-|p.1|)) (strip v₁) :=
    (integrableOn_exp_strip v₁).const_mul B
  rw [← integral_const_mul]
  exact (setIntegral_mono_on hρ (h1.mono_set hTs) hT h).trans
    (setIntegral_mono_set h1 (ae_of_all _ fun p => by positivity) (ae_of_all _ hTs))

/-- Cauchy–Schwarz with a weight. -/
theorem norm_integral_mul_le_sqrt {X : Type*} [MeasurableSpace X] {μ : Measure X} {Γ : X → ℂ}
    {ρ : X → ℝ} (hρ0 : ∀ x, 0 ≤ ρ x) (hΓ : AEStronglyMeasurable Γ μ) (hρ : Integrable ρ μ)
    (hi : Integrable (fun x => ‖Γ x‖ ^ 2 * ρ x) μ) :
    ‖∫ x, Γ x * (ρ x : ℂ) ∂μ‖ ≤ √(∫ x, ‖Γ x‖ ^ 2 * ρ x ∂μ) * √(∫ x, ρ x ∂μ) := by
  have csq : AEStronglyMeasurable (fun x => √(ρ x)) μ :=
    Real.continuous_sqrt.comp_aestronglyMeasurable hρ.1
  have s1 : ∀ x, (‖Γ x‖ * √(ρ x)) ^ 2 = ‖Γ x‖ ^ 2 * ρ x := fun x => by
    rw [mul_pow, Real.sq_sqrt (hρ0 x)]
  have s2 : ∀ x, √(ρ x) ^ 2 = ρ x := fun x => Real.sq_sqrt (hρ0 x)
  have cs := integral_mul_le_sqrt (μ := μ) (f := fun x => ‖Γ x‖ * √(ρ x))
    (g := fun x => √(ρ x)) (ae_of_all _ fun x => by positivity)
    (ae_of_all _ fun x => by positivity)
    (hΓ.norm.mul csq) csq (by simpa only [s1] using hi) (by simpa only [s2] using hρ)
  simp only [s1, s2, mul_assoc, Real.mul_self_sqrt (hρ0 _)] at cs
  refine (norm_integral_le_integral_norm _).trans ((le_of_eq ?_).trans cs)
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hρ0 x)]

/-- The part `|u| ≤ U` of the almost orthogonality: the contour lemma on the curves `u = const`
and the weighted estimate. -/
theorem IsStripData.exists_norm_setIntegral_stripRegion_le (h : IsStripData D L G a v₁ c₀ C a₀ a₂)
    {R : ℝ} (hR : Real.exp v₁ < R) : ∃ A : ℝ, 0 < A ∧ ∀ (n k : ℕ) (U ε c : ℝ), 1 ≤ n → 0 ≤ U →
      0 ≤ ε → 0 < c → (∀ u θ, |u| ≤ U → |stripV a n k u θ| ≤ v₁ ∧
        |stripw D L G a n k u θ - Real.exp (-2 * u ^ 2)| ≤
          ε * (1 + |u|) ^ 3 * Real.exp (-(3 / 2) * u ^ 2) ∧
        c * Real.exp (-(5 / 2) * u ^ 2) ≤ stripw D L G a n k u θ) →
      (∀ u, ContDiff ℝ 1 (stripV a n k u) ∧ Function.Periodic (stripV a n k u) (2 * π) ∧
        ∀ θ, |deriv (stripV a n k u) θ| ≤ ε * (1 + |u|)) →
      ∀ g : ℂ → ℂ, DifferentiableOn ℂ g (ball 0 R) → g 0 = 0 →
      ‖∫ p in stripRegion a n k U, g (eexp (-p.1) (-p.2)) * (stripW D L G n k p.1 p.2 : ℂ)‖ ≤
        A / √c * ε * √(∫ p in stripRegion a n k U,
          ‖g (eexp (-p.1) (-p.2))‖ ^ 2 * stripW D L G n k p.1 p.2) := by
  obtain ⟨A, hA, heart⟩ := exists_norm_integral_mul_le
  refine ⟨A, hA, fun n k U ε c hn hU hε hc Hw Hd g hg hg0 => ?_⟩
  have hV : ∀ u θ, |u| ≤ U → |stripV a n k u θ| ≤ v₁ := fun u θ hu => (Hw u θ hu).1
  have cΓ : ContinuousOn (fun p : ℝ × ℝ => g (eexp (-p.1) (-p.2))) (Ici (-v₁) ×ˢ univ) :=
    continuousOn_comp_eexp hR hg
  set F : ℝ → ℝ → ℂ := fun u θ => g (eexp (-stripV a n k u θ) (-θ))
  have e1 : ∫ p in stripRegion a n k U, g (eexp (-p.1) (-p.2)) *
      (stripW D L G n k p.1 p.2 : ℂ) = stripK •
        ∫ u in -U..U, ∫ θ in (0 : ℝ)..2 * π, F u θ * (stripw D L G a n k u θ : ℂ) := by
    have := (h.setIntegral_stripRegion hn hU hV cΓ).2
    simpa only [Complex.real_smul (x := stripw _ _ _ _ _ _ _ _),
      Complex.real_smul (x := stripW _ _ _ _ _ _ _),
      mul_comm ((stripw _ _ _ _ _ _ _ _ : ℝ) : ℂ),
      mul_comm ((stripW _ _ _ _ _ _ _ : ℝ) : ℂ)] using this
  set J := ∫ u in -U..U, ∫ θ in (0 : ℝ)..2 * π, ‖F u θ‖ ^ 2 * stripw D L G a n k u θ
  have e2 : ∫ p in stripRegion a n k U, ‖g (eexp (-p.1) (-p.2))‖ ^ 2 *
      stripW D L G n k p.1 p.2 = stripK * J := by
    have := (h.setIntegral_stripRegion (F := fun p => ‖g (eexp (-p.1) (-p.2))‖ ^ 2)
      hn hU hV (cΓ.norm.pow 2)).2
    simpa only [smul_eq_mul, mul_comm (stripw _ _ _ _ _ _ _ _),
      mul_comm (stripW _ _ _ _ _ _ _)] using this
  have hK := stripK_pos
  have hJ0 : 0 ≤ J := by
    have h1 : 0 ≤ stripK * J := by
      rw [← e2]
      exact integral_nonneg fun p => mul_nonneg (sq_nonneg _) (stripW_nonneg _ _ _ _)
    exact nonneg_of_mul_nonneg_right h1 hK
  have key := heart F (stripw D L G a n k) U ε c hU hε hc
    (h.continuousOn_comp_stripV hn hV cΓ) (h.continuousOn_stripw hn hV) (fun u hu => by
      obtain ⟨d1, d2, d3⟩ := Hd u
      exact norm_integral_curve_le ((Real.exp_pos _).trans hR) hg hg0 d1 d2 (fun θ =>
        lt_of_le_of_lt (Real.exp_le_exp.2
          (by linarith [(abs_le.1 (hV u θ (abs_le.2 hu))).1])) hR) d3)
    (fun u hu θ _ => (Hw u θ (abs_le.2 hu)).2.1) fun u hu θ _ => (Hw u θ (abs_le.2 hu)).2.2
  have h2 : stripK * √J ≤ √(stripK * J) := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [mul_pow, Real.sq_sqrt hJ0, sq, mul_assoc]
    exact mul_le_of_le_one_left (mul_nonneg hK.le hJ0) stripK_le_one
  rw [e1, e2, norm_smul, Real.norm_of_nonneg hK.le]
  calc _ ≤ stripK * (A / √c * ε * √J) := mul_le_mul_of_nonneg_left key hK.le
    _ = A / √c * ε * (stripK * √J) := by ring
    _ ≤ _ := by gcongr

/-- **Almost orthogonality** (M19, 4.3). -/
theorem exists_norm_setIntegral_strip_le {D L G : ℝ → ℝ → ℝ} {a : ℝ → ℝ} {v₁ c₀ C a₀ a₂ : ℝ}
    (h : IsStripData D L G a v₁ c₀ C a₀ a₂) {χ : ℝ → ℝ} {v₂ v₃ : ℝ} (hχ : IsStripCutoff χ v₁ v₂ v₃)
    {R : ℝ} (hR : Real.exp v₁ < R) {M : ℝ} (hM : 0 ≤ M) :
    ∃ K : ℝ, 0 < K ∧ ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ n ≥ n₀, ∀ k : ℕ, (k : ℝ) ≤ M * √n → ∀ g : ℂ → ℂ,
      DifferentiableOn ℂ g (ball 0 R) → g 0 = 0 →
      IntegrableOn (fun p : ℝ × ℝ =>
        ‖g (eexp (-p.1) (-p.2))‖ ^ 2 * (χ p.1 * stripW D L G n k p.1 p.2)) (strip v₁) ∧
      ‖∫ p in strip v₁, g (eexp (-p.1) (-p.2)) * (χ p.1 * stripW D L G n k p.1 p.2 : ℝ)‖ ≤
        K / √n * √(∫ p in strip v₁,
          ‖g (eexp (-p.1) (-p.2))‖ ^ 2 * (χ p.1 * stripW D L G n k p.1 p.2)) := by
  have hv₂₁ : v₂ < v₁ := hχ.v₂_lt.trans hχ.v₃_lt
  obtain ⟨A, hA, heart⟩ := h.exists_norm_setIntegral_stripRegion_le hR
  obtain ⟨c₁, K, c, hc₁, hK, hc, n₀, hn₀, H⟩ := h.exists_split hχ.v₂_pos hv₂₁ hM
  obtain ⟨K', hK', Hd⟩ := h.exists_abs_deriv_stripV_le hM
  set I₀ := ∫ p in strip v₁, Real.exp (-|p.1|)
  refine ⟨A / √c * (K + K') + √(K * I₀), by positivity, n₀, hn₀, ?_⟩
  intro n hn k hk g hg hg0
  have hn1 : 1 ≤ n := hn₀.trans hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  obtain ⟨Hw, Hr, Ht, B, hB, HB⟩ := H n hn k hk
  set U := c₁ * √n
  have hU : 0 ≤ U := by positivity
  set P := stripRegion a n k U
  have hPm : MeasurableSet P := h.measurableSet_stripRegion n k U
  have hPs : P ⊆ strip v₁ := stripRegion_subset hv₂₁ Hr
  have hSm := measurableSet_strip (v₁ := v₁)
  have hV : ∀ u θ, |u| ≤ U → |stripV a n k u θ| ≤ v₁ := fun u θ hu => (Hw u θ hu).1.trans hv₂₁.le
  set Γ : ℝ × ℝ → ℂ := fun p => g (eexp (-p.1) (-p.2))
  set ρ : ℝ × ℝ → ℝ := fun p => χ p.1 * stripW D L G n k p.1 p.2 with hρ
  have cΓ : ContinuousOn Γ (Ici (-v₁) ×ˢ univ) := continuousOn_comp_eexp hR hg
  have cρ : ContinuousOn ρ (Ici (-v₁) ×ˢ univ) :=
    (hχ.cont.comp continuous_fst).continuousOn.mul (h.continuousOn_stripW n k)
  have hρ0 : ∀ p, 0 ≤ ρ p := fun p => mul_nonneg (hχ.nonneg _) (stripW_nonneg _ _ _ _)
  have hρW : ∀ p, ρ p ≤ stripW D L G n k p.1 p.2 := fun p =>
    mul_le_of_le_one_left (stripW_nonneg _ _ _ _) (hχ.le_one _)
  have hρB : ∀ p ∈ strip v₁, ρ p ≤ B * Real.exp (-|p.1|) := fun p hp =>
    (hρW p).trans (HB _ _ (le_of_lt hp.1))
  obtain ⟨b, hb0, hb⟩ := exists_norm_comp_eexp_le
    ((Real.exp_lt_exp.2 hχ.v₃_lt).trans hR) hg
  have hΓb : ∀ p, ρ p = 0 ∨ ‖Γ p‖ ≤ b := fun p => by
    rcases le_total p.1 (-v₃) with h1 | h1
    · exact Or.inl (by simp only [hρ, hχ.eq_zero _ h1, zero_mul])
    · exact Or.inr (hb _ _ h1)
  have iρ : IntegrableOn ρ (strip v₁) := integrableOn_strip_of_le cρ fun p hp => by
    rw [Real.norm_of_nonneg (hρ0 p)]; exact hρB p hp
  have c2 : ContinuousOn (fun p => ‖Γ p‖ ^ 2 * ρ p) (Ici (-v₁) ×ˢ univ) := (cΓ.norm.pow 2).mul cρ
  have i2 : IntegrableOn (fun p => ‖Γ p‖ ^ 2 * ρ p) (strip v₁) :=
    integrableOn_strip_of_le (B := b ^ 2 * B) c2 fun p hp => by
      have h1 := hρ0 p
      rw [Real.norm_of_nonneg (by positivity), mul_assoc]
      rcases hΓb p with h2 | h2
      · rw [h2, mul_zero]; positivity
      · gcongr; exact hρB p hp
  have c1 : ContinuousOn (fun p => Γ p * (ρ p : ℂ)) (Ici (-v₁) ×ˢ univ) :=
    cΓ.mul (Complex.continuous_ofReal.comp_continuousOn cρ)
  have n1 : ∀ p, ‖Γ p * (ρ p : ℂ)‖ = ‖Γ p‖ * ρ p := fun p => by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hρ0 p)]
  have i1 : IntegrableOn (fun p => Γ p * (ρ p : ℂ)) (strip v₁) :=
    integrableOn_strip_of_le (B := b * B) c1 fun p hp => by
      have h1 := hρ0 p
      rw [n1, mul_assoc]
      rcases hΓb p with h2 | h2
      · rw [h2, mul_zero]; positivity
      · gcongr; exact hρB p hp
  refine ⟨i2, ?_⟩
  change ‖∫ p in strip v₁, Γ p * (ρ p : ℂ)‖ ≤ _ * √(∫ p in strip v₁, ‖Γ p‖ ^ 2 * ρ p)
  set X := ∫ p in strip v₁, ‖Γ p‖ ^ 2 * ρ p
  have hTs : strip v₁ \ P ⊆ strip v₁ := sdiff_subset
  have hTm : MeasurableSet (strip v₁ \ P) := hSm.diff hPm
  have pos2 : ∀ p, 0 ≤ ‖Γ p‖ ^ 2 * ρ p := fun p => mul_nonneg (sq_nonneg _) (hρ0 p)
  rw [← integral_inter_add_sdiff hPm i1, inter_eq_right.2 hPs, add_div, add_mul]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · -- the region
    have hχ1 : ∀ p ∈ P, ρ p = stripW D L G n k p.1 p.2 := fun p hp => by
      simp only [hρ, hχ.eq_one _ (abs_le.1 (Hr p hp)).1, one_mul]
    have e1 : ∫ p in P, Γ p * (ρ p : ℂ) = ∫ p in P, Γ p * (stripW D L G n k p.1 p.2 : ℂ) :=
      setIntegral_congr_fun hPm fun p hp => by simp only [hχ1 p hp]
    have e2 : ∫ p in P, ‖Γ p‖ ^ 2 * stripW D L G n k p.1 p.2 = ∫ p in P, ‖Γ p‖ ^ 2 * ρ p :=
      setIntegral_congr_fun hPm fun p hp => by simp only [hχ1 p hp]
    have key := heart n k U ((K + K') / √n) c hn1 hU (by positivity) hc
      (fun u θ hu => ⟨hV u θ hu, (Hw u θ hu).2.1.trans (by gcongr; linarith), (Hw u θ hu).2.2⟩)
      (fun u => ⟨(Hd n hn1 k hk u).1, (Hd n hn1 k hk u).2.1, fun θ =>
        ((Hd n hn1 k hk u).2.2 θ).trans (by gcongr; linarith)⟩) g hg hg0
    rw [e1, mul_div_assoc]
    refine key.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (by positivity))
    exact e2.le.trans (setIntegral_mono_set i2 (ae_of_all _ pos2) (ae_of_all _ hPs))
  · -- the tail: Cauchy–Schwarz
    have t1 : ∫ p in strip v₁ \ P, ‖Γ p‖ ^ 2 * ρ p ≤ X :=
      setIntegral_mono_set i2 (ae_of_all _ pos2) (ae_of_all _ hTs)
    have t2 : ∫ p in strip v₁ \ P, ρ p ≤ K / n * I₀ :=
      setIntegral_tail_le hTm hTs (iρ.mono_set hTs) (by positivity) fun p hp =>
        (hρW p).trans (Ht p hp)
    have mΓ : AEStronglyMeasurable Γ (volume.restrict (strip v₁ \ P)) :=
      (cΓ.mono (hTs.trans (prod_mono Ioi_subset_Ici_self (subset_univ _)))).aestronglyMeasurable
        hTm
    refine (norm_integral_mul_le_sqrt hρ0 mΓ (iρ.mono_set hTs) (i2.mono_set hTs)).trans ?_
    calc _ ≤ √X * √(K / n * I₀) := by gcongr
      _ = _ := by
        rw [show K / n * I₀ = K * I₀ / n by ring, Real.sqrt_div' _ hn0.le, mul_comm]

/-- **The mass of the density in the strip is `1 + O(n^{-1/2})`** (M19, 3.5). -/
theorem exists_abs_setIntegral_strip_sub_one_le {D L G : ℝ → ℝ → ℝ} {a : ℝ → ℝ}
    {v₁ c₀ C a₀ a₂ : ℝ} (h : IsStripData D L G a v₁ c₀ C a₀ a₂) {χ : ℝ → ℝ} {v₂ v₃ : ℝ}
    (hχ : IsStripCutoff χ v₁ v₂ v₃) {M : ℝ} (hM : 0 ≤ M) :
    ∃ K : ℝ, 0 < K ∧ ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ n ≥ n₀, ∀ k : ℕ, (k : ℝ) ≤ M * √n →
      IntegrableOn (fun p : ℝ × ℝ => χ p.1 * stripW D L G n k p.1 p.2) (strip v₁) ∧
      |(∫ p in strip v₁, χ p.1 * stripW D L G n k p.1 p.2) - 1| ≤ K / √n := by
  have hv₂₁ : v₂ < v₁ := hχ.v₂_lt.trans hχ.v₃_lt
  obtain ⟨c₁, K, _, hc₁, hK, _, n₀, hn₀, H⟩ := h.exists_split hχ.v₂_pos hv₂₁ hM
  set I₀ := ∫ p in strip v₁, Real.exp (-|p.1|)
  set m : ℝ → ℝ := fun u => (1 + |u|) ^ 6 * Real.exp (-(1 / 2) * u ^ 2) with hm
  have hm0 : ∀ u, 0 ≤ m u := fun u => by positivity
  set J := ∫ u, m u
  have hK0 := stripK_pos
  refine ⟨stripK * (2 * π * (K * J)) + stripK * (2 * π * (J / c₁)) + K * I₀ + 1, by positivity,
    n₀, hn₀, ?_⟩
  intro n hn k hk
  have hn1 : 1 ≤ n := hn₀.trans hn
  have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hn0 : (0 : ℝ) < n := by linarith
  have hs : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn0
  have hsn : √(n : ℝ) ≤ n := by
    nlinarith [Real.one_le_sqrt.2 hn1', Real.mul_self_sqrt hn0.le]
  obtain ⟨Hw, Hr, Ht, B, _, HB⟩ := H n hn k hk
  set U := c₁ * √n with hUdef
  have hU0 : 0 < U := by positivity
  have hUU : -U ≤ U := by linarith
  set P := stripRegion a n k U
  have hPm : MeasurableSet P := h.measurableSet_stripRegion n k U
  have hPs : P ⊆ strip v₁ := stripRegion_subset hv₂₁ Hr
  have hSm := measurableSet_strip (v₁ := v₁)
  have hV : ∀ u θ, |u| ≤ U → |stripV a n k u θ| ≤ v₁ := fun u θ hu => (Hw u θ hu).1.trans hv₂₁.le
  set ρ : ℝ × ℝ → ℝ := fun p => χ p.1 * stripW D L G n k p.1 p.2 with hρ
  have cρ : ContinuousOn ρ (Ici (-v₁) ×ˢ univ) :=
    (hχ.cont.comp continuous_fst).continuousOn.mul (h.continuousOn_stripW n k)
  have hρ0 : ∀ p, 0 ≤ ρ p := fun p => mul_nonneg (hχ.nonneg _) (stripW_nonneg _ _ _ _)
  have hρW : ∀ p, ρ p ≤ stripW D L G n k p.1 p.2 := fun p =>
    mul_le_of_le_one_left (stripW_nonneg _ _ _ _) (hχ.le_one _)
  have iρ : IntegrableOn ρ (strip v₁) := integrableOn_strip_of_le cρ fun p hp => by
    rw [Real.norm_of_nonneg (hρ0 p)]; exact (hρW p).trans (HB _ _ (le_of_lt hp.1))
  refine ⟨iρ, ?_⟩
  change |(∫ p in strip v₁, ρ p) - 1| ≤ _
  have hTs : strip v₁ \ P ⊆ strip v₁ := sdiff_subset
  have t2 : ∫ p in strip v₁ \ P, ρ p ≤ K / n * I₀ :=
    setIntegral_tail_le (hSm.diff hPm) hTs (iρ.mono_set hTs) (by positivity) fun p hp =>
      (hρW p).trans (Ht p hp)
  have t0 : 0 ≤ ∫ p in strip v₁ \ P, ρ p := integral_nonneg hρ0
  -- the region
  set w := stripw D L G a n k
  have cw : ContinuousOn (fun q : ℝ × ℝ => w q.1 q.2) (Icc (-U) U ×ˢ Icc 0 (2 * π)) :=
    h.continuousOn_stripw hn1 hV
  have e1 : ∫ p in P, ρ p = stripK * ∫ q in Icc (-U) U ×ˢ Icc 0 (2 * π), w q.1 q.2 := by
    have h1 := (h.setIntegral_stripRegion (F := fun _ => (1 : ℝ)) hn1 hU0.le hV
      continuousOn_const).2
    simp only [smul_eq_mul, mul_one] at h1
    rw [setIntegral_rect hU0.le cw, ← h1]
    refine setIntegral_congr_fun hPm fun p hp => ?_
    simp only [hρ, hχ.eq_one _ (abs_le.1 (Hr p hp)).1, one_mul]
  have cE : Continuous fun q : ℝ × ℝ => Real.exp (-2 * q.1 ^ 2) := by fun_prop
  have cm : Continuous fun q : ℝ × ℝ => K / √n * m q.1 := by fun_prop
  have hSc : IsCompact (Icc (-U) U ×ˢ Icc 0 (2 * π)) := isCompact_Icc.prod isCompact_Icc
  have rect : ∀ {f : ℝ → ℝ}, Continuous f →
      ∫ q in Icc (-U) U ×ˢ Icc 0 (2 * π), f q.1 = 2 * π * ∫ u in -U..U, f u := fun {f} hf => by
    rw [setIntegral_rect (f := fun q => f q.1) hU0.le (hf.comp continuous_fst).continuousOn]
    simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    rw [intervalIntegral.integral_const_mul]
  have r1 : |(∫ q in Icc (-U) U ×ˢ Icc 0 (2 * π), w q.1 q.2) -
      2 * π * ∫ u in -U..U, Real.exp (-2 * u ^ 2)| ≤ 2 * π * (K / √n * J) := by
    rw [← rect (f := fun u => Real.exp (-2 * u ^ 2)) (by fun_prop),
      ← integral_sub (cw.integrableOn_compact hSc) (cE.continuousOn.integrableOn_compact hSc)]
    refine (abs_integral_le_integral_abs).trans ?_
    calc _ ≤ ∫ q in Icc (-U) U ×ˢ Icc 0 (2 * π), K / √n * m q.1 := by
          refine setIntegral_mono_on
            ((cw.sub cE.continuousOn).abs.integrableOn_compact hSc)
            (cm.continuousOn.integrableOn_compact hSc) hSc.measurableSet fun q hq => ?_
          refine (Hw q.1 q.2 (abs_le.2 hq.1)).2.1.trans ?_
          rw [mul_assoc]
          have h1 : (1 + |q.1|) ^ 3 ≤ (1 + |q.1|) ^ 6 :=
            pow_le_pow_right₀ (by linarith [abs_nonneg q.1]) (by norm_num)
          simp only [hm]
          gcongr
          nlinarith [sq_nonneg q.1]
      _ = 2 * π * (K / √n * ∫ u in -U..U, m u) := by
          rw [rect (f := fun u => K / √n * m u) (by fun_prop),
            intervalIntegral.integral_const_mul]
      _ ≤ _ := by
          gcongr
          rw [intervalIntegral.integral_of_le hUU]
          exact setIntegral_le_integral integrable_moment (ae_of_all _ hm0)
  -- the Gaussian integral
  have iE : Integrable fun u : ℝ => Real.exp (-2 * u ^ 2) := integrable_exp_neg_mul_sq two_pos
  have g1 : |(∫ u in -U..U, Real.exp (-2 * u ^ 2)) - √(π / 2)| ≤ J / U := by
    rw [← integral_gaussian 2, intervalIntegral.integral_of_le hUU, abs_sub_comm,
      ← setIntegral_compl measurableSet_Ioc iE,
      abs_of_nonneg (integral_nonneg fun u => (Real.exp_pos _).le), ← integral_div]
    have i3 : Integrable fun u => m u / U := integrable_moment.div_const U
    refine (setIntegral_mono_on iE.integrableOn i3.integrableOn measurableSet_Ioc.compl
      fun u hu => ?_).trans (setIntegral_le_integral i3 (ae_of_all _ fun u => by positivity))
    have hu' : U ≤ |u| := by
      by_contra h1
      have := abs_lt.1 (not_le.1 h1)
      exact hu ⟨this.1, this.2.le⟩
    rw [le_div_iff₀ hU0, mul_comm]
    have h1 : 1 + |u| ≤ (1 + |u|) ^ 6 := le_self_pow₀ (by linarith [abs_nonneg u]) (by norm_num)
    have h2 : U ≤ (1 + |u|) ^ 6 := by linarith
    simp only [hm]
    gcongr
    nlinarith [sq_nonneg u]
  have hone : stripK * (2 * π * √(π / 2)) = 1 := by
    have h1 : √(2 * π) = 2 * √(π / 2) := by
      rw [show 2 * π = 2 ^ 2 * (π / 2) by ring, Real.sqrt_mul (by positivity),
        Real.sqrt_sq two_pos.le]
    have h2 : √(π / 2) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
    rw [stripK, h1]
    field_simp
  rw [← integral_inter_add_sdiff hPm iρ, inter_eq_right.2 hPs, e1]
  set I := ∫ q in Icc (-U) U ×ˢ Icc 0 (2 * π), w q.1 q.2
  set E := ∫ u in -U..U, Real.exp (-2 * u ^ 2)
  set T := ∫ p in strip v₁ \ P, ρ p
  have e2 : stripK * I + T - 1 =
      stripK * (I - 2 * π * E) + stripK * (2 * π * (E - √(π / 2))) + T := by
    linear_combination hone
  rw [e2]
  refine (abs_add_three _ _ _).trans ?_
  rw [abs_mul, abs_mul, abs_mul (2 * π), abs_of_pos hK0, abs_of_pos Real.two_pi_pos,
    abs_of_nonneg t0]
  have t3 : T ≤ K / √n * I₀ := t2.trans (by gcongr)
  calc _ ≤ stripK * (2 * π * (K / √n * J)) + stripK * (2 * π * (J / U)) + K / √n * I₀ := by
        gcongr
    _ = (stripK * (2 * π * (K * J)) + stripK * (2 * π * (J / c₁)) + K * I₀) / √n := by
        rw [hUdef]; field_simp
    _ ≤ _ := div_le_div_of_nonneg_right (by linarith) hs.le

end Edge
end CS
