/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import CountingStatistics.EdgeTheorem.Curve

/-!
# Tubular coordinates around the boundary of the droplet (Theorem 1.2, corrected)

`blueprint/M12_EdgeTheorem.md` §3. The map `Ψ(s, ρ) = γ s + ρ ν(γ s)`, written on `ℂ` as
`tubeMap γ x = γ(Re x) - i (Im x) γ'(Re x)`:

* its derivative and Jacobian determinant, `|det DΨ(s, ρ)| = |1 + ρ κ(s)| ∈ [1 - K|ρ|, 1 + K|ρ|]`
  (`κ = Im(conj γ' γ'')` the curvature);
* injectivity on `ℝ/Lℤ × (-r, r)` for small `r` (`IsTubeRadius`, `exists_isTubeRadius`), which
  is the claim "`h_n` is a diffeomorphism … by the inverse function theorem" of p. 6;
* every point is `γ s + ρ ν(γ s)` with `|ρ| = dist(z, ∂S)` (nearest point);
* the change of variables `∫_{Ψ(D)} g = ∫_0^L ∫_{-r}^{r} |det DΨ| g∘Ψ`;
* the description of `edgeTube`, `edgeDilation` (11)–(12) in these coordinates, their
  measurability, and the coordinate formula for integrals over `B ∩ S^{√2 ε}_{Q,n}`
  (`lintegral_inter_edgeTube`), with the scaling `ρ = ξ / √(n ΔQ(γ s))`.
-/

open MeasureTheory Metric Set Filter Complex Function
open scoped ENNReal NNReal Topology Real ComplexConjugate

namespace CS

variable {Q : ℂ → ℝ} {S : Set ℂ} {ν : ℂ → ℂ} {γ : ℝ → ℂ} {L : ℝ}

/-! ## The tubular-coordinate map -/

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
    tubeMap γ ⟨s, ρ⟩ = γ s + (ρ : ℂ) * ν (γ s) := by
  rw [tubeMap, hγ.normal_eq]; ring

theorem hasFDerivAt_tubeMap (hγ : IsEdgeParam S ν γ L) (x : ℂ) :
    HasFDerivAt (tubeMap γ) (tubeDeriv γ x) x := by
  sorry

theorem continuous_tubeMap (hγ : IsEdgeParam S ν γ L) : Continuous (tubeMap γ) := by
  sorry

/-- The determinant of `h ↦ (Re h) a + (Im h) b` is `Re a Im b - Im a Re b`. -/
theorem det_reCLM_smulRight_add_imCLM_smulRight (a b : ℂ) :
    (reCLM.smulRight a + imCLM.smulRight b : ℂ →L[ℝ] ℂ).det = a.re * b.im - a.im * b.re := by
  sorry

/-- `det DΨ(s, ρ) = -(1 + ρ Im(conj γ'(s) γ''(s)))`. -/
theorem det_tubeDeriv (hγ : IsEdgeParam S ν γ L) (x : ℂ) :
    (tubeDeriv γ x).det = -(1 + x.im * (conj (deriv γ x.re) * deriv (deriv γ) x.re).im) := by
  sorry

theorem continuous_det_tubeDeriv (hγ : IsEdgeParam S ν γ L) :
    Continuous fun x => (tubeDeriv γ x).det := by
  sorry

/-- `1 - K|ρ| ≤ |det DΨ(s, ρ)| ≤ 1 + K|ρ|` when `|γ''| ≤ K`. -/
theorem abs_det_tubeDeriv_mem (hγ : IsEdgeParam S ν γ L) {K : ℝ}
    (hK : ∀ s, ‖deriv (deriv γ) s‖ ≤ K) (x : ℂ) :
    1 - K * |x.im| ≤ |(tubeDeriv γ x).det| ∧ |(tubeDeriv γ x).det| ≤ 1 + K * |x.im| := by
  sorry

/-! ## Injectivity of tubular coordinates -/

/-- `r` is an admissible radius for tubular coordinates: `S` lies on the side `ρ ≤ 0` of the
normal segments of length `r`, and `(s, ρ) ↦ γ s + ρ ν(γ s)` is injective on
`ℝ/Lℤ × (-r, r)`. -/
def IsTubeRadius (S : Set ℂ) (ν : ℂ → ℂ) (γ : ℝ → ℂ) (L r : ℝ) : Prop :=
  0 < r ∧ (∀ s ρ : ℝ, |ρ| < r → (γ s + (ρ : ℂ) * ν (γ s) ∈ S ↔ ρ ≤ 0)) ∧
    ∀ s₁ s₂ ρ₁ ρ₂ : ℝ, |ρ₁| < r → |ρ₂| < r →
      γ s₁ + (ρ₁ : ℂ) * ν (γ s₁) = γ s₂ + (ρ₂ : ℂ) * ν (γ s₂) →
        ρ₁ = ρ₂ ∧ ∃ k : ℤ, s₂ = s₁ + k * L

theorem IsTubeRadius.mono {r r' : ℝ} (h : IsTubeRadius S ν γ L r) (hr' : 0 < r')
    (hle : r' ≤ r) : IsTubeRadius S ν γ L r' :=
  ⟨hr', fun s ρ hρ => h.2.1 s ρ (hρ.trans_le hle),
    fun s₁ s₂ ρ₁ ρ₂ h₁ h₂ => h.2.2 s₁ s₂ ρ₁ ρ₂ (h₁.trans_le hle) (h₂.trans_le hle)⟩

/-- The local estimate behind injectivity: with `h = |s₁ - s₂|`,
`|Ψ(s₁, ρ₁) - Ψ(s₂, ρ₂)| ≥ max(h, |ρ₁ - ρ₂|) - K h (h + |ρ₁|)`. -/
theorem IsEdgeParam.norm_tube_sub_ge (hγ : IsEdgeParam S ν γ L) {K : ℝ}
    (hK : ∀ s s', ‖deriv γ s - deriv γ s'‖ ≤ K * |s - s'|) (s₁ s₂ ρ₁ ρ₂ : ℝ) :
    max |s₁ - s₂| |ρ₁ - ρ₂| - K * |s₁ - s₂| * (|s₁ - s₂| + |ρ₁|) ≤
      ‖(γ s₁ + (ρ₁ : ℂ) * ν (γ s₁)) - (γ s₂ + (ρ₂ : ℂ) * ν (γ s₂))‖ := by
  sorry

/-- Tubular coordinates are injective on a thin tube (p. 6: "`h_n` is a diffeomorphism"). -/
theorem IsEdgeParam.exists_isTubeRadius (hγ : IsEdgeParam S ν γ L) :
    ∃ r : ℝ, IsTubeRadius S ν γ L r := by
  sorry

/-- Nearest point: every `z` is `γ s + ρ ν(γ s)` with `s ∈ [0, L)` and `|ρ| = dist(z, ∂S)`. -/
theorem IsEdgeParam.exists_coord (hγ : IsEdgeParam S ν γ L) (z : ℂ) :
    ∃ s ∈ Ico 0 L, ∃ ρ : ℝ, |ρ| = infDist z (frontier S) ∧ z = γ s + (ρ : ℂ) * ν (γ s) := by
  sorry

/-- Change of variables to tubular coordinates. -/
theorem lintegral_image_tubeMap (hγ : IsEdgeParam S ν γ L) {r : ℝ}
    (hr : IsTubeRadius S ν γ L r) {g : ℂ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ z in tubeMap γ '' (Ico 0 L ×ℂ Ioo (-r) r), g z =
      ∫⁻ s in Ico 0 L, ∫⁻ ρ in Ioo (-r) r,
        ENNReal.ofReal |(tubeDeriv γ ⟨s, ρ⟩).det| * g (tubeMap γ ⟨s, ρ⟩) := by
  sorry

/-- One-dimensional linear change of variables. -/
theorem lintegral_image_mul_left {c : ℝ} (hc : 0 < c) {I : Set ℝ} (hI : MeasurableSet I)
    (f : ℝ → ℝ≥0∞) :
    ∫⁻ ρ in (c * ·) '' I, f ρ = ENNReal.ofReal c * ∫⁻ ξ in I, f (c * ξ) := by
  sorry

/-! ## The tube `S^δ_{Q,n}` and the dilation `A_n(δ)` in tubular coordinates -/

theorem edgePoint_eq (n : ℕ) (z₀ : ℂ) (ξ : ℝ) :
    edgePoint Q ν n z₀ ξ = z₀ + ((ξ / √(n * qLap Q z₀) : ℝ) : ℂ) * ν z₀ := by
  rw [edgePoint, mul_comm]

/-- `edgeTube` parametrised by arc length. -/
theorem edgeTube_eq (hγ : IsEdgeParam S ν γ L) (n : ℕ) (δ : ℝ) :
    edgeTube Q S ν n δ = {w | ∃ s t : ℝ, |t| < |δ| ∧
      w = γ s + ((t / √(2 * n * qLap Q (γ s)) : ℝ) : ℂ) * ν (γ s)} := by
  sorry

theorem edgeTube_mono {n : ℕ} {δ δ' : ℝ} (h : |δ| ≤ |δ'|) :
    edgeTube Q S ν n δ ⊆ edgeTube Q S ν n δ' := by
  rintro w ⟨z, hz, t, ht, rfl⟩
  exact ⟨z, hz, t, ht.trans_le h, rfl⟩

theorem measurableSet_edgeTube (hS : EdgeGeometry Q S ν γ L) (n : ℕ) (δ : ℝ) :
    MeasurableSet (edgeTube Q S ν n δ) := by
  sorry

theorem measurableSet_edgeDilation (hS : EdgeGeometry Q S ν γ L) (n : ℕ) (δ : ℝ) :
    MeasurableSet (edgeDilation Q S ν n δ) := by
  unfold edgeDilation
  split_ifs
  · exact hS.isClosed.measurableSet.union (measurableSet_edgeTube hS n δ)
  · exact hS.isClosed.measurableSet.diff (measurableSet_edgeTube hS n δ)

/-- Points of `S^δ_{Q,n}` are at distance `< |δ| / √(2 n a₀)` from `∂S`. -/
theorem infDist_lt_of_mem_edgeTube (hS : EdgeGeometry Q S ν γ L) {a₀ : ℝ} (ha₀ : 0 < a₀)
    (ha : ∀ s, a₀ ≤ qLap Q (γ s)) {n : ℕ} (hn : 0 < n) {δ : ℝ} {z : ℂ}
    (hz : z ∈ edgeTube Q S ν n δ) : infDist z (frontier S) < |δ| / √(2 * n * a₀) := by
  sorry

/-- Points at distance `< ε / √(n a₁)` from `∂S` lie in `S^{√2 ε}_{Q,n}`. -/
theorem mem_edgeTube_of_infDist_lt (hS : EdgeGeometry Q S ν γ L) {a₁ : ℝ}
    (ha : ∀ s, qLap Q (γ s) ≤ a₁) {n : ℕ} (hn : 0 < n) {ε : ℝ} {z : ℂ}
    (hz : infDist z (frontier S) < ε / √(n * a₁)) : z ∈ edgeTube Q S ν n (√2 * ε) := by
  sorry

/-- Membership in `S^δ_{Q,n}` in tubular coordinates. -/
theorem mem_edgeTube_iff (hS : EdgeGeometry Q S ν γ L) {r : ℝ} (hr : IsTubeRadius S ν γ L r)
    {a₀ : ℝ} (ha₀ : 0 < a₀) (ha : ∀ s, a₀ ≤ qLap Q (γ s)) {n : ℕ} (hn : 0 < n) {δ : ℝ}
    (hδ : |δ| / √(2 * n * a₀) ≤ r) {s ρ : ℝ} (hρ : |ρ| < r) :
    γ s + (ρ : ℂ) * ν (γ s) ∈ edgeTube Q S ν n δ ↔ |ρ| * √(2 * n * qLap Q (γ s)) < |δ| := by
  sorry

/-- Membership in `A_n(δ)` in the coordinates `ξ` of Lemma 1.3: `ξ < δ/√2` inside,
`ξ > δ/√2` outside (the value `ξ = δ/√2` is a null set). -/
theorem edgePoint_mem_edgeDilation (hS : EdgeGeometry Q S ν γ L) {r : ℝ}
    (hr : IsTubeRadius S ν γ L r) {a₀ : ℝ} (ha₀ : 0 < a₀) (ha : ∀ s, a₀ ≤ qLap Q (γ s)) {n : ℕ}
    (hn : 0 < n) {δ : ℝ} (hδ : |δ| / √(2 * n * a₀) ≤ r) {s ξ : ℝ}
    (hξ : |ξ| / √(n * qLap Q (γ s)) < r) :
    (ξ < δ / √2 → edgePoint Q ν n (γ s) ξ ∈ edgeDilation Q S ν n δ) ∧
      (δ / √2 < ξ → edgePoint Q ν n (γ s) ξ ∉ edgeDilation Q S ν n δ) := by
  sorry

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
            G (edgePoint Q ν n (γ s) ξ) := by
  sorry

end CS
