# M20. The exterior chart from a `C²` boundary

**Answer: yes.** `∃ ψ ρ₀, IsExteriorChart (droplet Q) ν ψ ρ₀` follows from `IsEdgeParam (droplet Q) ν γ L` and the conditions on `Q` which `EdgePotential` already has.
The proof below uses neither Carathéodory's theorem, nor the Jordan curve theorem, nor the library's Schwarz reflection. From Tau Ceti it needs the Riemann mapping theorem, one criterion of simple connectivity and the
gradient estimate for harmonic functions; all are compiled in the store, with standard axioms. The estimate is about 1300 lines of Lean (range 1000–1800), in 10 almost independent lemmas.
Status: **proved in Lean** (`CountingStatistics/Edge/Chart/`), after an independent review of this proof (`reviews/rv22_M20.md`). The review gives seven short clarifications R1–R7, which the Lean files follow; read E2, E5, E8 and E10 together with them.
In Lean `SmoothEdgePotential` has `boundary : ∃ γ L, IsEdgeParam (droplet Q) ν γ L` in place of the parameters `γ`, `L`, and the final theorems are in `Edge/Chart/Theorem12.lean`. §§5–6 are the plan made before the implementation.

Notation: `S = droplet Q`, `D = {|ζ| < 1}`, `d(z) = infDist z S`, `σ` the equilibrium measure, `s̃ = frostmanPot Q = 2∫log|z-w|dσ(w) + c`, `∂ = ½(∂ₓ - i∂ᵧ)`, `ΔQ = qLap Q = ∂∂̄Q`.

## 1. Statement

```lean
theorem exists_isExteriorChart {Q : ℂ → ℝ} {ν : ℂ → ℂ} {γ : ℝ → ℂ} {L : ℝ}
    (hQ : ContDiff ℝ 2 Q)
    (hg : ∃ η : ℝ, 0 < η ∧ ∃ R : ℝ, ∀ z : ℂ, R ≤ ‖z‖ → (1 + η) * Real.log (‖z‖ ^ 2) ≤ Q z)
    (han : AnalyticOnNhd ℝ Q (frontier (droplet Q)))
    (hpos : ∀ z ∈ frontier (droplet Q), 0 < qLap Q z)
    (hγ : IsEdgeParam (droplet Q) ν γ L) :
    ∃ (ψ : ℂ → ℂ) (ρ₀ : ℝ), IsExteriorChart (droplet Q) ν ψ ρ₀
```

Consequence for Theorem 1.2. New structure, with no conformal map in it:

```lean
structure SmoothEdgePotential (Q : ℂ → ℝ) (ν : ℂ → ℂ) (γ : ℝ → ℂ) (L : ℝ) : Prop where
  contDiff : ContDiff ℝ 2 Q
  growth : ∃ η : ℝ, 0 < η ∧ ∃ R : ℝ, ∀ z : ℂ, R ≤ ‖z‖ → (1 + η) * Real.log (‖z‖ ^ 2) ≤ Q z
  analytic : AnalyticOnNhd ℝ Q (frontier (droplet Q))
  qLap_pos : ∀ z ∈ droplet Q, 0 < qLap Q z
  predroplet_eq : predroplet Q = droplet Q
  boundary : IsEdgeParam (droplet Q) ν γ L

theorem SmoothEdgePotential.exists_edgePotential (h : SmoothEdgePotential Q ν γ L) :
    ∃ ψ ρ₀, EdgePotential Q ν ψ ρ₀
```

The conclusions of `theorem12_droplet`, `_uniform`, `_tendstoUniformlyOn` contain `ν` but not `ψ`, `ρ₀`; so `obtain ⟨ψ, ρ₀, h'⟩` gives the new versions in one line each.

**On the hypotheses.**
* `IsEdgeParam S ν γ L` says: `∂S` is one closed simple `C²` curve parametrised by arc length, and `S` is on its inner side (`side`). With `S` compact this is "simply connected with smooth boundary" (p. 7), with `C²` for smooth.
* That `Sᶜ` is connected is **not** a hypothesis: it follows (E1). Nor is `S` connected.
* `side` and `ν` cannot be dropped from "`∂S` is a `C²` Jordan curve" for a general closed `S` (`S = ∂S` is a counterexample to `side`). If one wants a statement without `ν`, define `ν` by `normal_eq`; not needed here.
* `predroplet Q = droplet Q` and `ΔQ > 0` inside `S` are not used for the chart.
* Converse, already proved: `IsExteriorChart.exists_isEdgeParam` (`Edge/Geometry.lean`). So, for these `Q`, the two assumptions are equivalent, and by the way `C²` implies real analytic for `∂S`.

## 2. Idea

Let `ψ : {|ζ| > 1} → Sᶜ` be the exterior Riemann map. Near `∂S`, outside `S`, there is a holomorphic `Σ` with `Σ(z) - z̄ → 0` uniformly as `z → ∂S` (one-sided Schwarz function).
So `f = ψ` and `g = Σ∘ψ` are holomorphic for `1 < |ζ| < R` and `g - f̄ → 0` **uniformly** as `|ζ| → 1`: for this one needs only that `ψ` is proper (`d(ψ(ζ)) → 0`), not that it is continuous up to the circle.
Cauchy's formula then extends `f` across the circle (E6). Continuity up to the boundary comes out of the proof instead of going into it. The `C²` boundary is used at the end, through cones (E7), for `ψ' ≠ 0` and injectivity on the circle.

## 3. Proof

### E1. Topology of `S` (`S` compact, `IsEdgeParam S ν γ L`)
Claim: `Sᶜ` is connected, `∂S` is preconnected, `S̊ ≠ ∅`.
1. `∂S = range γ`, `γ` continuous: preconnected.
2. Let `r` be a tube radius (`exists_isTubeRadius`), `T = {γ(s) + ρν(γ(s)) : 0 < ρ < r}`: image of `ℝ × (0,r)` by a continuous map, so preconnected; `T ⊆ Sᶜ` by `side`.
3. Let `z ∈ Sᶜ`, `V` its component in `Sᶜ`: open, `≠ ∅`, `≠ ℂ`, so there is `a ∈ ∂V`. `a ∉ Sᶜ` (otherwise the component of `a` meets `V`, equals `V`, and `a ∈ V`, which is open). So `a ∈ S ∩ closure Sᶜ = ∂S`.
4. Take `z' ∈ V`, `|z' - a| < r`. By `exists_coord`, `z' = γ(s) + ρν(γ(s))`, `|ρ| = infDist z' ∂S < r`; `z' ∉ S` gives `ρ > 0`, so `z' ∈ T`. Then `T ⊆ V`. All components contain `T ≠ ∅`: there is only one.
5. `p = γ(0) - (r/2)ν(γ(0)) ∈ S`. If `p ∈ ∂S`, `p = γ(s) + 0·ν(γ(s))` and injectivity of the tube gives `-r/2 = 0`. So `p ∈ S̊`.

Library: `IsEdgeParam.exists_isTubeRadius`, `.exists_coord`, `continuous_tubeMap` (`EdgeTheorem/Tube.lean`), `IsPreconnected.subset_connectedComponentIn`, `IsOpen.connectedComponentIn`. **100–130 lines.**

### E2. The exterior Riemann map, in the coordinate `s = 1/ζ`
Fix `z₀ ∈ S̊`, `J(z) = 1/(z - z₀)`, `U = {0} ∪ J(Sᶜ)`. Claim: there is `g : D → U` holomorphic bijective, `g(0) = 0`, `g'(0) ≠ 0`.
1. `U` is open: at `ω ≠ 0`, `ω ∈ U ⇔ z₀ + 1/ω ∉ S`, an open condition; at `0`, because `S` is bounded.
2. `U` is bounded, since `|z - z₀| ≥ ε` on `Sᶜ`. So `Uᶜ` is unbounded and `U ≠ ℂ`.
3. `J(Sᶜ)` is connected and `J(Sᶜ) ⊆ U ⊆ closure J(Sᶜ)` (`Sᶜ` is unbounded): `U` is connected.
4. `∂U = J(∂S)`: if `ω ∈ ∂U` then `ω ∉ U`, `ω ≠ 0`, `z = z₀ + 1/ω ∈ S ∩ closure Sᶜ`; conversely by continuity of `J` at `z ∈ ∂S` (`z ≠ z₀`). So `∂U` is preconnected.
5. `U` is simply connected: `TauCeti.isSimplyConnected_of_isPreconnected_frontier`.
6. `TauCeti.riemannMapping_normalized` at `0 ∈ U`: `f : U → D` bijective holomorphic, `f(0) = 0`, `f'(0) > 0`. `g = f⁻¹` (`exists_bijOn_ball_differentiableOn_invFunOn` shows how the inverse is holomorphic: `DifferentiableOn.invFunOn`). `g'(0) = 1/f'(0)`.

Put `ψ(ζ) = z₀ + 1/g(1/ζ)`, `|ζ| > 1`: holomorphic, injective, `ψ({|ζ| > 1}) = Sᶜ`, and `ψ(ζ)/ζ → c = 1/g'(0) ≠ 0` at `∞`. **130–170 lines.**

### E3. `ψ` is proper
Claim: for `ε > 0` there is `τ > 0` with `d(ψ(ζ)) < ε` if `1 < |ζ| < 1 + τ`.
*Proof.* `K = U ∖ {ω ≠ 0 : infDist (z₀ + 1/ω) S < ε}`. Then `K` is the complement of the open set `{ω ≠ 0 : infDist (z₀ + 1/ω) S < ε}` (this set contains `Uᶜ`), so closed, and `K ⊆ U` is bounded: compact.
`f(K)` is a compact subset of `D`, so `f(K) ⊆ {|s| ≤ 1 - τ'}`. If `|s| > 1 - τ'`, `g(s) ∉ K`. ∎ **40–60 lines.**

### E4. The gradient of `s̃` at the boundary
Claim: there is `C` with `|∇s̃(z) - ∇Q(z)| ≤ C d(z)` for `z ∉ S`, `d(z) ≤ 1/4`.
1. `s̃` is harmonic on `Sᶜ` (`TauCeti.harmonicOnNhd_integral_mul_of_measure_compl_eq_zero`, as in `Contact.lean`, `harmonicOnNhd_frostmanPot_comp`, with the identity instead of the chart).
2. `CS.Edge.exists_sub_frostmanPot_le` and `frostmanPot_le` (`Edge/LemmaA.lean`, **already proved, no chart in the hypotheses**): `0 ≤ Q - s̃ ≤ C₁d²` on `Sᶜ`, `d ≤ 1/2`.
3. Let `d = d(z) > 0`; `B(z,d) ⊆ Sᶜ` and `d(·) ≤ 2d ≤ 1/2` there. `v(y) = s̃(y) - Q(z) - ∇Q(z)·(y-z)` is harmonic in `B(z,d)`, `|v| ≤ |s̃ - Q| + |Q - T₁Q| ≤ (4C₁ + C₂)d²`, `C₂` from `Q ∈ C²` on the compact `{d ≤ 1/2}`.
4. Gradient estimate with `ρ = d/2`, dimension 2: `|∇v(z)| ≤ (2²·2/ρ)(4C₁ + C₂)d² = 16(4C₁ + C₂)d`, and `∇v(z) = ∇s̃(z) - ∇Q(z)`. ∎

Library: `InnerProductSpace.HarmonicOnNhd.norm_fderiv_le_of_norm_le`. **80–110 lines.**

### E5. The one-sided Schwarz function
Claim: there are `δ > 0` and `Σ` holomorphic on `{z ∉ S : d(z) < δ}` such that for `ε > 0` there is `δ' > 0` with `|Σ(z) - z̄| ≤ ε` if `z ∉ S`, `d(z) < δ'`.
1. `h = ∂s̃` is holomorphic on `Sᶜ` (`HarmonicAt.differentiableAt_complex_partial`); by E4, `h(z) → ∂Q(a)` as `z → a ∈ ∂S`, `z ∉ S`.
2. Polarization with `L = ∂S` (`CS.exists_polarization`): `V ⊆ ℂ²` open, `Q₂` holomorphic on `V`, `Q₂(z,z̄) = Q(z)` near `∂S`. `G = ∂₁Q₂`. Differentiating `Q₂(z,z̄) = Q(z)` along `1` and `i`: `Qₓ = A + B`, `Qᵧ = i(A - B)`, `A = ∂₁Q₂`, `B = ∂₂Q₂`; so `G(a,ā) = ∂Q(a)`.
   And `∂₂G(a,ā) = polB0 Q₂ a ā = ΔQ(a) ≠ 0` (`hasDerivAt_polB0`, `polB0_antiDiag_eq_qLap`).
3. `Φ(z,w) = (z, G(z,w))` on `V`. On the compact `K = {(a,ā) : a ∈ ∂S}` it is injective (first coordinate) and `Φ'` is invertible, so it is locally injective at the points of `K`.
   **`Set.InjOn.exists_mem_nhdsSet` (Mathlib): `Φ` is injective on an open `N ⊇ K`**; shrink `N` so that `N ⊆ V`, `∂₂G ≠ 0` on `N`. Then `Φ : N → Φ(N)` is an open partial homeomorphism with holomorphic inverse (`map_nhds_eq_of_equiv`, `ofContinuousOpenRestrict`, `hasStrictFDerivAt_symm`).
4. `Σ(z) = ` second coordinate of `Φ⁻¹(z, h(z))`, where `(z,h(z)) ∈ Φ(N)`: holomorphic, no gluing.
5. Let `ε > 0`. For `a ∈ ∂S`: as `z → a`, `z ∉ S`, `(z,h(z)) → (a,∂Q(a)) = Φ(a,ā)`, so there is an open `O_a ∋ a` with `(z,h(z)) ∈ Φ(N)` and `|Σ(z) - z̄| < ε` for `z ∈ O_a ∖ S`.
   `∂S` is compact, so `∪O_a` contains `{infDist · ∂S < δ'}` (`IsCompact.exists_thickening_subset_open`); for `z ∉ S`, `infDist z S` is attained on `∂S` (`exists_mem_frontier_infDist_compl_eq_dist`). ∎

This avoids `TauCeti/Analysis/Complex/ImplicitFunction.lean`, which is not compiled in the store. **200–280 lines** (2: 50; 3: 100; 4–5: 80).

### E6. Extension across the circle, without continuity up to it
Claim: `f`, `g` holomorphic on `1 < |ζ| < R`, `sup_{|ζ|=r}|g - f̄| → 0` as `r ↓ 1`, `1 < R' < R`. There is `F` holomorphic on `1/R' < |ζ| < R'` with `F = f` on `1 < |ζ| < R'`.
Formula, with `C_u(t) = ∮_{|w|=R'} u(w)/(w-t) dw` (holomorphic for `|t| < R'`):

`F(ζ) = (1/2πi)·( C_f(ζ) - ζ⁻¹·conj C_{g/w}(1/ζ̄) )`.

*Proof.* Holomorphy: `ζ ↦ conj(C(1/ζ̄))` is holomorphic for `|ζ| > 1/R'`. Fix `ζ`, `1 < |ζ| < R'`, and `1 < r < |ζ|`.
1. Cauchy on `r ≤ |w| ≤ R'`: `2πi f(ζ) = C_f(ζ) - ∮_{|w|=r} f(w)/(w-ζ) dw`.
2. `|∮_{|w|=r}(f - ḡ)/(w-ζ)dw| ≤ 2πr·sup_{|w|=r}|f - ḡ|/(|ζ|-r) → 0` as `r → 1`.
3. On `|w| = r`, `w̄ = r²/w`: `conj ∮_{|w|=r} ḡ(w)/(w-ζ)dw = -∮_{|w|=r} g(w)·r²/(w(r²-ζ̄w)) dw`.
4. The integrand is `w⁻¹` times a function holomorphic for `r ≤ |w| ≤ R'` (the pole `r²/ζ̄` has modulus `< r`), so `|w| = r` can be replaced by `|w| = R'` (`circleIntegral_sub_center_inv_smul_eq_of_differentiable_on_annulus_off_countable`).
5. `r → 1`: `|r² - ζ̄w| ≥ |ζ|R' - r² ≥ R' - 1 > 0` for `|w| = R'` and `r² ≤ |ζ|`, so the limit is `∮_{|w|=R'} g(w)/(w(1-ζ̄w))dw = -ζ̄⁻¹C_{g/w}(1/ζ̄)`.
6. Hence `2πi f(ζ) = C_f(ζ) + conj(-ζ̄⁻¹C_{g/w}(1/ζ̄))`. ∎ (Checked by hand for `f = g = 1` and for `f = 1/ζ, g = ζ`.)

Library: `CS.Edge.circleIntegral_sub_circleIntegral_eq`, `differentiableOn_circleIntegral_sub_inv` (`Edge/CircleExtension.lean`). **140–200 lines.**

**Application.** `R` with `d(ψ(ζ)) < δ` for `1 < |ζ| < R` (E3), `f = ψ`, `g = Σ∘ψ`. So `Ψ` := `ψ` on `|ζ| > 1`, `F` on `1/R' < |ζ| ≤ 1`, is holomorphic on `|ζ| > 1/R'`.

### E7. Cones
Claim: `a ∈ ∂S`, `κ > 0`. For `z` near `a`: `Re((z-a)·conj ν(a)) < -κ|z-a|` implies `z ∈ S`.
*Proof.* `a = γ(s₀)`, `t = |z-a|`, `z = γ(s) + ρν(γ(s))`, `|ρ| = infDist z ∂S ≤ t` (`exists_coord`). `|γ(s) - a| ≤ 2t`; moving `s` by a period, `|s - s₀| ≤ 2t/c`, `c` of `exists_chord_ge`. With `K` the Lipschitz constant of `γ'`:
`|γ(s) - a - (s-s₀)γ'(s₀)| ≤ K(2t/c)²`, `Re(γ'(s₀)conj ν(a)) = Re i = 0`, `|ν(γ(s)) - ν(a)| ≤ 2Kt/c`. So `|Re((z-a)conj ν(a)) - ρ| ≤ C t²`, `C = 4K/c² + 2K/c`.
If `t < min(κ/C, r)`, then `ρ ≤ -κt + Ct² < 0`, and `z ∈ S` by `side`. ∎ **70–100 lines.**

### E8. `Ψ(∂D) = ∂S`, `Ψ' ≠ 0` on the circle, and the normal
1. `|ζ| = 1`: `Ψ(ζ) ∈ closure Sᶜ` and `d(Ψ(ζ)) = 0` (E3 and continuity), so `Ψ(ζ) ∈ ∂S`. Conversely `a ∈ ∂S` is a limit of `ψ(ζ_n)`; `ζ_n` is bounded (`ψ → ∞` at `∞`), a limit `ζ*` has `|ζ*| = 1` (otherwise `a = ψ(ζ*) ∉ S`), and `Ψ(ζ*) = a`.
2. Let `|ζ₀| = 1`, `a = Ψ(ζ₀)`, `n = ν(a)`, `|n| = 1`. `Ψ` is not constant near `ζ₀` (injective on `|ζ| > 1`): `Ψ(ζ) - a = (ζ-ζ₀)^m k(ζ)`, `m ≥ 1`, `k(ζ₀) ≠ 0` (`AnalyticAt.exists_eventuallyEq_pow_smul_ne_zero_iff`). `B := ζ₀^m k(ζ₀) n̄ ≠ 0`.
3. **(*)** `Re(B e^{imβ}) ≥ 0` for `|β| < π/2`. For `ζ = ζ₀(1 + te^{iβ})`, `t > 0`: `|ζ|² = 1 + 2t cos β + t² > 1`, so `Ψ(ζ) ∉ S`; and `(Ψ(ζ)-a)n̄ = t^m(Be^{imβ} + o(1))`. If `Re(Be^{imβ}) < 0`, E7 with `κ = -Re(Be^{imβ})/(2|B|)` gives `Ψ(ζ) ∈ S` for small `t`: contradiction.
4. `m = 1`: if `m ≥ 2`, `β = 0, ±2π/(3m)` are in `(-π/2,π/2)`; the three numbers `Be^{imβ}` have sum 0, so by (*) all real parts are 0; but `Re B = Re(Be^{2πi/3}) = 0` gives `B = 0`: contradiction. So `Ψ'(ζ₀) = k(ζ₀) ≠ 0`. (This covers the cusp `m = 2` and `m ≥ 3` at once.)
5. `m = 1` in (*) with `β → ±π/2`: `Im B = 0`, `Re B ≥ 0`. So `ζ₀Ψ'(ζ₀)n̄ = |Ψ'(ζ₀)|`, i.e. `ν(a) = ζ₀Ψ'(ζ₀)/|Ψ'(ζ₀)|`: this is `normal_eq`. ∎ **140–190 lines.**

### E9. `Ψ` is injective on the circle
Let `ζ₁ ≠ ζ₂` on the circle, `Ψ(ζ₁) = Ψ(ζ₂) = a`, `n = ν(a)`. Let `e_j` be the local inverse of `Ψ` at `ζ_j`. By E8, `t ↦ e_j(a + tn)` has derivative `n/Ψ'(ζ_j) = ζ_j/|Ψ'(ζ_j)|` at 0, so `|e_j(a+tn)|² = 1 + 2t/|Ψ'(ζ_j)| + o(t) > 1` for small `t > 0`.
The points `e_1(a+tn)`, `e_2(a+tn)` are different for small `t` (they tend to `ζ₁`, `ζ₂`), are in `|ζ| > 1` and have the same image: contradiction with the injectivity of `ψ`. ∎ Library: `HasStrictDerivAt.localInverse`, `.to_localInverse`. **50–80 lines.**

### E10. The end
1. In the coordinate `s`: `Γ(s) = g(s)` for `|s| < 1`, `Γ(s) = 1/(Ψ(1/s) - z₀)` for `1 ≤ |s| < 1 + η₀`; `Ψ ≠ z₀` near the circle because `z₀ ∉ ∂S`. `Γ` is holomorphic on `|s| < 1 + η₀`.
2. `Γ` is injective on the **compact** disc `|s| ≤ 1` (E2 inside; E9 on the circle; `∂S ∩ Sᶜ = ∅` mixed) and locally injective at its points (`Γ' ≠ 0`: E8 on the circle; injective holomorphic inside).
   `Set.InjOn.exists_mem_nhdsSet` + `exists_thickening_subset_open`: injective on `|s| < 1 + η₁`.
3. `ρ₀ := 1/(1 + min(η₀,η₁))`: `Ψ` is holomorphic and injective on `|ζ| > ρ₀`. `tendsto_div`, `image_exterior` from E2, `image_circle`, `normal_eq` from E8. ∎

**90–130 lines**, and 40 for `SmoothEdgePotential` and the new forms of the three theorems.

## 4. Library

Axioms "std" = `propext, Classical.choice, Quot.sound`, checked with `#print axioms`; ".olean" = in the store at the pinned version. Paths are in `TauCeti/Analysis/Complex/` if nothing else is said.

**Used**

| Name | File | Statement | .olean | axioms |
|---|---|---|---|---|
| `TauCeti.isSimplyConnected_of_isPreconnected_frontier` | `Conformal/SimplyConnected` | `U` open connected, `∂U` preconnected, `Uᶜ` unbounded ⇒ simply connected | yes | std |
| `TauCeti.riemannMapping_normalized` | `Conformal/RiemannMapping/Normalization` | Riemann map with `f z₀ = 0`, `f' z₀ > 0` (`IsNormalizedRiemannMapOn`), and unique | yes | std |
| `TauCeti.riemannMapping`, `exists_bijOn_ball_differentiableOn_invFunOn` | `Conformal/RiemannMapping/Existence` | Riemann map; with holomorphic inverse | yes | std |
| `InnerProductSpace.HarmonicOnNhd.norm_fderiv_le_of_norm_le` | `Analysis/InnerProductSpace/Harmonic/Decay` | `‖u‖ ≤ M` on `B(x,2ρ)` ⇒ `‖∇u(x)‖ ≤ 2ⁿnM/ρ` | yes | std |
| `TauCeti.harmonicOnNhd_integral_mul_of_measure_compl_eq_zero` | `Analysis/InnerProductSpace/Laplacian/ParametricIntegral` | harmonic parameter integrals (already used in `Contact.lean`) | yes | std |

`TauCeti.Contour.Cycle.isLocallyConstant_windingNumber` is **not** used by `isSimplyConnected_of_isPreconnected_frontier`, `riemannMapping_normalized`, `riemannMapping`, nor by the gradient estimate: checked by walking through all the constants in the proof terms (`scratch/ExteriorChart/Dep.lean`, `Dep2.lean`, with a positive control).
The first one does use the version for one curve, `ContinuousOn.isLocallyConstant_windingNumber_of_integer`.

From the project (std axioms checked for the first four): `CS.exists_polarization`, `CS.Edge.exists_sub_frostmanPot_le`, `IsEdgeParam.exists_coord`, `IsEdgeParam.exists_isTubeRadius`; also `frostmanPot_le`, `polB0_antiDiag_eq_qLap`, `hasDerivAt_polB0`, `exists_chord_ge`, `exists_deriv2_bound`, and two lemmas of `CircleExtension.lean`.

**Looked at and not needed**

| Topic | Name and file | .olean | axioms |
|---|---|---|---|
| Carathéodory | `TauCeti.exists_continuousOn_closedBall_bijOn_ball_of_locallyConnectedSpace_frontier_of_mem` (`Conformal/Caratheodory`): `U` open, bounded, simply connected, `∂U` locally connected ⇒ `g : D → U` continuous on the closed disc, `g 0 = p` | yes | std |
| Jordan curve theorem | `IsJordanCurve.not_isPreconnected_compl`, `.frontier_connectedComponentIn` (`PlaneSeparation/JordanCurve`) | yes | std |
| Jordan domains | `IsJordanDomain.isSimplyConnected`, `IsJordanCurve.isJordanDomain_filledHull_sdiff` (`Conformal/Jordan/Domain`) | yes | std (first one) |
| Schoenflies, exterior of a Jordan curve | `IsJordanCurve.exists_homeomorph_image_sphere` (`Conformal/Jordan/Schoenflies`), `Conformal/Jordan/{Complement,Unbounded,…}`. "Unbounded" there means curves **through** `∞`, not our case | **no** | not checked |
| Reflection, real axis | `TauCeti.exists_differentiableOn_eqOn_conj_of_symmetric` (`Conformal/Reflection/Principle`). Needs `f` continuous up to the axis | yes | std |
| Reflection, circles | `differentiableOn_circleSchwarzReflection_of_symmetric` (`Conformal/Reflection/Circle/Principle`). Circle to circle: not our case | **no** | not checked |
| Implicit function | `TauCeti.exists_jointImplicitFunction_of_eventually_differentiableAt` (`ImplicitFunction`), local; replaced by step 3 of E5 | **no** | not checked |
| `EvenReflection`, `LocalNormalForm` | not useful here (`z ↦ w(\|Im\|)` reflection; `f - f(z₀) = (z-z₀)^m k` is in Mathlib) | yes | not checked |
| `Germ/*` | rings of germs, not useful | **no** (the files directly in `Germ/`) | not checked |

Fallback for E6: Carathéodory gives `ψ` continuous up to the circle, then `ψ + Σ∘ψ` and `(ψ - Σ∘ψ)/i` are real on the circle and one can use the real-axis reflection after a Cayley map or `exp`. It costs the local connectivity of `J(∂S)` and the change of variables: longer than E6.

## 5. Costs and risks

| Step | Lines | Risk |
|---|---|---|
| E1 topology | 100–130 | low |
| E2 Riemann map | 130–170 | low–medium: `invFunOn`, sets |
| E3 properness | 40–60 | low |
| E4 gradient | 80–110 | low (the hard part is already in `LemmaA.lean`) |
| E5 Schwarz function | 200–280 | **medium–high** |
| E6 extension | 140–200 | medium |
| E7 cones | 70–100 | low–medium |
| E8 derivative and normal | 140–190 | medium: `o(1)` with cones |
| E9 injectivity on the circle | 50–80 | low |
| E10 assembly | 130–170 | medium: piecewise functions |
| **Total** | **1080–1490** | plan for up to 1800 |

The line counts are estimates by comparison with the files of `Edge/` (`Contact.lean`, `Geometry.lean`, `CircleExtension.lean`), not measurements.

**Riskiest step: E5**, points 2–3 (derivatives in `ℂ²`, the inverse of `Φ`, `∂₁Q₂` as an analytic function of two variables). The mathematics is elementary; the risk is only the amount of work. E6 is next: its formula is not in the library, but it was checked by hand on two examples and the two Cauchy lemmas exist.
No step needs a theorem that is missing in the store.

**Dependencies.** E1, E2+E3, E4, E5 (given E4), E6, E7, E8+E9 (given the statement of E7) can be done in parallel; E10 at the end. E6 and E8–E9 are statements without `Q`. Suggested files: `Edge/Chart/{Topology,RiemannMap,Gradient,Schwarz,CircleReflection,Cone,Boundary,Main}.lean`.

## 6. Recommendation

**Do it**, after `Edge/Main.lean` is finished and after a review of this proof. It changes the hypothesis of Theorem 1.2 from the existence of a conformal chart to the one printed in the paper (and weaker: `C²` instead of smooth), and nothing in the present files has to be changed.
**No intermediate version**: assuming that `∂S` is a real analytic Jordan curve would replace only E4–E5 (about 300–400 lines; `Σ` would come from the parametrization) and it is not the hypothesis of the paper.
If the work has to stop, the natural fallback is to keep `IsExteriorChart` as it is; E1–E3 and E6–E9 do not depend on `Q` and are reusable.
