# M18. The kernel estimates in the bulk: proof of `CS.KernelEstimates`

Goal: under the hypotheses of Theorem 1.1 only (`Q` is `C²`, growth (2), real analytic with `ΔQ > 0` on `U = S̊_Q`),
`KernelEstimates Q (obstacle Q) U (fun n => corrKernel Q n (orthoPolys Q n))`.
Hence `theorem11_droplet`, `theorem11_hausdorff_droplet`, `prop51_droplet`, `cor58_droplet` lose the hypothesis `hE`.

**The hypothesis is true as formulated**: §§1–8 prove it. Points looked at: `C, ε, d, V, Q₂` may depend on `L`; `n ≥ n₀` only (so `n₀ ≥ 1`, and `C/n` is harmless);
no lower bound of `ΔQ` near `∂U` is needed; (17) is for all `z ∈ ℂ`, also outside the droplet; `d` is a small number, not the distance to `∂U`.

Sources: Berman–Berndtsson–Sjöstrand (local kernel), Ameur–Hedenmalm–Makarov (∂̄ with the obstacle function), Berndtsson/Lindholm (decay). In one variable the
local part becomes ONE application of Pompeiu's formula (§5), and no property of minimal solutions is used: any solution with the estimate is enough.

Notation. `dA = dx dy/π`. `∂∂̄ = ¼Δ` (`qLap`, `ddbar`). `ω` = the variable in the place of `ζ̄`. `k_w(z) = Σ_{j<n} p_j(z) conj p_j(w)` (no weights), so
`K_n(z,w) = e^{-n(Q(z)+Q(w))/2} k_w(z)`. `⟨f,g⟩ = ∫ f ḡ e^{-nQ} dA`, `‖·‖` its norm. `𝒫_n` = polynomials of degree `< n`. `q(w) = ⟨q, k_w⟩` for `q ∈ 𝒫_n`; `‖k_w‖² = k_w(w)`.
`C, c > 0` never depend on `n ≥ n₀`, nor on points in the fixed compacts.

## 0. Dependencies
The general facts on `∂̄` are copied from other formalizations of the same author (Apache-2.0), with a provenance header: `Complex/Dbar`-type basics, `Complex/WeakDbar`, `Complex/CauchyTransform`,
`Complex/LocalEstimates` (only the `L²` sub-mean inequality), `Dbar/Duality`, `Dbar/Hormander` into `CountingStatistics/Foundations/`.
Used: `integral_ddbar…`, `exists_isWeakDbarSol_setLIntegral_le` (Hörmander, `C²` weight `ψ`, continuous `0 < Λ ≤ ∂∂̄ψ`), Weyl's lemma `IsWeakDbarSol.exists_differentiableOn_ae_eq`, Pompeiu `cauchyTransform_dbar`,
`ofReal_pi_mul_sq_mul_norm_sq_le_setLIntegral_ball`.

## 1. The droplet lies in the coincidence set (`BulkKernel/Frostman.lean`)
**1.1** `droplet Q ⊆ predroplet Q` (`Q` continuous, growth (2)). Let `σ` be the minimiser, `V(z) = ∫ log|z-w| dσ(w) ∈ [-∞,∞)`, `I(μ) = -∬ log|z-w| + ∫Q dμ`.
For a disc `B`, let `ν` be its normalised area; `I(ν) < ∞` and all the mixed energies are finite. `I((1-t)σ + tν) ≥ I(σ)` for `0 ≤ t ≤ 1` is a quadratic polynomial in `t`, so the derivative at `0` is `≥ 0`:
`∫ (Q - 2V) dν ≥ ∫ (Q - 2V) dσ =: c`. Put `s = 2V + c`. Then `⨍_B s ≤ ⨍_B Q` for every disc.
`s` is subharmonic (`V` is usc by Fatou, the area sub-mean inequality of `log|· - w|` and Tonelli). So `s(x) ≤ ⨍_{B(x,r)} s ≤ ⨍_{B(x,r)} Q → Q(x)`: **`s ≤ Q` everywhere**, and `s ≤ log|z|² + O(1)` as `σ` has compact support. So `s` is admissible, `s ≤ Q̌`.
Also `∫ (Q - s) dσ = 0` with `Q - s ≥ 0` lsc: the open set `{Q - s > 0}` is `σ`-null, hence disjoint from `supp σ`. On `supp σ`: `Q = s ≤ Q̌ ≤ Q`. ∎
(Mixed energies: `Equilibrium/LogKernel.lean`, `integral_log_norm_sub_smul_add_smul_prod`; finiteness: `Equilibrium/{Energy,Existence}.lean`.)

## 2. A `C²` subharmonic minorant (`BulkKernel/Mollify.lean`)
`ρ(y) = Real.smoothTransition (1 - ‖y‖²)` divided by its integral (`C^∞`, radial and nonincreasing in `‖y‖`, support in the closed unit disc; NOT Mathlib's `ContDiffBump`, which is an arbitrary choice and not provably radial); `ρ_δ` its rescaling with `δ = 1/n`; `Φ_n = Q̌ * ρ_δ`.
**2.1** Let `L' ⊂ U` be compact. For `n ≥ n₀`: (a) `Φ_n ∈ C^∞` and `∂∂̄Φ_n ≥ 0`; (b) `Φ_n ≤ Q + C_R/n` on `|z| ≤ R`; (c) `Φ_n ≤ log|z|² + C` for `|z| ≥ 2`; (d) `Φ_n ≥ Q - C/n` on `L'`; (e) `∂∂̄Φ_n ≥ c > 0` on `L'`, `c = c(L')`; (f) `Φ_n ≥ Q̌` everywhere.
*Proof.* `Q̌` is usc and `≥ log(1+|z|²) - C`, so locally bounded. (b): `Q̌ ≤ Q` and `Q` is Lipschitz on compacts. (c): the growth of `Q̌` (and `log|z-y|² ≤ log|z|² + 1`). (d): `Q̌ = Q` on `U` (1.1) and the Lipschitz bound.
(a),(e): **Lemma 2.2** if `f` is `C²` near `x` and `⨍_{B(x,r)} f ≥ f(x) + a r²/2` for all small `r`, then `∂∂̄f(x) ≥ a`. [If `∂∂̄f < a - η` near `x`, then `g = (a-η)|z-x|² - f` is subharmonic near `x`, so `⨍f ≤ f(x) + (a-η)r²/2`; contradiction.]
For all discs `⨍_{B(x,r)} Q̌ ≥ Q̌(x)`, and `⨍_{B(x,r)} Q̌ ≥ Q̌(x) + a r²/2` for `x` in a neighbourhood of `L'`, `r` small, `a = min ∂∂̄Q` on a larger compact of `U`. Both pass to `Φ_n` by Fubini.
(f): layer cake: `ρ_δ = ∫_0^∞ 1_{ρ_δ > t} dt`, the sets `{ρ_δ > t}` are discs centred at `0` or empty, and `Q̌(z) ≤ ⨍_{B(z,r)} Q̌`. ((f) is used only in §8.)

## 3. Hörmander for polynomials (`BulkKernel/PolyDbar.lean`)
**3.1** `L' ⊂ U` compact, `c = c(L')` of 2.1(e). There are `C, n₀` such that for `n ≥ n₀`, `θ : ℂ → ℝ` of class `C²`, `0 ≤ θ`, constant on a neighbourhood of every point off `L'`, `|∂∂̄θ| ≤ cn/4`, `g ∈ C¹_c(ℂ)` with `supp ∂̄g ⊆ L'`,
there is `q ∈ 𝒫_n` with `∫ |g - q|² e^{-nQ-2θ} dA ≤ (C/n) ∫ |∂̄g|² e^{-nQ-2θ} dA`.
*Proof.* `ψ = nΦ_n + 2θ + log(1+|z|²)`, `C²`; `∂∂̄ log(1+|z|²) = (1+|z|²)^{-2} > 0`, so `Λ := ∂∂̄ψ` is continuous, positive everywhere, and `≥ cn/2` on `L'`.
Hörmander on `Ω = ℂ`: `∂̄u = ∂̄g`, `∫|u|²e^{-ψ} ≤ (2/cn)∫|∂̄g|²e^{-ψ} ≤ (C/n)∫|∂̄g|²e^{-nQ-2θ}` by 2.1(d).
`g - u` is weakly holomorphic, so a.e. an entire `q`. *Degree*: `θ` is bounded, so for fixed `n`, `e^{-ψ} ≥ c_n (1+|z|²)^{-n-1}`, and `∫|q|²(1+|z|²)^{-n-1} < ∞`; the sub-mean inequality on `B(z,|z|/2)` gives `|q(z)|² ≤ C|z|^{-2}|z|^{2n+2} o(1)`, `q = o(|z|^n)`, so `q ∈ 𝒫_n`.
*Weight*: `nΦ_n + log(1+|z|²) ≤ nQ + C`: on `|z| ≤ R` by 2.1(b); for `|z| ≥ R`, `nQ - nΦ_n - log(1+|z|²) ≥ nη log|z|² - nC - log(2|z|²) ≥ 0` if `log R² ≥ max(1, 2C/η)` and `n ≥ 4/η`. ∎

## 4. Pointwise bounds (`BulkKernel/SubMean.lean`)
**4.1** `K` compact, `n ≥ 1`, `w ∈ K`, `f` holomorphic on `B = B(w, 1/√n)`: `|f(w)|² e^{-nQ(w)} ≤ Cn ∫_B |f|² e^{-nQ} dA`. [`h(ζ) = Q(w) + 2∂Q(w)(ζ-w)`; `|Q - Re h| ≤ C/n` on `B` as `Q ∈ C²`; sub-mean inequality for `f e^{-nh/2}`.]
**4.2** So `k_w(w) ≤ Cn e^{nQ(w)}`, `w ∈ K`. [`f = k_w`, `‖k_w‖² = k_w(w)`.]

## 5. Local reproduction (`BulkKernel/LocalKernel.lean`)
`Q₂` the polarization, `B₀ = ∂₁∂₂Q₂`, `B₁ = ½∂₁∂₂ log B₀`. Fix `z` in a compact of `U`; everything is for `ζ ∈ D = B(z,ρ)`, `ω ∈ D* = B(z̄,ρ)`, `ρ` and all bounds uniform in `z`.
- `θ'(ζ,ω) = [∂₂Q₂(ζ,ω) - ∂₂Q₂(z,ω)]/(ζ-z)`, value `B₀(z,ω)` at `ζ = z` (a `dslope`); holomorphic in each variable, bounded, `|θ'| ≥ c` for `ρ` small.
- `V₁ = (1 - B₀(z,ω)/θ')/(ζ-z)` (a `dslope`). At `ζ = z`: `V₁(z,ω) = ½ ∂₁B₀(z,ω)/B₀(z,ω)`, since `θ' = B₀ + ½∂₁B₀·(ζ-z) + O((ζ-z)²)`. So `∂_ω V₁(z,ω) = B₁(z,ω)`.
- `h = (∂_ωV₁ - B₁(z,ω))/(ζ-z)` (a `dslope`), `V₂ = h/θ'`, `W = V₁ + V₂/n`. All bounded with their `∂_ω`: Schwarz' lemma for the quotients, Cauchy's estimate for `∂_ω`, on slightly smaller discs.

**5.1 (algebra)** `nθ'(1 - (ζ-z)W) + ∂_ωW = nB₀(z,ω) + B₁(z,ω) + (1/n)∂_ωV₂`.
[`1-(ζ-z)V₁ = B₀/θ'`, so the left side is `nB₀ - (ζ-z)h + ∂_ωV₁ + ∂_ωV₂/n`, and `(ζ-z)h = ∂_ωV₁ - B₁`.]
**5.2 (Pompeiu)** `χ` a cutoff, `χ = 1` on `B(z,ρ/4)`, `supp χ ⊂ B(z,ρ/2)`, `u` holomorphic on `D`, `φ(ζ) = Q(ζ) - Q₂(z,ζ̄)`; note `∂̄φ = ∂₂Q₂(ζ,ζ̄) - ∂₂Q₂(z,ζ̄) = (ζ-z)θ'(ζ,ζ̄)` and `φ(z) = 0`.
Apply `F(z) = -∫ ∂̄F(ζ)/(ζ-z) dA(ζ)` to `F = χ u e^{-nφ}(1 - (ζ-z)W(ζ,ζ̄))`. With 5.1:
`u(z) = ∫ χu (nB₀(z,ζ̄) + B₁(z,ζ̄)) e^{-nφ} dA + (1/n)∫ χu ∂_ωV₂ e^{-nφ} dA - ∫ u ∂̄χ e^{-nφ} [1/(ζ-z) - W] dA`.
**5.3** `|e^{-nφ(ζ)}| e^{nQ(ζ)/2} ≤ e^{nQ(z)/2} e^{-cn|ζ-z|²}` on `supp χ` (`PolarizationBounds.abs_re_exponent_le`). Cauchy–Schwarz: the last two terms are at most `C e^{nQ(z)/2}‖u‖ (n^{-1}n^{-1/2} + e^{-cn}) ≤ C n^{-3/2} e^{nQ(z)/2} ‖u‖`.

## 6. (14)–(15) (`BulkKernel/FirstOrder.lean`)
`z` in a compact neighbourhood `L'' ⊂ U` of `L`, `A_z(ζ) = conj[(nB₀(z,ζ̄)+B₁(z,ζ̄)) e^{nQ₂(z,ζ̄)}]`, holomorphic on `D`. 5.2–5.3 with `u = k_w`, `w ∈ L`, and `‖k_w‖ ≤ C√n e^{nQ(w)/2}`:
`k_w(z) = ⟨k_w, χA_z⟩ + O(1/n) e^{n(Q(z)+Q(w))/2}`.
3.1 with `θ = 0`, `g = χA_z`: `q ∈ 𝒫_n`, `‖χA_z - q‖² ≤ (C/n)∫|A_z|²|∂̄χ|²e^{-nQ} ≤ C e^{nQ(z)} e^{-cn}` (5.3, `|ζ-z| ≥ ρ/4`). So `⟨k_w, χA_z⟩ = ⟨k_w, q⟩ + ⟨k_w, χA_z - q⟩ = conj q(w) + O(e^{-cn})e^{n(Q(z)+Q(w))/2}`.
If `|z-w| < ε := ρ/8`, then `A_z - q` is holomorphic on `B(w,1/√n)`, where `χ = 1`, and 4.1 gives `|A_z(w) - q(w)| ≤ C e^{-cn} e^{n(Q(z)+Q(w))/2}`.
So `k_w(z) = conj A_z(w) + O(1/n)e^{n(Q(z)+Q(w))/2}`; times `e^{-n(Q(z)+Q(w))/2}` this is `|K_n - firstOrderKernel| ≤ C/n`. ∎

## 7. Decay in `L²` (`BulkKernel/Decay.lean`)
`w ∈ L`, `2d < dist(L, Uᶜ)`, `L'` = the closed `d`-neighbourhood of `L`. `s(ζ) = √(|ζ-w|²+1/n)`, `χ₀` a bump, `1` on `B(w,d/2)`, support in `B̄(w,d)`, `G = χ₀ s + (1-χ₀)·2d`, `θ = ε√n G`.
For `n ≥ n₀`: `|∇G| ≤ C`, `|∂∂̄G| ≤ C√n`, `G = 2d` off `B(w,d)`, `G ≥ min(d/2, |ζ-w|)` , `θ ≤ 3ε` on `B(w,2/√n)`. So 3.1 applies to `θ` for `ε` small.
**7.1** `J := ∫|k_w|² e^{2θ} e^{-nQ} dA ≤ C n e^{nQ(w)} =: C X²`.
*Proof.* `χ₁ = 0` on `B(w,1/√n)`, `1` off `B(w,2/√n)`, `|∇χ₁| ≤ C√n`. `χ₁k_we^{2θ}` is not compactly supported, but equals `e^{2θ(∞)}k_w ∈ 𝒫_n` off `B(w,d)`; apply 3.1 to `g = χ₁k_we^{2θ} - e^{2θ(∞)}k_w`, supported in `B̄(w,d)`, and add the polynomial back.
So `q ∈ 𝒫_n`, `u = χ₁k_we^{2θ} - q`, `Y := ∫|u|²e^{-nQ-2θ} ≤ (C/n)∫|k_w|²|∂̄(χ₁e^{2θ})|²e^{-nQ-2θ} ≤ C(ε²J + X²)`, by `|∂̄(χ₁e^{2θ})| ≤ 2|∂̄θ|e^{2θ} + |∂̄χ₁|e^{2θ}`, `|∂̄θ| ≤ Cε√n`, and 4.2 on `supp ∂̄χ₁` where `θ ≤ 3ε`.
`I := ∫χ₁|k_w|²e^{2θ}e^{-nQ} = ⟨q,k_w⟩ + ⟨u,k_w⟩ = q(w) + ⟨u,k_w⟩`. On `B(w,1/√n)`, `q = -u`: 4.1 gives `|q(w)| ≤ C X √Y`. And `|⟨u,k_w⟩| ≤ √Y√J`.
`J ≤ I + CX² ≤ C(ε√J + X)(√J + X) + CX²`, so `J ≤ CεJ + CX√J + CX²`, and `J < ∞` (`θ` bounded): for `ε` small `J ≤ CX²`. ∎

## 8. (17) (`BulkKernel/OffDiag.lean`)
**8.1** `K` compact: `|k_w(z)|² ≤ C n X² e^{-2θ(z)} e^{nQ(z)}`, `z ∈ K`, by 4.1 (`θ` varies by at most `Cε` on `B(z,1/√n)`).
**8.2 (cheap form, enough for all the theorems)** `Qc' := min(Q, log⁺|z|² + C₂)`. `BulkPotential Q Qc' U` holds. `Qc'` must not depend on `L`: first `R₁ ≥ 1` with `U ⊂ B(0,R₁)` (`U ⊆ predroplet Q`, compact: `isCompact_predroplet`), then `C₂`, then `Qc'`. `B̄(w,d) ⊂ U ⊂ B(0,R₁)`; `k_w(z)/z^{n-1}` is holomorphic near `∞`, so for `|z| ≥ R₁` the maximum principle and 8.1 on `|z| = R₁` give `|k_w(z)|² ≤ CnX²e^{-2θ(∞)} e^{n(C₂ + log|z|²)}`, with `C₂ ≥ max_{|z|≤R₁} Q`; with 8.1 for `|z| ≤ R` and
`(1+η)log|z|² ≥ log|z|² + C₂` for `|z| ≥ R`: `|k_w|² ≤ CnX²e^{-2θ}e^{nQc'}` everywhere. As `θ ≥ ε√n min(d/2,|z-w|)`, this is (17) with `Qc'`: `KernelEstimates Q Qc' U K`. `Bulk.lean`/`Canonical.lean` take any `Qc`, so the theorems follow without 8.3.
**8.3 (as printed, `Qc = Q̌`)** Let `M = CnX²e^{-2θ(∞)}`, `s = (1/n)log(|k_w|²/M)`, `b = (2/n)(θ(∞)-θ) ≥ 0`, supported in `B̄(w,d)`, `|∂∂̄b| ≤ Cε`. By 8.1–8.2 `s ≤ Q + b` everywhere. For `ε` small `Φ_n - b` has `∂∂̄ ≥ 0` everywhere (2.1(a),(e)).
`t = ½s + ½(Φ_n - b) - C/n` is subharmonic, `≤ ½(Q+b) + ½(Q-b) = Q` (first replace `Φ_n` by its bound: `Φ_n ≤ Q + C/n` also for large `|z|`, by growth), and `≤ log|z|² + O(1)`. So `t ≤ Q̌`, and with 2.1(f): `s ≤ 2Q̌ - Φ_n + b + 2C/n ≤ Q̌ + b + 2C/n`. Hence `|k_w|² ≤ C M e^{nb}e^{nQ̌} = CnX²e^{-2θ}e^{nQ̌}`, and
`|K_n(z,w)| ≤ Cn e^{-θ(z)} e^{-n(Q(z)-Q̌(z))/2}`: (17) with `ε` and `d/2`. ∎

## 9. The polarization (`BulkKernel/Complexify.lean`)
**9.1** `L ⊂ U` compact: there are `ε > 0`, `V` open, `Q₂` analytic on `V` as in `KernelEstimates.firstOrder`.
*Local*: at `z₀ ∈ U`, `Q(z₀+h) = Σ_m p_m(h,…,h)`, `p_m` real `m`-linear, `‖p_m‖ ≤ Cr^{-m}`. For `(a,b) ∈ ℂ²` put `x = (a+b)/2`, `y = (a-b)/(2i)` and `P_m(a,b) = Σ_{S⊆[m]} x^{|S|}y^{m-|S|}p_m(1_S, i_{Sᶜ})`, `|P_m(a,b)| ≤ ‖p_m‖(|x|+|y|)^m ≤ ‖p_m‖(|a|+|b|)^m`; the series of polynomials converges locally uniformly on a polydisc, so the sum is analytic (Tau Ceti: Osgood, `differentiableOn_tsum_of_summable_norm`), and for `b = ā`, `x,y` are real and it is `Q(z₀+a)`.
*Gluing*: polydiscs `B(w,r_w) × B(w̄,r_w)`. The intersection of two of them is `D × D*`, `D` convex; if not empty it contains some `(z,z̄)`, and the two functions agree on `{(z,z̄) : z ∈ D}`, so everywhere on it (`CS.eq_zero_of_forall_real₂` near a point, then the identity theorem). `V` = the union over `w ∈ L`, `Q₂` by choice, `ε` a Lebesgue number of the cover of `L` by `B(w,r_w/2)`.

## 10. Assembly (`BulkKernel/Main.lean`)
`kernelEstimates_droplet`; the four theorems without `hE` keep their names (the versions with `hE` stay in `Canonical.lean`).

## 11. Where the Lean proof differs from this document
Everything is proved in Lean (25 Dec 2026), without `sorry`. Differences:
- **§1**: the Frostman-type argument uses disc averages of the logarithmic potential, not circle averages.
- **§2**: the mollifier is a radial kernel built from `Real.smoothTransition` (`radialMollify`), and the gain
  comes from `SubMeanUsc.lean`: a sub-mean value inequality with a gain `a|y|²` for upper semicontinuous functions.
- **§8**: 8.2 is not used. (17) is proved directly with `Q̌` (`OffDiag.lean`): the competitor is
  `(1/2n)(log(|k_w|² + η) - log 2M + nΦ + 2θ - B)`, which is real valued and `C²` thanks to `η > 0`, so no logarithm of zero appears.
- **§9**: the local complexification and the gluing are the Tau Ceti theorem `AnalyticOnNhd.exists_complexification`.
- **§10**: the assembly is stated for any open `U ⊆ predroplet Q` (`kernelEstimates_of_subset_predroplet`); the droplet is a corollary.
- **§3**: the weight added for strict positivity is `½ log(1+|z|²)`, not `log(1+|z|²)`.

## Order of work and risk
Risk: §5 (three `dslope`s with uniform bounds and `∂_ω`), then §3, §7. Easy: §4, §6 after §5. Independent of each other: §1; §2; §3 (from the statement of §2); §4; §5; §9.

## Review
Final review of the Lean statements: `reviews/rv19_M18_final.md`.
`reviews/rv18_M18_BulkKernel.md` (independent agent, 25 Dec 2026): no errors, two gaps (the radial bump of §2, the order of `C₂` and `L` in §8.2), both repaired above.
