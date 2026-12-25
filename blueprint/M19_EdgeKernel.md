# M19. Theorem 1.2 for general `Q`, without hypotheses on the kernel

Source: the elementary proof of w3 (`workers/reports/MR5032577-edge-plan.md`, "the plan"), checked in `reviews/rv20_edge_A.md`, `rv20_edge_B.md`.
This document is the version to formalize. Differences from the plan (reviewed: `reviews/rv21_M19_A.md`, `rv21_M19_B.md`): §1 (no Evans–Vasilesco, no use of `Q̌ = u∘φ`), §5 (peeling at `∞` instead of
Gram matrix of polynomials + dimension argument), §8 (Scheffé instead of truncation in `R` and `T`), no `log n` anywhere.

Notation of M18: `dA = dx dy/π`, `qLap = ¼Δ`, `k_w(z) = Σ_{j<n} p_j(z) conj p_j(w)`, `K_n(z,w) = e^{-n(Q(z)+Q(w))/2} k_w(z)`. `S = droplet Q`. `C, c > 0` do not depend on `n`, `k`, nor on the functions `q`, `g`.
`λ = v + iθ`, `ζ = e^λ`, `s = 1/ζ = e^{-λ}`.

## 0. Hypotheses
(H1) `Q ∈ C²(ℂ)`, growth (2). (H2) `predroplet Q = S`, `ΔQ > 0` on `S`. (H3) `Q` real analytic on a neighbourhood of `∂S`.
(H4) chart: `0 < ρ₀ < 1`, `ψ` holomorphic and injective on `{|ζ| > ρ₀}`, `ψ(ζ)/ζ → c ≠ 0` at `∞`, `ψ{|ζ| > 1} = Sᶜ`, `ψ{|ζ| = 1} = ∂S`; outward normal `ν(ψ(ζ)) = ζψ'(ζ)/|ψ'(ζ)|`, `|ζ| = 1`.
Consequences: `ψ' ≠ 0`; `Ω := ψ{|ζ| > ρ₀}` is open; `ψ{ρ₀ < |ζ| ≤ 1} ⊆ S`, `ψ{ρ₀ < |ζ| < 1} ⊆ S̊` (an open subset of `S`); `S̊ ⊆ predroplet Q`.

## 1. Contact on `∂S` (`Edge/Potential.lean`, `Edge/LemmaA.lean`, `Edge/Contact.lean`)
(Version of reviewer A, `reviews/rv21_M19_A.md` 2.1–2.4, where the full proofs are; it replaces a longer argument with balls crossing `∂S`.)
`σ` the equilibrium measure, `s̃(z) = 2∫ log|z-w| dσ(w) + c_Q` (`frostmanPot`), `M_r` its mean on discs (`frostmanMean`).
**1.1** `s̃ ≤ Q̌ ≤ Q` a.e. and at every `z ∉ S`; `Q ≤ M_r` on `S`; `M_r(z) = s̃(z)` if `dist(z,S) ≥ r`; `s̃ - log|z|²` is bounded near `∞`.
**1.2 (Lemma A)** There is `C₁` with `0 ≤ Q - s̃ ≤ C₁ dist(z,S)²` for `z ∉ S`, `dist(z,S) ≤ ½`. *Proof.* `z₀ ∈ S` nearest to `z`, `d` the distance. The mean of `Q - s̃ ≥ 0` over `B(z₀,2d)` is
`≤ Q(z₀) + 4Ad² - M_{2d}(z₀) ≤ 4Ad²`, so its mean over `B(z,d) ⊂ B(z₀,2d)` is `≤ 16Ad²`; `s̃` is harmonic on `B(z,d)`. ∎ (Only `Q ∈ C²` and growth.)
**1.3 (Lemma B)** `u(ζ) = 2log|ζ| + Re 𝒬̂(1/ζ)`, `Re 𝒬̂(1/ζ) = Q(ψ(ζ))` for `|ζ| = 1`. Then `s̃∘ψ = u` on `|ζ| > 1`. *Proof.* `h = s̃∘ψ - u` is harmonic, bounded at `∞`, and tends to 0 at the circle by 1.2; maximum principle for `±h - ε log|ζ|`. ∎
**1.4** `𝔇(v,θ) := Q(ψ(e^λ)) - u(e^λ)`. For `v > 0`: `𝔇 > 0` (`Q̌ < Q` off `S`), and `𝔇 ≤ Cv²` for `0 ≤ v ≤ v'` (1.2). So `𝔇(0,θ) = 0`, `∂_v𝔇(0,θ) = 0`.

## 2. The auxiliary functions (`Edge/CircleExtension.lean`, `Edge/Strip.lean`)
**2.1** `f` real valued and real analytic near the unit circle: there are `ρ₁ < 1` and `F` holomorphic on the disc `{|s| < 1/ρ₁}` with `Re F(1/ζ) = f(ζ)`, `|ζ| = 1`.
*Proof.* Polarization (`exists_polarization`): `f(z) = H(z,z̄)`; `f̃(ζ) = H(ζ,1/ζ)` is holomorphic near the circle and equal to `f` on it. Cauchy's formula on an annulus: `f̃ = F₊ + F₋`, `F₊` holomorphic in `|ζ| < R`, `F₋` in `|ζ| > r`, `F₋(∞) = 0`. `F(s) := F₋(1/s) + conj F₊(s̄)`. On the circle `1/ζ̄ = ζ`. ∎
(`F₋(1/s) = (1/2πi)∮ f̃(w) s/(1 - sw) dw` is holomorphic at `s = 0`. In Lean the splitting is proved with Cauchy integrals on two circles.)
**2.2** `a(θ) := √ΔQ(ψ(e^{iθ}))·|ψ'(e^{iθ})| > 0`, analytic, `2π`-periodic; `0 < a₀ ≤ a ≤ a₁`, `|a'| ≤ a₂`. Functions `𝒬̂, Ê, Ĝ` holomorphic on `{|s| < R₁}`, `1 < e^{v₁} < R₁ ≤ 1/ρ₀`, bounded, with, on `|s| = 1`: `Re 𝒬̂ = Q∘ψ`, `Re Ê = ½ log(a/|ψ'|²)`, `Re Ĝ = -1/(4a²)`.
**2.3 (strip data)** There are `v₁, c₀, C > 0` such that for `v ≥ -v₁`, all `θ`, with `L := 2Re Ê(e^{-λ}) + log|ψ'(e^λ)|² + 2v`, `Γ := 2Re Ĝ(e^{-λ})`:
 (S1) `|𝔇 - 2a²v²| ≤ C|v|³` if `|v| ≤ v₁`; (S2) `𝔇 ≥ c₀v²/(1+|v|)`; (S3) `|L - log a| ≤ C|v|` if `|v| ≤ v₁`, `L ≤ C + 2|v|`; (S4) `|Γ + 1/(2a²)| ≤ C|v|` if `|v| ≤ v₁`, `|Γ| ≤ C`.
*Proof.* (S1): Taylor in `v` (1.4), and at `v = 0` `∂_v²𝔇 = ∂_v²𝔇 + ∂_θ²𝔇 = 4ΔQ|ψ'|² = 4a²` (standard Laplacian `= 4 qLap`, `u` harmonic, `∂_θ²𝔇(0,·) = 0`). (S2): (S1) for `|v| ≤ v₁` small; `𝔇 > 0` on compacts of `v > 0` (H2, 1.4); for large `v`, `Q ≥ (1+η)log|z|²` gives `𝔇 ≥ 2ηv - C`. ∎

## 3. The functions `F_k` and the change of variables (`Edge/Model.lean`)
`F_k(ψ(e^λ)) = (2π)^{-1/4} n^{1/4} exp((n-k)λ + n𝒬̂(e^{-λ})/2 + Ê(e^{-λ}) + (k²/n)Ĝ(e^{-λ}))`, `1 ≤ k ≤ N := ⌈M√n⌉`, on `ψ{|ζ| > e^{-v₁}}`. `t = k/√n ≤ M + 1`.
**3.1** For `f ≥ 0`: `∫_{ψ{|ζ|>e^{-v₁}}} f dA = π⁻¹∫_{v>-v₁}∫_{θ∈[0,2π)} f(ψ(e^λ))|ψ'(e^λ)|²e^{2v} dθdv` (change of variables for the injective map `λ ↦ ψ(e^λ)` on the half-open strip).
**3.2** The density of `|F_k|²e^{-nQ}dA` is `W_k(v,θ) = κ√n exp(-n𝔇 - 2kv + L + (k²/n)Γ)`, `κ = (2π)^{-1/2}π⁻¹`.
**3.3** For fixed `θ` put `v = v_u(θ) := (u - t/(2a(θ)))/(√n a(θ))`. Then `W_k dv = κ w_k(u,θ)du`, and there are `c₁ > 0`, `C`, `n₀` (depending on `M`) with, for `n ≥ n₀`, `|u| ≤ c₁√n`:
`|w_k - e^{-2u²}| ≤ Cn^{-1/2}(1+|u|)³e^{-3u²/2}`, `w_k ≥ C⁻¹e^{-5u²/2}`.
*Proof.* `-2a²nv² - 2kv - t²/(2a²) = -2(√n a v + t/(2a))² = -2u²`; so `w_k = e^{-2u²+err}`, `|err| ≤ C(n|v|³ + (1+t²)|v|) ≤ C_M n^{-1/2}(1+|u|)³` and `≤ u²/2 + C_M` if `c₁` is small (`|v| ≤ C(|u|+M)/√n`). ∎
(`c₁ = min(a₀³/(8C), a₀v₂/2)` does not depend on `M`; only `n₀` and `C_M` do. Order of the choices: `v₁`, then `v₂ < v₃ < v₁` and `χ`, then `c₁`, then `M`, then `n₀(M)`.)
**3.4 (tails)** `∫∫_{v>-v₁, |u|>c₁√n} W_k ≤ C_M/n`: by (S2)–(S4) `W_k ≤ C√n exp(-c₀nv²/(1+|v|) + 2(M+1)√n|v| + 2|v| + C_M)`, and `|v| ≥ c` there. Also `∫∫_{-v₁<v<-v₂}W_k ≤ C_M e^{-cn}`.
**3.5** For a cutoff `0 ≤ χ ≤ 1`, `χ = 1` for `v ≥ -v₂`, `χ = 0` for `v ≤ -v₃`, `0 < v₂ < v₃ < v₁`: `|∫∫χW_k - 1| ≤ C_M n^{-1/2}` (`κ·2π·√(π/2) = 1`).
`⟨f,g⟩_χ := ∫ f ḡ χ e^{-nQ}dA`, `‖·‖_χ`. One weight `χ` for everything.

## 4. The heart (`Edge/Heart.lean`)
**4.1 (contour)** `g` holomorphic on `{|s| < R}`, `g(0) = 0`; `h : ℝ → ℝ` `C¹`, `2π`-periodic, `e^{-h} < R`. Then `∫₀^{2π} g(e^{-(h(θ)+iθ)})(h'(θ)+i)dθ = 0`.
*Proof.* `g(s)/s` (`dslope`) has a primitive `P` on the disc; the integrand is `-(d/dθ)P(e^{-(h+iθ)})`. ∎ So `|∫₀^{2π} g(e^{-(h+iθ)})dθ| ≤ ∫₀^{2π}|h'||g(e^{-(h+iθ)})|dθ`.
**4.2 (real variables)** `F` continuous on `[-U,U]×[0,2π]`, `|∫F(u,θ)dθ| ≤ ε(1+|u|)∫|F(u,θ)|dθ` for `|u| ≤ U`; `w` measurable, `|w - e^{-2u²}| ≤ ε(1+|u|)³e^{-3u²/2}`, `w ≥ c e^{-5u²/2}`. Then `|∫_{|u|≤U}∫F w| ≤ C(c)·ε·(∫∫|F|²w)^{1/2}`.
*Proof.* `|∫∫Fw| ≤ ∫∫|F|(ε(1+|u|)e^{-2u²} + ε(1+|u|)³e^{-3u²/2}) ≤ 2ε∫∫|F|(1+|u|)³e^{-3u²/2} ≤ 2ε(∫∫|F|²w)^{1/2}(∫∫(1+|u|)⁶e^{-3u²}/w)^{1/2}`. ∎
**4.3 (almost orthogonality)** `1 ≤ k ≤ N`, `g` holomorphic on `{|s| < R₁}`, `g(0) = 0`, `X := F_k·g(1/φ)`. Then `|⟨X,F_k⟩_χ| ≤ C_M n^{-1/2}‖X‖_χ`.
*Proof.* `⟨X,F_k⟩_χ = ∫∫ g(e^{-λ})χW_k`, `‖X‖²_χ = ∫∫|g|²χW_k`. Part `|u| ≤ c₁√n` (there `χ = 1`): 4.1 with `h = v_u`, `|v_u'| ≤ C_M n^{-1/2}(1+|u|)`, then 4.2, 3.3. Rest: Cauchy–Schwarz and 3.4 (`g` is bounded on `supp χ`, so `‖X‖_χ < ∞`). ∎

## 5. Peeling at infinity (`Edge/Peeling.lean`)
**5.1 (Hilbert space)** `e_0,…,e_{N-1}`, `x_0,…,x_N` vectors, `c_k ∈ ℂ`, `ε ≥ 0`, `√N ε ≤ δ ≤ 1/16`, `x_k = c_ke_k + x_{k+1}`, `|‖e_k‖² - 1| ≤ ε`, `|⟨x_{k+1},e_k⟩| ≤ ε‖x_{k+1}‖`, and `|⟨y,e_k⟩| ≤ ε‖y‖` for `y ∈ span(e_j, j>k)`.
Then `‖x_N‖ ≤ 2‖x_0‖` and `(Σ|c_k - ⟨x_0,e_k⟩|²)^{1/2} ≤ Cδ‖x_0‖`.
*Proof.* `‖x_k‖² ≥ (1-ε)|c_k|² + ‖x_{k+1}‖² - 2ε|c_k|‖x_{k+1}‖`. Sum over `k < K`: `‖x_0‖² ≥ (1-ε)X_K + ‖x_K‖² - 2δ√X_K·max‖x_j‖`, `X_K = Σ_{k<K}|c_k|²`. `K` = argmax, then `K = N`: `max‖x_j‖² ≤ 2‖x_0‖²`, `X_N ≤ 4‖x_0‖²`.
The same with `≤` for `y = Σ_{j>k}b_je_j`: `‖y‖ ≤ 2(Σ|b_j|²)^{1/2}`; `b_j = conj⟨e_j,e_k⟩` gives `Σ_{j>k}|⟨e_j,e_k⟩|² ≤ 4ε²`, so the off-diagonal Gram matrix has Hilbert–Schmidt norm `≤ 2√2 δ`.
`c_k - ⟨x_0,e_k⟩ = c_k(1-‖e_k‖²) - Σ_{j<k}c_j⟨e_j,e_k⟩ - ⟨x_{k+1},e_k⟩`; sum in `ℓ²`. ∎
**5.2** `q` polynomial of degree `< n`. On `ψ{|ζ|>e^{-v₁}}`: `q = Σ_{k=1}^N c_kF_k + r`, and every remainder `x_k = q - Σ_{j≤k}c_jF_j` is `F_k·g_k(1/φ)` with `g_k` holomorphic on the disc, `g_k(0) = 0`.
*Proof.* `s^{n-1}q(ψ(1/s))` extends to a holomorphic `Y_0` (removable singularity, `deg q ≤ n-1`), `F_k = s^{k-n}E_k(s)`, `E_k` holomorphic without zeros. Recursively `c_k = Y_{k-1}(0)/E_k(0)`, `Y_k = (Y_{k-1} - c_kE_k)/s` (`dslope`). Then `x_k = s^{k+1-n}Y_k`, `g_k = sY_k/E_k`. ∎
Same form for `Σ_{j>k}b_jF_j`: `g = Σ b_j s^{j-k}E_j/E_k`. So 5.1 applies in `L²(χe^{-nQ}dA)` with `ε = C_Mn^{-1/2}`, `δ = C_Mn^{-1/4}`.

## 6. The remainder and the polynomial corrections (`Edge/Remainder.lean`)
**6.1** `r = x_N` of 5.2. For `T` fixed, `M ≥ M₀(T)`, `n ≥ n₀(M,T)`, `|v| ≤ T/√n`: `|r|²e^{-nQ}(ψ(e^λ)) ≤ C n e^{-cM²}‖q‖²`, `C, c` independent of `M`.
*Proof.* `H(s) = Y_N(s)e^{-n𝒬̂(s)/2}` is holomorphic, `|H|² = |r|²e^{-nu}|s|^{-2(N+1)}·` [`r = s^{N+1-n}Y_N`, `|s^{-n}e^{n𝒬̂/2}|² = e^{nu}`], so `|H|² = |r|²e^{-nQ}e^{n𝔇}e^{2(N+1)v}`. On `|s| = e^{α/√n}` (`v = -α/√n`, `α = c'M`): `|r|²e^{-nQ} ≤ Cn‖r‖²_χ ≤ 4Cn‖q‖²` (weighted sub-mean value inequality, `χ = 1` on `B(z,1/√n)`), `n𝔇 ≤ Cα²`, `(N+1)v ≤ -Mα`.
So `|H|² ≤ Cn‖q‖²e^{Cα²-2Mα} ≤ Cn‖q‖²e^{-c M²}` on the circle and, by the maximum principle, in the disc. For `|v| ≤ T/√n ≤ α/√n`: `|r|²e^{-nQ} = |H|²e^{-n𝔇}e^{-2(N+1)v} ≤ |H|²e^{CT²+2T(M+2)}`. ∎
**6.2** There are `P_k` of degree `< n` with `∫|χF_k - P_k|²e^{-nQ}dA ≤ C_Me^{-cn}`, `1 ≤ k ≤ N`.
(rv20 R3: `v₁, v₂, v₃` come from 2.3 and are chosen before `M`; on `supp ∂̄χ`, `n𝔇 ≥ c₁n` with `c₁` independent of `M`, and `e^{2(M+1)√n v₃}` is absorbed for `n ≥ n₀(M)`.)
*Proof.* As `exists_polynomial_dbar` with `θ = 0`, `g = χF_k`, `L ⊇ supp ∂̄χ` compact in `S̊`, but `g` has no compact support: only `|g| = O(|z|^{n-1})`, which is what the proof needs at the end (`∫|g|²(1+|z|²)^{-(n+1/2)} < ∞`). `|∂̄χ|²|F_k|²e^{-nQ}` is `≤ C_Me^{-cn}` by (S2). ∎
**6.3** `z` in a fixed neighbourhood of `∂S`: `|F_k(z) - P_k(z)|²e^{-nQ(z)} ≤ C_Me^{-cn}` (sub-mean inequality).

## 7. The microscopic limit (L) (`Edge/Kernel.lean`)
**7.1** `z, w = ψ(e^λ)` with `|v| ≤ T/√n`: `|K_n(z,w) - e^{-n(Q(z)+Q(w))/2}Σ_{k=1}^N F_k(z)conj F_k(w)| ≤ C n e^{-(M²/C₁ - 2T(M+1))/2} + C_{M,T} n^{3/4}`, `n ≥ n₀(M,T)`, `C, C₁` independent of `M` and `T`, `T ≤ M/C₁`.
*Proof.* 5.2 with `q = k_w`, `‖k_w‖² = K_n(w,w)e^{nQ(w)} ≤ Cne^{nQ(w)}`: `k_w(z) = Σc_kF_k(z) + r(z)`. `r`: 6.1. `⟨k_w,F_k⟩_χ = conj∫(χF_k)conj(k_w)e^{-nQ} = conj P_k(w) + O(C_Me^{-cn}‖k_w‖)` and 6.3 give `conj F_k(w)`.
`|Σ(c_k - ⟨k_w,F_k⟩_χ)F_k(z)| ≤ Cδ‖k_w‖(Σ|F_k(z)|²)^{1/2}` and `Σ_{k≤N}|F_k(z)|²e^{-nQ(z)} ≤ C_{M,T}N√n ≤ C_{M,T}n`. ∎
**7.2 (L)** For `z₀ ∈ ∂S`, `ξ, η ∈ ℂ`, `z = z₀ + ν(z₀)ξ/√(nΔQ(z₀))`, `w = z₀ + ν(z₀)η/√(nΔQ(z₀))`: `|K_n(z,w)|/(nΔQ(z₀)) → G(ξ,η) = ½e^{-|ξ-η|²/2}|erfc((ξ+η̄)/√2)|`.
*Proof.* `z = ψ(e^{λ})`, `λ = iθ₀ + ξ/(a√n) + O(1/n)`. In the sum of 7.1 the factor of `k = 0` has modulus `(2π)^{-1/2}√n·(√ΔQ/|ψ'|)e^{-(Re ξ)²-(Re η)²}(1+o(1))` and does not depend on `k`; the rest is `exp(-τX/a - τ²/(2a²) + o(1))`, `τ = k/√n`, `X = ξ+η̄`, uniformly for `τ ≤ M+1`.
Riemann sum: `n^{-1/2}Σ_{k≤N} → ∫₀^M e^{-τX/a-τ²/(2a²)}dτ`. Then `M → ∞`; `∫₀^∞e^{-2s²-2sX}ds = √(π/8)e^{X²/2}erfc(X/√2)`, `τ = 2as`. ∎

## 8. (D) and Theorem 1.2
**8.1 (D)** (`Edge/Decay.lean`) There are `C, c, C₀, d₀` with `∫_{|ζ-w|≥d}|K_n(ζ,w)|²dA(ζ) ≤ Cne^{-c√n d}` whenever `C₀/√n ≤ d ≤ d₀`, `closedBall w (2d) ⊆ S`. *Proof.* That of `exists_integral_decay_le`, with
(i) minorants for `L_n = {z : closedBall z (2/n) ⊆ S}`, constants `c, B` independent of `n`; (ii) the weight `G_d(t) = d·G_1(t/d)` at the real level `nd² ≥ 16`: one constant for all `d`; (iii) constants of `SubMean`, `KernelPoly` for the compact `S`.
**8.2** `J_n(z) := ∫_{A_n(δ)ᶜ}|K_n(z,w)|²dA(w)`. `J_n(z) ≤ K_n(z,z) ≤ Cn` on compacts, and `J_n(z) ≤ Cne^{-c√n min(dist(z,∂S),d₀)}` for `z ∈ S` (for `dist ≥ C/√n`, `A_n(δ)ᶜ` is at distance `≥ dist/2` from `z`).
**8.3 (mass one)** `∫_ℂ G(ξ,η)²dA(η) = G(ξ,ξ)`, `ξ` real.
**8.4** For `z₀ ∈ ∂S`, `ξ` real `≠ δ₀/√2`, `δ_n → δ₀`: `J_n(z)/(nΔQ(z₀)) → j(ξ) := ∫_{Re η>δ₀/√2}G(ξ,η)²dA(η)`.
*Proof.* `w = z₀ + ν(z₀)η/√(nΔQ(z₀))`: `J_n(z)/(nΔQ) = ∫1_{w∉A_n(δ_n)}g_n(η)²dA(η)`, `g_n = |K_n|/(nΔQ) → G(ξ,·)` pointwise, `∫g_n² = K_n(z,z)/(nΔQ) → G(ξ,ξ) = ∫G(ξ,·)²`. Scheffé: `g_n² → G²` in `L¹`. The indicator tends to `1_{Re η>δ₀/√2}` off a line. ∎
**8.5** `n^{-1/2}Var N = n^{-1/2}∫_{A_n}J_n dA`. In the tube of radius `r` around `∂S` (`r` a tube radius, `r ≤ d₀`, so that `dist(z,∂S) = |ρ|`), coordinates `z = γ(s) + ν ξ/√(nΔQ)`, Jacobian `→ 1`: dominated convergence on `s ∈ [0,L)`, `ξ ∈ ℝ`, majorant `C e^{-c|ξ|}` (8.2). Deep part: `≤ Cn^{1/2}e^{-c√n r}`.
Limit `π⁻¹∫_{∂S}√ΔQ dℋ¹·∫_{ξ<δ₀/√2}j(ξ)dξ`, and the last integral is `f(δ₀)/(2√π)` (`lemma62`/`edge_constant`; EdgeIntegrals). ∎

## 9. Geometry from the chart (`Edge/Geometry.lean`)
`γ` = arc length parametrization of `θ ↦ ψ(e^{iθ})`; `IsEdgeParam S ν γ L`, hence `EdgeGeometry Q S ν γ L`. Then Theorem 1.2 has only (H1)–(H4).
**(H4) is proved** from "`∂S` is a closed simple `C²` curve" in `M20_ExteriorChart.md` (`Edge/Chart/`), so the final theorem has the hypotheses of the paper.

## 10. Order: 4 (riskiest) → 5.1 → 3 → 1, 2 → 5.2, 6 → 7; in parallel 8.1, 8.3–8.5, 9.
