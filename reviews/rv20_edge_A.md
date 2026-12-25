ACCEPTED WITH REPAIRS

# rv20, referee A: sections 3.1, 3.2, 3.3, 3.5 of `workers/reports/MR5032577-edge-plan.md` (25 Dec 2026)

No false statement in my half. All formulas and constants re-derived by hand: they are right. Section 3.3 (the heart) is correct, with a constant uniform in q and in k ≤ M√n. What is missing: details (R1-R6 below, all with a complete repair) and one hypothesis of an existing Lean lemma in 3.4.1 (X1, not my half).
Main suggestion: Lemma A below replaces Evans-Vasilesco, the inequality (≤) of Q̌ = u∘φ and the separate contact argument by one elementary estimate, from facts that are already inside `BulkKernel/Frostman.lean`.

Notation. D = Q∘ψ - u, ζ = e^{v+iθ}, y = √n|v|, t = k/√n ∈ [0,M], s = u' = √n a(θ)v + t/(2a(θ)), κ = (2π)^{-1/2}π^{-1}, a₋ ≤ a ≤ a₊, |a'| ≤ A₁.

# 1. Status of each step

| Step | Status |
|---|---|
| 3.1 (H1)-(H4) | correct; consequences to state explicitly, see 2.0 |
| 3.2 Laurent decomposition | correct, needs detail (2.1) |
| 3.2 F_k single valued, zero free, O(\|z\|^{n-k}) | correct |
| 3.2 Q̌ = u∘φ, (≤) | correct, but not needed |
| 3.2 Q̌ = u∘φ, (≥), Evans-Vasilesco | correct but needs detail (R1); better replaced by Lemma A |
| 3.2 contact of order 2 | correct but needs detail (R2); comes free from Lemma A |
| 3.2 density formula, constants, norm | correct; range and tails need detail (R3) |
| 3.3 main lemma | correct; R4 (tail inside the circle), R5 (which norm, cutoff) |
| 3.5 limit of the sum | correct; R6 (order of n and M). Dominated convergence is not needed |

# 2. Sections 3.1 and 3.2

**2.0 Consequences of (H4) used later without mention.** ψ' ≠ 0 on |ζ| > ρ₀ (injective); ψ({ρ₀<|ζ|<1}) ⊂ interior of S (it is open and disjoint from Sᶜ = ψ({|ζ|>1})); φ(z)/z is bounded above and below for |z| ≥ R; ν(z₀) = ζ₀ψ'(ζ₀)/|ψ'(ζ₀)|, so φ'(z₀)ν(z₀) = ζ₀|φ'(z₀)| for ζ₀ = φ(z₀).
Order of the radii: ρ₀ < ρ₁ < ρ₂ < ρ₃ < 1, with ρ₂ ≥ e^{-v₀}, v₀ from 2.4. So v₀ is chosen before the cutoff.

**2.1 Laurent.** If f(e^{iθ}) = Σ c_j e^{ijθ}, f real, |c_j| ≤ Cr^{|j|}, r < 1, then 𝓕(ζ) = c₀ + 2Σ_{j≥1} c_{-j}ζ^{-j} is holomorphic for |ζ| > r, bounded for |ζ| ≥ ρ₁ > r, holomorphic at ∞ with 𝓕(∞) = c₀ real, and Re 𝓕 = f on the circle because c_j = conj c_{-j}. It is a convergent series, hence single valued, and so are E, G₁ and exp(n𝒬/2+E+(k²/n)G₁); ζ^{n-k} is an integer power. So F_k is single valued.
Decay of c_j: by complexification f(ζ) = H(ζ,1/ζ) on the circle, with H holomorphic near {(ζ,ζ̄)} (the tool of M18 §9), so f is the restriction of a function holomorphic in an annulus r < |ζ| < 1/r; shift the contour of c_j = (2πi)^{-1}∮ f ζ^{-j-1}dζ to |ζ| = r'^{±1}.
Use it three times, for the real analytic functions Q∘ψ, ½log(a/|ψ'|²) = ¼ log(ΔQ∘ψ) - ½ log|ψ'|, and -1/(4a²) = -1/(4ΔQ|ψ'|²).
*How far inside:* 𝒬, E, G₁, ψ on ρ₂ ≤ |ζ| (cutoff); the precise expansion only for |v| ≤ C log n/√n; the lower bound D ≥ a₋²v² on e^{-v₀} ≤ |ζ| ≤ 1. Nothing deeper.

**R1. (≥) by Evans-Vasilesco.** The argument is right (|y'-y| ≤ 2|z-y| holds), but it needs: w = Q *everywhere* on S (true: w ≤ Q everywhere, Q-w lsc, ∫(Q-w)dσ = 0), w continuous on S as a restriction, and ∫_{B(z₀,r)}log|y'-y|dσ(y) → 0 as r → 0 *uniformly* for y' ∈ S near z₀. None of this is exported by `Frostman.lean`. Lemma A avoids all of it.

**Lemma A (replaces both inequalities and R2).** Let σ be the equilibrium measure, w(z) = 2∫log|z-y|dσ(y) + c, c as in `droplet_subset_predroplet`. There are C₁, d₁ > 0 with
0 ≤ Q(z) - w(z) ≤ C₁ d(z)², for z ∉ S, d(z) = dist(z,S) ≤ d₁. Also w ≤ Q̌ off S.
*Proof.* A_r(z) := ∫ginibreQc((y-z)/r)dσ(y) + log r² - 1 + c is the mean of w over B(z,r) (`two_mul_integral_log_discMeasure`, Fubini) and is continuous in z.
1. For every e > 0 there is r > 0 with A_r - e ≤ Q̌ everywhere (`hcomp` in the existing proof), and w ≤ A_r at every z where log|z-·| is σ-integrable (`one_add_log_le_ginibreQc`; existing proof of `hle`): at σ-a.e. z, at Lebesgue-a.e. z, and at every z ∉ S. So w ≤ Q̌ ≤ Q at all these points.
2. σ-a.e. w = Q (`heq`). So Q ≤ A_r σ-a.e., for each r > 0. The set {Q ≤ A_r} is closed, so it contains supp σ = S: **A_r(z₀) ≥ Q(z₀) for all z₀ ∈ S and all r > 0**. (Same trick as the last lines of the existing proof.)
3. Let A be the constant of `exists_abs_sub_fderiv_le` for the compact {dist(·,S) ≤ 1}: |mean_{B(x,r)}Q - Q(x)| ≤ Ar², r ≤ 1. Let z ∉ S, d = d(z) ≤ ½, z₀ ∈ S with |z-z₀| = d. By 2, mean_{B(z₀,2d)}(Q-w) ≤ Q(z₀) + 4Ad² - A_{2d}(z₀) ≤ 4Ad². Since Q - w ≥ 0 a.e. and B(z,d) ⊂ B(z₀,2d), mean_{B(z,d)}(Q-w) ≤ 16Ad².
4. For y ∈ S, |z-y| ≥ d, so ginibreQc((y-z)/d) = 1 + log|z-y|² - log d², i.e. A_d(z) = w(z) exactly. So Q(z) - w(z) = (Q(z) - mean_{B(z,d)}Q) + mean_{B(z,d)}(Q-w) ≤ 17Ad². ∎

**Lemma B. w = u∘φ on Sᶜ.** h = w - u∘φ is harmonic on Sᶜ, bounded near ∞ (w = log|z|² + O(1), σ being a probability of compact support; u∘φ = log|φ|² + O(1)), and h → 0 at ∂S (Lemma A and u∘φ = Q on ∂S, both continuous up to ∂S). For ε, δ > 0, ±h - ε log|φ| - δ < 0 near ∂S and near ∞; the maximum principle on {1+τ < |φ| < T} (`IsSubharmonicOn.le_of_le_frontier`, bounded sets only) gives ±h ≤ ε log|φ| + δ. Let ε, δ → 0. This treats the point at infinity with no extended maximum principle. ∎

What is used later is only: **0 ≤ D for |ζ| ≥ 1, D ≤ C v² for small v ≥ 0, D > 0 for |ζ| > 1.** The last: u∘φ = w ≤ Q̌ < Q off S, by (H2). The inequality Q̌ ≤ u∘φ is never used in §3. If wanted: for each admissible s, s - u∘φ - ε log|φ| → -∞ at ∞ and has limsup ≤ 0 at ∂S.

**R2. Contact.** The text proves α = 0 by the mean value of Q̌: correct, but it uses *both* inequalities (α ≥ 0 from D ≥ 0, i.e. (≥); α ≤ 0 from Q̌ ≤ u∘φ), and that Sᶜ occupies a fixed fraction of small discs. With Lemma A: dist(ψ(e^{v+iθ}),S) ≤ Cv, so 0 ≤ D(v,θ) ≤ C'v² for 0 ≤ v ≤ v₁, and D(0,θ) = 0; as D is real analytic in (v,θ) near v = 0 (both sides), D_v(0,θ) = 0. No contradiction argument.
Second derivative: u is harmonic in (v,θ), D_θθ(0,θ) = 0, so D_vv(0,θ) = (∂_v²+∂_θ²)(Q∘ψ∘exp) = 4ΔQ|ψ'|² = 4a². So D = 2a²v² + r, |r| ≤ C₃|v|³ for |v| ≤ v₀, C₃ = sup|D_vvv|/6. **Constant 2a² confirmed**, also numerically on the ellipse.

**2.3 Density.** |f_k|²e^{-nQ∘ψ} = (2π)^{-1/2}√n e^{-2kv} e^{-nD} e^{2Re E + 2t² Re G₁}. The exponent at leading order is -2n a²v² - 2t√n v - t²/(2a²) = -2(√n a v + t/(2a))². **t/(2a) and -1/(4a²) confirmed.** With e^{2Re E} = a/|ψ'|², dA = |ψ'|²e^{2v}dvdθ/π and √n a dv = ds, the density is κe^{-2s²}(1+ε)ds dθ, of total mass κ·2π·√(π/2) = 1. **(2π)^{-1/4} confirmed.**
Error: put e(v,θ) = 2Re E + 2log|ψ'| + 2v - log a, |e| ≤ C₄|v|, and |2Re G₁ + 1/(2a²)| ≤ C₅|v|. Then log(1+ε) = -n r + e + t²(2Re G₁ + 1/(2a²)), so
|log(1+ε)| ≤ C₆ n^{-1/2}(1+y)³, C₆ = C₃ + C₄ + M²C₅, for |v| ≤ v₀.
**R3 (range).** This is |ε| ≤ 2C₆n^{-1/2}(1+y)³ only where C₆n^{-1/2}(1+y)³ ≤ ¼; there also ½ ≤ 1+ε ≤ 3/2, which 3.3 uses silently. On |s| ≤ L: y ≤ (|s| + M/(2a₋))/a₋, so the condition is L³ ≪ √n: n ≥ n₀(M). L = log n is fine; L = n^{1/8} also works and may be easier in Lean.

**2.4 Tails (needed in 3.2, 3.3 and 3.4; only sketched).** Claim: for L ≥ L₀(M), n ≥ n₀(M), all 0 ≤ k ≤ M√n: ∫_{ρ₂<|φ|, |s|>L}|F_k|²e^{-nQ}dA ≤ C_M(e^{-c₁L²} + √n e^{-c₂n}), c₁ = a₋²/(16a₊²).
- |v| ≤ v₀, with C₃v₀ ≤ a₋²: D ≥ a₋²v². **R4:** the text says "|ζ|^{-2k} ≤ 1 outside". Inside the circle |ζ|^{-2k} = e^{2k|v|} = e^{2ty}, as large as e^{2My}, and the region ρ₂ < |φ| < 1 is in the integral. Repair: -nD - 2kv ≤ -a₋²y² + 2My ≤ -a₋²y²/2 when y ≥ 4M/a₋². As |s| > L gives y ≥ L/(2a₊) if L ≥ M/a₋, it is enough that L ≥ max(M/a₋, 8Ma₊/a₋²). Then the density is ≤ C_M√n e^{-a₋²y²/2}dvdθ; integrate in y.
- v ≥ v₀, |z| ≤ R: D ≥ c₂ > 0 by compactness, |ζ|^{-2k} ≤ 1.
- |z| ≥ R: (2) gives Q ≥ (1+η)log|z|², u∘φ ≤ log|z|² + C₀, so D ≥ (η/2)log|z|² if η log R² ≥ 2C₀; and ∫_{|z|≥R}|z|^{-nη}dA = 2R^{2-nη}/(nη-2) for nη > 2. **n > 2/η is needed for the norm of F_k to be finite.**
So ‖F_k‖² = 1 + O_M(n^{-1/2}), uniformly in k ≤ M√n.

# 3. Section 3.3, the main lemma

**R5. Statement to formalize** (one statement for all the uses; "cutoff included" is ambiguous in the text). For every M there are C_M, n₀ such that for n ≥ n₀, 1 ≤ k ≤ M√n, every measurable χ̃ : ℂ → [0,1] with χ̃ = 0 where |φ| ≤ ρ₂ and χ̃ = 1 where |φ| ≥ ρ₃, and every q holomorphic on {|φ| > ρ₁} with q = O(|z|^{n-k-1}) at ∞ and ∫χ̃|q|²e^{-nQ} < ∞:
|∫χ̃ q conj(F_k) e^{-nQ}dA| ≤ C_M n^{-1/2}(∫χ̃|q|²e^{-nQ}dA)^{1/2}.
- χ̃ = χ: this is ⟨q, χF_k⟩ for a polynomial q, with right side ≤ C_M n^{-1/2}‖q‖.
- χ̃ = χ²: this is ⟨χq, χF_k⟩ for q = Σ_{j>k}c_jF_j, with ‖χq‖ on the right. So the Gram matrix of the χF_j appears on both sides, as 3.4.2 needs. With the norm over {|φ| > ρ₂} without cutoff, 3.4.2 would not close literally.

*Proof, checked line by line.*
1. **g.** F_k has no zeros, so g = (q/F_k)∘ψ is holomorphic for |ζ| > ρ₁; q∘ψ = O(|ζ|^{n-k-1}) and |f_k| ≥ c|ζ|^{n-k} at ∞ (c may depend on n, k), so g = O(1/|ζ|). The exact degree hypothesis is used only here. k ≥ 1 is not used in 3.3 (it is used in 3.4.1). Uses: q ∈ 𝒫_{n-k}; q = F_j, j > k; q ∈ 𝒫_m, m = n - ⌊M√n⌋, for all k ≤ ⌊M√n⌋. All satisfy it.
2. **Tail** |s| > L: Cauchy-Schwarz in the measure χ̃e^{-nQ}dA and 2.4: ≤ (∫χ̃|q|²e^{-nQ})^{1/2}·C_M(e^{-c₁L²/2}+n^{1/4}e^{-c₂n/2}), which is ≤ n^{-1/2}(…)^{1/2} for L = log n (or n^{1/8}) and n ≥ n₀(M).
3. **Strip** |s| ≤ L: χ̃ = 1 for n ≥ n₀. The integral is κ∫_{-L}^{L}e^{-2s²}∫_0^{2π}g(e^{iθ+v_s(θ)})(1+ε)dθds, v_s(θ) = s/(√n a) - t/(2√n a²). The substitution v → s is affine for each fixed θ, Fubini on a compact set with a continuous integrand.
4. **Curve.** v_s'(θ) = -s a'/(√n a²) + t a'/(√n a³), |v_s'| ≤ n^{-1/2}(A₁/a₋²)(|s| + M/a₋). |v_s| ≤ (L+M/(2a₋))/(a₋√n), so |ζ| > ρ₁ for n ≥ n₀(M). v_s is 2π-periodic.
5. **Contour.** h(w) = g(1/w)/w extends holomorphically to |w| < 1/ρ₁ (|g(1/w)| ≤ C|w|: put 0 at w = 0, then `dslope`), so h = H' on that disc. With w(θ) = e^{-iθ-v_s(θ)}: w' = -w(i+v_s'), so 0 = H(w(2π)) - H(w(0)) = -∫_0^{2π}g(e^{iθ+v_s})(i+v_s')dθ. Hence |∫g dθ| ≤ ∫|g||v_s'|dθ. Valid for each s separately. No winding number.
6. **Sum.** With (|s|+x) ≤ (1+x)(1+|s|), the strip is at most κC₇n^{-1/2}∫∫|g|e^{-2s²}(1+|s|)³dθds,
C₇ = (A₁/a₋²)(1+M/a₋) + 2C₆(1+(1+M/(2a₋))/a₋)³.
7. **Back to q.** 1+ε ≥ ½, so κe^{-2s²}ds dθ ≤ 2|F_k|²e^{-nQ}dA, and |g||F_k|² = |q||F_k|. Cauchy-Schwarz: ≤ 2C₇n^{-1/2}(∫_strip|q|²e^{-nQ})^{1/2}(∫_strip|F_k|²e^{-nQ}(1+|s|)⁶)^{1/2}, and the last factor is ≤ (3πκ∫e^{-2s²}(1+|s|)⁶ds)^{1/2}, an absolute constant. In the strip χ̃ = 1. ∎
The power 3 is right (it comes from n·O(v³)). C_M depends on M, a₋, a₊, A₁, C₃-C₅ only. q enters only through ∫χ̃|q|²e^{-nQ}, so the bound is for the norm of the functional, as claimed.

**For Lean (E5 first).** Steps 4-6 need none of Q, ψ, n large. Abstract core: a C¹, 2π-periodic, a₋ ≤ a, |a'| ≤ A₁, 0 ≤ t ≤ M, g holomorphic on |ζ| > ρ₁ with g = O(1/|ζ|), N > 0 (for √n), exp(-(L+M/(2a₋))/(a₋N)) > ρ₁ ⊢ for |s| ≤ L, |∫_0^{2π}g(e^{iθ+v_s(θ)})dθ| ≤ (A₁/(a₋²N))(|s|+M/a₋)∫_0^{2π}|g(e^{iθ+v_s(θ)})|dθ. Then the density as a hypothesis: "1+ε between ½ and 3/2, |ε| ≤ 2C₆n^{-1/2}(1+y)³ on the strip" and "tail ≤ n^{-1}".

# 4. Section 3.5

Fix z₀, ζ₀ = φ(z₀), ξ, η ∈ ℂ, and M. 1/(2a) = |φ'(z₀)|/(2√ΔQ(z₀)) = b, as a = √ΔQ/|φ'|.
1. ℓ_n := Log(φ(z)conj φ(w)), principal branch, near 1 since |ζ₀| = 1. By differentiability of φ at z₀ and φ'(z₀)ν = ζ₀|φ'|: √n ℓ_n → 2b(ξ+η̄). So (φ(z)conj φ(w))^{-k} = e^{-t√nℓ_n} → e^{-2tb(ξ+η̄)}, uniformly for t ∈ [0,M]. Correct for complex ξ, η.
2. e^{t²(G₁(φ(z))+conj G₁(φ(w)))} → e^{2t²Re G₁(ζ₀)} = e^{-t²/(2a²)} = e^{-2b²t²}, uniformly for t ≤ M.
3. √n log|φ(z)| → 2b Re ξ, so nD → 2a²·4b²(Re ξ)² = 2(Re ξ)² (for Im ξ ≠ 0 the angle moves by O(n^{-1/2}), harmless since D = 2a(θ)²v²+O(v³) uniformly in θ). e^{2Re E(ζ₀)} = a|φ'|² = √ΔQ|φ'|. So |F₀(z)F₀(w)|e^{-n(Q(z)+Q(w))/2} = (2π)^{-1/2}√n√ΔQ|φ'|e^{-(Re ξ)²-(Re η)²}(1+o(1)).
4. Phase: F_k(z)conj F_k(w) = F₀(z)conj F₀(w)·(φ(z)conj φ(w))^{-k}e^{(k²/n)(G₁(φ(z))+conj G₁(φ(w)))} exactly, so the factor with the unknown phase leaves the sum, and only its modulus enters.
5. n^{-1/2}Σ_{1≤k≤M√n}(…) → ∫_0^M e^{-2b²t²-2bt(ξ+η̄)}dt: uniform convergence on [0,M] and a continuous limit. **Dominated convergence is not needed**, the number of terms being ≤ M√n.
6. With s = bt and |φ'|/b = 2√ΔQ, the limit for fixed M is ΔQ·(2/√(2π))e^{-(Re ξ)²-(Re η)²}|∫_0^{bM}e^{-2s²-2s(ξ+η̄)}ds|.
7. ∫_0^∞e^{-2s²-2sX}ds = 2^{-1/2}e^{X²/2}∫_0^∞e^{-(r+X/√2)²}dr = √(π/8)e^{X²/2}erfc(X/√2), with `CS.erfc` as defined (horizontal half-line). (2/√(2π))√(π/8) = ½. Re((ξ+η̄)²/2) - (Re ξ)² - (Re η)² = -|ξ-η|²/2. **The final constant and formula are confirmed.**
**R6 (order of limits).** 3.5 writes ∫_0^∞ for the sum k ≤ M√n; for fixed M it is ∫_0^{bM}. Correct form: for each M ≥ M₀(ξ,η), limsup_n | |K_n(z,w)|/(nΔQ) - G(ξ,η) | ≤ C(e^{-M²/C} + ∫_{bM}^∞e^{-2s²+2s|ξ+η̄|}ds), from 3.4.5 and 6; the left side does not depend on M; let M → ∞.
**Ginibre.** ψ(ζ) = ζ, 𝒬 = 1, a = 1, E = 0, G₁ = -¼, D = e^{2v}-1-2v = 2v²+…. The coefficient of F_k squared is (2π)^{-1/2}√n e^{n-t²/2}; that of p_{n-k} is n^{n-k+1}/(n-k)! = (2π)^{-1/2}√n e^{n-k²/(2n)}(1+o(1)) by Stirling. They agree, so the sign and size of G₁ are right.

# 5. Numerical checks (scripts in /tmp/claude-1000/s/421015493231/scratchpad/refA)

`t.py`: a potential with **ΔQ not constant on ∂S** (the test of the plan, the ellipse, has constant ΔQ): Q = |z|² + 0.3(|z|²-1)²(1+x+x²). Here S = predroplet = closed unit disc, ψ(ζ) = ζ, u = 1+2log|ζ|, a² = 1+0.6(1+cos θ+cos²θ) ∈ [1.45, 2.8], ΔQ ≥ 0.096 on S (on a grid). Orthonormal polynomials by Arnoldi with quadrature. N_k = the exact norm of the functional q ↦ ⟨q,F_k⟩ on polynomials of degree < n-k (F_k cut at |z| > 0.6).

| n | √n·N_k, k = 1; ½√n; √n; 1.5√n | the same with G₁ removed | √n·max\|\|K_n\|/(nΔQ) - G\|, 18 pairs, complex ξ, η |
|---|---|---|---|
| 64 | 0.019; 0.046; 0.091; 0.162 | 0.014; 0.050; 0.285; 0.710 | 0.564 |
| 144 | 0.013; 0.041; 0.082; 0.143 | 0.009; 0.096; 0.461; 1.097 | 0.561 |
| 256 | 0.009; 0.038; 0.078; 0.135 | 0.007; 0.140; 0.633; 1.479 | 0.560 |

So N_k = O(n^{-1/2}) for k ≤ M√n; without G₁ this fails (N_k = O(1)), so G₁ is needed. √n(‖F_k‖²-1) is stable (0.44 at k = 1.5√n). The kernel error is O(n^{-1/2}) also here. This Q is a good second example for non-vacuity.
`ell.py`: ellipse τ = 0.4: D/v² → 2a² at three angles, from both sides.

# 6. Seen in the other half

- **X1 (3.4.1).** `exists_polynomial_dbar` and `exists_polynomial_dbar_integral` assume `HasCompactSupport g`. g = χF_k is not compactly supported and is not a polynomial near ∞, so the trick of M18 §7.1 (subtract the polynomial at ∞) does not apply: the lemma cannot be used as it is. Repair: replace the hypothesis by "∂̄g vanishes off the compact L, and ∫|g|²(1+|z|²)^{-(n+1/2)} < ∞". By reading, compact support serves only for the compact support of ∂̄g and for the integrability of |g|² against the weight. For g = χF_k the integrand is O(|z|^{2(n-k)-2n-1}) = O(|z|^{-2k-1}), integrable in the plane exactly when **k ≥ 1**: this is where k ≥ 1 is used.
- 3.4.2: with R5, x = ‖Gram-I‖_HS satisfies x² ≤ C_M n^{-1/2}(1+x), so x² ≤ C'_M n^{-1/2}. Fine.
- 3.4.4: signs and the degree at ∞ (coefficient of log|z| is 2(M√n-⌊M√n⌋)-2 < 0) are right.
- §2: I re-derived the mass-one identity ∫G(ξ,η)²dA(η) = ½erfc(√2ξ) for real ξ. It is right.

# 7. Skipped steps that Lean will need (checklist)

1. Constants in this order: Q, ψ → v₀, a₋, a₊, A₁, C₃-C₅ → ρ₂ ≥ e^{-v₀}, ρ₃, χ → R, c₂ → M → L₀(M), C₆, C₇, C_M → n₀(M). Nothing depends on k, q, z₀.
2. Change of variables z = ψ(e^{v+iθ}) on {|φ| > ρ₂}: injectivity on θ ∈ [0,2π), Jacobian |ψ'|²e^{2v}, factor 1/π of dA.
3. D ∈ C³ in (v,θ) for |v| ≤ v₀ with Taylor remainder uniform in θ (2.2-2.3); e and G₁ Lipschitz in v.
4. The tail bound 2.4 in its three regions, with n > 2/η.
5. The two-sided bound ½ ≤ 1+ε ≤ 3/2 on the strip.
6. Export from `Frostman.lean`: c, A_r, "A_r - e ≤ Q̌", "w ≤ A_r", "w = Q σ-a.e."; then Lemma A.
7. Harmonicity of w off S: A_ρ(z) = w(z) for ρ ≤ dist(z,S) is the mean value property on discs.
8. Riemann sum for a uniformly convergent family on [0,M].

# 8. Not checked

- 3.4 and 4 (only the remarks of §6); §2 except the mass-one identity.
- That (H4) follows from a C¹ or smooth boundary (3.1, last sentence). I find it plausible (one-sided Schwarz function, reflection), but did not write a proof. The proof does not need it if (H4) is a hypothesis.
- The table of §5 of the plan was not reproduced; my tests are independent of it.
- Lean: nothing was built. I read `Defs.lean`, `Frostman.lean`, and parts of `SubMean.lean`, `Minorant.lean`, `PolyDbar.lean`; the lemma names quoted are from there. That the relaxed form of `exists_polynomial_dbar` (X1) goes through is by reading only.
- The literature was not searched for this argument.
