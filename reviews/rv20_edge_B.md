ACCEPTED WITH REPAIRS

# rv20 B. Referee report on `workers/reports/MR5032577-edge-plan.md`: §1 (what is not needed), §2, §3.4, §4 (independent agent, 25 Dec 2026)

No step is false in a way that endangers the theorem. **Two statements fail as written, both with short complete repairs**: 3.4.1 (`PolyDbar` does not apply to `χF_k`, which has no compact support: **R1**) and 4, change 1 (the set `L_n` with radius `1/n` is too large for the existing proof: **R2**).
Two places need detail that a formalization would trip on (**R3**: `ρ₂` close to 1; **R4**: cutoffs `χ` / `χ²`). Three simplifications are proposed (**S1** Fatou instead of the `R`-splitting, **S2** `P_k` := orthogonal projection, **S3** one abstract lemma of linear algebra for all of 3.4.2, 3.4.3, 3.4.5).
All formulas and constants of my sections were re-derived by hand; those marked [num] were also tested numerically (end of the report).

Notation: `a₀ ≤ ΔQ(γ s) ≤ a₁`; `C₀` = the constant of `K_n(z,z) ≤ C₀ n` on a fixed compact neighbourhood `𝒦` of `S` (`exists_norm_corrKernel_self_le`); `v = log|ζ|`; `N = ⌊M√n⌋`, `m = n - N`; `tube(T)` = `edgeTube Q S ν n (√2 T)` = `{γ s + ν ξ/√(nΔQ) : |ξ| < T}`.

| Step | Status |
|---|---|
| §1: (i), (ii), (iii), `IsBoundaryAngle` not needed | correct |
| §2.1 far part | correct, needs detail (constants below) |
| §2.2 mass one instead of (ii) | correct [num: constant] |
| §2.3, "pointwise is enough", indicator, factor | correct, needs detail; simpler with S1 |
| 3.4.1 polynomials `P_k` | **wrong as cited**, repaired (R1); needs detail (R3) |
| 3.4.2 Gram matrix | correct; cutoffs R4 |
| 3.4.3 dimension argument, factor 8 | correct |
| 3.4.4 `K_m` small, order of constants, points outside `S`, complex `ξ` | correct |
| 3.4.5 conclusion | correct |
| §4.1 minorant up to the boundary | **wrong as stated**, repaired (R2) |
| §4.2 weight for all `d√n ≥ 4` | correct [num] |
| §4.3 decay with uniform constants | correct [num] |

# 1. What is not needed
- Correct. The proof of §2 uses only: `EdgeGeometry`, (L), (D), the reproducing identity, `K_n(z,z) ≤ C₀n` on compacts. `φ`, `τ` do not occur in the statement nor in §2; so `theorem12_droplet` needs neither `IsBoundaryAngle` nor (i)-(iii).
- (iii) from (D): the argument is right; it is not used, since §2 never needs an estimate for `w` far outside (see S1).
- (D) needs `ΔQ > 0` on the **closed** set `S` and `S ⊆ {Q̌ = Q}`; no analyticity. The hypotheses of part 1 on the open interior alone would NOT give uniform constants (`c = min ΔQ` could tend to 0 at `∂S`). (H2) contains what is needed, and `droplet_subset_predroplet` gives the inclusion. The reverse inclusion `predroplet ⊆ S` is used only for `Q > Q̌` off `S` (tails of `F_k`).

# 2. Theorem 1.2 from (L) and (D)
**Factor: correct.** `edgeTube` has `t/√(2nΔQ)`, `|t| < |δ|`; `edgePoint` has `ξ/√(nΔQ)`; so `t = √2 ξ` and the threshold is `ξ = δ/√2`. With `dA(z) = π⁻¹|1+κρ| dρ ds`, `ρ = ξ/√(nΔQ)`, and `dA(w) = dA(η)/(nΔQ)`, `|K_n|² ≈ (nΔQ)²G²`:
`n^{-1/2} Var → ∫_{∂S}√ΔQ dℋ¹ · π⁻¹∫_{ξ<δ/√2}∫_{Re η>δ/√2} G(ξ,η)² dA(η) dξ`.
By `integral_exp_mul_norm_erfc_sq` / `lemma62` the double integral times `π⁻¹` is `π⁻²·¼·edgeLimit(δ/√2)`, which is `edgeProfile δ/(2π√π)` (`edgeLimit_div_sqrt_two`). By hand: both are `(4√2 π)⁻¹∫_δ^∞ erfc(t)erfc(-t)dt`. [num: Var N_A for the ellipse, δ = -1.5, 0, 1, converges to this value.] So the limit constant is computed directly from existing lemmas; the detour through `theorem12_ginibre` is not needed.

**Mass one: correct.** With `η = x+iy`: `∫G²dA(η) = (4π)⁻¹∫e^{-(ξ-x)²}·2√π erfc(ξ+x)dx = (2√π)⁻¹·√π·erfc(√2ξ) = G(ξ,ξ)`. (Or: Tonelli in the formula `(2/π)∫∫_{s>0}e^{-2(ξ+s)²-2(x+s)²}`.)

**S1 (simplification: no `R`, no bound for the inner integrand).** Fix `s` and real `ξ`; `z = z₀+ν(z₀)ξ/√(nΔQ(z₀))`, `X_n(η) = |K_n(z, z₀+ν(z₀)η/√(nΔQ(z₀)))|²/(nΔQ(z₀))²`. By (L), `X_n → G(ξ,·)²` for every `η ∈ ℂ`; by the reproducing identity and the exact affine change of variables, `∫X_n dA(η) = K_n(z,z)/(nΔQ(z₀)) → G(ξ,ξ) = ∫G² dA(η) < ∞`.
*Lemma (Scheffé form).* `X_n, X ≥ 0` measurable, `X_n → X` a.e., `∫X_n → ∫X < ∞`, `B_n` measurable with `1_{B_n} → 1_B` a.e. Then `∫_{B_n}X_n → ∫_B X`. Proof: Fatou for `X_n1_{B_n}` and for `X_n1_{B_nᶜ}`, and the sum converges.
With `B_n = {η : w ∉ A_n}`: the inner integral converges for every `(s,ξ)`, `ξ ≠ δ/√2`, **including all `w` far away or outside `S`**. It is `≤ K_n(z,z)/(nΔQ) ≤ C₀/a₀`, so dominated convergence on the finite set `s ∈ [0,L)`, `|ξ| < T` finishes. Steps 2 and 3 of the document become one step; the order of limits is only `n → ∞`, then `T → ∞`.
Points `z ∈ A_n` outside `S` (`0 < ξ < δ/√2`, `δ > 0`) lie in `tube(T)`; the only thing used for them is (L) with `Re ξ > 0` and `K_n(z,z) ≤ C₀n` on `𝒦`. No exterior estimate of the kernel is needed.

**Indicator** (to be written; `δ_n → δ₀`, any `δ₀`, also 0). Let `x = Re η ≠ δ₀/√2`, `w = z₀+ν(z₀)η/√(nΔQ(z₀))`. `IsEdgeParam.exists_coord` gives `w = γ(s')+ρν(γ s')`, `|ρ| = infDist w ∂S ≤ |η|/√(nΔQ(z₀))`. So `|γ s' - z₀| ≤ 2|η|/√(nΔQ(z₀))`, and after a shift by a period `|s'-s| ≤ C/√n` (`exists_chord_ge`).
Then `ρ = Re((w-γ s')·conj ν(γ s')) = Re(η ν(z₀) conj ν(γ s'))/√(nΔQ(z₀)) + O(|s-s'|²)` (`norm_sub_sub_le`), so `ρ√(2nΔQ(γ s')) → √2 x` (continuity of `ΔQ` on `∂S`). By `side` and `mem_edgeTube_iff`, for `|ρ| < r`: if `δ_n ≥ 0`, `w ∈ A_n ⟺ ρ√(2nΔQ(γs')) < δ_n or ρ ≤ 0`; if `δ_n < 0`, `w ∈ A_n ⟺ ρ√(2nΔQ(γs')) ≤ δ_n`. Both agree with `√2x < δ₀` for large `n`. This also covers the uniform version. For `z` itself (tubular, exact) use `edgePoint_mem_edgeDilation`.

**Step 1 (far part), with constants.** `|δ_n| ≤ D`. Take `T ≥ max(D, D√(2a₁/a₀), C_D√a₁)`, `C_D` the threshold of (D). If `z ∈ A_n∖tube(T)`, then `z ∈ S` (`edgeTube_mono`) and `d_z := infDist z ∂S ≥ T/√(na₁)` (`mem_edgeTube_of_infDist_lt`). If `w ∉ A_n`: either `w ∉ S`, `|w-z| ≥ d_z` (the segment meets `∂S`); or `δ_n < 0` and `infDist w ∂S < D/√(2na₀) ≤ d_z/2`, so `|w-z| ≥ d_z/2` (`infDist` is 1-Lipschitz). So the inner integral is `≤ Cn e^{-c√n d_z}`, and with a tube radius `r`, `K ≥ |γ''|`:
`∫_{S∖tube(T)} Cn e^{-c√n d_z}dA(z) ≤ π⁻¹L(1+Kr)·C n∫_{T/√(na₁)}^∞ e^{-c√nρ}dρ + dA(S)·Cn e^{-c√n r} ≤ C'√n e^{-cT/√a₁} + o(√n)`.
Points of depth between `C_D/√n` and `T/√n` are in `tube(T)`; nothing is lost there.
**Measurability**: `z ↦ ∫⁻_{A_nᶜ}‖K_n(z,w)‖²` by `Measurable.lintegral_prod_right'`, `measurableSet_edgeDilation`, `measurable_corrKernel`. Coordinates for `z`: `lintegral_inter_edgeTube`.

**(L) is needed only for `z₀ ∈ ∂S`, `ξ` real, `η ∈ ℂ`, pointwise.** No uniformity in `z₀`, `ξ`, `η` is used anywhere.

# 3. Section 3.4
## 3.4.1 — wrong as cited; R1, R3
**R1.** `exists_polynomial_dbar(_integral)` has the hypothesis `HasCompactSupport g`. `g = χF_k` grows like `|z|^{n-k}`, and subtracting a polynomial (the trick of `exists_decay_correction`) does not help: `F_k` minus its polynomial part is `O(1/z)`, not compactly supported.
*Repair*: new version of the lemma with `hgc` replaced by
`(hgd : HasCompactSupport (dbar g))` and `(hgi : ∫⁻ z, ofReal (‖g z‖² exp(-((n+1/2) log(1+‖z‖²)))) < ∞)`; same conclusion. The proof changes in three places only: `hgdcs := hgd`; `hgI` disappears; in `hHI` bound `‖H‖² ≤ 2(‖g‖²+‖u‖²)` and use `hgi` for `g` and `e^{-(n+1/2)log(1+|z|²)} ≤ E e^{-ψ}` for `u`. In the Bochner version `hi1` uses `hgd`. Everything else (Hörmander, Weyl, `hup`, `low`) is untouched, as `∂̄g` was the only thing that had to be compactly supported.
For `g = χF_k`: `|g| ≤ C_n(1+|z|)^{n-k}`, `k ≥ 1`, so `|g|²(1+|z|²)^{-n-1/2} ≤ C_n 2^n(1+|z|²)^{-3/2}`, integrable. (`C_n` may depend on `n`: only finiteness is used.) So `deg P_k < n`: the claim "no statement on the degree is needed" is correct.
Other hypotheses: `θ = 0`; `L ⊇ supp ∂̄χ`, no compactness of `L` needed; the minorant is that of §4 below (one lemma for both uses). `g ∈ C¹(ℂ)`: `χF_k` extended by 0; one needs `ψ({|ζ| ≥ ρ₂})` closed (proper, as `ψ(ζ)/ζ → c ≠ 0`) and `supp ∂̄χ ⊆ ψ({ρ₂ ≤ |ζ| ≤ ρ₃})`, compact in the interior of `S` (`ψ` is open and injective, `ψ({|ζ|>1}) = Sᶜ`).

**R3.** `|F_k|²e^{-nQ} = (2π)^{-1/2}√n |ζ|^{-2k} e^{-n(Q∘ψ-u)} e^{2Re E+2(k²/n)Re G₁}`. Inside `S`, `Q∘ψ-u > 0` is known only near the circle: `Q∘ψ-u ≥ a²v²` for `|v| ≤ v₀`. So **`ρ₂` must be chosen with `|log ρ₂| ≤ v₀`**, before `M`. Then on `ρ₂ ≤ |ζ| ≤ ρ₃`, with `c₁ = min a²·(log ρ₃)²`,
`|F_k|²e^{-nQ} ≤ C√n exp(2M√n|log ρ₂| + CM² - c₁n) ≤ e^{-c₁n/2}` for `n ≥ n₀(M)`, uniformly for `1 ≤ k ≤ M√n`. `c₁` does not depend on `M`; `n₀` does. Hence `‖χF_k-P_k‖² ≤ (2e^{2B}/(cn))∫|∂̄χ|²|F_k|²e^{-nQ}dA ≤ e^{-c₂n}`.

**S2.** Define `P_k` as the orthogonal projection of `χF_k` on `𝒫_n` in `L²(e^{-nQ}dA)`: coefficients `∫χF_k conj(p_j)e^{-nQ}dA`, `j < n`. It is at least as close to `χF_k` as the polynomial of R1, and gives exact identities: `⟨q,P_k⟩ = ⟨q,χF_k⟩` for `q ∈ 𝒫_n`, and `⟨P_j,P_k⟩ = ⟨χF_j,χF_k⟩ - ⟨χF_j-P_j, χF_k-P_k⟩`.

## 3.4.2 — correct; R4
**R4 (cutoff).** The lemma 3.3 must be stated with a weight: for `η ∈ {χ, χ²}` (any measurable `0 ≤ η ≤ 1`, `η = 1` where `|φ| ≥ ρ₃`, `η = 0` where `|φ| ≤ ρ₂`),
`|∫ηq conj(F_k)e^{-nQ}dA| ≤ C_M n^{-1/2}(∫η|q|²e^{-nQ}dA)^{1/2}` for all `q` holomorphic in `|φ|>ρ₁`, `q = O(|z|^{n-k-1})`. The proof is the same (`η = √η√η` in Cauchy-Schwarz; `η = 1` on `|u'| ≤ log n`). `η = χ²` gives the Gram matrix of the `χF_k` exactly; `η = χ` gives `⟨q,χF_k⟩` for polynomials `q`, with `(∫χ|q|²)^{1/2} ≤ ‖q‖`.

Let `Γ_{jk} = ⟨χF_j,χF_k⟩`, `1 ≤ j,k ≤ N`. Apply it to `q = Σ_{j>k}c_jF_j`, `c_j = conj Γ_{jk}`: `Σ_{j>k}|Γ_{jk}|² ≤ C²n^{-1}‖Γ‖_op` (`q = O(z^{n-k-1})`: correct). Diagonal: `|Γ_{kk}-1| ≤ Cn^{-1/2}`. With `N ≤ M√n` rows and `x = ‖Γ-I‖_HS`, `‖Γ‖_op ≤ 1+x`:
`x² ≤ b(2+x)`, `b = 2C²Mn^{-1/2}`. For `b ≤ 1` this gives `x² ≤ 5b` (`bx ≤ x²/2+b²/2`). So **`‖Γ-I‖_HS ≤ C_M n^{-1/4}`**. The bootstrap is legitimate (`x < ∞` for each `n`) and necessary (the trace bound gives only `O(1)`). From `Γ` to the Gram matrix of the `P_k`: `N²` entries, error `e^{-c₂n}` each.

## 3.4.3 and the algebra of 3.4.5 — correct; one abstract lemma (S3)
Checked: `deg q ≤ m-1 = n-N-1 ≤ n-k-1` for all `k ≤ N`, so 3.3 applies to every `k`; `dim W = N` (Gram invertible), `dim 𝒫_m = m = n-N = dim(W^⊥∩𝒫_n)`; `q ↦ q-proj_W q` injective because `‖proj_W q‖ ≤ ½‖q‖`, hence onto; `‖q‖ ≤ 2‖r‖`; `8 = 2·2²`; the term `C_Mn^{1/2}` is right (`Cn` times `N·C/n`). Also `𝒫_m` is spanned by `p_{n,0},…,p_{n,m-1}` (weight `e^{-nQ}`, same `n`), so `K_m` is a partial sum of `K_n`.

**S3. Lemma.** `H` = `EuclideanSpace ℂ (Fin n)`; `V ⊆ H` of dimension `m`; `g_1,…,g_N ∈ H`, `N+m = n`; `Γ` = Gram matrix of the `g_k`, `‖Γ-I‖_HS ≤ ε ≤ ½`; `|⟨g_k,v⟩| ≤ β‖v‖` for `v ∈ V`, with `Nβ² ≤ 1/8`. Then for all `x,y ∈ H`
`|⟨x,y⟩ - Σ_k⟨x,g_k⟩⟨g_k,y⟩| ≤ 2ε‖x‖‖y‖ + κ(x)κ(y)`, `κ(x)² = 8‖proj_V x‖² + 16Nβ²‖x‖²`.
*Proof.* `W = span g_k`, `Tc = Σc_kg_k`, so `T*T = Γ` and `(1-ε)|c|² ≤ ‖Tc‖² ≤ (1+ε)|c|²`; `dim W = N`.
(1) `(P_W-TT*)` vanishes on `W^⊥`, and on `W`: `(P_W-TT*)Tc = T(I-Γ)c`, norm `≤ √(1+ε) ε|c| ≤ √((1+ε)/(1-ε)) ε‖Tc‖ ≤ 2ε‖Tc‖`. So `‖P_W-TT*‖ ≤ 2ε`. No inverse of `Γ` is needed.
(2) For `v ∈ V`, `P_Wv = Tc`: `‖P_Wv‖² = ⟨Tc,v⟩ ≤ |c|√N β‖v‖ ≤ √(2N)β‖P_Wv‖‖v‖`, so `‖P_Wv‖ ≤ ρ‖v‖`, `ρ² = 2Nβ² ≤ ¼`.
(3) `A : V → W^⊥`, `v ↦ v-P_Wv`, satisfies `‖v‖ ≤ 2‖Av‖`; injective, equal finite dimensions `m = n-N`, so onto (`LinearMap.injective_iff_surjective_of_finrank_eq_finrank`).
(4) `r ∈ W^⊥`, `‖r‖ = 1`, `r = Av`, `‖v‖ ≤ 2`: `|⟨x,r⟩| ≤ 2‖proj_V x‖+2ρ‖x‖`; so `‖P_{W^⊥}x‖² ≤ 8‖proj_V x‖²+8ρ²‖x‖² = κ(x)²`. Finally `⟨x,y⟩ = ⟨x,P_Wy⟩+⟨P_{W^⊥}x,P_{W^⊥}y⟩`. ∎
*Use*: `e_z = (conj p_j(z) e^{-nQ(z)/2})_{j<n}`, `g_k` = coefficients of `P_k`, `V` = the first `m` coordinates. `‖e_z‖² = K_n(z,z) ≤ C₀n`, `‖proj_V e_z‖² = K_m(z,z)`, `ε = C_Mn^{-1/4}`, `β = C_Mn^{-1/2}` (exact by S2). Result, for `z,w ∈ 𝒦`, `n ≥ n₀(M)`:
`|K_n(z,w) - Σ_{k≤N}P_k(z)conj P_k(w)e^{-n(Q(z)+Q(w))/2}| ≤ C_Mn^{3/4} + √(8K_m(z,z)+C_M√n)·√(8K_m(w,w)+C_M√n)`.

## 3.4.4 — correct
Write it with the circle `|ζ| = e^{-α/√n}`. Constants independent of `n`, `M`, `T`: `v₀, C₁` with `0 ≤ Q∘ψ-u ≤ C₁v²` for `|v| ≤ v₀` (from the contact of order 2; **both signs of `v`**; no global inequality is used here); `C₂` with `|log|φ(z)|| ≤ C₂|ξ|/√n` for `z = z₀+νξ/√(nΔQ)`, `ξ ∈ ℂ`, `n ≥ n(ξ)`.
`q ∈ 𝒫_m`, `‖q‖ = 1`; `h(ζ) = q(ψ(ζ))ζ^{-m}e^{-n𝒬(ζ)/2}` is holomorphic in `|ζ| > ρ₁` and `O(1/ζ)`, so `h(1/ω)` has a removable singularity at `ω = 0`: this takes care of ∞. `|h|² = |q∘ψ|²e^{-nu}|ζ|^{2N}`.
On `|ζ| = e^{-α/√n}`, `α ≤ v₀√n`: `|q|²e^{-nQ} ≤ C₀n` and `N ≥ M√n-1` give `|h|² ≤ C₀n e^{C₁α²-2Mα+2v₀}`; `α = M/C₁`: `|h|² ≤ C₀e^{2v₀}n e^{-M²/C₁}` there, hence for all `|ζ| ≥ e^{-α/√n}`.
For `z` as in (L), `T ≥ |ξ|`, `C₂T ≤ α`, and `n` large: `|v| ≤ v₀`, so `Q∘ψ-u ≥ 0` on either side of `∂S`, and `|ζ|^{-2N} ≤ e^{2C₂TM}` (`≤ 1` outside). So
`K_m(z,z) ≤ C₀e^{2v₀} n exp(-M²/C₁+2C₂TM)`.
**Order**: `ξ, η` (so `T`) fixed; `M ≥ C₁C₂T`; then `n ≥ n₀(M,ξ,η)`, in particular `n ≥ (M/(C₁v₀))²`, `n > M²`. `n → ∞` first, then `M → ∞`: right. Valid for `z` outside `S` and for complex `ξ`.

## 3.4.5 — correct
- `P_k` → `F_k`, at `z ∈ 𝒦` near `∂S`, inside or outside `S`: `P_k-F_k` is holomorphic on `B(z,1/√n)`, where `χ = 1`; `exists_norm_sq_mul_weight_le` (any compact, no relation to `S`) gives `|P_k-F_k|²e^{-nQ} ≤ Cn e^{-c₂n}`. With `|P_k|²e^{-nQ} ≤ 2C₀n` the sum over `N` values of `k` is off by `≤ C_M n^{3/2}e^{-c₂n/2}`.
- The error `O(e^{-M²/C})+O_M(n^{-1/4})` is right for fixed `ξ,η`; the first `O` depends on `T` (`e^{-M²/C₁+2C₂TM}`).
- Then `limsup_n | |K_n(z,w)|/(nΔQ) - G_M(ξ,η) | ≤ C e^{-M²/C₁+2C₂TM}` for every `M`, `G_M` = the integral up to `t = M`; `G_M → G`. This is (L).
- In 3.5 the positivity `φ'(z₀)ν(z₀)conj φ(z₀) = |φ'(z₀)|` is used silently. Proof: `|φ∘γ| = 1` gives `φ'(z₀)γ'(s) = iτφ(z₀)`, `τ` real, so with `ν = -iγ'` the product is `τ`; `τ ≠ 0` (`φ' ≠ 0`), and `τ ≥ 0` because `|φ(z₀+ρν)| > 1` for small `ρ > 0` (`side`).

# 4. (D)
**R2 (minorant).** With `L_n = {z : closedBall z (1/n) ⊆ S}` the proof of `le_ddbar` breaks: `subMean_radialMollify` needs one `r > 0` with `SubMean Q̌ c (z-t) r` for **all** `|t| < 1/n`, i.e. `Q̌ = Q` on `z-t+y`, `|y| < r`; these points can leave `S`. *Repair*: **`L_n = {z : closedBall z (2/n) ⊆ S}`** and `r < 1/n`: then `|t|+|y| < 2/n`. Nothing is lost (`2/n ≪ 1/√n`). New lemma: `S` compact, `S ⊆ predroplet Q`, `0 < qLap Q` on `S` ⊢ `∃ c B, 0 < c ∧ ∃ n₀, ∀ n ≥ n₀, ∃ Φ, IsSmoothMinorant Q L_n c B n Φ`, `c = min_S ddbar Q`.
I read the rest of `exists_isSmoothMinorant`: `low` uses only `Q̌ = Q` at `z`; `up`, `growth`, `K`, `R`, `B` do not see `L`; `n₂ ≥ 2/δ₀` and the thickening are used only for `le_ddbar` and disappear. The claim of the document about them is right. Up to the boundary: yes.

**Weight: correct.** The constant in the present proof is not uniform (it contains `S₁·2d ~ 1/d`), but the bound is: by scaling `G_d(t) = d G₁(t/d)`, `G₁` at the real level `ν = nd² ≥ 16`: `√(|t/d|²+1/ν)·d = √(|t|²+1/n)`; `|∇G_d| = |∇G₁|`; `|∂∂̄G_d| = d⁻¹|∂∂̄G₁| ≤ d⁻¹C√ν = C√n`; `|t| ≤ 2/√n ⟺ |t/d| ≤ 2/√ν`, `G_d ≤ 3d/√ν = 3/√n`. In the Lean proof `n` enters only through `1 ≤ n`, `√n` and `δ = 1/n`, so the lemma can be restated for `d = 1` and real `ν ≥ 16` with the same proof. [num: identical sup for `d = 1,…,10⁻³` at fixed `d√n`.]

**Decay: correct.** In `exists_integral_decay_le` the number `d` enters only through `hLL₂` and `n₂ ≥ 4/d²` (i.e. `2/√n ≤ d`); `A₀, C` depend on `c, B, C₄, C₅, D, m = 3`. Restate as: `∃ A₀ C n₁, ∀ n ≥ n₁, ∀ d, 2/√n ≤ d → ∀ w ∈ S, closedBall w d ⊆ L_n → ∀ ε A θ, …`, with `hmin` for `L_n`; the proof is the same text. `L := S` compact for `C₄, C₅`. `exists_decay_correction` needs no change. `ε := min(1, A₀/C_w)`, `C_w` the constant of the weight: uniform.
*Conclusion*: `w ∈ S` with depth `d_w ≥ 8/√n`; take `d = d_w/2`: `d√n ≥ 4`, and `closedBall w d ⊆ L_n` since `d_w/2 ≥ 4/√n > 2/n`. As `θ ≥ ε√n d` for `|ζ-w| ≥ d`:
`∫_{|ζ-w| ≥ d_w/2}|K_n(ζ,w)|²dA(ζ) ≤ Cn e^{-ε√n d_w}`. So (D) holds with threshold `C_D = 8`, and **`d₀` is not needed** (no step of the proof uses an upper bound of `d`). `‖K_n(z,w)‖ = ‖K_n(w,z)‖` turns it into the form of §2.

# 5. Seen in the other half (not checked systematically)
Re-derived and right: the density of `F_k` and the completion of the square, `‖F_k‖ → 1`, the constant `(2π)^{-1/4}n^{1/4}`, the identity `∮g dζ/ζ = 0` on the curves, `b = 1/(2a)`, the limit in 3.5. To write down: R3, R4, the sign of `φ'ν conj φ`, `ψ' ≠ 0` from injectivity.

# 6. Numerical checks (`/tmp/claude-1000/s/421015493231/scratchpad/refB`; ellipse, τ = 0.4; tests, not proofs)
- `t2.py`: `n^{-1/2}Var N_{A_n(δ)}`, n = 50, 100, 200: δ = -1.5: 0.548, 0.574, 0.592 (limit 0.634); δ = 0: 0.3158, 0.3173, 0.3182 (0.3202); δ = 1: 0.0423, 0.0413, 0.0405 (0.0386). Errors decrease like `n^{-1/2}`: the constant is right.
- `t3.py`: `n⁻¹∫_{|w-z|≥d/2}|K_n|²` at depth `d = D/√n`, D = 2, 4, 6, 8: ≈ 0.37, 1.0e-2, 2.8e-5, 6.8e-9, the same for n = 100, 400, 900 where the depth fits (D ≤ 4 only for n = 100), at both ends of the axes: (D) uniform up to depth `C/√n`.
- `t4.py`: the weight: uniform, as said.
- `t1.py`: `P_k` = projection of `χF_k` (sharp cutoff). n = 400: `‖Gram-I‖_HS` = 0.073 (M = 1), 0.159 (M = 2); `√n β` = 0.30, 1.84. `max|K_n-K_P|/n` and `max K_m/n` over 15 pairs agree within 0.02 (1.08; 0.89), as 3.4.5 predicts. The M values reachable are too small to see `K_m/n → 0`; at n = 100, M = 2 and n = 400, M = 3 the asymptotic regime is not reached (HS 0.36 and 1.6; the sharp cutoff at `|ζ| = 0.68` cuts `F_k`). So the numbers support the structure but do not test the smallness in `M`.

# 7. Not checked
3.1, 3.2, 3.3, 3.5 beyond §5 above (in particular `Q̌ = u∘φ`, the contact of order 2 and the tails, which 3.4 uses as hypotheses); that (H4) follows from a C¹ boundary; `theorem12_corrected`'s own proof; the Lean proofs of part 1 other than `PolyDbar`, `Minorant`, `DecayWeight`, `Decay`, `DecayStep`, `SubMean`, `KernelPoly` (read, not compiled); the line counts of §7; the literature (novelty, prior art); nothing was built in Lean.
