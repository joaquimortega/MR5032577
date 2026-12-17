# M01 — The correlation kernel (`CountingStatistics/Kernel.lean`)

> **Quality pass (December 2026, `blueprint/QUALITY_PASS.md`).** The `dA` API of `Kernel.lean`
> differs from §2.1 and the statements below: the instance `sFinite_dA` is replaced by the
> instance `isAddHaarMeasure_dA` (moved here from `Printed.lean`; Lean infers from it `SFinite`,
> `SigmaFinite`, translation invariance, `IsOpenPosMeasure` and `NoAtoms`), and `setLIntegral_dA`
> (from `Gaussian.lean`) and `ae_dA` (from `Bulk/Energy.lean`) moved here. `lintegral_dA`,
> `integral_dA` and `integrable_dA_iff` are unchanged. R1 is thus settled.

**Paper pages:** p. 2 (`dA = dx dy/π`), p. 3 (kernel (5), orthogonality relations), p. 4
((8), (9)), p. 10 (reproducing property of the polynomial Bergman kernel), p. 12 ("by the
reproducing property of the kernel, [the Berezin measure] defines a probability measure").

**Status:** fully proved (no `sorry`), builds without warnings.

**Depends on**
- M00 `Defs.lean`: `dA`, `weight`, `IsOrthonormalPolys`, `corrKernel`, `kernelVariance`,
  `pairEnergy`, `IsReproducingFamily`.
- Mathlib only otherwise.

**Provides** (Lean names used by other modules)
- `isReproducingFamily_corrKernel` (★; used by M06 `theorem11`, `theorem11_hausdorff`, `cor58`,
  M07b `theorem11_ginibre`).
- `pairEnergy_indicator_eq` (M06, proof of Theorem 1.1 from Proposition 5.1).
- `kernelVariance_le_lintegral_diag` (M06, Corollary 5.8 for `n < n₀`).
- The `dA` API: `sFinite_dA` (instance), `lintegral_dA`, `integral_dA`, `integrable_dA_iff`
  (used by M07; useful for M01b, M03, M04, M06 — see Requests).
- Kernel identities: `continuous_corrKernel`, `corrKernel_swap`, `norm_corrKernel_swap`,
  `corrKernel_self`, `norm_corrKernel_self`, `ofReal_sq_norm_corrKernel`,
  `integrable_sq_norm_corrKernel`, `integral_sq_norm_corrKernel`,
  `lintegral_sq_enorm_corrKernel` (useful for M01b `Determinantal.lean`).
- For abstract families: `IsReproducingFamily.measurable_enorm_sq`,
  `IsReproducingFamily.lintegral_lintegral_swap`, `enorm_indicator_sub_indicator`.

## 1. Overview

Let `p_0, …, p_{n-1}` be orthonormal for `e^{-nQ} dA` (`IsOrthonormalPolys Q n p`; only the
indices `j, k < n` are used, see NOTEBOOK candidate C1) and
`𝒦_n(z,w) = e^{-n(Q(z)+Q(w))/2} ∑_{j<n} p_j(z) conj(p_j(w))` (5). We prove:

1. `𝒦_n(w,z) = conj 𝒦_n(z,w)`, `𝒦_n(w,w) = e^{-nQ(w)} ∑_{j<n} |p_j(w)|² ≥ 0`.
2. The reproducing property `∫ |𝒦_n(z,w)|² dA(z) = 𝒦_n(w,w)`, by expanding
   `|𝒦_n(z,w)|² = 𝒦_n(z,w) conj 𝒦_n(z,w)` as a double finite sum and integrating termwise with
   the orthonormality relations. No continuity of `Q` is needed for this; continuity is only
   used for the joint measurability field of `IsReproducingFamily`.
3. For any `IsReproducingFamily K` (abstract kernels, as in Section 5):
   `pairEnergy (K n) 𝟙_A = 2 kernelVariance (K n) A` (the identity (9)), and
   `kernelVariance (K n) A ≤ ∫_A |K_n(z,z)| dA(z)`.

The route is the paper's (the paper uses these facts without proof). No route change.

## 2. Detailed proofs

Conventions: `dA = (ENNReal.ofReal π)⁻¹ • volume`; `K z w` abbreviates `corrKernel Q n p z w`;
`a_j(z) = (p j).eval z`; `W(z) = weight Q n z = e^{-nQ(z)}`.

### 2.1 `sFinite_dA`, `lintegral_dA`, `integral_dA`, `integrable_dA_iff`
- `SFinite dA`: unfold `dA`; `infer_instance` (s-finite measures are closed under scalar
  multiplication by any `c : ℝ≥0∞`). Needed because `dA` is a plain `def`, so instance search
  does not see through it; `lintegral_lintegral_swap` and `Measurable.lintegral_prod_right'`
  need `SFinite`.
- `lintegral_dA`: `lintegral_smul_measure` + `smul_eq_mul`.
- `integral_dA`: `integral_smul_measure`, then
  `((ENNReal.ofReal π)⁻¹).toReal = π⁻¹` by `ENNReal.toReal_inv`, `ENNReal.toReal_ofReal`
  (`Real.pi_pos.le`).
- `integrable_dA_iff`: `integrable_smul_measure` with `c ≠ 0` (`simp`) and `c ≠ ∞`
  (`simpa using Real.pi_pos`).

### 2.2 `continuous_corrKernel` (hypothesis `Continuous Q`)
`unfold corrKernel; fun_prop` (polynomial evaluation, `conj`, `Complex.ofReal`, `Real.exp`,
finite sums are `fun_prop`-continuous). Joint measurability is `Continuous.measurable`.

### 2.3 `corrKernel_swap`, `norm_corrKernel_swap`
`conj (E · ∑_j a_j(z) conj a_j(w)) = E · ∑_j conj a_j(z) a_j(w)` for real `E`
(`map_mul`, `map_sum`, `Complex.conj_ofReal`, `Complex.conj_conj`); the exponent is symmetric
(`add_comm (Q w)`), and each term is `a_j(w) conj a_j(z)` after `mul_comm`. Norm:
`Complex.norm_conj`.

### 2.4 `corrKernel_self`, `norm_corrKernel_self`
`e^{-n(Q(w)+Q(w))/2} = W(w)` (`congr 1; ring`), and `a_j(w) conj a_j(w) = ‖a_j(w)‖²`
(`Complex.mul_conj`, `Complex.normSq_eq_norm_sq`), then push the casts. The real number
`W(w) ∑ ‖a_j(w)‖²` is `≥ 0`, so `Complex.norm_real` + `Real.norm_of_nonneg` give the norm.

### 2.5 `ofReal_sq_norm_corrKernel`
With `E = e^{-n(Q(z)+Q(w))/2}`: `E² = W(w) W(z)` (`sq`, `← Real.exp_add` twice, `ring` in the
exponent). Then
`(‖K‖² : ℂ) = K · conj K` (`Complex.mul_conj'`)
`= E² (∑_j a_j(z) conj a_j(w)) (∑_k conj a_k(z) a_k(w))` (`simp` with `map_mul`, `map_sum`,
`conj_ofReal`, `conj_conj`, then `ring`)
`= ∑_j ∑_k (conj a_j(w) a_k(w) W(w)) (a_j(z) conj a_k(z) W(z))` (`Finset.sum_mul_sum`,
`Finset.mul_sum` twice, `ring` termwise).

### 2.6 `integrable_sq_norm_corrKernel` (hypothesis `IsOrthonormalPolys Q n p`)
The complex function `z ↦ (‖K z w‖² : ℂ)` equals by 2.5 a finite double sum of constants times
`f_{jk}(z) = a_j(z) conj a_k(z) W(z)`, which are `dA`-integrable by `hp.integrable j _ k _`
(`j, k ∈ range n`). So it is integrable (`integrable_finsetSum` twice, `Integrable.const_mul`).
Its real part `RCLike.re (‖K‖² : ℂ) = ‖K‖²` (`RCLike.ofReal_re`) is integrable
(`Integrable.re`, `Integrable.congr`).

### 2.7 `integral_sq_norm_corrKernel` — the reproducing property (p. 10)
Cast to `ℂ` (`Complex.ofReal_injective`, `← integral_complex_ofReal`), rewrite with 2.5, and
integrate the double sum termwise (`integral_finsetSum` twice, `integral_const_mul`). By
`hp.orthonormal j _ k _`, `∫ f_{jk} dA = if j = k then 1 else 0`, so the inner sum over `k`
collapses to the term `k = j` (`Finset.sum_eq_single`): the integral is
`∑_j conj a_j(w) a_j(w) W(w) = W(w) ∑_j ‖a_j(w)‖² = ‖K w w‖` (`Complex.conj_mul'`,
`norm_corrKernel_self`).

### 2.8 `lintegral_sq_enorm_corrKernel`
`‖K w w‖ₑ = ofReal ‖K w w‖` (`ofReal_norm`) `= ofReal (∫ ‖K z w‖² dA)` (2.7)
`= ∫⁻ ofReal (‖K z w‖²) dA` (`ofReal_integral_eq_lintegral_ofReal`, integrability 2.6,
nonnegativity `sq_nonneg`) `= ∫⁻ ‖K z w‖ₑ² dA` (`ENNReal.ofReal_pow`, `ofReal_norm`).

### 2.9 `isReproducingFamily_corrKernel` ★
Structure fields: `measurable n` from 2.2; `norm_symm n z w` from 2.3; `reproducing n w` from
2.8 applied to `hp n`. Every hypothesis is used: `hQ` only in `measurable`.

### 2.10 `IsReproducingFamily.measurable_enorm_sq`, `IsReproducingFamily.lintegral_lintegral_swap`
`(hK.measurable n).eNorm.pow_const 2`. For the swap: `MeasureTheory.lintegral_lintegral_swap`
for the restricted measures `dA.restrict t`, `dA.restrict s` (s-finite), with `AEMeasurable` of
the uncurried integrand from `measurable_enorm_sq`; then rename variables and use
`hK.norm_symm` under `lintegral_congr` (via `← ofReal_norm`). No measurability of `s`, `t` is
needed (restricted measures).

### 2.11 `enorm_indicator_sub_indicator`
Four cases `z ∈ A`, `w ∈ A` (`by_cases`, `simp`).

### 2.12 `pairEnergy_indicator_eq` (hypothesis `MeasurableSet A`)
For fixed `z`, the inner integral `∫⁻ w, ‖𝟙_A z - 𝟙_A w‖ₑ ‖K z w‖ₑ² dA(w)` equals
`A.indicator F z + Aᶜ.indicator G z` with `F z = ∫⁻ w in Aᶜ, ‖K z w‖ₑ²`,
`G z = ∫⁻ w in A, ‖K z w‖ₑ²`: case `z ∈ A`: the integrand is `Aᶜ.indicator (‖K z ·‖ₑ²)`,
and `lintegral_indicator hA.compl`; case `z ∉ A`: symmetric with `lintegral_indicator hA`
(rewrite the two indicator values with `indicator_of_mem`/`indicator_of_notMem` *as stated
equalities* — a bare `rw` would also rewrite the indicator inside the integrand). Then
`lintegral_add_left` (measurability of `A.indicator F`: `F` is measurable by
`Measurable.lintegral_prod_right'` applied to `measurable_enorm_sq`, then
`Measurable.indicator hA`), `lintegral_indicator` twice, and 2.10 with `s = Aᶜ`, `t = A` turns
`∫_{Aᶜ}∫_A` into `∫_A∫_{Aᶜ}`; `two_mul`.

### 2.13 `kernelVariance_le_lintegral_diag`
For every `z`: `∫⁻ w in Aᶜ, ‖K z w‖ₑ² ≤ ∫⁻ w, ‖K z w‖ₑ²` (`setLIntegral_le_lintegral`, no
measurability) `= ∫⁻ w, ‖K w z‖ₑ²` (`norm_symm`) `= ‖K z z‖ₑ` (`reproducing`); integrate over
`A` with `lintegral_mono`. `A` need not be measurable.

## 3. Lean statements (verbatim from `CountingStatistics/Kernel.lean`)

```lean
/-- `dA = π⁻¹ • volume` is s-finite (needed for Tonelli). -/
instance sFinite_dA : SFinite dA

/-- `∫⁻ f dA = π⁻¹ ∫⁻ f dx dy`. -/
lemma lintegral_dA (f : ℂ → ℝ≥0∞) : ∫⁻ z, f z ∂dA = (ENNReal.ofReal π)⁻¹ * ∫⁻ z, f z

/-- `∫ f dA = π⁻¹ ∫ f dx dy`. -/
lemma integral_dA {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : ℂ → E) :
    ∫ z, f z ∂dA = π⁻¹ • ∫ z, f z

/-- Integrability with respect to `dA` is integrability with respect to `volume`. -/
lemma integrable_dA_iff {E : Type*} [NormedAddCommGroup E] {f : ℂ → E} :
    Integrable f dA ↔ Integrable f

/-- The correlation kernel of a continuous potential is jointly continuous. -/
lemma continuous_corrKernel {Q : ℂ → ℝ} (hQ : Continuous Q) (n : ℕ) (p : ℕ → ℂ[X]) :
    Continuous (fun x : ℂ × ℂ => corrKernel Q n p x.1 x.2)

/-- Hermitian symmetry of (5): `𝒦_n(w,z) = conj 𝒦_n(z,w)`. -/
lemma corrKernel_swap (Q : ℂ → ℝ) (n : ℕ) (p : ℕ → ℂ[X]) (z w : ℂ) :
    corrKernel Q n p w z = conj (corrKernel Q n p z w)

/-- `|𝒦_n(w,z)| = |𝒦_n(z,w)|`. -/
lemma norm_corrKernel_swap (Q : ℂ → ℝ) (n : ℕ) (p : ℕ → ℂ[X]) (z w : ℂ) :
    ‖corrKernel Q n p w z‖ = ‖corrKernel Q n p z w‖

/-- The diagonal of (5) is real and nonnegative:
`𝒦_n(w,w) = e^{-nQ(w)} ∑_{j<n} |p_j(w)|²`. -/
lemma corrKernel_self (Q : ℂ → ℝ) (n : ℕ) (p : ℕ → ℂ[X]) (w : ℂ) :
    corrKernel Q n p w w =
      ((weight Q n w * ∑ j ∈ Finset.range n, ‖(p j).eval w‖ ^ 2 : ℝ) : ℂ)

/-- `|𝒦_n(w,w)| = e^{-nQ(w)} ∑_{j<n} |p_j(w)|²`. -/
lemma norm_corrKernel_self (Q : ℂ → ℝ) (n : ℕ) (p : ℕ → ℂ[X]) (w : ℂ) :
    ‖corrKernel Q n p w w‖ = weight Q n w * ∑ j ∈ Finset.range n, ‖(p j).eval w‖ ^ 2

/-- Expansion of the square of (5): `|𝒦_n(z,w)|² = ∑_{j,k<n} c_{jk}(w) f_{jk}(z)` with
`c_{jk}(w) = conj(p_j(w)) p_k(w) e^{-nQ(w)}` and `f_{jk}(z) = p_j(z) conj(p_k(z)) e^{-nQ(z)}`. -/
lemma ofReal_sq_norm_corrKernel (Q : ℂ → ℝ) (n : ℕ) (p : ℕ → ℂ[X]) (z w : ℂ) :
    ((‖corrKernel Q n p z w‖ ^ 2 : ℝ) : ℂ) =
      ∑ j ∈ Finset.range n, ∑ k ∈ Finset.range n,
        (conj ((p j).eval w) * (p k).eval w * (weight Q n w : ℂ)) *
          ((p j).eval z * conj ((p k).eval z) * (weight Q n z : ℂ))

/-- `z ↦ |𝒦_n(z,w)|²` is `dA`-integrable. -/
lemma integrable_sq_norm_corrKernel {Q : ℂ → ℝ} {n : ℕ} {p : ℕ → ℂ[X]}
    (hp : IsOrthonormalPolys Q n p) (w : ℂ) :
    Integrable (fun z => ‖corrKernel Q n p z w‖ ^ 2) dA

/-- The reproducing property (p. 10), Bochner form: `∫ |𝒦_n(z,w)|² dA(z) = |𝒦_n(w,w)|`. -/
lemma integral_sq_norm_corrKernel {Q : ℂ → ℝ} {n : ℕ} {p : ℕ → ℂ[X]}
    (hp : IsOrthonormalPolys Q n p) (w : ℂ) :
    ∫ z, ‖corrKernel Q n p z w‖ ^ 2 ∂dA = ‖corrKernel Q n p w w‖

/-- The reproducing property (p. 10), `ℝ≥0∞` form. -/
lemma lintegral_sq_enorm_corrKernel {Q : ℂ → ℝ} {n : ℕ} {p : ℕ → ℂ[X]}
    (hp : IsOrthonormalPolys Q n p) (w : ℂ) :
    ∫⁻ z, ‖corrKernel Q n p z w‖ₑ ^ 2 ∂dA = ‖corrKernel Q n p w w‖ₑ

/-- The correlation kernel (5) of a continuous potential and a family of orthonormal polynomial
systems is a reproducing family (p. 10): it is jointly measurable, `|𝒦_n(z,w)| = |𝒦_n(w,z)|`,
and `∫ |𝒦_n(z,w)|² dA(z) = 𝒦_n(w,w)`. -/
theorem isReproducingFamily_corrKernel {Q : ℂ → ℝ} (hQ : Continuous Q) {p : ℕ → ℕ → ℂ[X]}
    (hp : ∀ n, IsOrthonormalPolys Q n (p n)) :
    IsReproducingFamily (fun n => corrKernel Q n (p n))

/-- `(z, w) ↦ |K_n(z,w)|²` is measurable on `ℂ × ℂ`. -/
lemma IsReproducingFamily.measurable_enorm_sq {K : ℕ → ℂ → ℂ → ℂ}
    (hK : IsReproducingFamily K) (n : ℕ) :
    Measurable (fun x : ℂ × ℂ => ‖K n x.1 x.2‖ₑ ^ 2)

/-- Tonelli and symmetry: `∫_s ∫_t |K(z,w)|² dA(w) dA(z) = ∫_t ∫_s |K(z,w)|² dA(w) dA(z)`
(no measurability of `s`, `t` is needed). -/
lemma IsReproducingFamily.lintegral_lintegral_swap {K : ℕ → ℂ → ℂ → ℂ}
    (hK : IsReproducingFamily K) (n : ℕ) (s t : Set ℂ) :
    ∫⁻ z in s, ∫⁻ w in t, ‖K n z w‖ₑ ^ 2 ∂dA ∂dA =
      ∫⁻ z in t, ∫⁻ w in s, ‖K n z w‖ₑ ^ 2 ∂dA ∂dA

/-- `|𝟙_A(z) - 𝟙_A(w)| = 𝟙_A(z) 𝟙_{Aᶜ}(w) + 𝟙_{Aᶜ}(z) 𝟙_A(w)`. -/
lemma enorm_indicator_sub_indicator (A : Set ℂ) (z w : ℂ) :
    ‖A.indicator (fun _ => (1 : ℝ)) z - A.indicator (fun _ => (1 : ℝ)) w‖ₑ =
      A.indicator (fun _ => (1 : ℝ≥0∞)) z * Aᶜ.indicator (fun _ => (1 : ℝ≥0∞)) w +
        Aᶜ.indicator (fun _ => (1 : ℝ≥0∞)) z * A.indicator (fun _ => (1 : ℝ≥0∞)) w

/-- `pairEnergy` of an indicator is twice the kernel side of (9) (p. 4):
`∫∫ |𝟙_A(z) - 𝟙_A(w)| |K(z,w)|² dA dA = 2 ∫_A ∫_{Aᶜ} |K(z,w)|² dA dA`, by Tonelli and the
symmetry `|K(z,w)| = |K(w,z)|`. -/
theorem pairEnergy_indicator_eq {K : ℕ → ℂ → ℂ → ℂ} (hK : IsReproducingFamily K) (n : ℕ)
    {A : Set ℂ} (hA : MeasurableSet A) :
    pairEnergy (K n) (A.indicator fun _ => 1) = 2 * kernelVariance (K n) A

/-- The kernel side of (9) is at most `∫_A |K(z,z)| dA(z)`, by the reproducing property and the
symmetry (the inner integral over `Aᶜ` is at most the integral over `ℂ`). -/
theorem kernelVariance_le_lintegral_diag {K : ℕ → ℂ → ℂ → ℂ} (hK : IsReproducingFamily K)
    (n : ℕ) (A : Set ℂ) :
    kernelVariance (K n) A ≤ ∫⁻ z in A, ‖K n z z‖ₑ ∂dA
```

## 4. NOTEBOOK candidates (pp. 2–4, 10, 12)

Numbers refer to the consolidated `NOTEBOOK.md` (N-01..N-25).

- **C1 = N-24 (p. 3, orthogonality relations, clarification; adds an example).** Printed: `∫ p_j conj(p_k) e^{-nQ} dA =
  δ_{jk}`, "`j, k = 0, 1, …`". Under the standing assumptions (`Q ∈ C²` and (2)) the moments
  `∫ |z|^{2j} e^{-nQ} dA` need not be finite for all `j`, so orthonormal polynomials of all
  degrees need not exist. Example: `Q(z) = 2 log(1 + |z|²)` satisfies (2)
  (`liminf Q/log|z|² = 2 > 1`, `η = 1`), but `|z|^{2j} e^{-nQ} = |z|^{2j}(1 + |z|²)^{-2n}` is integrable
  iff `j < 2n - 1`. Only `j, k ≤ n - 1` are used (the kernel (5) sums `j < n`), and for these
  the moments exist (`(1+η)n - 1 > n - 1`). Correction: "`j, k = 0, 1, …, n - 1`". Also, the
  `p_j = p_{j,n}` depend on `n` (suppressed in the notation). The formalization uses
  `j, k < n` (`IsOrthonormalPolys`).
- **C2 (p. 10 / p. 12, implicit fact; could be appended to N-25).** The paper uses, without stating it, the identity
  `∫ |𝒦_n(z,w)|² dA(z) = 𝒦_n(w,w)` (p. 12: "By the reproducing property of the kernel, it
  defines a probability measure"); p. 10 states the reproducing property only as
  `p(z) = ∫ k_n(z,w) p(w) e^{-nQ(w)} dA(w)`. The identity follows by applying that formula to
  `p = k_n(·, w)` (degree `< n`) — or directly from orthonormality, as done here. Minor
  clarification; no change needed.
- **C3 (p. 4, (9); N-25).** Verified: `½ ∫∫ |𝟙_A(z) - 𝟙_A(w)| |𝒦_n|² = ∫_A ∫_{Aᶜ} |𝒦_n|²` uses only
  `|𝒦_n(z,w)| = |𝒦_n(w,z)|` and Tonelli (formalized as `pairEnergy_indicator_eq`). No issue.

## 5. Requests

- **R1 (coordinator; `dA` API).** `sFinite_dA`, `lintegral_dA`, `integral_dA`,
  `integrable_dA_iff` live here. M03 (`Gaussian.lean`) imports only `Defs.lean`; if its author
  needs the same facts, they should import `Kernel.lean` (or the coordinator moves this section
  to a shared file) rather than duplicate the instance.
- **R2 (M01b `Determinantal.lean`).** `corrKernel_self`, `ofReal_sq_norm_corrKernel`,
  `integral_sq_norm_corrKernel` and `continuous_corrKernel` are available for the proof of
  (8)–(9).
