/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import CountingStatistics.Kernel
import CountingStatistics.Determinantal.Andreief

/-!
# The eigenvalue law (3) as a determinantal process (module M01b)

J. Marzo, L. Molag, J. Ortega-Cerdà, *Universality for fluctuations of counting statistics of
random normal matrices*, J. London Math. Soc. (2) **113** (2026), e70462, pp. 2–4.

Let `p_0, …, p_{n-1}` be orthonormal for `e^{-nQ} dA` (`IsOrthonormalPolys Q n p`). With the
Gram matrix `G_h = [∫ p_j conj(p_k) e^{-nQ} h dA]_{j,k<n}` (`CS.gram`):

* `jointDensity Q n z = |∏_j lc(p_j)|⁻² |det [p_j(z_i)]|² ∏_i e^{-nQ(z_i)}` (Vandermonde), hence,
  by Andreief's identity, `∫ jointDensity · ∏_i h(z_i) dA^{⊗n} = n! |∏_j lc(p_j)|⁻² det G_h`;
* the normalisation `Z_n = n! |∏_j lc(p_j)|⁻² ∈ (0, ∞)`, so `eigenvalueLaw Q n` is a probability
  measure, and `𝔼 ∏_i h(z_i) = det G_h` (`CS.integral_prod_eigenvalueLaw`);
* comparing the coefficients of `t` and `t²` in `𝔼 ∏_i (1 + t g(z_i)) = det (1 + t G_g)`:
  `𝔼 ∑_i g(z_i) = tr G_g` and `𝔼 (∑_i g(z_i))² = tr G_{g²} + (tr G_g)² - tr (G_g²)`;
* the trace form of the variance: `Var 𝔛_n(f) = tr G_{f²} - tr (G_f²)`
  (`CS.ofReal_variance_linearStatistic`).

See `blueprint/M01b_Determinantal.md`.
-/

open MeasureTheory Set Polynomial Matrix
open scoped ENNReal NNReal Real ComplexConjugate ComplexOrder

namespace CS

/-- `dA = π⁻¹ • volume` is σ-finite (needed for `Measure.pi` and Fubini). -/
instance sigmaFinite_dA : SigmaFinite dA := by
  refine Measure.sigmaFinite_of_le volume (Measure.le_iff'.2 fun s => ?_)
  rw [dA, smul_apply, smul_eq_mul]
  refine mul_le_of_le_one_left zero_le (ENNReal.inv_le_one.2 ?_)
  exact ENNReal.one_le_ofReal.2 (by linarith [Real.pi_gt_three])

/-! ## The Gram matrix of a test function -/

/-- The Gram matrix `G_h = [∫ p_j conj(p_k) e^{-nQ} h dA]_{j,k<n}` of a test function
`h : ℂ → ℂ`; by orthonormality `G_1 = 1` (`CS.gram_one`). -/
noncomputable def gram (Q : ℂ → ℝ) (n : ℕ) (p : ℕ → ℂ[X]) (h : ℂ → ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  of fun j k => ∫ x, (p j).eval x * conj ((p k).eval x) * (weight Q n x : ℂ) * h x ∂dA

variable {Q : ℂ → ℝ} {n : ℕ} {p : ℕ → ℂ[X]}

/-- The integrand of `G_h` is integrable for bounded measurable `h`. -/
theorem integrable_gram_integrand (hp : IsOrthonormalPolys Q n p) {h : ℂ → ℂ}
    (hh : Measurable h) {B : ℝ} (hB : ∀ x, ‖h x‖ ≤ B) (j k : Fin n) :
    Integrable (fun x => (p j).eval x * conj ((p k).eval x) * (weight Q n x : ℂ) * h x) dA :=
  (hp.integrable j j.isLt k k.isLt).mul_bdd hh.aestronglyMeasurable (ae_of_all _ hB)

/-- Orthonormality: `G_1 = 1`. -/
theorem gram_one (hp : IsOrthonormalPolys Q n p) : gram Q n p (fun _ => 1) = 1 := by
  ext j k
  simp only [gram, of_apply, mul_one, Matrix.one_apply, hp.orthonormal j j.isLt k k.isLt,
    Fin.val_inj]

/-- `G_{c h} = c G_h`. -/
theorem gram_const_mul (Q : ℂ → ℝ) (n : ℕ) (p : ℕ → ℂ[X]) (c : ℂ) (h : ℂ → ℂ) :
    gram Q n p (fun x => c * h x) = c • gram Q n p h := by
  ext j k
  simp only [gram, of_apply, Matrix.smul_apply, smul_eq_mul]
  rw [← integral_const_mul]
  congr 1
  ext x
  ring

/-- `G_{1 + t g} = 1 + t G_g` for bounded measurable `g`. -/
theorem gram_one_add_mul (hp : IsOrthonormalPolys Q n p) {g : ℂ → ℂ} (hg : Measurable g)
    {B : ℝ} (hB : ∀ x, ‖g x‖ ≤ B) (t : ℂ) :
    gram Q n p (fun x => 1 + t * g x) = 1 + t • gram Q n p g := by
  ext j k
  have h1 := integrable_gram_integrand hp (h := fun _ => (1 : ℂ)) measurable_const
    (B := 1) (fun _ => by simp) j k
  have h2 := (integrable_gram_integrand hp hg hB j k).const_mul t
  have hsplit : (fun x => (p j).eval x * conj ((p k).eval x) * (weight Q n x : ℂ) *
      (1 + t * g x)) = fun x => (p j).eval x * conj ((p k).eval x) * (weight Q n x : ℂ) * 1 +
        t * ((p j).eval x * conj ((p k).eval x) * (weight Q n x : ℂ) * g x) := by
    funext x; ring
  have hone := congrFun (congrFun (gram_one hp) j) k
  simp only [gram, of_apply] at hone
  simp only [gram, of_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  rw [hsplit, integral_add h1 h2, integral_const_mul, hone]

/-! ## The joint density and Andreief's identity -/

/-- The joint density (3) is nonnegative. -/
theorem jointDensity_nonneg (Q : ℂ → ℝ) (n : ℕ) (z : Fin n → ℂ) : 0 ≤ jointDensity Q n z := by
  unfold jointDensity weight
  positivity

/-- The leading coefficients of an orthonormal system do not vanish:
`0 < |∏_{j<n} lc(p_j)|²`. -/
theorem sq_norm_prod_leadingCoeff_pos (hp : IsOrthonormalPolys Q n p) :
    0 < ‖∏ j : Fin n, (p j).leadingCoeff‖ ^ 2 := by
  refine pow_pos (norm_pos_iff.2 (Finset.prod_ne_zero_iff.2 fun j _ => ?_)) 2
  exact (hp.leadingCoeff_pos (j : ℕ) j.isLt).ne'

/-- **Vandermonde form of (3)**:
`jointDensity(z) ∏_i h(z_i) = |∏_j lc(p_j)|⁻² det [p_j(z_i) e^{-nQ(z_i)} h(z_i)]`
`· det [conj p_j(z_i)]`. -/
theorem ofReal_jointDensity_mul_prod (hp : IsOrthonormalPolys Q n p) (h : ℂ → ℂ)
    (z : Fin n → ℂ) :
    (jointDensity Q n z : ℂ) * ∏ i, h (z i) =
      (((‖∏ j : Fin n, (p j).leadingCoeff‖ ^ 2)⁻¹ : ℝ) : ℂ) *
        (det (of fun i j : Fin n => (p j).eval (z i) * ((weight Q n (z i) : ℂ) * h (z i))) *
          det (of fun i j : Fin n => conj ((p j).eval (z i)))) := by
  set V : ℂ := ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (z j - z i) with hV
  set κ : ℂ := ∏ j : Fin n, (p j).leadingCoeff
  have hκ0 : ((‖κ‖ ^ 2 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (sq_norm_prod_leadingCoeff_pos hp).ne'
  have hP : det (of fun i j : Fin n => (p j).eval (z i)) = κ * V :=
    det_eval_eq_prod_leadingCoeff_mul p hp.natDegree_eq z
  have hF : det (of fun i j : Fin n => (p j).eval (z i) * ((weight Q n (z i) : ℂ) * h (z i))) =
      (∏ i, ((weight Q n (z i) : ℂ) * h (z i))) * (κ * V) := by
    rw [← hP, ← det_mul_column]
    congr 1
    ext i j
    simp only [of_apply]
    ring
  have hG : det (of fun i j : Fin n => conj ((p j).eval (z i))) = conj (κ * V) := by
    rw [← hP, RingHom.map_det]
    rfl
  have hJ : (jointDensity Q n z : ℂ) = ((‖V‖ ^ 2 : ℝ) : ℂ) * ∏ i, (weight Q n (z i) : ℂ) := by
    simp only [jointDensity, hV, norm_prod, Finset.prod_pow, Complex.ofReal_mul,
      Complex.ofReal_prod, Complex.ofReal_pow]
  have hmc : (κ * V) * conj (κ * V) = ((‖κ‖ ^ 2 : ℝ) : ℂ) * ((‖V‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.mul_conj', norm_mul]
    push_cast
    ring
  rw [hF, hG, hJ, eq_comm, Complex.ofReal_inv, inv_mul_eq_iff_eq_mul₀ hκ0,
    Finset.prod_mul_distrib]
  linear_combination (∏ i, (weight Q n (z i) : ℂ)) * (∏ i, h (z i)) * hmc

/-- `z ↦ jointDensity(z) ∏_i h(z_i)` is integrable for `dA^{⊗n}`, `h` bounded measurable. -/
theorem integrable_jointDensity_mul_prod (hp : IsOrthonormalPolys Q n p) {h : ℂ → ℂ}
    (hh : Measurable h) {B : ℝ} (hB : ∀ x, ‖h x‖ ≤ B) :
    Integrable (fun z => (jointDensity Q n z : ℂ) * ∏ i, h (z i)) (Measure.pi fun _ => dA) := by
  have hFG : ∀ j k : Fin n, Integrable (fun x => (p j).eval x * ((weight Q n x : ℂ) * h x) *
      conj ((p k).eval x)) dA := fun j k =>
    (integrable_gram_integrand hp hh hB j k).congr (ae_of_all _ fun x => by ring)
  refine ((integrable_det_mul_det (μ := dA) (fun j x => (p j).eval x * ((weight Q n x : ℂ) * h x))
    (fun k x => conj ((p k).eval x)) hFG).const_mul
      (((‖∏ j : Fin n, (p j).leadingCoeff‖ ^ 2)⁻¹ : ℝ) : ℂ)).congr (ae_of_all _ fun z => ?_)
  exact (ofReal_jointDensity_mul_prod hp h z).symm

/-- **Andreief's identity for (3)**:
`∫ jointDensity(z) ∏_i h(z_i) dA^{⊗n}(z) = n! |∏_j lc(p_j)|⁻² det G_h`. -/
theorem integral_jointDensity_mul_prod (hp : IsOrthonormalPolys Q n p) {h : ℂ → ℂ}
    (hh : Measurable h) {B : ℝ} (hB : ∀ x, ‖h x‖ ≤ B) :
    ∫ z, (jointDensity Q n z : ℂ) * ∏ i, h (z i) ∂(Measure.pi fun _ => dA) =
      ((n.factorial / ‖∏ j : Fin n, (p j).leadingCoeff‖ ^ 2 : ℝ) : ℂ) * det (gram Q n p h) := by
  have hFG : ∀ j k : Fin n, Integrable (fun x => (p j).eval x * ((weight Q n x : ℂ) * h x) *
      conj ((p k).eval x)) dA := fun j k =>
    (integrable_gram_integrand hp hh hB j k).congr (ae_of_all _ fun x => by ring)
  have hgram : (of fun j k : Fin n => ∫ x, (p j).eval x * ((weight Q n x : ℂ) * h x) *
      conj ((p k).eval x) ∂dA) = gram Q n p h := by
    ext j k
    simp only [gram, of_apply]
    congr 1
    ext x
    ring
  simp_rw [ofReal_jointDensity_mul_prod hp h]
  rw [integral_const_mul, integral_det_mul_det (μ := dA)
    (fun j x => (p j).eval x * ((weight Q n x : ℂ) * h x)) (fun k x => conj ((p k).eval x)) hFG,
    hgram]
  push_cast
  ring

/-- The joint density (3) is integrable for `dA^{⊗n}`. -/
theorem integrable_jointDensity (hp : IsOrthonormalPolys Q n p) :
    Integrable (jointDensity Q n) (Measure.pi fun _ => dA) := by
  refine (integrable_jointDensity_mul_prod hp (h := fun _ => (1 : ℂ)) measurable_const (B := 1)
    (fun _ => by simp)).re.congr (ae_of_all _ fun z => ?_)
  simp

/-- The normalisation constant: `∫ jointDensity dA^{⊗n} = n! |∏_j lc(p_j)|⁻²`. -/
theorem integral_jointDensity (hp : IsOrthonormalPolys Q n p) :
    ∫ z, jointDensity Q n z ∂(Measure.pi fun _ => dA) =
      n.factorial / ‖∏ j : Fin n, (p j).leadingCoeff‖ ^ 2 := by
  have h := integral_jointDensity_mul_prod hp (h := fun _ => (1 : ℂ)) measurable_const (B := 1)
    (fun _ => by simp)
  simp only [Finset.prod_const_one, mul_one, gram_one hp, det_one, integral_complex_ofReal] at h
  exact_mod_cast h

/-- The normalisation constant `Z_n` of (3), as the `ℝ≥0∞` integral of `eigenvalueLaw`. -/
theorem lintegral_jointDensity (hp : IsOrthonormalPolys Q n p) :
    ∫⁻ z, ENNReal.ofReal (jointDensity Q n z) ∂(Measure.pi fun _ => dA) =
      ENNReal.ofReal (n.factorial / ‖∏ j : Fin n, (p j).leadingCoeff‖ ^ 2) := by
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_jointDensity hp)
    (ae_of_all _ (jointDensity_nonneg Q n)), integral_jointDensity hp]

/-! ## The eigenvalue law -/

/-- The eigenvalue law (3) is a probability measure. -/
theorem isProbabilityMeasure_eigenvalueLaw (hp : IsOrthonormalPolys Q n p) :
    IsProbabilityMeasure (eigenvalueLaw Q n) := by
  have hpos : 0 < (n.factorial : ℝ) / ‖∏ j : Fin n, (p j).leadingCoeff‖ ^ 2 :=
    div_pos (Nat.cast_pos.2 n.factorial_pos) (sq_norm_prod_leadingCoeff_pos hp)
  constructor
  rw [eigenvalueLaw, smul_apply, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ, lintegral_jointDensity hp, smul_eq_mul]
  exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.2 hpos).ne' ENNReal.ofReal_ne_top

/-- Expectations under (3):
`∫ g d(eigenvalueLaw Q n) = |∏_j lc(p_j)|² / n! · ∫ jointDensity(z) g(z) dA^{⊗n}(z)`. -/
theorem integral_eigenvalueLaw (hp : IsOrthonormalPolys Q n p) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (g : (Fin n → ℂ) → E) :
    ∫ z, g z ∂(eigenvalueLaw Q n) =
      (‖∏ j : Fin n, (p j).leadingCoeff‖ ^ 2 / n.factorial) •
        ∫ z, jointDensity Q n z • g z ∂(Measure.pi fun _ => dA) := by
  have hc := sq_norm_prod_leadingCoeff_pos hp
  rw [eigenvalueLaw, integral_smul_measure, integral_withDensity_eq_integral_toReal_smul₀
    (integrable_jointDensity hp).aemeasurable.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top), lintegral_jointDensity hp, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal (div_nonneg (Nat.cast_nonneg _) hc.le), inv_div]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  simp only
  rw [ENNReal.toReal_ofReal (jointDensity_nonneg Q n z)]

/-- **The generating function**: `𝔼 ∏_i h(z_i) = det G_h` for bounded measurable `h`. -/
theorem integral_prod_eigenvalueLaw (hp : IsOrthonormalPolys Q n p) {h : ℂ → ℂ}
    (hh : Measurable h) {B : ℝ} (hB : ∀ x, ‖h x‖ ≤ B) :
    ∫ z, ∏ i, h (z i) ∂(eigenvalueLaw Q n) = det (gram Q n p h) := by
  have hc := (sq_norm_prod_leadingCoeff_pos hp).ne'
  have hn : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 n.factorial_ne_zero
  rw [integral_eigenvalueLaw hp]
  simp_rw [Complex.real_smul]
  rw [integral_jointDensity_mul_prod hp hh hB, ← mul_assoc,
    ← Complex.ofReal_mul, div_mul_div_comm, mul_comm (n.factorial : ℝ),
    div_self (mul_ne_zero hc hn), Complex.ofReal_one, one_mul]

/-! ## The first two moments of a linear statistic -/

/-- Products of a bounded measurable function over a set of coordinates are integrable for (3). -/
theorem integrable_prod_eigenvalueLaw (hp : IsOrthonormalPolys Q n p) {g : ℂ → ℂ}
    (hg : Measurable g) {B : ℝ} (hB : ∀ x, ‖g x‖ ≤ B) (S : Finset (Fin n)) :
    Integrable (fun z : Fin n → ℂ => ∏ i ∈ S, g (z i)) (eigenvalueLaw Q n) := by
  have := isProbabilityMeasure_eigenvalueLaw hp
  refine Integrable.of_bound (Finset.measurable_prod S fun i _ =>
    hg.comp (measurable_pi_apply i)).aestronglyMeasurable (B ^ S.card) (ae_of_all _ fun z => ?_)
  rw [norm_prod, ← Finset.prod_const]
  exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => hB _

/-- The polynomial identity in `t`: `∑_S 𝔼[∏_{i∈S} g(z_i)] t^{|S|} = det (1 + t G_g)`. -/
theorem sum_powerset_eq_det_one_add_X_smul (hp : IsOrthonormalPolys Q n p) {g : ℂ → ℂ}
    (hg : Measurable g) {B : ℝ} (hB : ∀ x, ‖g x‖ ≤ B) :
    ∑ S ∈ (Finset.univ : Finset (Fin n)).powerset,
        Polynomial.C (∫ z, ∏ i ∈ S, g (z i) ∂(eigenvalueLaw Q n)) * X ^ S.card =
      det (1 + (X : ℂ[X]) • (gram Q n p g).map Polynomial.C) := by
  have := isProbabilityMeasure_eigenvalueLaw hp
  refine Polynomial.funext fun t => ?_
  have hbd : ∀ x, ‖1 + t * g x‖ ≤ 1 + ‖t‖ * B := fun x => by
    refine (norm_add_le _ _).trans ?_
    rw [norm_one, norm_mul]
    gcongr
    exact hB x
  rw [eval_det_one_add_X_smul, ← gram_one_add_mul hp hg hB t,
    ← integral_prod_eigenvalueLaw hp (h := fun x => 1 + t * g x)
      (measurable_const.add (measurable_const.mul hg)) hbd, eval_finsetSum]
  simp only [eval_mul, eval_C, eval_pow, eval_X]
  simp_rw [← integral_mul_const]
  rw [← integral_finsetSum _ fun S _ => (integrable_prod_eigenvalueLaw hp hg hB S).mul_const _]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  simp only
  rw [Finset.prod_one_add]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [Finset.prod_mul_distrib, Finset.prod_const, mul_comm]

/-- The coefficients of `∏_i (1 + g(z_i) X)` are integrable for (3). -/
theorem integrable_coeff_prod_eigenvalueLaw (hp : IsOrthonormalPolys Q n p) {g : ℂ → ℂ}
    (hg : Measurable g) {B : ℝ} (hB : ∀ x, ‖g x‖ ≤ B) (k : ℕ) :
    Integrable (fun z : Fin n → ℂ => (∏ i, (1 + X * Polynomial.C (g (z i)))).coeff k)
      (eigenvalueLaw Q n) := by
  simp_rw [prod_one_add_X_mul_C, finsetSum_coeff, coeff_C_mul_X_pow]
  refine integrable_finsetSum _ fun S _ => ?_
  split_ifs
  · exact integrable_prod_eigenvalueLaw hp hg hB S
  · exact integrable_zero _ _ _

/-- Coefficientwise: `𝔼 [t^k-coefficient of ∏_i (1 + t g(z_i))] = t^k-coefficient of
det (1 + t G_g)`. -/
theorem integral_coeff_prod_eigenvalueLaw (hp : IsOrthonormalPolys Q n p) {g : ℂ → ℂ}
    (hg : Measurable g) {B : ℝ} (hB : ∀ x, ‖g x‖ ≤ B) (k : ℕ) :
    ∫ z, (∏ i, (1 + X * Polynomial.C (g (z i)))).coeff k ∂(eigenvalueLaw Q n) =
      (det (1 + (X : ℂ[X]) • (gram Q n p g).map Polynomial.C)).coeff k := by
  rw [← sum_powerset_eq_det_one_add_X_smul hp hg hB, finsetSum_coeff]
  simp_rw [prod_one_add_X_mul_C, finsetSum_coeff, coeff_C_mul_X_pow]
  rw [integral_finsetSum _ fun S _ => ?_]
  · refine Finset.sum_congr rfl fun S _ => ?_
    split_ifs <;> simp
  · split_ifs
    · exact integrable_prod_eigenvalueLaw hp hg hB S
    · exact integrable_zero _ _ _

/-- **First moment**: `𝔼 ∑_i g(z_i) = tr G_g`. -/
theorem integral_sum_eigenvalueLaw (hp : IsOrthonormalPolys Q n p) {g : ℂ → ℂ}
    (hg : Measurable g) {B : ℝ} (hB : ∀ x, ‖g x‖ ≤ B) :
    ∫ z, ∑ i, g (z i) ∂(eigenvalueLaw Q n) = trace (gram Q n p g) := by
  have h := integral_coeff_prod_eigenvalueLaw hp hg hB 1
  simp_rw [coeff_one_prod_one_add_X_mul_C] at h
  rw [h, coeff_det_one_add_X_smul_one]

/-- **Second moment**: `𝔼 (∑_i g(z_i))² = tr G_{g²} + (tr G_g)² - tr (G_g²)`. -/
theorem integral_sum_sq_eigenvalueLaw (hp : IsOrthonormalPolys Q n p) {g : ℂ → ℂ}
    (hg : Measurable g) {B : ℝ} (hB : ∀ x, ‖g x‖ ≤ B) :
    ∫ z, (∑ i, g (z i)) ^ 2 ∂(eigenvalueLaw Q n) =
      trace (gram Q n p fun x => g x ^ 2) + trace (gram Q n p g) ^ 2 -
        trace (gram Q n p g * gram Q n p g) := by
  have := isProbabilityMeasure_eigenvalueLaw hp
  have hB2 : ∀ x, ‖g x ^ 2‖ ≤ B ^ 2 := fun x => by
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hB x) 2
  have hsq := integral_sum_eigenvalueLaw hp (g := fun x => g x ^ 2) (hg.pow_const 2) hB2
  have h2 := integral_coeff_prod_eigenvalueLaw hp hg hB 2
  have hpt : ∀ z : Fin n → ℂ, (∑ i, g (z i)) ^ 2 =
      ∑ i, g (z i) ^ 2 + 2 * (∏ i, (1 + X * Polynomial.C (g (z i)))).coeff 2 := fun z => by
    rw [two_mul_coeff_two_prod_one_add_X_mul_C (fun i => g (z i))]
    ring
  have hint : Integrable (fun z : Fin n → ℂ => ∑ i, g (z i) ^ 2) (eigenvalueLaw Q n) :=
    integrable_finsetSum _ fun i _ => by
      simpa using integrable_prod_eigenvalueLaw hp (hg.pow_const 2) hB2 {i}
  simp_rw [hpt]
  rw [integral_add hint ((integrable_coeff_prod_eigenvalueLaw hp hg hB 2).const_mul 2),
    integral_const_mul, hsq, h2]
  linear_combination two_mul_coeff_two_det_one_add_X_smul (gram Q n p g)

/-- A bounded measurable linear statistic is in `L²` of (3). -/
theorem memLp_linearStatistic (hp : IsOrthonormalPolys Q n p) {f : ℂ → ℝ} (hf : Measurable f)
    {B : ℝ} (hB : ∀ z, |f z| ≤ B) :
    MemLp (linearStatistic f) 2 (eigenvalueLaw Q n) := by
  have := isProbabilityMeasure_eigenvalueLaw hp
  refine MemLp.of_bound (Finset.measurable_sum _ fun i _ =>
    hf.comp (measurable_pi_apply i)).aestronglyMeasurable (n * B) (ae_of_all _ fun z => ?_)
  rw [Real.norm_eq_abs, linearStatistic]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum fun i _ => hB (z i)).trans ?_
  simp

/-- **Trace form of the variance**: `Var 𝔛_n(f) = tr G_{f²} - tr (G_f²)` for bounded measurable
real `f`. -/
theorem ofReal_variance_linearStatistic (hp : IsOrthonormalPolys Q n p) {f : ℂ → ℝ}
    (hf : Measurable f) {B : ℝ} (hB : ∀ z, |f z| ≤ B) :
    ((ProbabilityTheory.variance (linearStatistic f) (eigenvalueLaw Q n) : ℝ) : ℂ) =
      trace (gram Q n p fun x => (f x : ℂ) ^ 2) -
        trace (gram Q n p (fun x => (f x : ℂ)) * gram Q n p (fun x => (f x : ℂ))) := by
  have := isProbabilityMeasure_eigenvalueLaw hp
  have hgm : Measurable fun x => (f x : ℂ) := Complex.measurable_ofReal.comp hf
  have hgB : ∀ x, ‖(f x : ℂ)‖ ≤ B := fun x => by
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact hB x
  rw [ProbabilityTheory.variance_eq_sub (memLp_linearStatistic hp hf hB), Complex.ofReal_sub,
    Complex.ofReal_pow, ← integral_complex_ofReal, ← integral_complex_ofReal]
  simp only [Pi.pow_apply, linearStatistic, Complex.ofReal_pow, Complex.ofReal_sum]
  rw [integral_sum_sq_eigenvalueLaw hp hgm hgB, integral_sum_eigenvalueLaw hp hgm hgB]
  ring

end CS
