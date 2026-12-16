/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib

/-!
# Statement-level definitions

J. Marzo, L. Molag, J. Ortega-Cerdà, *Universality for fluctuations of counting statistics of
random normal matrices*, J. London Math. Soc. (2) **113** (2026), e70462 (MR5032577).

This file imports only `Mathlib` and contains every definition that appears in the statements of
the main theorems.  It is copied verbatim into `CSChallenge.lean` (the self-contained file
checked by `lake comparator`), so it must stay free of project imports.

## Conventions (see `blueprint/README.md` §2)

* `dA = dx dy / π` is the area measure of the paper (p. 2): `CS.dA = π⁻¹ • volume`.
  The `L¹` norms of Section 5 are taken with respect to `volume` (`dx dy`), as in the paper.
* `Δ` of the paper is the *quarter* Laplacian `∂_z ∂_z̄ = ¼ (∂²ₓ + ∂²ᵧ)` (eq. (6)); here it is
  `CS.qLap Q = Δ Q / 4`, where `Δ` is Mathlib's (standard) Laplacian.  For `Q = |z|²`,
  `qLap Q = 1`.
* A vector field on `ℝ²` is a function `ψ : ℂ → ℂ`; its divergence is `CS.divergence ψ`.
  The gradient of `g : ℂ → ℝ` is `fderiv ℝ g z`, and `|∇g(z)| = ‖fderiv ℝ g z‖`.
* The weighted total variation is defined in its corrected form (NOTEBOOK N-02): the supremum of
  `∫ f div ψ dx dy` over smooth compactly supported `ψ` with `|ψ| ≤ ω`.  It is `ℝ≥0∞`-valued.
* The eigenvalues follow the law (3) (`CS.eigenvalueLaw`), and `Var N_A` is the variance of the
  counting statistic under it (`CS.numberVariance`).  The correlation kernel is built from a
  system of orthonormal polynomials (eq. (5)); the identities (8)–(9) are theorems.
* The estimates (14)–(15) and (17) of Section 2, quoted by the paper from the literature, are
  hypotheses (`CS.KernelEstimates`); everything else used in Section 5 is derived from them.
* Junk values (none reaches a main statement, see `reviews/rv6_defs_statements.md`): if the weight
  `ω` is negative at some point there is no test field and `weightedVariation ω f = 0`; if the
  normalising constant `Z_n = ∫ jointDensity` is infinite, `eigenvalueLaw Q n = 0` and
  `numberVariance Q n A = 0` (`Z_n ∈ (0, ∞)` for `Q` continuous with the growth (2), and whenever
  an orthonormal system exists: `lintegral_jointDensity_pos_lt_top`, `OrthoPolys.lean`).
-/

@[expose] public noncomputable section

open MeasureTheory Metric Set Filter Polynomial
open scoped ENNReal NNReal Topology Laplacian ComplexConjugate ComplexOrder Real

namespace CS

/-! ## Area measure, Laplacian, divergence -/

/-- The area measure `dA(z) = dx dy / π` of the paper (p. 2). -/
def dA : Measure ℂ := (ENNReal.ofReal π)⁻¹ • volume

/-- The quarter Laplacian `Δ = ∂_z ∂_z̄ = ¼ (∂²ₓ + ∂²ᵧ)` of the paper (eq. (6)), written with
Mathlib's standard Laplacian `Δ`. -/
def qLap (Q : ℂ → ℝ) (z : ℂ) : ℝ := Δ Q z / 4

/-- The divergence `∂ₓ (Re ψ) + ∂ᵧ (Im ψ)` of a vector field `ψ : ℂ → ℂ` on `ℝ² ≅ ℂ`. -/
def divergence (ψ : ℂ → ℂ) (z : ℂ) : ℝ :=
  (fderiv ℝ ψ z 1).re + (fderiv ℝ ψ z Complex.I).im

/-! ## Functions of bounded variation (Section 3) -/

/-- The weighted total variation `[f]^ω_BV` (Section 3, in the corrected form of NOTEBOOK N-02):
the supremum of `∫ f div ψ dx dy` over the smooth compactly supported vector fields `ψ` with
`|ψ| ≤ ω`.  For `ω = 1` this is the total variation `[f]_BV`, and for `f = 𝟙_A` it is the
weighted perimeter of `A`, equal to `∫_{∂_* A} ω dℋ¹` by De Giorgi's theorem (24). -/
def weightedVariation (ω : ℂ → ℝ) (f : ℂ → ℝ) : ℝ≥0∞ :=
  ⨆ (ψ : ℂ → ℂ) (_ : ContDiff ℝ (⊤ : ℕ∞) ψ) (_ : HasCompactSupport ψ) (_ : ∀ z, ‖ψ z‖ ≤ ω z),
    ENNReal.ofReal (∫ z, f z * divergence ψ z)

/-- The measure theoretic boundary `∂_* A` (p. 5): the points at which the density of `A` is
neither `1` nor `0`. -/
def measureTheoreticBoundary (A : Set ℂ) : Set ℂ :=
  {z | ¬ Tendsto (fun r : ℝ => volume (A ∩ ball z r) / volume (ball z r)) (𝓝[>] 0) (𝓝 1)} ∩
    {z | ¬ Tendsto (fun r : ℝ => volume (A ∩ ball z r) / volume (ball z r)) (𝓝[>] 0) (𝓝 0)}

/-! ## The correlation kernel and the number variance (Section 1) -/

/-- The weight `e^{-nQ(z)}` of the random normal matrix model with potential `Q` (eq. (3)). -/
def weight (Q : ℂ → ℝ) (n : ℕ) (z : ℂ) : ℝ := Real.exp (-(n * Q z))

/-- `p 0, …, p (n-1)` are the planar orthonormal polynomials of the weight `e^{-nQ} dA` (p. 3):
`p j` has degree `j` and positive leading coefficient, and
`∫ p_j conj(p_k) e^{-nQ} dA = δ_{jk}` for `j, k < n`. -/
structure IsOrthonormalPolys (Q : ℂ → ℝ) (n : ℕ) (p : ℕ → ℂ[X]) : Prop where
  natDegree_eq : ∀ j < n, (p j).natDegree = j
  leadingCoeff_pos : ∀ j < n, 0 < (p j).leadingCoeff
  integrable : ∀ j < n, ∀ k < n,
    Integrable (fun z => (p j).eval z * conj ((p k).eval z) * (weight Q n z : ℂ)) dA
  orthonormal : ∀ j < n, ∀ k < n,
    ∫ z, (p j).eval z * conj ((p k).eval z) * (weight Q n z : ℂ) ∂dA = if j = k then 1 else 0

open Classical in
/-- **The orthonormal polynomials** `p_j = p_{n,j}` of degree `j` with positive leading
coefficient for `e^{-nQ} dA` (p. 3): an orthonormal system, chosen; by
`CS.eq_of_isOrthonormalPolys` (`OrthoPolys.lean`) its members `j < n` do not depend on the
choice.  Junk value `0` if no orthonormal system exists (i.e. if the moment matrix is not positive
definite); the members `j ≥ n` are unspecified. -/
def orthoPolys (Q : ℂ → ℝ) (n : ℕ) : ℕ → ℂ[X] :=
  if h : ∃ p : ℕ → ℂ[X], IsOrthonormalPolys Q n p then h.choose else fun _ => 0

/-- The correlation kernel (5):
`𝒦_n(z, w) = e^{-n(Q(z)+Q(w))/2} ∑_{j<n} p_j(z) conj(p_j(w))`. -/
def corrKernel (Q : ℂ → ℝ) (n : ℕ) (p : ℕ → ℂ[X]) (z w : ℂ) : ℂ :=
  (Real.exp (-(n * (Q z + Q w)) / 2) : ℂ) *
    ∑ j ∈ Finset.range n, (p j).eval z * conj ((p j).eval w)

/-- The kernel side of (9): `∫_A ∫_{Aᶜ} |K(z,w)|² dA(w) dA(z)`; for the correlation kernel it
is the number variance (`numberVariance_eq_kernelVariance`). -/
def kernelVariance (K : ℂ → ℂ → ℂ) (A : Set ℂ) : ℝ≥0∞ :=
  ∫⁻ z in A, ∫⁻ w in Aᶜ, ‖K z w‖ₑ ^ 2 ∂dA ∂dA

/-- The unnormalised joint density (3) of the eigenvalues `z₁, …, z_n` with respect to
`dA^{⊗n}`: `∏_{i<j} |z_i - z_j|² ∏_j e^{-nQ(z_j)}`. -/
def jointDensity (Q : ℂ → ℝ) (n : ℕ) (z : Fin n → ℂ) : ℝ :=
  (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, ‖z j - z i‖ ^ 2) * ∏ j : Fin n, weight Q n (z j)

/-- The law `ℙ_n` of the eigenvalues of the random normal matrix model (3): the measure on `ℂⁿ`
with density `jointDensity Q n / Z_n` with respect to `dA^{⊗n}`, `Z_n = ∫ jointDensity Q n`. -/
def eigenvalueLaw (Q : ℂ → ℝ) (n : ℕ) : Measure (Fin n → ℂ) :=
  (∫⁻ z, ENNReal.ofReal (jointDensity Q n z) ∂(Measure.pi fun _ => dA))⁻¹ •
    (Measure.pi fun _ => dA).withDensity fun z => ENNReal.ofReal (jointDensity Q n z)

/-- The linear statistic `𝔛_n(f) = f(z₁) + ⋯ + f(z_n)` (7). -/
def linearStatistic {n : ℕ} (f : ℂ → ℝ) (z : Fin n → ℂ) : ℝ := ∑ j, f (z j)

/-- The number variance `Var N_A^{(n)}`: the variance, under the eigenvalue law (3), of the number
`N_A^{(n)} = 𝔛_n(𝟙_A)` of eigenvalues in `A`. -/
def numberVariance (Q : ℂ → ℝ) (n : ℕ) (A : Set ℂ) : ℝ≥0∞ :=
  ProbabilityTheory.evariance (linearStatistic (A.indicator fun _ => 1)) (eigenvalueLaw Q n)

/-- The double integral `∫_{ℂ²} |f(z) - f(w)| |K(z,w)|² dA(z) dA(w)` of Proposition 5.1. -/
def pairEnergy (K : ℂ → ℂ → ℂ) (f : ℂ → ℝ) : ℝ≥0∞ :=
  ∫⁻ z, ∫⁻ w, ‖f z - f w‖ₑ * ‖K z w‖ₑ ^ 2 ∂dA ∂dA

/-! ## Hypotheses of Section 5 -/

/-- The standing hypotheses on the potential in Theorem 1.1 and Section 5: `Q` is `C²` on `ℂ`,
satisfies the growth condition (2), is real analytic on the open set `U` (the interior of the
droplet `S_Q`), and `ΔQ > 0` on `U`.  `Qc` stands for the obstacle function `Q̌` of (17): it
satisfies `Q̌ ≤ Q` and `Q̌(z) ≤ log |z|² + O(1)` (p. 11). -/
structure BulkPotential (Q Qc : ℂ → ℝ) (U : Set ℂ) : Prop where
  contDiff : ContDiff ℝ 2 Q
  growth : ∃ η : ℝ, 0 < η ∧ ∃ R : ℝ, ∀ z : ℂ, R ≤ ‖z‖ → (1 + η) * Real.log (‖z‖ ^ 2) ≤ Q z
  isOpen : IsOpen U
  analyticOnNhd : AnalyticOnNhd ℝ Q U
  qLap_pos : ∀ z ∈ U, 0 < qLap Q z
  obstacle_le : ∀ z, Qc z ≤ Q z
  obstacle_growth : ∃ C : ℝ, ∀ z : ℂ, 1 ≤ ‖z‖ → Qc z ≤ Real.log (‖z‖ ^ 2) + C

/-- The structural properties of a correlation kernel used in Section 5: joint measurability,
Hermitian symmetry `|K_n(z,w)| = |K_n(w,z)|`, and the reproducing property
`∫ |K_n(z,w)|² dA(z) = K_n(w,w)` (p. 10).  `CS.corrKernel` has them (`Kernel.lean`). -/
structure IsReproducingFamily (K : ℕ → ℂ → ℂ → ℂ) : Prop where
  measurable : ∀ n, Measurable (fun x : ℂ × ℂ => K n x.1 x.2)
  norm_symm : ∀ n z w, ‖K n z w‖ = ‖K n w z‖
  reproducing : ∀ n w, ∫⁻ z, ‖K n z w‖ₑ ^ 2 ∂dA = ‖K n w w‖ₑ

/-- `B₀(z, w) = ∂_z ∂_w Q(z, w)` for the polarization `Q₂` of `Q` (p. 11). -/
def polB0 (Q₂ : ℂ × ℂ → ℂ) (z w : ℂ) : ℂ :=
  deriv (fun w' => deriv (fun z' => Q₂ (z', w')) z) w

/-- `B₁(z, w) = ½ ∂_z ∂_w log ∂_z ∂_w Q(z, w)` (p. 11). -/
def polB1 (Q₂ : ℂ × ℂ → ℂ) (z w : ℂ) : ℂ :=
  deriv (fun w' => deriv (fun z' => Complex.log (polB0 Q₂ z' w')) z) w / 2

/-- The weighted first-order approximation (15) of the Bergman kernel:
`𝒦¹_n(z,w) = (n B₀(z, w̄) + B₁(z, w̄)) e^{n(Q(z, w̄) - Q(z)/2 - Q(w)/2)}`. -/
def firstOrderKernel (Q : ℂ → ℝ) (Q₂ : ℂ × ℂ → ℂ) (n : ℕ) (z w : ℂ) : ℂ :=
  (n * polB0 Q₂ z (conj w) + polB1 Q₂ z (conj w)) *
    Complex.exp (n * (Q₂ (z, conj w) - (Q z : ℂ) / 2 - (Q w : ℂ) / 2))

/-- The estimates of Section 2 that the paper quotes from the literature, for a family of kernels
`K n` on the open set `U` (the interior of the droplet), with `Qc` the obstacle function `Q̌`:

* (14)–(15) [Berman, Thm 3.8; Ameur–Hedenmalm–Makarov, Thm 2.3]: on every compact `L ⊆ U` there
  are `ε > 0` and a polarization `Q₂` of `Q` (analytic in both variables near `{(z, w̄)}`, with
  `Q₂(z, z̄) = Q(z)`) such that `|𝒦_n(z,w) - 𝒦¹_n(z,w)| ≤ C/n` for `w ∈ L`, `|z - w| < ε`;
* (17) [AHM, Thm 2.12]: `|𝒦_n(z,w)| ≤ C n e^{-ε√n min(d,|z-w|)} e^{-n(Q(z)-Q̌(z))/2}` for
  `w ∈ L`, `z ∈ ℂ` (with some `d > 0` in place of the distance `d_L` to the complement of the
  droplet, a weaker hypothesis).

The estimates (16), (18) on compact sets and (21) are derived from these (`Polarization.lean`). -/
structure KernelEstimates (Q Qc : ℂ → ℝ) (U : Set ℂ) (K : ℕ → ℂ → ℂ → ℂ) : Prop where
  /-- (14)–(15): the first-order approximation of the kernel near the diagonal. -/
  firstOrder : ∀ L : Set ℂ, IsCompact L → L ⊆ U → ∃ ε : ℝ, 0 < ε ∧
    ∃ V : Set (ℂ × ℂ), IsOpen V ∧ ∃ Q₂ : ℂ × ℂ → ℂ, AnalyticOnNhd ℂ Q₂ V ∧
      (∀ w ∈ L, ∀ z : ℂ, ‖z - w‖ < ε →
        (z, conj w) ∈ V ∧ (z, conj z) ∈ V ∧ Q₂ (z, conj z) = Q z) ∧
      ∃ C : ℝ, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ w ∈ L, ∀ z : ℂ, ‖z - w‖ < ε →
        ‖K n z w - firstOrderKernel Q Q₂ n z w‖ ≤ C / n
  /-- (17): off-diagonal decay. -/
  offdiag_le : ∀ L : Set ℂ, IsCompact L → L ⊆ U → ∃ C ε d : ℝ, 0 < ε ∧ 0 < d ∧ ∃ n₀ : ℕ,
    ∀ n ≥ n₀, ∀ w ∈ L, ∀ z : ℂ,
      ‖K n z w‖ ≤ C * n * Real.exp (-(ε * √n * min d ‖z - w‖)) * Real.exp (-(n * (Q z - Qc z)) / 2)

/-! ## Special functions of Sections 4 and 6 -/

/-- The complementary error function `erfc ζ = (2/√π) ∫_ζ^∞ e^{-z²} dz` (p. 8), the integral
taken along the horizontal half-line `ζ + [0, ∞)`. -/
def erfc (ζ : ℂ) : ℂ :=
  ((2 / √π : ℝ) : ℂ) * ∫ t in Ioi (0 : ℝ), Complex.exp (-(ζ + t) ^ 2)

/-- The function `f(δ) = √(2π) ∫_δ^∞ erfc(t) erfc(-t) / 4 dt` of Theorem 1.2. -/
def edgeProfile (δ : ℝ) : ℝ :=
  √(2 * π) * ∫ t in Ioi δ, (erfc t * erfc (-t)).re / 4

/-! ## Theorem 1.2: the microscopic dilations of the droplet -/

/-- The tubular neighbourhood `S^δ_{Q,n} = {h_n(z,t) : z ∈ ∂S, |t| < |δ|}` of the boundary of `S`
(p. 6), where `h_n(z,t) = z + ν(z) t / √(2nΔQ(z))` (11) and `ν` is the outward unit normal. -/
def edgeTube (Q : ℂ → ℝ) (S : Set ℂ) (ν : ℂ → ℂ) (n : ℕ) (δ : ℝ) : Set ℂ :=
  {w | ∃ z ∈ frontier S, ∃ t : ℝ, |t| < |δ| ∧ w = z + ν z * ((t / √(2 * n * qLap Q z) : ℝ) : ℂ)}

/-- The microscopic dilation `A_n(δ)` of `S` (12): `S ∪ S^δ_{Q,n}` for `δ ≥ 0` and `S \ S^δ_{Q,n}`
for `δ < 0`. -/
def edgeDilation (Q : ℂ → ℝ) (S : Set ℂ) (ν : ℂ → ℂ) (n : ℕ) (δ : ℝ) : Set ℂ :=
  if 0 ≤ δ then S ∪ edgeTube Q S ν n δ else S \ edgeTube Q S ν n δ

/-! ## The Ginibre ensemble -/

/-- The Ginibre potential `Q(z) = |z|²`. -/
def ginibreQ (z : ℂ) : ℝ := ‖z‖ ^ 2

/-- The obstacle function of the Ginibre potential: `|z|²` on the closed unit disc and
`1 + log |z|²` outside. -/
def ginibreQc (z : ℂ) : ℝ := if ‖z‖ ≤ 1 then ‖z‖ ^ 2 else 1 + Real.log (‖z‖ ^ 2)

/-- The orthonormal polynomials of the Ginibre ensemble for the weight `e^{-n|z|²} dA`:
`p_j(z) = √(n^{j+1} / j!) z^j`. -/
def ginibrePoly (n j : ℕ) : ℂ[X] :=
  Polynomial.C ((√((n : ℝ) ^ (j + 1) / j.factorial) : ℝ) : ℂ) * Polynomial.X ^ j

end CS
