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
  the structure `CS.KernelEstimates`.  It is a hypothesis of the theorems for a general bulk `U`,
  and it is proved for the interior of the droplet (`CS.kernelEstimates_droplet`); everything else
  used in Section 5 is derived from it.
* Junk values (none reaches a main statement; see `reviews/rv6_defs_statements.md`, and for
  `orthoPolys`, `obstacle`, `equilibriumMeasure`, `droplet` `reviews/rv13_M14_Final.md` §1.3): if
  the weight `ω` is negative at some point there is no test field and `weightedVariation ω f = 0`;
  if the normalising constant `Z_n = ∫ jointDensity` is infinite, `eigenvalueLaw Q n = 0` and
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
  droplet; the two forms are equivalent, with another `ε`).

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

/-! ## Theorem 1.2 deduced from Lemmas 1.3 and 1.4: the hypotheses

The hypotheses of the conditional versions `theorem12_corrected*` (Section 6 of the paper, NOTEBOOK
N-08); `CS.theorem12` needs none of (i)-(iii), see `CS.SmoothEdgePotential` below:

* `EdgeGeometry Q S ν γ L` — (iv): `S` is closed, its boundary is the `C²` simple closed curve
  `γ` of length `L` parametrised by arc length, `ν (γ s) = -i γ'(s)` is the outward unit normal,
  `S` lies on the side `ρ ≤ 0` of the normal lines near `∂S`, and `ΔQ` is continuous and positive
  on `∂S`.
* `IsBoundaryAngle φ γ L τ` — the boundary values of the exterior conformal map `φ` (p. 6):
  `φ(γ s) = e^{iτ(s)}` with `τ' = |φ'∘γ| > 0` and `τ(s + L) = τ(s) + 2π`.
* `EdgeKernelAsymptotics Q S ν φ K` — (i): the corrected Lemma 1.3 (p. 8; N-05, N-17), for real
  `ξ, η`, literally (with `φ` and `log(φ(z₀) conj φ(w₀))`).
* `EdgeOffDiagonalBound Q S ν φ K` — (ii): the corrected Lemma 1.4 (p. 9; N-07) combined with the
  "second fact" of the proof of Lemma 6.3: on the range `|φ(z₀) conj φ(w₀) - 1| ≥ A √(log n / n)`
  the Szegő kernel `|𝒮(z, w)|` is replaced by `1/|φ(z₀) conj φ(w₀) - 1|` (equivalent up to
  constants there, `blueprint/M12_EdgeTheorem.md` §0.4).
* `EdgeSzegoBound Q S ν φ K` — the corrected Lemma 1.4 literally, with the Szegő kernel
  `szegoNorm φ z w = |𝒮(z, w)|` at the points off the boundary (away from `φ(z) conj φ(w) = 1`).
* `EdgeLocalization Q S ν K` — (iii): the localization claim of p. 32–33, which the paper uses
  without proof (attributed there to [AHM2, Prop. 3.6] and [Ameur]; Prop. 3.6 gives only the
  exterior decay `𝒦_n(w,w) ≤ Cn e^{-n(Q - Q̌)(w)}`, NOTEBOOK N-23): for every `δ` there is `M`
  such that the part of the variance integral of `A_n(δ)` where `z` or `w` is at distance
  `≥ M √(log n / n)` from `∂S` is `o(√n)`.
-/

/-- The point `z₀ + n⃗(z₀) ξ / √(n ΔQ(z₀))` of Lemmas 1.3 and 1.4 (p. 8–9); for `z₀ ∈ ∂S` it is
`h_n(z₀, √2 ξ)` in the notation (11) of `edgeTube`. -/
noncomputable def edgePoint (Q : ℂ → ℝ) (ν : ℂ → ℂ) (n : ℕ) (z₀ : ℂ) (ξ : ℝ) : ℂ :=
  z₀ + ν z₀ * ((ξ / √(n * qLap Q z₀) : ℝ) : ℂ)

/-- The decay factor of the corrected Lemma 1.4 (p. 9; NOTEBOOK N-07):
`e^{-q(0)} + ∫_0^∞ t e^{-q(t)} dt` with `q(t) = (ξ + g₁ t)² + (η + g₂ t)²`, where
`g₁ = γ(z₀) = |φ'(z₀)| / (2 √ΔQ(z₀))` and `g₂ = γ(w₀)`. -/
noncomputable def edgeDecay (g₁ g₂ ξ η : ℝ) : ℝ :=
  Real.exp (-(ξ ^ 2 + η ^ 2)) +
    ∫ t in Ioi (0 : ℝ), t * Real.exp (-((ξ + g₁ * t) ^ 2 + (η + g₂ * t) ^ 2))

/-- (iv) The boundary of `S` is a `C²` simple closed curve of length `L`, parametrised by arc
length by the `L`-periodic map `γ`, injective on `[0, L)`; `ν (γ s) = -i γ'(s)` is the outward
unit normal (so `γ` runs counterclockwise around `S`); near `∂S`, the point `γ s + ρ ν(γ s)` lies
in `S` exactly when `ρ ≤ 0` (the description of `S` in tubular coordinates). -/
structure IsEdgeParam (S : Set ℂ) (ν : ℂ → ℂ) (γ : ℝ → ℂ) (L : ℝ) : Prop where
  length_pos : 0 < L
  periodic : Function.Periodic γ L
  injOn : InjOn γ (Ico 0 L)
  contDiff : ContDiff ℝ 2 γ
  norm_deriv : ∀ s, ‖deriv γ s‖ = 1
  range_eq : range γ = frontier S
  normal_eq : ∀ s, ν (γ s) = -Complex.I * deriv γ s
  side : ∃ r : ℝ, 0 < r ∧ ∀ s ρ : ℝ, |ρ| < r → (γ s + (ρ : ℂ) * ν (γ s) ∈ S ↔ ρ ≤ 0)

/-- (iv) The geometric hypotheses of `theorem12_corrected*` (p. 7): `S` is closed, `∂S` is
the curve `γ` (`IsEdgeParam`), and `ΔQ` is continuous and positive on `∂S`. -/
structure EdgeGeometry (Q : ℂ → ℝ) (S : Set ℂ) (ν : ℂ → ℂ) (γ : ℝ → ℂ) (L : ℝ) : Prop
    extends IsEdgeParam S ν γ L where
  isClosed : IsClosed S
  continuousOn_qLap : ContinuousOn (qLap Q) (frontier S)
  qLap_pos : ∀ z ∈ frontier S, 0 < qLap Q z

/-- The boundary values of the exterior conformal map `φ : S_Qᶜ → D̄ᶜ` of p. 6, as used in
Section 6: `φ` is complex differentiable at the points of `∂S`, and `φ(γ s) = e^{iτ(s)}` for a
`C¹` angle function `τ` with `τ' > 0` (then `τ' = |φ' ∘ γ|`, `IsBoundaryAngle.norm_deriv_eq`) and
`τ(s + L) = τ(s) + 2π` (`φ` maps `∂S` bijectively onto the unit circle). This does not tie `φ`
to the conformal map (only its boundary values enter); it is the hypothesis (i) that pins `φ`
down (`blueprint/M12_EdgeTheorem.md` §0.4). -/
structure IsBoundaryAngle (φ : ℂ → ℂ) (γ : ℝ → ℂ) (L : ℝ) (τ : ℝ → ℝ) : Prop where
  contDiff : ContDiff ℝ 1 τ
  deriv_pos : ∀ s, 0 < deriv τ s
  add_period : ∀ s, τ (s + L) = τ s + 2 * π
  map_eq : ∀ s, φ (γ s) = Complex.exp (τ s * Complex.I)
  differentiableAt : ∀ s, DifferentiableAt ℂ φ (γ s)

/-- (i) **The corrected Lemma 1.3** (p. 8, (13); NOTEBOOK N-05, N-17), for real `ξ, η`: with
`z = z₀ + n⃗(z₀) ξ/√(nΔQ(z₀))`, `w = w₀ + n⃗(w₀) η/√(nΔQ(w₀))` and `𝓛 = log(φ(z₀) conj φ(w₀))`,
`(n √(ΔQ(z₀)ΔQ(w₀)))⁻¹ |𝒦_n(z, w)| =
  ½ exp(-½ |ξ - η + √(nΔQ(z₀)) 𝓛/|φ'(z₀)||²) |erfc((ξ + η)/√2 + √(nΔQ(z₀)) 𝓛/(√2 |φ'(z₀)|))|
  + O(log³ n / √n)`,
uniformly for `z₀, w₀ ∈ ∂S` with `|z₀ - w₀| = O(√(log n / n))` and `ξ, η = O(√(log n))`. -/
def EdgeKernelAsymptotics (Q : ℂ → ℝ) (S : Set ℂ) (ν φ : ℂ → ℂ) (K : ℕ → ℂ → ℂ → ℂ) : Prop :=
  ∀ B : ℝ, ∃ C : ℝ, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ z₀ ∈ frontier S, ∀ w₀ ∈ frontier S,
    ‖z₀ - w₀‖ ≤ B * √(Real.log n / n) → ∀ ξ η : ℝ, |ξ| ≤ B * √(Real.log n) →
      |η| ≤ B * √(Real.log n) →
        |‖K n (edgePoint Q ν n z₀ ξ) (edgePoint Q ν n w₀ η)‖ / (n * √(qLap Q z₀ * qLap Q w₀))
            - 1 / 2 * Real.exp (-‖((ξ - η : ℝ) : ℂ) + (√(n * qLap Q z₀) : ℂ) *
                Complex.log (φ z₀ * conj (φ w₀)) / (‖deriv φ z₀‖ : ℂ)‖ ^ 2 / 2) *
              ‖erfc (((ξ + η) / √2 : ℝ) + (√(n * qLap Q z₀) : ℂ) *
                Complex.log (φ z₀ * conj (φ w₀)) / ((√2 * ‖deriv φ z₀‖ : ℝ) : ℂ))‖| ≤
          C * Real.log n ^ 3 / √n

/-- (ii) **The corrected Lemma 1.4** (p. 9; NOTEBOOK N-07) on the range used in Lemma 6.3:
`n^{-1/2} |𝒦_n(z, w)| ≤ C |φ(z₀) conj φ(w₀) - 1|⁻¹ (e^{-q(0)} + ∫_0^∞ t e^{-q(t)} dt)`, with `q`
as in `edgeDecay` and `γ(z₀) = |φ'(z₀)|/(2√ΔQ(z₀))`, uniformly for `z₀, w₀ ∈ ∂S` with
`|φ(z₀) conj φ(w₀) - 1| ≥ A √(log n / n)` and `ξ, η = O(√(log n))`. On this range the Szegő
kernel `|𝒮(z, w)|` of the printed lemma is comparable to `|φ(z₀) conj φ(w₀) - 1|⁻¹` (the
"second fact" of the proof of Lemma 6.3, p. 33). -/
def EdgeOffDiagonalBound (Q : ℂ → ℝ) (S : Set ℂ) (ν φ : ℂ → ℂ) (K : ℕ → ℂ → ℂ → ℂ) : Prop :=
  ∀ A B : ℝ, 0 < A → ∃ C : ℝ, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ z₀ ∈ frontier S, ∀ w₀ ∈ frontier S,
    A * √(Real.log n / n) ≤ ‖φ z₀ * conj (φ w₀) - 1‖ → ∀ ξ η : ℝ, |ξ| ≤ B * √(Real.log n) →
      |η| ≤ B * √(Real.log n) →
        ‖K n (edgePoint Q ν n z₀ ξ) (edgePoint Q ν n w₀ η)‖ ≤
          C * √n / ‖φ z₀ * conj (φ w₀) - 1‖ *
            edgeDecay (‖deriv φ z₀‖ / (2 * √(qLap Q z₀))) (‖deriv φ w₀‖ / (2 * √(qLap Q w₀))) ξ η

/-- The part of the variance integral `∫_{A_n(δ)} ∫_{A_n(δ)ᶜ} |K_n(z, w)|² dA dA` (9) where `z`
or `w` is at distance `≥ M √(log n / n)` from `∂S` (p. 32–33). -/
noncomputable def edgeFarPart (Q : ℂ → ℝ) (S : Set ℂ) (ν : ℂ → ℂ) (K : ℕ → ℂ → ℂ → ℂ) (M : ℝ)
    (n : ℕ) (δ : ℝ) : ℝ≥0∞ :=
  ∫⁻ z in edgeDilation Q S ν n δ, ∫⁻ w in (edgeDilation Q S ν n δ)ᶜ,
    (if M * √(Real.log n / n) ≤ infDist z (frontier S) ∨
        M * √(Real.log n / n) ≤ infDist w (frontier S) then ‖K n z w‖ₑ ^ 2 else 0) ∂dA ∂dA

/-- (iii) **Near-edge localization**: the localization claim of p. 32–33, which the paper uses
without proof (attributed there to [AHM2, Prop. 3.6] and [Ameur]; Prop. 3.6 gives only the
exterior decay `𝒦_n(w,w) ≤ Cn e^{-n(Q - Q̌)(w)}`, NOTEBOOK N-23): for every `δ` there is `M > 0`
such that the part of the variance integral of `A_n(δ)` where `z` or `w` is at distance
`≥ M √(log n / n)` from `∂S` is `o(√n)`. -/
def EdgeLocalization (Q : ℂ → ℝ) (S : Set ℂ) (ν : ℂ → ℂ) (K : ℕ → ℂ → ℂ → ℂ) : Prop :=
  ∀ δ : ℝ, ∃ M : ℝ, 0 < M ∧
    Tendsto (fun n : ℕ => (ENNReal.ofReal √n)⁻¹ * edgeFarPart Q S ν K M n δ) atTop (𝓝 0)

/-- The modulus of the Szegő kernel of `∂S` (p. 9):
`|𝒮(z, w)| = |φ'(z)|^{1/2} |φ'(w)|^{1/2} / (2π |φ(z) conj φ(w) - 1|)`. -/
noncomputable def szegoNorm (φ : ℂ → ℂ) (z w : ℂ) : ℝ :=
  √‖deriv φ z‖ * √‖deriv φ w‖ / (2 * π * ‖φ z * conj (φ w) - 1‖)

/-- **The corrected Lemma 1.4** (p. 9; NOTEBOOK N-07), literally, for real `ξ, η`:
`n^{-1/2} |𝒦_n(z, w)| ≤ C |𝒮(z, w)| (e^{-q(0)} + ∫_0^∞ t e^{-q(t)} dt)`, uniformly for
`z₀, w₀ ∈ ∂S` and `ξ, η = O(√(log n))`, at the points where `φ(z) conj φ(w) ≠ 1` (Lean's
`x / 0 = 0` would otherwise force `𝒦_n = 0` there). -/
def EdgeSzegoBound (Q : ℂ → ℝ) (S : Set ℂ) (ν φ : ℂ → ℂ) (K : ℕ → ℂ → ℂ → ℂ) : Prop :=
  ∀ B : ℝ, ∃ C : ℝ, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ z₀ ∈ frontier S, ∀ w₀ ∈ frontier S, ∀ ξ η : ℝ,
    |ξ| ≤ B * √(Real.log n) → |η| ≤ B * √(Real.log n) →
      φ (edgePoint Q ν n z₀ ξ) * conj (φ (edgePoint Q ν n w₀ η)) ≠ 1 →
        ‖K n (edgePoint Q ν n z₀ ξ) (edgePoint Q ν n w₀ η)‖ / √n ≤
          C * szegoNorm φ (edgePoint Q ν n z₀ ξ) (edgePoint Q ν n w₀ η) *
            edgeDecay (‖deriv φ z₀‖ / (2 * √(qLap Q z₀))) (‖deriv φ w₀‖ / (2 * √(qLap Q w₀)))
              ξ η

/-! ## The obstacle problem (p. 11, after (17))

Subharmonic functions `u : ℂ → [-∞, ∞)` (`CS.IsSubharmonicOn`; equivalent to Tau Ceti's
superharmonic notion by `CS.isSubharmonicOn_iff_isSuperharmonicOn`, `Obstacle/Subharmonic.lean`),
the admissible class, the obstacle function `Q̌` (`CS.obstacle`) and the predroplet
(`CS.predroplet`).  The paper: "`Q̌` denotes the obstacle function, that is, the maximal subharmonic
function that satisfies both `Q̌ ≤ Q` and `Q̌(z) = log|z|² + O(1)` as `|z| → ∞`.  The predroplet is
defined as the coincidence set `Q̌ = Q`."  (NOTEBOOK N-41, N-42.) -/

/-- A function `u : ℂ → [-∞, ∞]` is **subharmonic** on `Ω` if it is upper semicontinuous on `Ω`,
`< +∞` there, satisfies `u x ≤ ⨍_{B(x,r)} φ` for every closed disc `closedBall x r ⊆ Ω`
(`r > 0`) and every continuous majorant `φ` of `u` on that disc (for `u` usc this is the area
sub-mean-value inequality `u x ≤ ⨍_{B(x,r)} u`), and is not identically `-∞` on any connected
component of `Ω`. -/
def IsSubharmonicOn (u : ℂ → EReal) (Ω : Set ℂ) : Prop :=
  UpperSemicontinuousOn u Ω ∧ (∀ x ∈ Ω, u x ≠ ⊤) ∧
    (∀ ⦃x : ℂ⦄ ⦃r : ℝ⦄, 0 < r → closedBall x r ⊆ Ω → ∀ φ : C(ℂ, ℝ),
      (∀ y ∈ closedBall x r, u y ≤ (φ y : EReal)) →
        u x ≤ ((⨍ y in ball x r, φ y : ℝ) : EReal)) ∧
    ∀ x ∈ Ω, ∃ y ∈ connectedComponentIn Ω x, u y ≠ ⊥

/-- The admissible class of the obstacle problem (p. 11): `s` is subharmonic on `ℂ`, `s ≤ Q`, and
`s(z) ≤ log|z|² + O(1)` as `|z| → ∞`. -/
structure IsObstacleAdmissible (Q : ℂ → ℝ) (s : ℂ → EReal) : Prop where
  isSubharmonicOn : IsSubharmonicOn s univ
  le : ∀ z, s z ≤ ((Q z : ℝ) : EReal)
  growth : ∃ C R : ℝ, ∀ z : ℂ, R ≤ ‖z‖ → s z ≤ ((Real.log (‖z‖ ^ 2) + C : ℝ) : EReal)

/-- The upper envelope `sup {s z : s admissible}` of the admissible class, in `EReal`.  It is `⊥`
if every admissible `s` has `s z = ⊥` (in particular if the class is empty); it is never `⊤`
(`CS.obstacleSup_ne_top`). -/
def obstacleSup (Q : ℂ → ℝ) (z : ℂ) : EReal :=
  ⨆ (s : ℂ → EReal) (_ : IsObstacleAdmissible Q s), s z

/-- The obstacle function `Q̌` (p. 11): the upper envelope of the admissible class.  It is finite
when `Q` is continuous with `Q(z) ≥ log|z|² - C` near `∞` (`CS.coe_obstacle`).  Wherever the
envelope is `-∞` (for instance when the class is empty) the junk value is `0`. -/
def obstacle (Q : ℂ → ℝ) (z : ℂ) : ℝ :=
  (obstacleSup Q z).toReal

/-- The predroplet (p. 11): the coincidence set `{Q̌ = Q}`. -/
def predroplet (Q : ℂ → ℝ) : Set ℂ :=
  {z | obstacle Q z = Q z}

/-! ## The equilibrium problem (pp. 3, 11)

The weighted logarithmic energy `I_Q(μ) = ∬ log(1/|z−w|) dμ dμ + ∫ Q dμ` (`CS.weightedEnergy`, the
extended integral of the kernel `(Q z + Q w)/2 − log|z − w|`, with `∞ − ∞ = +∞`), the equilibrium
measure `σ_Q` (`CS.equilibriumMeasure`, its unique minimiser) and the droplet `S_Q = supp σ_Q`
(`CS.droplet`); `Equilibrium.lean` proves existence, uniqueness and compactness
(NOTEBOOK N-43). -/

/-- The weighted logarithmic kernel `k_Q(z, w) = (Q z + Q w) / 2 + log (1 / |z - w|)` of the
energy `I_Q` (p. 11), as an extended real; it is `+∞` on the diagonal. -/
def weightedEnergyKernel (Q : ℂ → ℝ) (z : ℂ × ℂ) : EReal :=
  ((Q z.1 + Q z.2) / 2 : ℝ) - ENNReal.log (edist z.1 z.2)


/-- The weighted logarithmic energy (p. 11)
`I_Q(μ) = ∬ log (1 / |z - w|) dμ(z) dμ(w) + ∫ Q dμ`, as the extended integral of the kernel
`CS.weightedEnergyKernel Q` against `μ ⊗ μ`: the infimum over real levels `a` of
`∫⁻ (k_Q - a)⁺ d(μ ⊗ μ) + a`.  This is `∫ k_Q` when `k_Q⁺` is integrable (possibly `⊥`), and `⊤`
otherwise.  Under the growth condition (2) the kernel is bounded below and the infimum is attained
at any floor (`CS.weightedEnergy_eq_lintegral_sub_add`). -/
def weightedEnergy (Q : ℂ → ℝ) (μ : ProbabilityMeasure ℂ) : EReal :=
  ⨅ a : ℝ, (((∫⁻ z, (weightedEnergyKernel Q z - a).toENNReal ∂(μ.prod μ).toMeasure : ℝ≥0∞) :
    EReal) + a)


open Classical in
/-- The equilibrium measure `σ_Q` (p. 11): the minimizer of the weighted logarithmic energy
`CS.weightedEnergy Q` over the Borel probability measures on `ℂ` (it exists and is unique under
lower semicontinuity and the growth condition (2), `CS.isMinOn_equilibriumMeasure`,
`CS.eq_equilibriumMeasure_of_isMinOn`).  If `Q` violates these hypotheses, `equilibriumMeasure Q`
is unspecified: an arbitrary minimizer if one exists (for `Q ≡ 0` every atomless `μ` with
`∬ log⁺ |z - w| = ∞ > ∬ log⁻ |z - w|` has energy `⊥`), the Dirac mass at `0` otherwise.  Under
`CS.BulkPotential` it is the unique minimizer. -/
def equilibriumMeasure (Q : ℂ → ℝ) : ProbabilityMeasure ℂ :=
  if h : ∃ μ : ProbabilityMeasure ℂ, IsMinOn (weightedEnergy Q) univ μ then h.choose
  else diracProba 0

/-- The droplet `S_Q = supp σ_Q` (pp. 3, 11): the support of the equilibrium measure.  It is
compact and nonempty (`CS.isCompact_droplet`, `CS.droplet_nonempty`); its interior is the bulk
`S̊_Q` of Theorem 1.1.  Where `CS.equilibriumMeasure` is unspecified (hypotheses on `Q`
violated) so is the droplet; under `CS.BulkPotential` it is the genuine droplet. -/
def droplet (Q : ℂ → ℝ) : Set ℂ :=
  (equilibriumMeasure Q : Measure ℂ).support

/-! ## Theorem 1.2: the conditions on `Q` (pp. 6-7)

The paper assumes that `Q` is `C²` with the growth (2), real analytic and strictly subharmonic near
the droplet `S_Q`, and that `S_Q` is simply connected with smooth boundary and equals the
predroplet.  In `CS.SmoothEdgePotential` "strictly subharmonic" is `ΔQ > 0`, and "simply connected
with smooth boundary" is that `∂S_Q` is a closed simple `C²` curve with `S_Q` on its inner side
(`CS.IsEdgeParam`).  `CS.EdgePotential` has instead the conformal map of the exterior, extended
beyond the unit circle; the two are equivalent (`CS.smoothEdgePotential_iff`). -/

/-- **The conditions of Theorem 1.2 on `Q`** (p. 7): `Q` is `C²` with the growth (2), real analytic
near the boundary of the droplet, with `ΔQ > 0` on the droplet, which equals the predroplet and is
bounded by a closed simple `C²` curve with outward unit normal `ν`. -/
structure SmoothEdgePotential (Q : ℂ → ℝ) (ν : ℂ → ℂ) : Prop where
  contDiff : ContDiff ℝ 2 Q
  growth : ∃ η : ℝ, 0 < η ∧ ∃ R : ℝ, ∀ z : ℂ, R ≤ ‖z‖ → (1 + η) * Real.log (‖z‖ ^ 2) ≤ Q z
  analytic : AnalyticOnNhd ℝ Q (frontier (droplet Q))
  qLap_pos : ∀ z ∈ droplet Q, 0 < qLap Q z
  predroplet_eq : predroplet Q = droplet Q
  boundary : ∃ (γ : ℝ → ℂ) (L : ℝ), IsEdgeParam (droplet Q) ν γ L

/-- **The exterior chart of a droplet `S`** (pp. 6-7): `ψ`, the inverse of the conformal map `φ` of
the exterior of `S`, is holomorphic and injective on `{|ζ| > ρ₀}` for some `ρ₀ < 1`, so beyond the
unit circle; `ψ(ζ) ~ c ζ` at `∞`; it maps the exterior of the closed unit disc onto the complement
of `S` and the unit circle onto `∂S`. The function `ν` is the outward unit normal
`ζ ψ'(ζ) / |ψ'(ζ)|` at the point `ψ(ζ)` of `∂S`. -/
structure IsExteriorChart (S : Set ℂ) (ν ψ : ℂ → ℂ) (ρ₀ : ℝ) : Prop where
  radius_pos : 0 < ρ₀
  radius_lt_one : ρ₀ < 1
  differentiableOn : DifferentiableOn ℂ ψ {ζ | ρ₀ < ‖ζ‖}
  injOn : InjOn ψ {ζ | ρ₀ < ‖ζ‖}
  tendsto_div : ∃ c : ℂ, c ≠ 0 ∧ Tendsto (fun ζ => ψ ζ / ζ) (Bornology.cobounded ℂ) (𝓝 c)
  image_exterior : ψ '' {ζ | 1 < ‖ζ‖} = Sᶜ
  image_circle : ψ '' sphere 0 1 = frontier S
  normal_eq : ∀ ζ ∈ sphere (0 : ℂ) 1, ν (ψ ζ) = ζ * deriv ψ ζ / (‖deriv ψ ζ‖ : ℂ)

/-- The conditions of `CS.SmoothEdgePotential` in terms of the conformal map: `Q` is `C²` with the
growth (2), real analytic near the boundary of the droplet, with `ΔQ > 0` on the droplet, which
equals the predroplet and has the exterior chart `ψ` and the outward normal `ν`. -/
structure EdgePotential (Q : ℂ → ℝ) (ν ψ : ℂ → ℂ) (ρ₀ : ℝ) : Prop where
  contDiff : ContDiff ℝ 2 Q
  growth : ∃ η : ℝ, 0 < η ∧ ∃ R : ℝ, ∀ z : ℂ, R ≤ ‖z‖ → (1 + η) * Real.log (‖z‖ ^ 2) ≤ Q z
  analytic : AnalyticOnNhd ℝ Q (frontier (droplet Q))
  qLap_pos : ∀ z ∈ droplet Q, 0 < qLap Q z
  predroplet_eq : predroplet Q = droplet Q
  chart : IsExteriorChart (droplet Q) ν ψ ρ₀

/-- The point `z₀ + ν(z₀) ξ / √(n ΔQ(z₀))` with a complex coordinate `ξ`; for real `ξ` it is
`CS.edgePoint`. -/
noncomputable def edgePointC (Q : ℂ → ℝ) (ν : ℂ → ℂ) (n : ℕ) (z₀ ξ : ℂ) : ℂ :=
  z₀ + ν z₀ * (ξ / (√(n * qLap Q z₀) : ℂ))

/-! ## The random normal matrix model (1) (p. 2)

The normal matrices in the Frobenius Euclidean model `ℂ^{n×n} ≅ ℝ^{2n²}`, the measure
`dM = ℋ^{n²+n}` restricted to them (NOTEBOOK N-45), `Tr Q(M)` as the sum of `Q` over the
eigenvalues, the matrix model `𝒫_n` and the eigenvalue count; `MatrixModel.lean` proves that the
eigenvalues of `𝒫_n` have the law (3) and that `CS.numberVariance` is the variance of the
eigenvalue count under `𝒫_n`. -/

open scoped Matrix

noncomputable section

/-! ## The matrix model -/


/-- The space `ℂ^{n×n}` of complex `n × n` matrices, as the Euclidean space `ℂ^{n²}`: its norm
is the Frobenius norm `(∑ |M_ij|²)^{1/2}` and its real inner product `Re ∑ X_ij conj(Y_ij)` is
the standard metric of `ℂ^{n²}` (paper, p. 2). -/
abbrev MatrixSpace (n : ℕ) : Type := EuclideanSpace ℂ (Fin n × Fin n)

/-- The matrix `[M_ij]` of a point `M` of `ℂ^{n×n}`. -/
def toMatrix {n : ℕ} (M : MatrixSpace n) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j => M (i, j)

/-- The normal matrices `M Mᴴ = Mᴴ M` (paper, p. 2). -/
def normalMatrices (n : ℕ) : Set (MatrixSpace n) :=
  {M | toMatrix M * (toMatrix M)ᴴ = (toMatrix M)ᴴ * toMatrix M}

/-- `Tr Q(M)`: the sum of `Q` over the eigenvalues of `M` (the roots of its characteristic
polynomial, counted with multiplicity), paper p. 2. For a normal matrix
`M = U diag(λ) Uᴴ` this is `∑_i Q(λ_i)`. -/
def traceQ (Q : ℂ → ℝ) {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) : ℝ :=
  (M.charpoly.roots.map Q).sum

/-- The volume `dM` of (1) on the normal matrices: the `(n² + n)`-dimensional Euclidean
Hausdorff measure of `ℂ^{n²}`, restricted to the normal matrices.  On the normal matrices with
distinct eigenvalues, an embedded submanifold of real dimension `n² + n`, this is the Riemannian
volume of the metric induced by `ℂ^{n²}`; the normal matrices with a repeated eigenvalue are
null (`blueprint/M17_MatrixModel.md` §1.3, §4.6, §4.7; `setLIntegral_patch_eq_area` shows that in
coordinates `dM = normDet(DΦ) dλ da`, with `normDet = √det g` the Riemannian density). -/
def normalMatrixVolume (n : ℕ) : Measure (MatrixSpace n) :=
  (μHE[n ^ 2 + n] : Measure (MatrixSpace n)).restrict (normalMatrices n)

/-- The normalising constant `𝒵_n = ∫ e^{-n Tr Q(M)} dM` of (1). -/
def matrixModelZ (Q : ℂ → ℝ) (n : ℕ) : ℝ≥0∞ :=
  ∫⁻ M, ENNReal.ofReal (Real.exp (-(n * traceQ Q (toMatrix M)))) ∂normalMatrixVolume n

/-- The random normal matrix model (1): `d𝒫_n(M) = 𝒵_n⁻¹ e^{-n Tr Q(M)} dM` on the normal
matrices.  (If `𝒵_n = ∞` this is the zero measure; for continuous `Q` satisfying (2),
`0 < 𝒵_n < ∞`, `CS.isProbabilityMeasure_matrixModel`.) -/
def matrixModel (Q : ℂ → ℝ) (n : ℕ) : Measure (MatrixSpace n) :=
  (matrixModelZ Q n)⁻¹ • (normalMatrixVolume n).withDensity fun M =>
    ENNReal.ofReal (Real.exp (-(n * traceQ Q (toMatrix M))))

open Classical in
/-- The number `N_A(M)` of eigenvalues of `M` in `A`, counted with multiplicity. -/
def eigenvalueCount (A : Set ℂ) {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) : ℕ :=
  (M.charpoly.roots.filter (· ∈ A)).card

end

end CS
