/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import CountingStatistics.Defs

/-!
# The weighted energy, the equilibrium measure and the droplet: definitions (module M16)

J. Marzo, L. Molag, J. Ortega-Cerdà, *Universality for fluctuations of counting statistics of
random normal matrices*, J. London Math. Soc. (2) **113** (2026), e70462, pp. 3, 11.

The four statement-level definitions of module M16, kept in a file that imports only
`CountingStatistics.Defs`, so that they can be moved verbatim into `Defs.lean` and the challenge
file.  The theory is in `CountingStatistics/Equilibrium/*.lean`.
-/

noncomputable section

open MeasureTheory Metric Set Filter Polynomial
open scoped ENNReal NNReal Topology Laplacian ComplexConjugate ComplexOrder Real

namespace CS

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

end CS
