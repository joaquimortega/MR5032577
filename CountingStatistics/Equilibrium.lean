/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import CountingStatistics.Equilibrium.Defs
import CountingStatistics.Equilibrium.Energy
import CountingStatistics.Equilibrium.LogKernel
import CountingStatistics.Equilibrium.Existence
import CountingStatistics.Equilibrium.Uniqueness
import CountingStatistics.Equilibrium.Basic
import CountingStatistics.Equilibrium.Ginibre

/-!
# The equilibrium measure and the droplet (module M16)

J. Marzo, L. Molag, J. Ortega-Cerdà, *Universality for fluctuations of counting statistics of
random normal matrices*, J. London Math. Soc. (2) **113** (2026), e70462, pp. 3, 11.

The equilibrium measure `σ_Q` is the unique minimizer of the weighted logarithmic energy
`I_Q(μ) = ∬ log (1 / |z - w|) dμ(z) dμ(w) + ∫ Q dμ` over the Borel probability measures on `ℂ`
(E. B. Saff, V. Totik, *Logarithmic Potentials with External Fields*, Thm I.1.3, with their
`Q = Q / 2`), and the droplet is its support `S_Q`.  The main theorems of the paper concern the
bulk `S̊_Q = interior (droplet Q)` (the set `U` of `CS.BulkPotential`).

* `CountingStatistics/Equilibrium/Defs.lean`: the four statement-level definitions
  (`CS.weightedEnergyKernel`, `CS.weightedEnergy`, `CS.equilibriumMeasure`, `CS.droplet`),
  importing only `CountingStatistics.Defs`.
* `CountingStatistics/Equilibrium/Energy.lean`: the energy `CS.weightedEnergy`, its lower
  semicontinuity and compact sublevel sets (planar version of Tau Ceti's beta-gas energy).
* `CountingStatistics/Equilibrium/LogKernel.lean`: conditional strict positive definiteness of
  `-log |z - w|` (planar version of Tau Ceti's Gaussian superposition).
* `CountingStatistics/Equilibrium/Existence.lean`: existence and compact support of minimizers.
* `CountingStatistics/Equilibrium/Uniqueness.lean`: uniqueness, and the sufficient condition for
  minimality `CS.isMinOn_weightedEnergy_of_le_potential`.
* `CountingStatistics/Equilibrium/Basic.lean`: `CS.equilibriumMeasure`, `CS.droplet` and their
  properties.
* `CountingStatistics/Equilibrium/Ginibre.lean`: `σ_{|z|²} = 𝟙_𝔻 dA`, `S_{|z|²} = 𝔻̄`.
-/
