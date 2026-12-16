/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import CountingStatistics.Defs

/-!
# The complementary error function

Basic facts on `erfc`, the closed form (26) (corrected), and the integral in the proof of Lemma 1.4.

Stub with the statements pinned in `blueprint/README.md` §4 (proofs `sorry`); the blueprint
author of this module completes the scaffold.
-/

open MeasureTheory Metric Set Filter Polynomial Complex
open scoped ENNReal NNReal Topology Real ComplexConjugate

namespace CS
theorem erfc_ofReal (x : ℝ) :
    erfc x = (((2 / √π) * ∫ t in Ioi x, Real.exp (-t ^ 2) : ℝ) : ℂ) := sorry

theorem re_erfc_mul_I (y : ℝ) : (erfc (y * I)).re = 1 := sorry

theorem closedForm26 (a b β : ℝ) :
    ((2 * √2 / √π : ℝ) : ℂ) *
        ∫ t in Ioi (0 : ℝ), cexp (-(a + t) ^ 2 - (b + t) ^ 2 + β * t * I) =
      cexp (-(a - b) ^ 2 / 2 - β * (a + b) / 2 * I - β ^ 2 / 8) *
        erfc ((a + b) / √2 - β / (2 * √2) * I) := sorry

theorem closedForm26_printed_false :
    ¬ ∀ a b β : ℝ, ((2 * √2 / √π : ℝ) : ℂ) *
        ∫ t in Ioi (0 : ℝ), cexp (-(a + t) ^ 2 - (b + t) ^ 2 + β * t * I) =
      cexp (-a ^ 2 / 2 - b ^ 2 / 2 - (a + b) * β / 2 * I + β ^ 2 / 8) *
        erfc ((a + b) / √2 - β / (2 * √2) * I) := sorry

theorem lemma14_integral (x : ℝ) :
    ∫ t in Ioi (0 : ℝ), t * Real.exp (-2 * (x + t) ^ 2) =
      Real.exp (-2 * x ^ 2) / 4 - √π / (2 * √2) * x * (erfc (√2 * x)).re := sorry

theorem lemma14_integral_not_isBigO :
    ¬ (fun x : ℝ => ∫ t in Ioi (0 : ℝ), t * Real.exp (-2 * (x + t) ^ 2)) =O[atBot]
      (fun x => Real.exp (-2 * x ^ 2)) := sorry


end CS
