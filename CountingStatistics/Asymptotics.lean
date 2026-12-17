/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import CountingStatistics.Defs

/-!
# Elementary asymptotics shared by several modules

J. Marzo, L. Molag, J. Ortega-Cerdà, *Universality for fluctuations of counting statistics of
random normal matrices*, J. London Math. Soc. (2) **113** (2026), e70462.

The limit `log^k n / √n → 0` (`CS.tendsto_log_pow_div_sqrt`; for instance the radius
`r_n = M log n / √n` of Section 5 and the error `log³ n / √n` of Lemma 1.3 tend to `0`).  It is
used by the corrected form of (21) (`Polarization.lean`) and by the counterexamples to the printed
Lemmas 1.3 and 4.2 (`Printed.lean`, `RiemannSum.lean`); the quality pass
(`blueprint/QUALITY_PASS.md`) merged the two former copies into this file.
-/

open Filter
open scoped Topology

namespace CS

/-- `log^k n / √n → 0`. -/
theorem tendsto_log_pow_div_sqrt (k : ℕ) :
    Tendsto (fun n : ℕ => Real.log n ^ k / √n) atTop (𝓝 0) := by
  have h := (isLittleO_log_rpow_rpow_atTop (k : ℝ)
    (by norm_num : (0 : ℝ) < 1 / 2)).tendsto_div_nhds_zero
  refine (h.comp tendsto_natCast_atTop_atTop).congr' (Eventually.of_forall fun n => ?_)
  simp [Real.rpow_natCast, Real.sqrt_eq_rpow]

end CS
