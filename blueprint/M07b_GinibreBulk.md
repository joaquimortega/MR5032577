# M07b — Ginibre bulk (`GinibreBulk.lean`)

The proofs are those of `M06_Bulk.md` §9 (the M07b material is part of the M06 document).

## Implementation notes

All four declarations are proved without deviation from §9:
* `weightedVariation_ginibreBump` uses `weightedVariation_eq_lintegral`, finiteness via
  `((hc.continuous_fderiv one_ne_zero).integrable_of_hasCompactSupport
  (ginibreBump.hasCompactSupport.fderiv (𝕜 := ℝ))).hasFiniteIntegral`, and non-vanishing via
  `Continuous.ae_eq_iff_eq` and `is_const_of_fderiv_eq_zero`.
* `prop51_printed_false_ginibre` applies `prop51_printed_false` with `L := closedBall 0 (1/2)` and continuity of `ginibreQ`
  from `ginibre_bulkPotential.contDiff.continuous`.
* Docstring reference changed to § 9 (rv5 F7).
