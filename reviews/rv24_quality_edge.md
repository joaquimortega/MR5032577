# rv24. Quality pass on `Edge/` and `Edge/Chart/` (read-only; nothing was built)

Paths are relative to `CountingStatistics/`. Confidence means "compiles as written": high, medium,
low. Nothing here was compiled. Library oleans were checked for the Tau Ceti modules proposed in B.

## A. Safe: dead code and exact duplicates

A1. `BulkKernel/Decay.lean:67` and `Edge/KernelApprox.lean:24`: the same theorem
`CS.degree_kernelPoly_lt`, twice, under the same full name. Delete `KernelApprox.lean:24-33`, move
the `Decay.lean` version (docstring "`k_w` has degree `< n`") to `BulkKernel/KernelPoly.lean`, which
both import. High.

A2. `eexp` lemmas, three copies of the norm and three of the inverse:
`Edge/Outer.lean:22-28` (`eexp_ne_zero`, `norm_eexp`, `inv_eexp`), `Edge/Contact.lean:314-318`
(private `norm_eexp'`, `eexp_neg_neg'`), `Edge/StripDataModel.lean:43,51` (`norm_eexp_eq_exp`,
`eexp_neg_zero`), plus `continuous_eexp` in `Edge/Density.lean:33`.
Move the three `Outer` lemmas and `continuous_eexp` to `Edge/StripDefs.lean` after `def eexp`.
Delete the others and replace their uses:
`norm_eexp'` and `norm_eexp_eq_exp` by `norm_eexp`; `eexp_neg_neg'` by `(inv_eexp v θ).symm`
(`Contact.lean:323`: `rw [edgeD, chartPot, norm_eexp, ← inv_eexp, Real.log_exp]; ring`);
`rw [eexp_neg_zero]` by `rw [← inv_eexp]` (`StripData.lean:187,318,341`). High / medium on the
rewrites.

A3. `Edge/Chart/Theorem12.lean:47-52` `CS.edgePointC_ofReal` has no user and repeats
`CS.Edge.edgePointC_ofReal` (`Edge/LimitAux.lean:134`, already imported). Delete. High.

A4. No use anywhere (code, comparator, README). Delete. High.
- `Edge/MassOne.lean:28-31` `edgeKer_nonneg`
- `Edge/StripAux.lean:43-45` `stripW_pos`
- `Edge/StripDataAux.lean:26-28` `isOpen_vstrip`
- `Edge/StripDataAux.lean:30-31` `vstrip_mono`

A5. `Edge/StripAux.lean:207` `abs_exp_sub_one_le_mul` is Tau Ceti's
`TauCeti.abs_exp_sub_one_le_mul_exp_abs`, same statement. Delete `:205-217`, add
`import TauCeti.Analysis.SpecialFunctions.Exp.Bounds`, and at `:349` write
`gcongr; exact TauCeti.abs_exp_sub_one_le_mul_exp_abs err`. High.

A6. `set x := e with _h` where `_h` is never used (about 30 places; `grep -n "with _" Edge/*.lean`):
drop `with _h`. High.

A7. `Edge/Main.lean:22` has 138 characters (limit 100). Break before "It is the corrected form".
High.

## B. Large duplicates of `BulkKernel` (most valuable, about 600 lines; needs care)

B1. `Edge/DecayAux.lean:177` `exists_decayWeight_real` (192 lines) is a copy of
`BulkKernel/DecayWeight.lean:85` `exists_decayWeight` (193 lines; 173 lines identical). The bulk
lemma is the case `ν = n`. Move `exists_decayWeight_real` (statement unchanged) into
`DecayWeight.lean` and replace the proof of `exists_decayWeight` by

```lean
  obtain ⟨C, hC, h⟩ := exists_decayWeight_real hd
  exact ⟨C, hC, fun n hn hnd => h n (by exact_mod_cast hn) hnd⟩
```
High.

B2. `Edge/DecayAux.lean:467` `exists_integral_decay_le_uniform` (183 lines) is a copy of
`BulkKernel/Decay.lean:144` `exists_integral_decay_le` (188 lines; 171 identical). Move the uniform
lemma into `Decay.lean` above it. New proof of the bulk one:

```lean
  obtain ⟨A₀, C, hA₀, hC, n₁, hn₁, h⟩ :=
    exists_integral_decay_le_uniform hQ hL (L₂ := fun _ => L₂) hc hmin hp
  obtain ⟨n₂, hn₂⟩ := exists_nat_ge (4 / d ^ 2)
  refine ⟨A₀, C, hA₀, hC, max n₁ n₂, hn₁.trans (le_max_left _ _),
    fun n hn w hw ε A hε hε1 hA θ hθ => ?_⟩
  have hsn0 : 0 < √(n : ℝ) :=
    Real.sqrt_pos.2 (by exact_mod_cast hn₁.trans ((le_max_left _ _).trans hn))
  have hnd : 2 / √(n : ℝ) ≤ d := by
    have h1 : 4 / d ^ 2 ≤ (n : ℝ) := hn₂.trans (by exact_mod_cast (le_max_right _ _).trans hn)
    have h2 : 2 / d ≤ √(n : ℝ) := Real.le_sqrt_of_sq_le (by rw [div_pow]; norm_num; exact h1)
    rw [div_le_iff₀ hd] at h2
    rw [div_le_iff₀ hsn0]
    linarith
  exact h n ((le_max_left _ _).trans hn) d hnd w hw (hLL₂ w hw) ε A hε hε1 hA θ hθ
```
High.

B3. `Edge/DecayAux.lean:33` `exists_isSmoothMinorant_closedBall` (142 lines) shares 117 lines with
`BulkKernel/Minorant.lean:56` `exists_isSmoothMinorant`. Add `∧ ∀ z, obstacle Q z ≤ Φ z` to the
conclusion of the edge one (its proof already has `hge`: end the `refine` with `…⟩, hge⟩`; its one
caller `Edge/Decay.lean:31` must project `.1`). Move it to `Minorant.lean` and prove the bulk one by

```lean
  obtain ⟨δ₀, hδ₀, hthick⟩ := hL.exists_cthickening_subset_open hU hLU
  obtain ⟨c, B, hc, n₀, h⟩ := exists_isSmoothMinorant_closedBall hQ hg
    (hL.cthickening (r := δ₀)) (hthick.trans hUQ) (fun z hz => hpos z (hthick hz))
  obtain ⟨n₁, hn₁⟩ := exists_nat_ge (2 / δ₀)
  refine ⟨c, B, hc, max (max n₀ n₁) 1, fun n hn => ?_⟩
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (le_max_right _ _).trans hn
  have h2n : 2 / (n : ℝ) ≤ δ₀ := (div_le_comm₀ hδ₀ hn0).1
    (hn₁.trans (by exact_mod_cast (le_max_right _ _).trans ((le_max_left _ _).trans hn)))
  have hsub : L ⊆ {z | closedBall z (2 / n) ⊆ cthickening δ₀ L} := fun z hz =>
    (closedBall_subset_closedBall h2n).trans (closedBall_subset_cthickening hz δ₀)
  obtain ⟨Φ, hΦ, hge⟩ := h n ((le_max_left _ _).trans ((le_max_left _ _).trans hn))
  exact ⟨Φ, ⟨hΦ.contDiff, hΦ.ddbar_nonneg, fun z hz => hΦ.le_ddbar z (hsub hz),
    fun z hz => hΦ.low z (hsub hz), hΦ.up, hΦ.growth⟩, hge⟩
```
Medium (the direction of `div_le_comm₀` is the doubtful step).

B4. `Edge/Potential.lean:127` `exists_frostmanMean_sub_le_obstacle` (133 lines) repeats the step
`hcomp` of `BulkKernel/Frostman.lean:287` `droplet_subset_predroplet` (185 lines; 106 identical).
Move `frostmanConst`, `frostmanMean`, the three integrability lemmas and this theorem into
`Frostman.lean`, and prove `hcomp` by

```lean
    intro e he
    obtain ⟨r, hr, h⟩ := Edge.exists_frostmanMean_sub_le_obstacle hQ hg he
    refine ⟨r, hr, fun z => ?_⟩
    have := h z
    simp only [Edge.frostmanMean, Edge.frostmanConst] at this
    linarith
```
Medium-low (the `set σ a c` abbreviations may need `rw [hc]` or removal before `linarith`).

B5. `Edge/PolyDbar.lean:25` (151 lines) shares 47 lines with `BulkKernel/PolyDbar.lean:121`
`exists_polynomial_dbar` (the construction of `ψ = nΦ + 2θ + l` and `ψL`, `ψ0`). A common lemma for
that construction would shorten both. No text proposed.

## C. Library and project duplicates inside single lemmas

C1. `Edge/LimitAux.lean:115` `ae_re_ne`: Tau Ceti `Complex.volume_setOf_re_eq`
(`import TauCeti.MeasureTheory.Measure.Lebesgue.Complex`).
```lean
theorem ae_re_ne (a : ℝ) : ∀ᵐ η : ℂ ∂dA, η.re ≠ a := by
  rw [ae_dA, ae_iff]
  simpa only [ne_eq, not_not] using Complex.volume_setOf_re_eq a
```
High.

C2. `Edge/Limit.lean:274-296` `lintegral_exp_neg_abs_lt_top`: Tau Ceti
`integrable_exp_neg_mul_abs` (`import TauCeti.MeasureTheory.Integral.Exp.Decay`). Body:
`((TauCeti.integrable_exp_neg_mul_abs hc).const_mul C).lintegral_lt_top`. High.

C3. `Edge/Limit.lean:29` `closedBall_infDist_subset`
(`import TauCeti.Analysis.Normed.Module.InfDist`):
```lean
  rw [TauCeti.infDist_frontier_eq_infDist_compl (subset_closure hz)]
  rcases eq_or_ne (infDist z Sᶜ) 0 with h0 | h0
  · rw [h0, closedBall_zero]; exact singleton_subset_iff.2 hz
  · rw [← closure_ball z h0]; exact hS.closure_subset_iff.2 ball_infDist_compl_subset
```
High.

C4. `Edge/KernelApprox.lean:45` `isCompact_annulus`: Mathlib-style `Metric.isCompact_annulus` is in
Tau Ceti (`import TauCeti.Topology.MetricSpace.Annulus`). Body:
`simpa only [dist_zero_right] using Metric.isCompact_annulus (0 : ℂ) (Real.exp (-b)) (Real.exp b)`.
High.

C5. `Edge/StripData.lean:121` `exists_abs_le_of_periodic_real`: Mathlib
`Function.Periodic.isBounded_of_continuous`.
```lean
  obtain ⟨C, hC, h⟩ := (hp.isBounded_of_continuous Real.two_pi_pos.ne' hg).exists_pos_norm_le
  exact ⟨C, hC, fun θ => h _ (mem_range_self θ)⟩
```
High.

C6. Cauchy–Schwarz twice: `Edge/Heart.lean:131` `setIntegral_mul_le_sqrt` is a case of
`Edge/StripChange.lean:104` `integral_mul_le_sqrt`. Move the latter to `Heart.lean` (which
`StripChange` imports) and weaken `(hf0 : 0 ≤ f) (hg0 : 0 ≤ g)` to `(hf0 : 0 ≤ᵐ[μ] f)
(hg0 : 0 ≤ᵐ[μ] g)` (Mathlib's lemma takes these: pass `hf0 hg0` directly). In
`Strip.lean:52` the two arguments become `(ae_of_all _ fun x => by positivity)`. The body of
`setIntegral_mul_le_sqrt` becomes
```lean
  have hSm := hS.measurableSet
  exact integral_mul_le_sqrt ((ae_restrict_iff' hSm).2 (ae_of_all _ hf0))
    ((ae_restrict_iff' hSm).2 (ae_of_all _ hg0)) (hf.aestronglyMeasurable hSm)
    (hg.aestronglyMeasurable hSm) ((hf.pow 2).integrableOn_compact hS)
    ((hg.pow 2).integrableOn_compact hS)
```
High.

C7. `Edge/Peeling.lean:76` `sum_Ico_sub_succ` follows from `Finset.sum_Ico_sub`:
`simpa [neg_sub_neg] using Finset.sum_Ico_sub (fun i => -f i) h`. Medium (argument order).

C8. `Edge/StripDataAux.lean:140` `hasFDerivAt_fderiv_apply` is close to Tau Ceti
`ContDiffAt.hasFDerivAt_fderiv_apply`, which assumes `ContDiffAt 2`. Ours is weaker: keep.

## D. Hypotheses and workarounds

D1. `Edge/StripAux.lean:219` `IsStripData.abs_stripV_mul_le`: `(_hM : 0 ≤ M)` follows from `hk`.
Signature `{M : ℝ} {n k : ℕ} (hn : 1 ≤ n) (hk : (k : ℝ) ≤ M * √n) (u θ : ℝ)`; add after `hk'`:
`have hM : 0 ≤ M := (div_nonneg (Nat.cast_nonneg k) hs.le).trans hk'`; at `:273` write
`h.abs_stripV_mul_le hn1 hk u θ`. High.

D2. `have _x : …` (the project filter forbids `_h` workarounds): `Expansion.lean:48`,
`ReproducingAux.lean:51,310,313,317`, `Reproducing.lean:131`, `KernelApprox.lean:77,214`,
`StripAux.lean:64,65,133,158,190,258`, `PolyDbar.lean:125`, `Limit.lean:216,359`,
`Strip.lean:136,228,232`, `Chart/Schwarz.lean:40`, `DecayAux.lean` (two or more). Delete each, or
rename without underscore where a tactic uses it from the context (`positivity`, `field_simp`,
`fun_prop`). Needs a build to decide one by one.

D3. `Edge/ChartBasic.lean:29` `isOpen_domain (_h : …)`: unused by design (dot notation). Keep.

D4. No other unused hypothesis found. A textual scan found hypotheses named only once; all can be
consumed implicitly by tactics, so this is not a mutation test.

## E. Docstrings

No wrong docstring found on the main lemmas sampled (theorem12*, Heart, Strip, Expansion,
KernelApprox, Reproducing, Remainder, Decay, Limit, Chart/Main). Undocumented public lemmas, lesser
ones: `Outer.lean:64 norm_sq_edgeF` (the one worth a line: "`|F_k(ψ(e^{v+iθ}))|²` in the strip
coordinates"), `WeightedPeeling.lean:24,36,49`, `KernelApprox.lean:35 sqrt_weight_mul`,
`StripRegion.lean:28,33,42,163`, `Density.lean:25-68`, `StripAux.lean:25-50`.

## F. Proofs over 100 lines (`scripts/long_proofs.py`)

| Lines | Declaration | Remedy |
|---|---|---|
| 199 | `KernelApprox.lean:152 IsEdgeModel.exists_corrKernel_sub_le` | split: expansion of `k_w`; remainder; pairing with `χF_k` |
| 192 | `DecayAux.lean:177 exists_decayWeight_real` | B1 (one copy remains) |
| 183 | `DecayAux.lean:467 exists_integral_decay_le_uniform` | B2 (one copy remains) |
| 164 | `Heart.lean:164 exists_norm_integral_mul_le` | split the three error terms |
| 156 | `Expansion.lean:26 IsEdgeModel.exists_expansion` | split: construction; norm estimate |
| 151 | `PolyDbar.lean:25` | B5 |
| 142 | `DecayAux.lean:33` | B3 (one copy remains) |
| 133 | `Potential.lean:127` | split: growth of the competitor; minimality on a disc |
| 133 | `Strip.lean:219` | split: tail; main region |
| 120 | `StripAux.lean:237 IsStripData.exists_near` | split: the three conclusions |
| 111 | `Reproducing.lean:86` | |
| 105 | `Remainder.lean:152` | |

## Candidates for the library

- `Chart/SchwarzAux.lean:29 exists_differentiableOn_leftInverse`: analytic, injective on compact `K`,
  invertible derivative gives a holomorphic left inverse near `f(K)`.
- `Chart/CircleReflection.lean:24 conj_circleIntegral`: conjugate of an integral over `C(0,r)`.
- `CircleExtension.lean:24 circleIntegral_sub_circleIntegral_eq`: Cauchy's formula on an annulus.
- `CircleExtension.lean:121 differentiableOn_circleIntegral_sub_inv`: the Cauchy integral is
  holomorphic in the disc.
- `CircleExtension.lean:164 exists_differentiableOn_re_inv_eq`: a real analytic function on the
  circle is `Re F(1/ζ)`.
- `Chart/Schwarz.lean:46 exists_forall_infDist_lt`: a property near every boundary point of a compact
  set holds in a uniform outer neighbourhood.
- `Chart/Boundary.lean:49 eq_zero_of_forall_re_pow_nonneg`: `Re (B w^m) ≥ 0` on the right half
  plane, `m ≥ 2`, forces `B = 0`.
- `LimitAux.lean:34 setLIntegral_le_liminf`: Fatou on moving sets.
- `LimitAux.lean:73 tendsto_setLIntegral_of_tendsto_lintegral`: Scheffé on moving sets.
- `LimitAux.lean:54 tendsto_of_add_tendsto`: two `liminf` bounds and convergence of the sum.
- `Kernel.lean:24 tendsto_of_approx`: limit from approximations with a second parameter.
- `WeightedPeeling.lean:36 inner_toLp_sqrt_mul`: inner product in `L²` of `√ω f`, `√ω g`.
- `Strip.lean:41 norm_integral_mul_le_sqrt`: weighted Cauchy–Schwarz for `∫ Γρ`.
- `StripDataAux.lean:73 abs_le_of_deriv_le`: integrate `|g'| ≤ C|v|^k` from a zero.
