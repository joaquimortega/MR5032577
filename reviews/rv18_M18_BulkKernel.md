# rv18: referee report on blueprint M18 (bulk kernel estimates)

Verdict: the mathematics holds. Two GAPs, both with local repairs; no false Lean statement found.

## Blueprint
- §0 dependencies: OK. The copied Hörmander theorem has the form used (C² weight, continuous 0<Λ≤∂∂̄ψ, ∫|g|²e^{-ψ}/Λ).
- §1 droplet ⊆ predroplet: OK (first variation, factor 2, s=2V+c admissible, supp σ step).
- §2 minorant, (a)-(e) and Lemma 2.2: OK. (f): GAP 1.
- §3 ∂̄ for polynomials: OK (Λ≥cn/2 on L; Λ>0 off L; degree <n; weight transfer on all of ℂ).
- §4 pointwise bounds: OK.
- §5 local reproduction: OK (V₁(z,ω), ∂_ωV₁=B₁, identity 5.1, Pompeiu signs, factor π, error n^{-3/2}).
- §6 (14)-(15): OK (error C/n; q(w) and A_z(w) comparison; matches firstOrderKernel).
- §7 L² decay: OK (bounds on G and θ; Y ≤ C(ε²J+X²); absorption, J<∞; constants independent of ε).
- §8.1: OK.
- §8.2: GAP 2.
- §8.3: OK given GAP 1 (s≤Q+b everywhere; t admissible; k_w≠0; (17) with ε and d/2).
- §9 polarization: OK (complexification, gluing on D×D*, Lebesgue number, L empty).
- §10 assembly: OK. The four theorems with hE are in `Final.lean`, not `Canonical.lean` as §10 says (wording only).

## Lean statements (`scratch/Statements.lean`), checked by reading only
- droplet_subset_predroplet: OK.
- le_qLap_of_le_setAverage: OK (f is integrable on small balls; no junk-value issue).
- exists_smooth_minorant: OK (true, strong enough for §3 and §8.3; B R/n plus log growth gives Φ≤Q+C/n everywhere). Proof route: GAP 1.
- exists_polynomial_dbar: OK (q.degree<n allows q=0; n₀≥1 may be chosen; Lebesgue instead of dA on both sides).
- norm_sq_mul_weight_le: OK (infinite right side harmless with C>0).
- exists_local_reproducing: OK. (z, conj ζ)∈V is not in hdiag but follows from z=w, V open and compactness for small ρ₀. Cut-off radii are twice those of §5.2, consistently.
- exists_polarization: OK.
- kernelEstimates_min: OK (true; proof needs GAP 2).
- kernelEstimates_droplet: OK. Exactly the type of `hE` in prop51_droplet, theorem11_droplet, theorem11_hausdorff_droplet, cor58_droplet; its four hypotheses are theirs without hE.
- No Lean statement for §6, §7, §8.1, §8.3 (not an error).

## GAPs
1. §2 (f), "ρ a radial bump (ContDiffBump)". Mathlib's `ContDiffBump` uses an arbitrary `someContDiffBumpBase` (`Nonempty.some`). The base only guarantees evenness, smoothness, values in [0,1], support and the value 1 on the unit ball. So neither radiality nor "superlevel sets are discs" is provable. The layer-cake step, hence Q̌≤Φ_n and the whole of §8.3 (the target), is unsupported with this choice.
   Repair: take ρ(y)=Real.smoothTransition(1-‖y‖²)/∫(same). It is C^∞, supported in the closed unit disc, radial and nonincreasing in ‖y‖.
2. §8.2: `Qc' = min(Q, log⁺|z|²+C₂)` must be one function for all compacts (`KernelEstimates Q Qc' U` quantifies L after Qc'), but C₂ ≥ max_{|z|≤R₁}Q and R₁ is chosen from B̄(w,d), w∈L. As written C₂ depends on L.
   Repair: U⊆predroplet Q, which is compact (`isCompact_predroplet`). Fix R₁≥1 with U⊆B(0,R₁), then C₂, then Qc', before L. Since d<dist(L,Uᶜ)/2, B̄(w,d)⊆U for every L.

## Not checked
- No build or elaboration, so the Lean statements were not type-checked.
- Proofs inside `Foundations/`, `Equilibrium/`, `Obstacle/`, `Polarization/`, `Bulk.lean`, `Canonical.lean`; only the signatures or facts quoted were relied on (several not opened).
- The existing files in `BulkKernel/`.
