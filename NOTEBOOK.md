# NOTEBOOK (draft, to be consolidated after the referee audit rv0) — MR5032577

Paper: Marzo–Molag–Ortega-Cerdà, Universality for fluctuations of counting statistics of random
normal matrices, JLMS 113 (2026) e70462 (35 pp). PDF authoritative; TeX = arXiv v5, matches closely.

## Candidate errors (to verify against PDF)
N-01. Sec 5 constant: Prop 5.1, Lemma 5.4, Cor 5.5, Lemma 5.6, Lemma 5.7 state 1/(2π√π); correct is
   1/(π√π) (Ginibre check: ∫∫|1_A(z)-1_A(w)||K|^2 = 2 Var ≈ √n L/(π√π)). Lemma 5.4 last equality
   off by 2; Lemma 5.6 writes 2/π where (1/π)·4 = 4/π. Thm 1.1 (Var) constant 1/(2π√π) is right
   because (9) has the factor 1/2 which the proof of Thm 1.1 omits: two errors cancel.
N-02. Def of [f]^ω_BV (Sec 3): sup ∫ f (div φ) ω is the variation of fω, not ∫ω d|Df|; should be
   sup{∫ f div ψ : |ψ| ≤ ω} (Baldi). Also dA (1/π) normalization inconsistent with (24) and
   Lemma 5.7 (uses Lebesgue L¹). (23) justification via ∇(fω) − f∇ω does not work.
N-03. Prop 5.1 lacks supp f ⊂ S̊_Q (compact).
N-04. Lower bound (Lemma 5.9 + final proof): needs liminf, written limsup; also uses [f]_BV < ∞, so
   the case [f] = ∞ (claimed in Prop 5.1/Thm 1.1 for every Borel A) is not covered.
N-05. Lemma 1.3: sign of nΔQ (log φφ̄)²/(2|φ'|²) wrong (printed RHS unbounded; contradicts
   |K| ≤ √(K(z,z)K(w,w)) ≤ Cn). Correct: exp(-½|ξ-η+√(nΔQ) L/|φ'||²), L = log(φ(z0)φ̄(w0)).
   Lemma 6.1 proof silently uses the correct sign.
N-06. (26)/(27): closed form of ∫_0^∞ e^{-(a+t)^2-(b+t)^2+iβt} dt: correct constant
   -(a-b)²/2 - iβ(a+b)/2 - β²/8; printed -a²/2-b²/2 ... + nα²/8 (two errors), and the inferred
   |e^{n(A0(z)+Ā0(w))}| is then wrong too; (27) lacks the factor 1/2.
N-07. Lemma 1.4: false for Re ξ ≪ 0 (Ginibre, z0=w0, ξ=η=-2√log n: K(z,z) ≥ n/2 vs bound → 0).
   Proof step ∫_0^∞ t e^{-2(x+t)^2} dt = O(e^{-2x²}) false for x → -∞.
N-08. Thm 1.2 / Sec 6: Jacobian of (z0,ξ) ↦ z0 + n(z0)ξ/√(..) wrt arclength has no |φ'(z0)|; I_n's
   |φ'(z0)||φ'(w0)| factors and the "transform t back" step: the correct local computation gives
   ∫ √ΔQ dH¹ (arc length), NOT the harmonic measure ∫√ΔQ |φ'| dH¹. Then δ → -∞ recovers Thm 1.1
   exactly (paper's remark says it does not). NEEDS NUMERICAL CONFIRMATION (elliptic Ginibre).
N-09. Lemma 4.2: Q(z0) → ΔQ(z0); Euler–Maclaurin endpoint correction sign; "uniformly for ξ,η ∈ ℂ"
   too strong (tail truncation needs Re ξ, Re η ≳ -log n).
N-10. Ĩ_n threshold log n/√n should be √(log n/n) (gap otherwise); dH¹(w0) twice in I_n, Ĩ_n.
N-13. Lemma 5.4 DCT majorant depends on n; c_Q undefined (use ‖∇f‖∞ bound).
N-11. Lemma 5.2: "uniformly for n = 1,2,..." only n ≥ n0; n^{2-εδ} after dividing by √n.
N-12. (21) asserted as refinement of AHM (7.5), not literally in the literature.
N-15. Cor 5.8: needs A ⊂ K ⋐ S̊_Q; O(1) depends on perimeter; hypotheses on Q differ from Thm 1.1.
N-14. Lemma 6.2: limit follows by monotone convergence; (31) only needed for a rate.
N-16. Typos: Suhb; equilibirum; sup{Q(z)} should be q(z); Herglotz dH¹(z) → dH¹(ζ), 1/(2π);
    ΔQ(w - 1/√n) missing zt; o(n) → o(√n) in Lemma 5.9; 1/√n missing in final proof; (27) says
    ξ,η = O(√n) instead of O(√log n).

## Scope idea
A. Model: kernel from orthonormal polynomial system; Var via (9); symmetry/reproducing proved;
   Ginibre explicit system.
B. Bulk (Sec 5): weighted BV (correct def), kernel hypotheses (16),(17),(18),(21), Prop 5.1
   (constant 1/(π√π)), Thm 1.1 (weighted-perimeter form; H¹ form under De Giorgi (24) as hyp),
   Cor 5.8.
C. Edge computations (Sec 4, 6): erfc (path def), (26) corrected, Lemma 4.2 corrected, (32),
   Lemma 6.2, f(δ) properties, constant, Lemma 6.3 integral, Lemma 1.4 proof integral.
D. Counterexamples: printed Lemma 1.3, printed Lemma 1.4 (Ginibre).
Not formalized: Thm 1.2, Lemmas 1.3/1.4 positive forms, Sec 4 (HW expansions), (24), (8)/(9).

## Report from the author (J. Ortega-Cerdà, 2026-12-16)
N-17. Lemma 4.2's additive error (and the endpoint term -(γ0/(2√n)) e^{-a²-b²}) is dropped in the
    computations that follow it (§4, (26)–(27), proof of Lemma 1.3). This does not change the
    statement of Theorem 1.2 (checked by the author), only its proof. Lemma 1.3 as printed is
    missing an additive error term, and the relative form (1/2 + O(log³n/√n))·|erfc(...)| cannot
    hold because erfc has complex zeros. Check (coordinator): first zero of erfc at
    ζ ≈ -1.3548101 + 1.9914668 i; in Lemma 6.1's variables erfc((ξ+η+iθ)/√2) = 0 at
    ξ+η ≈ -1.91599, θ ≈ 2.81636, inside the integration region (e.g. δ = 0, ξ = 0.1,
    η ≈ -2.016). Correct form: additive error, LHS = (1/2)E|erfc(...)| + O(log³ n/√n).
    Independent of item 5 (the sign of the n ΔQ L²/(2|φ'|²) term) and of item 8 (harmonic
    measure vs arc length in Theorem 1.2).
