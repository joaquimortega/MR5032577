# rv0 — Referee audit of Marzo–Molag–Ortega-Cerdà, *Universality for fluctuations of counting statistics of random normal matrices*, J. London Math. Soc. (2) 113 (2026) e70462

Scope: Theorem 1.1, Theorem 1.2, Lemma 1.3, Lemma 1.4 and all of Sections 2–6. The printed PDF
(`literature/2026JLMS.pdf`, 35 pp.) is authoritative. "p. k" means "page k of 35". TeX line numbers
refer to `literature/MarzoMolagOrtegaCerdaApril6.tex` (arXiv v5). Where PDF and TeX differ in a way
that matters, this is said explicitly.

Conventions used in this report (they are the paper's): dA = dx dy/π; Δ = ∂∂̄ = ¼(∂²ₓ+∂²ᵧ); the L¹ norm
of Section 5 is taken with dx dy. Throughout, for z₀, w₀ ∈ ∂S_Q,

* L := log(φ(z₀)\overline{φ(w₀)}) ∈ iℝ, written L = iΘ, and Θ′ := √(nΔQ(z₀)) Θ/|φ′(z₀)|;
* J(δ) := ∫∫_{ξ<δ<η} ∫_ℝ e^{−(ξ−η)²−θ²} |erfc((ξ+η+iθ)/√2)|² dθ dξ dη (the Lemma 6.2 integral with
  infinite limits);
* a := Re ξ, b := Re η, β := √n α.

Severity labels:
**error** = a false statement or formula;
**gap** = a step that is not justified as written;
**slip** = a typo or notational problem;
**simplification** = a shorter argument exists.

Numerical scripts are in `/tmp/claude-1000/s/569030443773/scratchpad/referee0/` (run with `python3 -I`):

* `ident2.py` and `ident3.py`: erfc and Gaussian identities;
* `ginibre_kernel.py`: the exact Ginibre kernel, used for Lemmas 1.3 and 1.4 and for (27);
* `ginibre_var.py`: the exact Ginibre number variance;
* `elliptic.py`: the exact elliptic-Ginibre number variance, validated against `ginibre_var.py` at τ=0
  to 10 digits, with orthonormality checked to 4·10⁻¹⁴;
* `berezin21.py`: a check of (21);
* `lemma42.py`: a check of the Euler–Maclaurin step in Lemma 4.2.

The exact Ginibre kernel (Q=|z|², dA = dxdy/π) is
K_n(z,w) = n e^{n z w̄ − n|z|²/2 − n|w|²/2} · e^{−x} Σ_{j<n} xʲ/j!, where x = n z w̄.

---

## A. Statements in Section 1

### A1. Theorem 1.2 must use arc length, not the harmonic measure — **error**
*Location:* p. 7, Theorem 1.2. The same claim is in the abstract (p. 1), in the remark after
Thm 1.2 (p. 7) and in the remark on several components (p. 8). TeX 234–251, 262.

*Printed:*
lim (1/√n) Var N_{A_n(δ)} = f(δ)/(2π√π) ∫_{∂S_Q} √ΔQ(z) dω^∞_{S_Q^c}(z), with
dω^∞_{S_Q^c} = |φ′(z)| dℋ¹(z) (p. 6).

*Correction:*
lim (1/√n) Var N_{A_n(δ)} = f(δ)/(2π√π) ∫_{∂S_Q} √ΔQ(z) dℋ¹(z).

*Justification.*
1. **Scaling counterexample (exact).** Take Q_R(z) = |z|²/R² with R > 0. It satisfies every hypothesis
   of Thm 1.2. Here S_Q is the closed disc of radius R, ΔQ = R⁻², φ(z) = z/R and |φ′| = 1/R.
   - The Q_R-eigenvalues are R times the Ginibre eigenvalues. Since 1/√(2nΔQ) = R/√(2n), we have
     A_n^{Q_R}(δ) = R·A_n^{Gin}(δ). So Var N_{A_n(δ)} does not depend on R; it equals the Ginibre value,
     whose limit is f(δ)/√π.
   - The Ginibre limit was checked numerically (`ginibre_var.py`). For δ = 0, −1, 1 at n = 10⁶:
     0.282068, 0.529785, 0.034061, against f(δ)/√π = 0.282095, 0.530157, 0.034033.
   - The printed right-hand side gives f(δ)/(2π√π)·R⁻¹·(1/R)·2πR = f(δ)/(R√π), which is wrong for R ≠ 1.
     The arc-length version gives f(δ)/(2π√π)·R⁻¹·2πR = f(δ)/√π, which is correct.
   - The reason: ∫√ΔQ dℋ¹ is dilation invariant, while ∫√ΔQ |φ′| dℋ¹ scales like R⁻¹.
2. **Origin of the error.** It is the Jacobian factor |φ′(z₀)||φ′(w₀)| inserted in I_n, together with
   an inconsistent substitution in Lemma 6.1; see F1 and F2. Note also that
   √(nΔQ(z₀))·L/|φ′(z₀)| = i√(nΔQ(z₀))·(signed arc length from w₀ to z₀) + o(1). So the integrand
   in Lemma 1.3 is local in arc length, and |φ′| cannot survive.
3. **Elliptic Ginibre numerics.** Q = (|z|²−τ Re z²)/(1−τ²) with dA = dxdy/π. Here ΔQ = 1/(1−τ²) is
   constant, so the two candidates differ by the factor perimeter/2π. Values of Var/√n (exact up to
   quadrature, `elliptic.py`):

   | τ, δ | n=100 | n=200 | n=400 | n=800 | arc-length prediction | printed (harmonic) prediction |
   |---|---|---|---|---|---|---|
   | 0.6, 0 | 0.381807 | 0.382934 | 0.383653 | 0.384125 | **0.385144** | 0.352618 |
   | 0.6, −1.5 | 0.699934 | 0.719289 | 0.732165 | – | **0.762037** | 0.697683 |
   | 0.8, 0 | 0.543867 | 0.545971 | 0.547149 | – | **0.549055** | 0.470158 |

   The ratio Var/√n ÷ (arc-length limit) reproduces the finite-n drift of the exactly solvable Ginibre
   case at the same n:

   | case | n=100 | n=200 | n=400 | n=800 |
   |---|---|---|---|---|
   | δ=0, elliptic τ=0.6 | .991 | .994 | .996 | .997 |
   | δ=0, Ginibre | .990 | .993 | .995 | .997 |
   | δ=−1.5, elliptic τ=0.6 | .919 | .944 | .961 | – |
   | δ=−1.5, Ginibre | .894 | .925 | .947 | .963 |

   The ratio to the printed prediction exceeds 1 and increases: 1.083 → 1.089 for τ=0.6, δ=0, and
   1.16 for τ=0.8.
4. **Consistency with Theorem 1.1.** With arc length, δ → −∞ gives f(−∞) = 1 and exactly the
   Theorem 1.1 value for A = S_Q.

*Knock-on effects.*
- The remark on p. 7 ("cannot directly be considered an interpolation … due to the different measures")
  is an artefact of the error. So are the pull-back formula ∫_{∂𝔻}√ΔQ(φ⁻¹(ζ))dℋ¹(ζ) and the
  Dirichlet-problem remark: they describe the wrong quantity.
- The remark on several components (p. 8) should be a sum of ∫_{∂S_k}√ΔQ dℋ¹.
- The abstract sentence "dℋ¹(z) is replaced by the harmonic measure at ∞" must go.

### A2. Normalization of the harmonic measure — **slip** (moot after A1)
*Location:* p. 6–7.

*Printed:* "the harmonic measure at ∞ … is given by dω^∞_{S_Q^c}(z) = |φ′(z)|dℋ¹(z)", and "this
particular term is the solution to the Dirichlet problem on S_Q^c with boundary values √ΔQ … evaluated
at z = ∞".

*Correction:* The harmonic measure at ∞ is (2π)⁻¹|φ′|dℋ¹, a probability measure. ∫√ΔQ |φ′| dℋ¹ is 2π
times the value at ∞ of the harmonic extension.

### A3. Lemma 1.3, equation (13): sign error and a missing cross term — **error**
*Location:* p. 8, (13); TeX 274–277.

*Printed exponent:* −½|ξ−η|² − nΔQ(z₀) (log(φ(z₀)\overline{φ(w₀)}))² / (2|φ′(z₀)|²).

*Correction:*
(1/(n√(ΔQ(z₀)ΔQ(w₀)))) |K_n(·,·)| = (½ + O(log³n/√n)) · exp(−½ |ξ − η + √(nΔQ(z₀)) L/|φ′(z₀)||²) · |erfc((ξ+η̄)/√2 + √(nΔQ(z₀)) L/(√2|φ′(z₀)|))|,
with the additive form of the error explained in A4. The erfc factor is unchanged. Expanding with L = iΘ:
−½|ξ−η|² + nΔQ L²/(2|φ′|²) − Θ′ Im(ξ−η).
- The sign of the L² term is wrong in print: L² = −Θ² < 0.
- The cross term −Θ′ Im(ξ−η) is missing. It vanishes for real ξ, η, which is the only case used in §6.

*Justification.*
- Substitute the paper's own identification −½√nα = Im ξ − Im η + Θ′ (p. 19) into the corrected (27)
  (see D3). Then −½(a−b)² − β²/8 = −½|ξ−η+iΘ′|².
- Boundedness check at ξ = η = 0 and Θ′ = c√(log n):
  - the printed right-hand side is ½e^{Θ′²/2}|erfc(iΘ′/√2)| ~ e^{Θ′²}/(√(2π)Θ′) ≍ n^{c²}/√(log n), using
    |erfc(iy)| ~ e^{y²}/(√π y);
  - this is incompatible with |K_n(z,w)| ≤ √(K_n(z,z)K_n(w,w)) ≤ Cn, under which the left-hand side is ≤ C;
  - the corrected right-hand side is ~ 1/(√(2π)Θ′), which is Szegő decay, consistent with Lemma 1.4.
- Ginibre check (z₀=1, w₀=e^{iθ}, θ = c/√n, ξ = 0.3+0.4i, η = −0.2+0.1i, `ginibre_kernel.py`):

  | n | c | \|K\|/n | corrected | printed (13) |
  |---|---|---|---|---|
  | 1600 | 1.5 | 0.319073 | 0.320745 | 1.940396 |
  | 1600 | 3 | 0.156680 | 0.156785 | 516.52 |
  | 400 | 3 | 0.156653 | 0.156785 | 516.52 |

- The proof of Lemma 6.1 (p. 30) uses the corrected sign, e^{−(ξ−η)² + nΔQ(z₀)L²/|φ′(z₀)|²}, silently.

### A4. Lemma 1.3 and (27): a relative error cannot hold near zeros of erfc — **gap**
*Location:* p. 8 (13) and p. 18 (27).

*Printed:* "(½ + O(log³n/√n)) exp(…) |erfc(…)|", a multiplicative error, uniform for ξ, η = O(√log n).

*Problem:* erfc has zeros at bounded distance from 0; the first is ζ₁ = −1.354810 + 1.991467i. The
argument Y = (ξ+η̄)/√2 + √(nΔQ)L/(√2|φ′|) reaches them for ξ, η = O(1). This includes the §6 situation,
where Y = (ξ+η+iθ)/√2 with ξ, η real. At such points the right-hand side vanishes while K_n does not.

*Ginibre check:* z₀=w₀=1, ξ = √2 ζ₁, η = 0, so the prediction is 0.

| n | 100 | 400 | 1600 | 6400 |
|---|---|---|---|---|
| \|K\|/n | 1.067e−2 | 3.161e−3 | 1.253e−3 | 5.624e−4 |

This is ≈ 30/√n times the envelope ½e^{−|ξ−η|²/2} = 1.51e−3.

*Correction:* State (13) and (27) with an additive error, e.g. + O(log³n/√n)·e^{−½(Re(ξ−η))²}. The
square of an additive error of this size is what the §6 integrals actually need.

### A5. Lemma 1.4 is false inside the droplet (Re ξ ≪ 0) — **error**
*Location:* p. 9; TeX 300–307. Proof on p. 20–21.

*Printed:* (1/√n)|K_n(z,w)| ≤ C_Q|S(z,w)| e^{−(Re ξ)²}e^{−(Re η)²}, "uniformly for z₀,w₀ ∈ ∂S_Q and
ξ,η = O(√log n)".

*Counterexample (Ginibre).* Here φ(z) = z and S(z,w) = 1/(2π(z w̄ − 1)), continued analytically inside
the disc.
- Take z₀ = w₀ = 1 and ξ = η = −x. Then the left-hand side is K_n(z,z)/√n ≈ √n, while the right-hand
  side is ≈ C_Q√n e^{−2x²}/(4πx). The smallest admissible C_Q is:

  | x | n=400 | n=1600 | n=6400 |
  |---|---|---|---|
  | 1 | 88 | – | – |
  | 2 | 7.1e4 | – | – |
  | √(log n) | 4.6e6 | 8.4e7 | 1.5e9 |

- For separated points, w₀ = e^{iθ} with θ = √(log n/n) and x = √(log n), the smallest admissible C_Q
  is 5.1e5, 3.8e6, 2.9e7 at n = 400, 1600, 6400.
- In that regime |K_n| agrees to 6 digits with the bulk term n e^{−n|z−w|²/2}.
- For bounded Re ξ = Re η = −x (x = 0, 1) the ratio stays O(1): 1.3–7.7 for c = 1 and 2.5–2.6 for c = 2. Only the regime Re ξ, Re η → −∞ fails.

*Failing step* (p. 21): "∫₀^∞ t e^{−2(Re ξ+t)²}dt = ¼e^{−2(Re ξ)²} − (√π/(2√2)) Re ξ erfc(√2 Re ξ) =
𝒪(e^{−2(Re ξ)²})".
- The closed form is right; it was checked numerically.
- The 𝒪-claim holds only for Re ξ ≥ −C. For x → −∞ the integral is ~ √(π/2)|x|. Numerically
  (`ident2.py`): at x = −2, −5, −10 the integral is 2.5066, 6.2666, 12.5331, against e^{−2x²} = 3.4e−4,
  1.9e−22, 1.4e−87.

*Correction:* Either restrict to Re ξ, Re η ≥ −C for a fixed C (then C_Q depends on C), or add a bulk
term. Ginibre suggests the form
|K_n| ≤ C(√n|S|e^{−(Re ξ)²−(Re η)²} + n e^{−c n|z−w|²}).
The paper's argument proves neither version for Re ξ ≪ 0.

*Further slip:* for z ∈ S_Q the Szegő kernel S(z,w) requires the analytic continuation of φ across
∂S_Q. This exists when ∂S_Q is real-analytic, but the paper never says so.

*Downstream:* Lemma 6.3 (see F4).

### A6. The limit is finite iff A is a Caccioppoli set — **slip**
*Location:* p. 5.

*Printed:* "Note that the limit exists if and only if A is a Caccioppoli set".

*Correction:* "the limit is finite if and only if A has finite perimeter". The paper itself claims the
limit (= +∞) for every Borel A.

### A7. "Bernoulli numbers of the second kind" — **slip**
*Location:* p. 8–9.

*Printed:* 1/log(φφ̄) = 1/(φφ̄−1) + Σ B_{k+1}/(k+1)! (φφ̄−1)^k, "B_k are the Bernoulli numbers of the
second kind".

*Problem:* Since 1/log(1+x) − 1/x = ½ − x/12 + x²/24 − 19x³/720 + …, the coefficients B_{k+1}/(k+1)! are
the Gregory coefficients. So B_k = k!G_k are the Cauchy numbers of the first kind (½, −1/6, ¼, −19/30, …).
In the common convention, "Bernoulli numbers of the second kind" are the Gregory coefficients themselves,
and then the factorial must be dropped.

---

## B. Section 2

### B1. (18) is not an immediate consequence of (17) — **gap** (minor)
*Location:* p. 11–12.

*Printed:* "One immediate consequence of (17) is that 𝒦_n(z,z) ≤ Cn uniformly for z ∈ ℂ".

*Problem:* (17) is stated only for w ∈ K, so setting z = w gives (18) only on K. The global bound is
true, e.g. from K_n(z,z) ≤ Cn e^{−n(Q−Q̌)(z)} (AHM), but it needs that argument.

*Simplification:* §5 only uses (18) on K and Ω (Lemmas 5.2, 5.3), so state it there.

### B2. (21) drops a relative error of order |z−w| — **error** (minor; harmless downstream)
*Location:* p. 12, second line of (21).

*Printed:* B_n^{(w)}(z) = (1 + O(n|z−w|³) + O(n⁻¹)) nΔQ(w) e^{−nΔQ(w)|z−w|²} + O(n⁻²).

*Problem:* B₀(w,z̄) = ΔQ(w) + ∂̄ΔQ(w)(z̄−w̄) + O(|z−w|²), so n²|B₀(w,z̄)|²/(nΔQ(w)) =
nΔQ(w)(1 + 2Re(∂̄ΔQ(w)(z̄−w̄))/ΔQ(w) + O(|z−w|²)). The first line of (21) is fine; the second line
loses this term.

*Correction:* (1 + O(|z−w|) + O(n|z−w|³) + O(n⁻¹)). Equivalently, since |z−w| ≤ n|z−w|³ + n^{−1/2},
(1 + O(n|z−w|³) + O(n^{−1/2})).

*Numerical check* (`berezin21.py`). Radial Q = |z|²+|z|⁴/2, so ΔQ = 1+2|z|²; w = 0.4 in the bulk;
|z−w| = n^{−3/4}, radial direction. The odd part of the relative deviation is:

| n | odd part | predicted 4w|z−w|/ΔQ | printed allowance n|z−w|³+1/n |
|---|---|---|---|
| 1600 | 4.71e−3 | 4.79e−3 | 7.2e−4 |
| 6400 | 1.68e−3 | 1.69e−3 | 1.7e−4 |

The ratio to the printed allowance grows like n^{1/4}.

*Downstream:*
- In Lemma 5.3 the factor (1+O(|z|³/√n)+O(1/n)) must read (1+O((|z|+|z|³)/√n)). Lemma 5.6 already uses
  the latter.
- The phrase "slightly more refined version of (7.5) in [9]" is not a citation of an existing statement;
  (21) should be derived from (14)–(15).

---

## C. Section 3

### C1. The definition of [f]^ω_BV gives the variation of fω, not ∫ω d|Df| — **error**
*Location:* p. 13; TeX 419–427.

*Printed:* [f]^ω_BV := sup{∫ f (div φ) ω dA : φ ∈ C_c^∞(ℂ,ℝ²), ‖φ‖_∞ ≤ 1}.

*Problem:* For smooth f, ∫ f ω div φ = −∫ φ·∇(fω), so this sup equals ∫|ω∇f + f∇ω| = [fω]_BV.

*Counterexample:* f = 1_B for a disc B, with ω smooth, positive and non-constant on B. Choosing φ ≈ ν on
∂B and φ ≈ −∇ω/|∇ω| inside gives sup = ∫_{∂B}ω dℋ¹ + ∫_B|∇ω| dx dy > ∫_{∂B} ω dℋ¹. This
contradicts (24).

*Correction (Baldi):* [f]^ω_BV := sup{∫ f div ψ dx dy : ψ ∈ C¹_c(ℂ,ℝ²), |ψ| ≤ ω} = ∫ ω d|Df|.
With this, (23) and (24) are true, and it is how §5 uses the notion: "∫|∇f_j|√ΔQ → [f]^{√ΔQ}_BV",
Lemma 5.7.

*Also, the justification of (23) is insufficient.* "Write (∇f)ω = ∇(fω) − f∇ω and use the earlier
sequence for fω" does not work: strict convergence Dg_j → Dg does not pass through an L¹-convergent
absolutely continuous perturbation. In one dimension, μ_j = (1+sin jx)dx → dx strictly on [0,1], yet
|μ_j − dx|([0,1]) = ∫|sin jx| → 2/π ≠ 0. A correct argument uses mollification: for f_j = f∗ρ_j,
∫|∇f_j|ω ≤ ∫(ω∗ρ̌_j) d|Df| → ∫ω d|Df| since ω is continuous, and lower semicontinuity gives the reverse
inequality.

### C2. Normalization dA versus dx dy — **slip** (a factor π)
*Location:* p. 12–13.

*Problem:* [f]_BV, (22), [f]^ω_BV and (23) are written with dA = dxdy/π. But:
- De Giorgi's identity (24), [1_A]_BV = ℋ¹(∂_*A), holds only with dx dy; with dA one gets ℋ¹(∂_*A)/π;
- §5 measures ‖∇f√ΔQ‖_{L¹} with dx dy (p. 21, "no extra factor 1/π").

*Correction:* Use dx dy throughout §3. Also, the bound |∫ f div φ dA| ≤ ‖∇f‖_{L¹} is true but off by
the factor 1/π.

### C3. (24) for Borel sets of infinite perimeter — **gap** (minor)
*Location:* p. 13, (24), as used in the proof of Thm 1.1 for arbitrary Borel A ⋐ S̊_Q.

*Problem:* The identity [1_A]^ω = ∫_{∂_*A} ω dℋ¹ in [0, ∞] for every Borel A also needs Federer's
theorem (ℋ¹(∂_*A) < ∞ ⇒ A has finite perimeter), not only De Giorgi's structure theorem. It also needs
ω continuous and positive near A.

---

## D. Section 4

### D1. Closed form of ∫₀^∞ e^{−(a+t)²−(b+t)²+iβt} dt — **error**
*Location:* p. 17, display after Lemma 4.2; TeX 570–579.

*Printed:*
(2√2/√π)∫₀^∞ … dt = (2√2/√π) e^{−½(Re ξ)²−½(Re η)²−½(Re ξ+Re η)i√nα + nα²/4} ∫₀^∞ e^{−2(t+½Re ξ+½Re η−¼i√nα)²}dt
= e^{−½(Re ξ)²−½(Re η)²−½(Re ξ+Re η)i√nα + nα²/8} erfc((Re ξ+Re η)/√2 − i√nα/(2√2)).

*Correction:* Complete the square:
−(a+t)²−(b+t)²+iβt = −2(t+c)² − (a−b)²/2 − iβ(a+b)/2 − β²/8, with c = (a+b)/2 − iβ/4.
Hence
(2√2/√π)∫₀^∞ = e^{−(a−b)²/2 − iβ(a+b)/2 − β²/8} erfc((a+b)/√2 − iβ/(2√2)).
- −a²/2 − b²/2 must be −(a−b)²/2.
- +nα²/4 (middle line) and +nα²/8 (last line) must both be −nα²/8.
- The erfc argument and the prefactor are right.

*mpmath check* (`ident2.py`), at (a,b,β) = (0.3, −0.7, 1.1) and (0.5, 0.5, 3):

| (a,b,β) | integral | corrected | printed last line |
|---|---|---|---|
| (0.3, −0.7, 1.1) | 0.4030966+0.2317324i | identical | 0.6729535+0.3868678i |
| (0.5, 0.5, 3) | 0.1209249+0.1071724i | identical | 0.8935208+0.7919026i |

### D2. Bookkeeping of K̂_n and A₀ — **gap**
*Location:* p. 14–18.

1. *K̂_n is defined with e^{−½n𝒬(z)}e^{−½n\overline{𝒬(w)}}* (p. 14). Re 𝒬 = Q only on ∂S_Q, and
   Q − Re𝒬 = (Q − Q̌) + 2log|φ| ≈ 2|φ′(z₀)| Re ξ/√(nΔQ(z₀)) near z₀. So
   |K̂_n|/|K̂_n with e^{−nQ/2} weights| ≈ exp(√n(|φ′(z₀)|Re ξ/√ΔQ(z₀) + |φ′(w₀)|Re η/√ΔQ(w₀))).
   For Ginibre, 𝒬 ≡ 1 and the ratio is e^{n(|z|²−1)/2 + n(|w|²−1)/2}. Therefore:
   - "the difference between |K̂_n| and |K_n| is smaller than any negative power of n" (p. 18) is false
     for this K̂_n;
   - the moduli used afterwards, |e^{nA₀+jA₁+j²A₂/n}| = ΔQ(z₀)^{1/4} e^{−(Re ξ + j|φ′|/(2√(nΔQ)))²}, are
     those of the e^{−nQ/2}-weighted terms.

   Fix: take moduli with the weights e^{−½nQ(z)−½nQ(w)}; analyticity is only needed for the phases.
2. *A₀′(z₀) = 0 (p. 16).* With the 𝒬-convention, A₀ = log φ + const, so A₀′(z₀) = φ′/φ ≠ 0. With
   e^{−nQ/2} weights, A₀ is not holomorphic.
3. *The formula for n Re A₀(z) (p. 18).* "n Re A₀(z) = Re(A₀″(z₀) n⃗(z₀)²ξ²/(2nΔQ(z₀)))" has a spurious
   n in the denominator. Taylor expansion gives Re(A₀″(z₀)n⃗(z₀)²ξ²/(2ΔQ(z₀))).
4. *The inferred modulus (p. 18).* "|e^{n(A₀(z)+\overline{A₀(w)})}| = e^{−½|ξ−η|²+½(Re ξ)²+½(Re η)²}(1+…)"
   was obtained by matching Hedenmalm–Wennman with the wrong closed form D1. With the correct D1 at
   z₀ = w₀, where −β/2 = Im ξ − Im η, one has −(a−b)²/2 − β²/8 = −½|ξ−η|² already. So the
   j-independent factor must be unimodular to leading order: every summand carries its full Gaussian
   modulus, and e^{n(A₀(z)+\overline{A₀(w)})} contributes a phase only.

### D3. Equation (27) — **error**
*Location:* p. 18, (27); TeX 597–603.

*Printed:* (1/(n√(ΔQ(z₀)ΔQ(w₀))))|K_n| = (1 + O(log³n/√n)) e^{−½|ξ−η|² + nα²/8}
|erfc((Re ξ+Re η)/√2 − i√nα/(2√2))|, "uniformly for |z₀−w₀| = O(√(log n/n)) and ξ, η = O(√n)".

*Correction:*
(½ + O(log³n/√n)) e^{−½(Re ξ − Re η)² − nα²/8} |erfc((Re ξ+Re η)/√2 − i√nα/(2√2))|, for
ξ, η = O(√log n), with an additive error as in A4. Four corrections:
- factor ½;
- only the real parts in the Gaussian;
- sign of nα²/8;
- range O(√log n) instead of O(√n).

*Ginibre check* (z₀ = w₀ = 1, ξ = 0.3+0.4i, η = −0.2+0.1i, so √nα = −2(Im ξ − Im η)):

| n | \|K\|/n | corrected (27) | printed (27) |
|---|---|---|---|
| 400 | 0.393634 | 0.399911 | 0.836637 |
| 1600 | 0.396763 | 0.399911 | 0.836637 |

(13) inherits its sign error from (27): for real ξ, η, nα²/8 = ½Θ′² = −nΔQL²/(2|φ′|²).

### D4. Lemma 4.2 as printed is false: the Euler–Maclaurin endpoint term is missing — **error**
(harmless downstream)
*Location:* p. 17; TeX 537–569. **PDF and TeX differ here.**

*Printed (PDF):*
Σ_{j=1}^{m_n} (|φ′(z₀)|/(2√(nΔQ(z₀)))) e^{…} = ∫₀^∞ e^{−(Re ξ+t)²−(Re η+t)²+i√nαt}dt
+ O((|Re ξ|+|Re η|+√n|α|+log n)² log n / n),
proved via "|(1/m_n)Σ_{j=1}^{m_n} g_n(j/m_n) − ∫₀¹ g_n| ≤ (1/(12m_n²)) sup|g_n″|".

*The quoted inequality is false.* For g(t) = t the left-hand side is 1/(2m) and the right-hand side is
0. The correct trapezoidal bound is
|(1/m)Σ_{j=1}^m g(j/m) − (g(1)−g(0))/(2m) − ∫₀¹ g| ≤ sup|g″|/(12m²).

*Consequence:* the lemma misses −(|φ′(z₀)|/(4√(nΔQ(z₀)))) e^{−(Re ξ)²−(Re η)²}. This is ≍ n^{−1/2} and is
not covered by the O-term, which is ≍ log³n/n for bounded ξ, η, α.

*Numerical check* (`lemma42.py`, γ₀ = ½, ξ = η = 0, α = 0): sum − integral = −1/(4√n) to 4 digits. Its
ratio to log³n/n is:

| n | 10⁴ | 10⁶ | 10⁸ | 10¹⁰ | 10¹² |
|---|---|---|---|---|---|
| ratio | 0.03 | 0.09 | 0.4 | 2.05 | 11.9 |

The ratio is unbounded.

*The TeX version (line 544)* has the term, with Q(z₀) where it should be ΔQ(z₀), but its Euler–Maclaurin
display (line 563) has the wrong sign: "+ (g_n(1)−g_n(0))/(2√n)".

*Further problems.*
- "Uniformly for ξ, η ∈ ℂ" is false. The truncation at m_n·γ₀/√n ≈ γ₀ log n is negligible only if
  Re ξ, Re η ≥ −(1−ε)γ₀ log n. For Re ξ = Re η = −2γ₀ log n the sum is ≈ 0 while the integral is
  ≈ √(π/8).
- g_n(t) = f_n(t log n) with nodes j/m_n reproduces f_n(j/√n) only if m_n = √n log n exactly; use
  g_n(t) = f_n(t m_n/√n).

*Downstream:* The missing term is a relative O((1+|a|+|b|+|β|)/√n) = O(√log n/√n) correction, which is
absorbed by the O(log³n/√n) of Lemma 1.3. Restricting to ξ, η = O(√log n) is all that is used.

### D5. Error orders in the proof of Lemma 1.3 — **slip**
*Location:* p. 19.

*Printed:* "w₀ − z₀ = (φ⁻¹)′(φ(z₀))(φ(w₀)−φ(z₀)) + O(√(log n/n))" (three lines), and
"n⃗(z₀)\overline{(w₀−z₀)} = |φ′(z₀)|⁻¹ log(φ(z₀)\overline{φ(w₀)}) + O(√(log n/n))".

*Correction:* The errors are second order, O(|z₀−w₀|²) = O(log n/n). An O(√(log n/n)) error would be as
large as the main term. After multiplication by √(nΔQ) this gives the O(log n/√n) of the next display,
which is right.

*Checked:* n⃗(z₀) = φ(z₀)\overline{φ′(z₀)}/|φ′(z₀)| and the identity n⃗(z₀)\overline{(w₀−z₀)} = L/|φ′(z₀)|
to leading order. Also "since we just proved 27" is missing its parentheses.

### D6. Lemma 4.1 and the obstacle problem — **slip**
*Location:* p. 14–15.

- *Herglotz formula.* It should read 𝒬_τ(φ_τ⁻¹(z)) = (1/2π)∫_{∂𝔻}((z+ζ)/(z−ζ)) Q(φ_τ⁻¹(ζ)) dℋ¹(ζ).
  The printed version lacks 1/2π and has dℋ¹(z). Indeed Re((z+ζ)/(z−ζ)) = (|z|²−1)/|z−ζ|² is 2π times
  the exterior Poisson kernel.
- *Obstacle problem.* "Q̌_τ(z) = sup{Q(z) : q ∈ Subh_τ(ℂ) and q ≤ Q}" should read sup{q(z) : …}.
- "Suhb_τ" should read "Subh_τ".

### D7. Summation by parts (p. 19) and the a_j (p. 20) — **slip**
*Correction:* With x = φ(z)\overline{φ(w)} and m = n − m_n,
Σ_{j=m}^{n−1} a_j x^j = (x−1)⁻¹(a_{n−1}xⁿ − Σ_{j=m}^{n−2}(a_{j+1}−a_j)x^{j+1} − a_m x^m).

*Printed:* "+Σ" and "a_m(φφ̄)^{m+1}"; m is undefined.

*Also:* a_j is written with φ_{1−j/n}, 𝒬_{1−j/n}, exponent j and no factor ½. For degree j it should be
φ_{j/n} and ½n(𝒬_{j/n} − Q). These are harmless, since only moduli are estimated.

### D8. Proof of Lemma 1.4: error bookkeeping — **gap** (subsumed by A5)
*Location:* p. 20.

- The additive O(log³n/√n) in the first display is not multiplied by e^{−(Re ξ)²−(Re η)²}. So even for
  Re ξ, Re η ≥ 0 the chain as written does not give the stated form. Tracking
  |a_{n−j}x^{n−j}| ≲ e^{−(a+jγ₀/√n)²−(b+jγ₀/√n)²} inside that error term fixes this when a, b ≥ −C.
- "a_{n−m_n} = e^{−c log² n}" should be O(e^{−c log²n}).

---

## E. Section 5

### E1. The constant in Prop 5.1 and Lemmas 5.4–5.7 is off by a factor 2 — **error**
*Location:* Prop 5.1 (p. 21), Lemma 5.4 (p. 23–24), Cor 5.5 (p. 24), Lemma 5.6 (p. 24–26), Lemma 5.7
(p. 26), and the proof of Thm 1.1/Prop 5.1 (p. 29). TeX 704–710, 831–1017, 1130–1144.

*Printed:* 1/(2π√π). *Correction:* 1/(π√π).

*Justification.*
1. *Lemma 5.4's own second-to-last line.* ∫_Ω∫₀^∞ (4/π)√ΔQ‖∇f‖ r²e^{−r²} dr dA(w)
   = (4/π)(√π/4)∫√ΔQ‖∇f‖ dA = (1/√π)·(1/π)‖∇f√ΔQ‖_{L¹} = ‖∇f√ΔQ‖_{L¹}/(π√π).
   Also checked numerically: ∫_ℂ|e·e_θ| |z| e^{−|z|²} dA(z) = 0.5641896 = 1/√π.
2. *Lemma 5.6 (p. 26).* "(2/π)∫_{K′}…" must be (4/π), since ∫₀^{2π}|∇f·(cos θ, sin θ)|dθ = 4‖∇f‖ was
   just used. Then (4/π)ΔQ²∫₀^∞ r²e^{−ΔQr²}dr = √ΔQ/√π, which gives (1/(π√π))‖∇f√ΔQ‖_{L¹}.
3. *Ginibre half-plane.* |K|² ≈ n²e^{−n|z−w|²}. Per unit length of boundary,
   ∫∫|1_A(z)−1_A(w)||K|²dAdA = 2n²π⁻²·√(π/n)·∫₀^∞u e^{−nu²}du = √n/(π√π).
4. *Consistency.* By (9), Var N_A = ½∫∫|1_A(z)−1_A(w)||K_n|². Theorem 1.1's constant 1/(2π√π) is
   correct: for Ginibre and B(0,½), Var/√n = 0.2820947 at n = 10⁶, against 1/(2√π) = 0.2820948. Hence
   Prop 5.1 must have 1/(π√π).
5. *Two errors cancel.* "Theorem 1.1 follows directly from Proposition 5.1 and (24)" omits the ½ of (9).
   So Thm 1.1 and (29) are correct as printed, while all the intermediate statements are off by 2.

### E2. Prop 5.1 lacks the support hypothesis — **error** (statement)
*Location:* p. 21.

*Printed:* "Let f : ℂ → ℝ be a compactly supported function in L¹(ℂ)".

*Correction:* Require supp f ⊂ K ⋐ S̊_Q, as all of §5 assumes.

*Counterexamples (Ginibre):*
- f = 1_{B(5,1)}. The left-hand side → 0, since K_n(z,z) ≤ Cn e^{−n(Q−Q̌)(z)} is exponentially small
  there. The right-hand side is c·2π > 0.
- f = 1_{S_Q}. The left-hand side is 2Var/√n → 2·f(0)/√π = 1/√π, by the δ = 0 case of Thm 1.2, which
  is confirmed numerically. The corrected right-hand side is 2/√π. (It coincides with the printed one,
  which is a coincidence.)

### E3. The case [f]^{√ΔQ}_BV = ∞ is not covered by the proof — **gap**
*Location:* Prop 5.1 (p. 21) and Thm 1.1 (p. 5), which claim every compactly supported f ∈ L¹,
respectively every Borel A ⋐ S̊_Q, including the value +∞.

*Problem:* The lower bound rests on Lemma 5.9. Its error term is [f]^{√ΔQ}_BV·O(√n/j) (p. 28), which is
vacuous when [f] = ∞, and the lemma assumes f ∈ BV. Lemma 5.7 is trivial in that case.

*Fix (sketch):* For z, w ∈ Ω with |z−w| ≤ δ_n, (21) gives |K_n|² ≥ c n² e^{−Cn|z−w|²}. Hence
(1/√n)∫∫|f(z)−f(w)||K_n|² ≥ c∫∫|f(z)−f(w)| ρ_n(z−w)/|z−w|, with radial kernels
ρ_n(h) ≍ n^{3/2}|h|e^{−Cn|h|²}. If the liminf were finite, f would be in BV(Ω) by
Bourgain–Brezis–Mironescu/Dávila [15, 23]. Alternatively, restrict Prop 5.1 and Thm 1.1 to sets of
finite perimeter.

### E4. liminf versus limsup, and existence of the limit — **gap** (one-line fix)
*Location:* p. 29.

*Printed:* "(1/(2π√π))[f_j]^{√ΔQ}_BV = lim_n (1/√n)∫|f_j(z)−f_j(w)||K_n|² ≤
limsup_{n→∞}∫|f(z)−f(w)||K_n|² + O(j⁻¹)".

*Problems:*
- 1/√n is missing.
- With limsup, combined with Lemma 5.7 (limsup ≤), this only shows limsup = c[f]. It does not show that
  the limit exists.

*Fix:* Lemma 5.9 holds for every n, with o(√n) independent of j, so liminf_n can be taken instead. Then
let j → ∞. This needs liminf_j [f_j]^ω ≥ [f]^ω, i.e. lower semicontinuity for the C1 definition. The
paper does not state it.

### E5. Lemma 5.3: uniformity in f is not proved — **gap** (minor)
*Location:* p. 22–23.

*Printed:* "= (1 + O(1/√n)) ∫_Ω 𝒦_n(w,w)∫… e^{−|z|²}… where the implied constant is independent of f".

*Problems:*
- The proof only estimates the O(n⁻³) term. The relative integrand error O(|z|³/√n), and O(|z|/√n) from
  B2, is not treated.
- "That we can absorb the error term into the O(1/√n) term will follow from Lemma 5.4" cannot give
  uniformity in f: Lemma 5.4 is a limit for fixed f.

*What the argument does give* (and what every use needs) is an additive error C‖∇f‖_{L¹}. It uses
∫|f(w+h)−f(w)|dA(w) ≤ |h|‖∇f‖_{L¹}/π and ∫(|z|+|z|³)|z|e^{−|z|²}dA < ∞. In Lemma 5.7 this becomes
O([f]^{√ΔQ}), which is harmless after division by √n.

*Also:* "The second estimate was proved in the previous lemma" is a dangling reference. It points to the
commented-out lemma at TeX 757–792. The estimate is elementary:
- for smooth f, f(w+z)−f(w) = ∫₀¹∇f(w+tz)·z dt;
- for BV f, ‖f(·+h)−f‖_{L¹} ≤ |h||Df|(ℂ).

### E6. Lemma 5.4: the DCT majorant depends on n — **gap** (minor) + **simplification**
*Location:* p. 24.

*Problems:*
- The majorant C√ΔQ(w)∫₀^{√c_Q}‖∇f(w+zt/√n)‖dt |z|e^{−|z|²} depends on n. DCT needs a fixed majorant;
  generalized DCT works, since the majorant's integral is constant in n.
- c_Q is undefined. It should be max_{Ω̄} 1/ΔQ.
- There is a stray "dA(z)" in the majorant.
- "= ½√π√c_Q‖∇f‖_{L¹}" should be √c_Q‖∇f‖_{L¹}/(2√π), by the dA versus dx dy normalization.

*Simplification:* f ∈ C_c^∞ and (18) give the n-independent majorant C‖∇f‖_∞ |z| e^{−|z|²} 1_Ω(w).

### E7. Lemma 5.6 — **slip**
*Location:* p. 25.

- "ΔQ(w − 1/√n)" should be ΔQ(w − zt/√n).
- "2/π" should be 4/π (see E1).
- The expansion e^{−ΔQ(w−zt/√n)|z|²} = e^{−ΔQ(w)|z|²}(1+O(|z|³/√n)) is fine because |z| ≤ δ log n.

### E8. Lemma 5.7 — **slip**
*Location:* p. 26.

- The approximants f_j must be supported in a fixed compact subset of S̊_Q to apply Lemmas 5.2–5.6.
  Mollifications of f are supported in K + B_{1/j}, so enlarge K at the outset.
- "f_j → f in L¹ pointwise": for Fatou one needs a.e. convergence, along a subsequence.
- BV(ℂ, √ΔQ) is not defined in the paper.
- ‖·‖_{L¹} versus dA: see C2.

### E9. Corollary 5.8 — **gap/slip**
*Location:* p. 27.

1. *Hypothesis on A.* "Let A ⊂ ℂ be a Borel set with finite perimeter" needs A ⊂ K ⋐ S̊_Q. The proof
   needs it, and √ΔQ need not even be defined outside S_Q, because ΔQ > 0 is assumed only on S_Q.
2. *"O(1)" depends on A.* The proof gives Var ≤ (√n/(2π√π))∫√ΔQ dℋ¹ + C_{K,Q}(ℋ¹(∂_*A) +
   |A| n^{2−εδ}). So "uniformly for all A ⊂ K" fails unless the perimeter is bounded.
3. *Meaningless sentence.* "(10) holds uniformly for n = 1, 2, … and all A ⊂ K" is meaningless, since (10)
   is a limit. Presumably (29) is meant, with the caveat of item 2.
4. *Hypotheses differ.* The hypotheses ("real analytic on an open neighborhood of S_Q") differ from those
   of Thm 1.1.
5. *The constant.* Deriving (29) from the printed Lemma 5.7 and (9) would give √n/(4π√π). The printed
   (29) is right because of E1.

### E10. Lemma 5.9 — **slips** + minor gap
*Location:* p. 27–28.

1. "where the term in o(n) is independent of j" should be o(√n).
2. "𝒦_n(u+v,u+v) = 𝒦_n(v,v) + O(j⁻¹)" has the wrong scale, since 𝒦_n ≍ n. It should be
   n⁻¹𝒦_n(u+v,u+v) = n⁻¹𝒦_n(v,v) + O(j⁻¹) + O(n⁻¹). Its error contribution, like that of ΔQ(u+v), is
   O(√n/j)[f] and is not written out.
3. "e^{−Δ(w)|z|²}" should be e^{−ΔQ(w)|z|²}.
4. The last two equalities apply Lemmas 5.2 and 5.3 to the non-smooth f ∈ BV, but Lemma 5.3 is stated for
   smooth f. The extension is routine, using (21), (18) and ‖f(·+h)−f‖_{L¹} ≤ |h||Df|(ℂ), but must be
   stated.
5. "compact support contained in the bulk Ω" conflicts with the standing assumption supp ⊂ K.
6. The mollifier is written both as φ_j and as ϕ_j.

---

## F. Section 6

### F1. I_n and the Jacobian: the factor |φ′(z₀)||φ′(w₀)| is wrong — **error** (root of A1)
*Location:* p. 29–30; TeX 1168–1183.

*Printed:* I_n carries the factor |φ′(z₀)||φ′(w₀)|/(n√(ΔQ(z₀)ΔQ(w₀))), and
"|∂(Re z, Im z)/∂(z₀,ξ)| = (|φ′(z₀)|/√(2nΔQ(z₀)))(1 − κ(z₀)ξ/√(2nΔQ(z₀)))".

*Correction:* Parametrize z₀ ∈ ∂S_Q by arc length s and set z = z₀(s) + n⃗ξ/√(nΔQ(z₀)). Then ∂z/∂ξ is
normal and the tangential part of ∂z/∂s is τ⃗(1+κξ/√(nΔQ)), so
dx dy = (1/√(nΔQ(z₀)))(1 + κ(z₀)ξ/√(nΔQ(z₀)) + O(ξ²/n)) dξ dℋ¹(z₀),
with κ > 0 where ∂S_Q is convex and the normal is outward; the sign of the κ-term is a convention.
- No |φ′| can appear. Even in the parametrization φ(z₀) = e^{it}, |dz₀/dt| = 1/|φ′(z₀)| would give
  1/|φ′(z₀)|.
- So I_n should carry 1/(n√(ΔQ(z₀)ΔQ(w₀))), exactly the factor already in Ĩ_n (p. 32).
- The displayed Jacobian uses √(2nΔQ) from h_n in (11), while I_n uses √(nΔQ).
- "dℋ¹(w₀)dℋ¹(w₀)" should be dℋ¹(w₀)dℋ¹(z₀). The same slip occurs in Ĩ_n and in the proof of Lemma 6.1
  ("|φ′(w₀)|dℋ¹(w₀)|φ′(z₀)|dℋ¹(w₀)").

### F2. Lemma 6.1 is not consistent even with the paper's own I_n — **error**
*Location:* p. 30–31; TeX 1186–1213.

*Printed:* (1/√n)I_n = (¼+O(log³n/√n))∫_{∂S_Q}√ΔQ(z₀)|φ′(z₀)|∫∫∫(…)dθdξdη dℋ¹(z₀).

*Carrying out the paper's own substitution with its I_n:*
- |φ′(w₀)|dℋ¹(w₀) = ds and |φ′(z₀)|dℋ¹(z₀) = dt.
- The prefactor nΔQ(z₀), which the printed display after the substitution drops, together with
  ds = |φ′(z₀)|dθ/√(nΔQ(z₀)), gives √n√ΔQ(z₀)|φ′(z₀)| dθ dt.
- "Transforming t back to z" means dt = |φ′(z₀)|dℋ¹(z₀). The result is ¼√n∫√ΔQ |φ′|² J dℋ¹, not
  ∫√ΔQ|φ′| J dℋ¹. The printed statement treats dt as dℋ¹.

*With the corrected I_n (F1):*
- dℋ¹(w₀) = dθ/√(nΔQ(z₀))·(1+O(√(log n/n))), because θ = √(nΔQ(z₀))(t−s)/|φ′(z₀)| is
  √(nΔQ(z₀)) times the signed arc length.
- Hence (1/√n)I_n = (¼ + o(1)) J_n(δ) ∫_{∂S_Q} √ΔQ dℋ¹, where J_n is the truncated integral.

The first display uses the corrected sign of (13) (see A3).

### F3. Thresholds on d(z₀,w₀) leave a band uncovered — **gap**
*Location:* p. 30, 32, 33.

*The four thresholds:*
- I_n: d(z₀,w₀) ≤ √(log n/n) (p. 30);
- Ĩ_n: d ≥ log n/√n (p. 32);
- proof of Lemma 6.3: d ≥ √(log n/n) (p. 33);
- proof of Thm 1.2: "d(z₀,w₀) ≥ log n/√n" (p. 33).

*Problem:* Since log n/√n > √(log n/n), the band √(log n/n) < d < log n/√n lies in neither integral.

*Fix:* Define Ĩ_n with d ≥ √(log n/n). The proof of Lemma 6.3 as written then gives O(√(n/log n)), since
∫_{ε≤|θ|≤π}dθ/|e^{iθ}−1|² = cot(ε/2) with ε = √(log n/n). The write-up also has d(z,w) where d(z₀,w₀) is
meant.

### F4. Lemma 6.3 depends on the false part of Lemma 1.4 — **gap**
*Location:* p. 32–33.

*Problem:* Ĩ_n integrates one variable over (−ε_n, δ), down to −M√(log n), where Lemma 1.4 is false (A5).
Using the true size ∫₀^∞te^{−2(x+t)²}dt ~ √(π/2)|x| in the paper's Cauchy–Schwarz argument only yields
|K̂| ≲ √n|S|(I(a)I(b))^{1/2}, where I(x) := ∫₀^∞te^{−2(x+t)²}dt. Integrating over (−ε_n,δ) costs
O(ε_n²) = O(M² log n), hence Ĩ_n = O(M²√(n log n)), which is not o(√n). So the proof of Lemma 6.3, and
therefore of Thm 1.2, has a gap.

*The conclusion is true for Ginibre.* There, |K_n| = (bulk term n e^{−n|z−w|²/2}) + (edge term
≈ √(2π)√n|S|e^{−(Re ξ)²−(Re η)²}), with the errors seen in A5.
- For d ≥ √(log n/n) the bulk term contributes O(1/√(n log n)) to Ĩ_n.
- The edge term contributes O(√(n/log n)).

A general proof needs a near-edge bound with a bulk term, as in A5(b), or Lemma 1.4 for Re η ≥ −C plus
an off-diagonal Gaussian decay estimate for z inside the droplet.

*Simplification:* The "rescaling (ξ,η) → √n(ξ,η) followed by Laplace's method" is unnecessary. Once
|K|² ≲ n|S|²e^{−2a²−2b²}, integrate e^{−2a²}e^{−2b²} directly, and use
|φ(z)\overline{φ(w)} − 1| ≥ |Im(φ(z)\overline{φ(w)})| ≳ d(z₀,w₀).

### F5. (30) is not uniform when ξ+η ≪ 0 — **gap** (minor)
*Location:* p. 31.

*Printed:* "∫_{θ₀}^∞ e^{−θ²}|erfc((ξ+η+iθ)/√2)|² dθ = ∫ O(e^{−(ξ+η)²}/((ξ+η)²+θ²))dθ", "uniform for
ξ, η = O(√log n)".

*Problem:* For Re w < 0, erfc(w) = 2 − erfc(−w) ≈ 2, and the asymptotics GR 8.357 only hold for
|arg w| < 3π/4. So the integrand is ≈ 4e^{−θ²} for θ₀ ≤ θ < |ξ+η|. Numerically (`ident3.py`), at
s = −6: θ₀ = 2 gives tail = 1.66e−2 against the claimed 1.16e−16; θ₀ = 4 gives 5.47e−8 against 5.8e−17.

*Correction:* The tail is ≤ C e^{−s²}/θ₀ + C e^{−θ₀²}, by |erfc(w)| ≤ 2·1_{Re w<0} + C|e^{−w²}|/|w|.
After multiplying by e^{−(ξ−η)²} and integrating over ξ < δ < η, the extra term is O(n^{−c}), so
Lemma 6.2's O(1/√log n) survives.

### F6. Integration limits in the first line of (31) — **slip**
*Location:* p. 31.

*Printed:* (4/π)∫e^{−θ²}∫_{−∞}^{∞}∫_{−∞}^{∞} e^{−(x−w)²}e^{−(y−w̄)²}dxdy dθ.

*Problem:* Over full lines the inner integral is π, a constant. The x- and y-integrals must run over
(−∞,0]. Equivalently, erfc(w) = (2/√π)∫₀^∞e^{−(x+w)²}dx. The next lines (∫_{|x₋|}^∞ dx₊, the Heaviside
function with H(0) = ½) are the half-line version and are correct.

*(31) checked numerically* (`ident3.py`, stable evaluation e^{−θ²}|erfc|² = e^{−s²}|w(iw)|²):

| s | integral | 2√π erfc(s) |
|---|---|---|
| −2 | 7.073233264861 | 7.073233264861 |
| −0.7 | 5.947650374142 | 5.947650374142 |
| 0 | 3.544907701811 | 3.544907701811 |
| 0.9 | 0.719941641957 | 0.719941641957 |
| 2.5 | 0.001442607341 | 0.001442607341 |

### F7. Missing factor in the "Hence" display — **slip**
*Location:* p. 32.

*Problem:* The left-hand side of the "Hence" display lacks the factor e^{−(ξ−η)²}. The right-hand side
2√π∫∫e^{−(ξ−η)²}erfc(ξ+η) is right.

### F8. Proof of Theorem 1.2 — **slips**, plus a reliance on external estimates
*Location:* p. 33.

*Slips:*
- "(1/√n)Var N = (1/π²)I_n(δ,Q) + O(1/√log n)" should be (1/(π²√n))I_n.
- The final display omits the boundary-integral factor: ∫√ΔQ dω in the paper's version, ∫√ΔQ dℋ¹
  after A1.

*With all corrections:*
(1/√n)Var N_{A_n(√2δ)} = (1/(4π²)) J(δ)∫√ΔQ dℋ¹ + o(1)
= (1/(4π²))(π/√2)·(4/√(2π)) f(√2δ) ∫√ΔQ dℋ¹ + o(1)
= (f(√2δ)/(2π√π)) ∫√ΔQ dℋ¹ + o(1).
- The constant assembly and the δ ↦ √2δ rescaling are correct: A_n(√2δ) has normal offset δ/√(nΔQ),
  which matches ξ < δ.

*Reliance on external estimates:*
- The reduction "Var ≈ π⁻²I_n" discards pairs with z or w at distance ≥ ε_n/√n from ∂S_Q.
- (17) alone gives only e^{−ε√n|z−w|} ≥ e^{−εM√(log n)} there, which is not polynomially small.
- The paper relies on [9, Prop. 3.6] and [5] for Gaussian-type decay near the edge. This could not be
  checked here.

### F9. Lemma 6.2 needs only monotone convergence — **simplification**
The integrand of Lemma 6.2 is non-negative and the domains increase. So the limit equals J(δ) by
monotone convergence, uniformly in z₀ by domination by J(δ). (30) is only needed for the rate
O(1/√log n), which Thm 1.2 does not state. (31) and the t-derivative are still needed to evaluate J(δ)
in closed form.

---

## G. Checked and correct

These items were verified by explicit computation; the formalization may rely on them.

1. (8) and (9): the variance formula for a projection-kernel DPP, including the factor ½, with
   ∫|K(z,w)|²dA(w) = K(z,z).
2. (14)–(16) on K. The normalization B₀(w,w̄) = ΔQ(w), with dA = dxdy/π. The Berezin measure is a
   probability measure, and nΔQ e^{−nΔQ|h|²}dA(h) has mass 1. The first line of (21).
3. Lemma 5.2:
   - the symmetry trick gives the factor 2;
   - √nδ_n = δ log n;
   - ∫e^{−½n(Q−Q̌)}dA < ∞ for large n by (2);
   - the choice δ > 3/(2ε) makes (1/√n)·n^{2−εδ} → 0;
   - "uniformly for n = 1,2,…" is harmless, using the trivial bound 2Cn‖f‖ for small n.
   It implicitly uses K_n(w,w) ≥ cn on K, from (16).
4. Lemma 5.4: the pointwise limit √ΔQ|∇f·e_θ||z|e^{−|z|²}; ∫₀^{2π}|v·e_θ|dθ = 4|v|; and the
   second-to-last expression.
5. Theorem 1.1's constant 1/(2π√π), confirmed by Ginibre exact numerics: B(0,½) gives 0.28209472 at
   n = 10⁶ against 0.28209479. The Akemann–Byun–Ebke and Lin/Levi–Marzo–Ortega-Cerdà formulas on p. 4 are
   consistent with it.
6. f(−∞) = 1 and f(0) = ½ (mpmath: 1.0 and 0.5). The Ginibre microscopic formula f(δ)/√π of [41] (p. 6),
   confirmed numerically (A1).
7. The erfc argument in the closed form (p. 17), and −½√nα = Im ξ − Im η at z₀ = w₀ (Ginibre).
8. n⃗(z₀) = φ(z₀)\overline{φ′(z₀)}/|φ′(z₀)| and n⃗(z₀)\overline{(w₀−z₀)} = L/|φ′(z₀)| + O(log n/n). The
   Szegő kernel formula on p. 9.
9. The Hedenmalm–Wennman normalization in (25): checked against Ginibre via Stirling,
   p_j = √(n^{j+1}/j!) zʲ.
10. The closed form ∫₀^∞te^{−2(x+t)²}dt = ¼e^{−2x²} − (√π/(2√2))x erfc(√2x) (p. 21).
11. (31) (table in F6) and the t-derivative identity: d/dt[2√π∫∫e^{−(ξ+η)²}erfc(ξ−η+2t)] =
    −π erfc(√2t)erfc(−√2t), giving −2.2231276331 against −2.2231276331 at t = 0.37.
12. Lemma 6.2's final value J(δ) = (π/√2)∫_{√2δ}^∞ erfc(t)erfc(−t)dt:

    | δ | via (31) | formula |
    |---|---|---|
    | −1 | 3.49219931015 | 3.49219931015 |
    | 0 | 1.77245385091 | 1.77245385091 |
    | 0.6 | 0.330506822599 | 0.330506822599 |

    A direct triple integral without (31) gives 0.8970877943 at δ = 0.3, equal to the formula.
13. The change of variables (ξ,η) → (δ−u, δ+v) on p. 32. The final constant f(√2δ)/(2π√π) of Thm 1.2,
    computed in F8.
14. Lemma 6.3's angular integral, with the threshold √(log n/n).

---

## H. Verdicts on the coordinator's preliminary notebook items

| # | Notebook item | Verdict |
|---|---|---|
| 1 | Sec 5 constant 1/(π√π); Thm 1.1 right by cancellation | **confirmed** (E1); Lemma 5.6's slip is "2/π" in place of 4/π |
| 2 | definition of [f]^ω_BV; dA versus Lebesgue; justification of (23) | **confirmed** (C1, C2); counterexample computed; the fω route also fails |
| 3 | Prop 5.1 lacks the support hypothesis | **confirmed** (E2), with counterexamples |
| 4 | liminf versus limsup; [f] = ∞ not covered | **confirmed** (E3, E4); liminf is available because Lemma 5.9 holds for each n |
| 5 | sign error in Lemma 1.3 | **confirmed, extended** (A3): there is also a missing cross term for complex ξ, η, and a relative-error problem near erfc zeros (A4) |
| 6 | (26)/(27) constants | **confirmed** (D1, D3); the location is the display on p. 17 (unnumbered) and (27) |
| 7 | Lemma 1.4 false for Re ξ ≪ 0 | **confirmed** (A5); the consequence for Lemma 6.3 is a genuine proof gap (F4) |
| 8 | harmonic measure versus arc length | **confirmed: error** (A1, F1, F2), by an exact scaling counterexample and elliptic Ginibre numerics |
| 9 | Lemma 4.2 | **confirmed, restated for the PDF** (D4): the PDF has no endpoint term at all; Q(z₀) → ΔQ(z₀) is a TeX-only slip |
| 10 | thresholds; dℋ¹(w₀) twice | **confirmed** (F3, F1) |
| 11 | DCT majorant; c_Q undefined | **confirmed** (E6) |
| 12 | Lemma 5.2 "uniformly for n" | **modified**: harmless, not an error |
| 13 | (21) as a refinement of AHM (7.5) | **confirmed and strengthened**: (21) is actually false as written (B2) |
| 14 | Cor 5.8 hypotheses | **confirmed**; the O(1) also depends on the perimeter (E9) |
| 15 | Lemma 6.2 by monotone convergence | **confirmed, modified** (F9): (30) is only for the rate; (31) is still needed for the value |
| 16 | typos | **confirmed** for Suhb, sup{Q(z)}, Herglotz, ΔQ(w−1/√n), o(n), the missing 1/√n, and O(√n) in (27). "equilibirum" is in the TeX only. |

New findings not in the notebook:
- A2: normalization of the harmonic measure;
- A4: relative error near erfc zeros;
- A7: "Bernoulli numbers of the second kind";
- B1: (18) on K only;
- B2: (21) is false;
- C1: the (23) justification via fω fails;
- C3: Federer's theorem is needed;
- D2: |K̂_n| ≠ |K_n| and A₀′(z₀) ≠ 0;
- D5: wrong error orders in the proof of Lemma 1.3;
- D7: summation by parts;
- E5: Lemma 5.3 uniformity and the dangling reference;
- E9(3): a meaningless sentence;
- E10(2): scale of the 𝒦_n expansion;
- F2: Lemma 6.1 is |φ′|-inconsistent even internally;
- F4: the Cauchy–Schwarz fix is insufficient;
- F5–F7;
- A1(1): the scaling counterexample Q=|z|²/R².

---

## Summary table

| # | Location (PDF page) | Severity | One-line content |
|---|---|---|---|
| A1 | p. 7 Thm 1.2; p. 1 abstract; p. 7–8 remarks | error | the harmonic measure must be arc length dℋ¹ (counterexample Q=\|z\|²/R²; elliptic Ginibre numerics) |
| A2 | p. 6–7 | slip | the harmonic measure is (2π)⁻¹\|φ′\|dℋ¹; the Dirichlet remark is off by 2π |
| A3 | p. 8 (13) | error | the exponent is −½\|ξ−η+√(nΔQ)L/\|φ′\|\|²: wrong sign, missing cross term |
| A4 | p. 8 (13), p. 18 (27) | gap | a multiplicative error is impossible near zeros of erfc; use an additive error |
| A5 | p. 9 Lemma 1.4; p. 21 | error | false for Re ξ ≪ 0 (Ginibre); ∫t e^{−2(x+t)²} ≠ O(e^{−2x²}) for x → −∞ |
| A6 | p. 5 | slip | "limit exists iff Caccioppoli" should be "is finite iff" |
| A7 | p. 8–9 | slip | B_k are Cauchy numbers of the first kind under the printed factorial |
| B1 | p. 12 (18) | gap | (18) does not follow from (17) off K; only needed on K |
| B2 | p. 12 (21) | error | a missing O(\|z−w\|) relative term (numerics); harmless downstream |
| C1 | p. 13 | error | the printed [f]^ω_BV equals [fω]_BV; use sup{∫f div ψ : \|ψ\| ≤ ω}; the fω justification fails |
| C2 | p. 12–13 | slip | dA versus dx dy: (24) and §5 need dx dy (factor π) |
| C3 | p. 13 (24) | gap | infinite perimeter needs Federer's theorem |
| D1 | p. 17 | error | the closed form is e^{−(a−b)²/2−iβ(a+b)/2−β²/8}erfc(…) |
| D2 | p. 14–18 | gap | K̂_n with the 𝒬-weight has \|K̂_n\| ≠ \|K_n\|; A₀′(z₀) ≠ 0; spurious 1/n; inferred \|e^{n(A₀+Ā₀)}\| is an artefact |
| D3 | p. 18 (27) | error | the correct form has ½, e^{−½(Re ξ−Re η)²−nα²/8}, and ξ,η = O(√log n) |
| D4 | p. 17 Lemma 4.2 | error | the PDF drops the Euler–Maclaurin endpoint term (false E–M bound); "ξ,η ∈ ℂ" too strong |
| D5 | p. 19 | slip | O(√(log n/n)) should be O(log n/n) in the expansion of w₀−z₀ |
| D6 | p. 14–15 | slip | Herglotz 1/2π and dℋ¹(ζ); sup{q(z)}; Subh |
| D7 | p. 19–20 | slip | summation-by-parts signs and indices; a_j indices |
| D8 | p. 20 | gap | the Lemma 1.4 error term lacks Gaussian factors |
| E1 | p. 21–29 | error | Prop 5.1 and Lemmas 5.4–5.7 have 1/(π√π); the proof of Thm 1.1 omits the ½ of (9); the errors cancel |
| E2 | p. 21 Prop 5.1 | error | needs supp f ⊂ K ⋐ S̊_Q (counterexamples) |
| E3 | p. 21, p. 5 | gap | [f] = ∞ / infinite perimeter not proved (fix via BBM/Dávila) |
| E4 | p. 29 | gap | the lower bound is written with limsup, so existence of the limit is not shown; 1/√n missing |
| E5 | p. 22–23 Lemma 5.3 | gap | the uniform (1+O(1/√n)) is unproved; dangling reference |
| E6 | p. 24 Lemma 5.4 | gap + simplification | the majorant depends on n; c_Q undefined; use ‖∇f‖_∞ |
| E7 | p. 25–26 Lemma 5.6 | slip | ΔQ(w−zt/√n); 4/π |
| E8 | p. 26 Lemma 5.7 | slip | supports of f_j; a.e. subsequence; BV(ℂ,√ΔQ) undefined |
| E9 | p. 27 Cor 5.8 | gap/slip | needs A ⊂ K; O(1) depends on the perimeter; "(10) uniformly" is meaningless |
| E10 | p. 27–28 Lemma 5.9 | slip | o(√n); scale of 𝒦_n; Δ(w); Lemma 5.3 applied to non-smooth f |
| F1 | p. 29–30 | error | the Jacobian has no \|φ′\| factor; √(2nΔQ) versus √(nΔQ); dℋ¹(w₀) twice |
| F2 | p. 30–31 Lemma 6.1 | error | inconsistent even with its own I_n (gives \|φ′\|²); the corrected result has arc length |
| F3 | p. 30, 32, 33 | gap | the band √(log n/n) < d < log n/√n is uncovered |
| F4 | p. 32–33 Lemma 6.3 | gap | uses Lemma 1.4 where it fails; the conclusion holds for Ginibre but the proof does not |
| F5 | p. 31 (30) | gap | not uniform when ξ+η ≪ 0; harmless after the e^{−(ξ−η)²} factor |
| F6 | p. 31 (31) | slip | integration limits in the first line; (31) itself is correct |
| F7 | p. 32 | slip | e^{−(ξ−η)²} missing on the left-hand side |
| F8 | p. 33 | slip (+ external gap) | 1/√n and the boundary integral missing; the constant assembly is correct |
| F9 | p. 31–32 | simplification | Lemma 6.2 follows by monotone convergence |
