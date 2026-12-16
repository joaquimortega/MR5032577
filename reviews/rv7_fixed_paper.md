# rv7 — Referee report on the corrected version of MR5032577

J. Marzo, L. Molag, J. Ortega-Cerdà, *Universality for fluctuations of counting statistics of random
normal matrices*, J. London Math. Soc. (2) 113 (2026) e70462, corrected version
`fixed/counting_statistics_fixed.pdf` and its red-marked diff `fixed/counting_statistics_fixed_red.pdf`.

**Version reviewed.** The files were regenerated twice while I was reviewing. Changes 139–147 were
appended and the Corollary 5.8 paragraph was reworded. Changes 1–138 are unchanged: the appended
block accounts for the whole size difference of `make_fixed.py`. This report refers to the final
build, 2026-12-16 22:08:

- `make_fixed.py` md5 `e96090aa…`
- `counting_statistics_fixed.tex` md5 `c7bd8c55…`
- `CHANGES.md` with 147 changes
- corrected PDF: 36 pages; red PDF: 38 pages

Page numbers ("p.") refer to the corrected PDF. "Change k" refers to the numbered list in
`CHANGES.md`.

## Verdict

**Accept after minor revision.** I found no mathematical error in the corrections. All E and G
entries of the NOTEBOOK (N-01 … N-28, including the additions from rv3–rv5) are addressed. Where an
item is left open (N-14 S, N-15(d), N-21 heuristic structure, N-23 external near-edge input),
`CHANGES.md` says so and gives a reason. I recomputed every substantial new argument by hand. Where a
number could be computed, I also checked it numerically, including an independent recomputation of
the arc-length constant of Theorem 1.2 for the elliptic Ginibre ensemble, which reproduces the
NOTEBOOK table digit for digit.

The red version is exactly the corrected version plus markup. I checked this mechanically: stripping
the markup from `counting_statistics_fixed_red.tex` gives `counting_statistics_fixed.tex`, up to
whitespace. One limitation: inside formulas the deleted text is not shown (finding 6).

The findings below are all minor: one reversed region, one punctuation slip, one definition that
needs its domain stated, one undefined symbol, one cross-reference to something that is not stated,
a presentational limitation of the red version, and a missing citation of the reproducing property.

## Findings

### 1. Lemma 6.3: the integration region is reversed (minor)

- **Where:** p. 32, proof of Lemma 6.3, "First, …"; change 132. The same wording appears in
  `CHANGES.md` (entry 132 and the paragraph after the list).
- **Problem:** the text proves boundedness of the integral of `(e^{-q(0)}+∫_0^∞ t e^{-q(t)}dt)^2`
  over `ξ<δ<η`, using "`η>δ` gives `t_0≲1+|u|`". But the domain of `Ĩ_n` is `η<δ<ξ`:
  - In `∫_{-ε_n}^δ ∫_δ^{ε_n} … dξ dη` the inner integral is in `ξ`, so `ξ∈(δ,ε_n)`. This is the
    point `z∈A^c` of `∫_A∫_{A^c}|𝒦_n(z,w)|^2 dA(z)dA(w)` (the variance formula (9), with the inner
    integral over `z∈A^c`).
  - NOTEBOOK N-14 also says "`η < δ < ξ`".
  - The integrands of Lemmas 6.1 and 6.2 are symmetric in `ξ ↔ η`, so nothing else in Section 6
    depends on the orientation. Only the new text of Lemma 6.3 (and `CHANGES.md`) uses the other
    one.
- **Why the conclusion still holds:** the claim is symmetric under `(ξ,γ(z_0)) ↔ (η,γ(w_0))`, and
  it is uniform in `z_0,w_0`. Numerically both regions give finite integrals: for
  `γ=(0.2,1.0)`, `δ=-2`, the values are 1508.6 and 0.0078, stable as the box grows from 20 to 30
  (`check5.py`, `check5b.py`).
- **Fix (exact text):**
  - Replace "over $\xi<\delta<\eta$ is bounded" by "over $\eta<\delta<\xi$ (the domain of
    $\tilde I_n(\delta,Q)$) is bounded".
  - Replace "and $\eta>\delta$ gives $t_0\lesssim1+|u|$" by "and $\xi>\delta$ gives
    $t_0=-\frac{\xi}{\gamma(z_0)}+\frac{\gamma(w_0)u}{\gamma(z_0)\sqrt\Gamma}\lesssim1+|u|$".
  - Replace "ξ < δ < η" by "η < δ < ξ" in `CHANGES.md` (entry 132 and the added paragraph).

### 2. Section 3, (24): a sentence starts in lower case after the display (minor)

- **Where:** p. 13, after (24); change 37.
- **Problem:** the display (24) keeps its final period from the print. The inserted text then
  continues "for every Borel set $A\Subset U$, …" in lower case.
- **Fix:** replace "for every Borel set $A\Subset U$, where $\omega$ is positive and continuous on
  the open set $U$." by "Formula \eqref{eq:BV1AdHA} holds for every Borel set $A\Subset U$ of finite
  perimeter, where $\omega$ is positive and continuous on the open set $U$." The next sentence, "If
  $A$ does not have finite perimeter, both sides …", stays as it is.

### 3. Section 3: the weighted variation needs its domain stated (minor)

- **Where:** p. 13, definition of $[f]^\omega_{BV}$; change 33.
- **Problem:** the new definition takes the supremum over $\psi\in C_c^\infty(\mathbb C,\mathbb R^2)$
  with $|\psi|\le\omega$ on all of $\mathbb C$. This requires $\omega\ge0$ on all of $\mathbb C$.
  In Section 5, $\omega=\sqrt{\Delta Q}$, and the hypotheses of Theorem 1.1 give only $\Delta Q>0$
  on $S_Q$. Where $\Delta Q<0$, $\sqrt{\Delta Q}$ is undefined, and the constraint would make the
  admissible set empty. The printed definition, with $\omega$ inside the integral, used $\omega$
  only on $\operatorname{supp}f$. The new text after (24) already works with an open set $U$.
- **Fix:**
  - In the definition, replace "$\psi\in C_c^\infty(\mathbb C,\mathbb R^2)\text{ with }|\psi|\leq
    \omega$" by "$\psi\in C_c^\infty(U,\mathbb R^2)\text{ with }|\psi|\leq \omega$".
  - Add at the start of the sentence "Here $[f]^\omega_{BV}=\int\omega\,d|Df|$, …": "Here $\omega$
    is positive and continuous on an open set $U$ containing the support of $f$ (only the values of
    $\omega$ near the support of $f$ matter; in Section~\ref{sec:proofMain}, $\omega=\sqrt{\Delta Q}$
    and $U=\mathring S_Q$), and".
  - Nothing else changes. The mollification proof of (23) and (24) for $A\Subset U$ go through
    verbatim.

### 4. Proof of Proposition 5.1, case $[f]=\infty$: `f*φ_j` is not defined (minor)

- **Where:** pp. 28–29; change 108.
- **Problem:** the paragraph writes $g=f*\varphi_j$. In Section 5 the regularization is
  $f_j=\int f(\cdot-u)\varphi_j(u)\,dA(u)$, with $\int\varphi_j\,dA=1$ (change 144). Section 3 writes
  $f*\rho_j$ with a standard mollifier, i.e. a $dx\,dy$-convolution. If "$*$" is read that way,
  $f*\varphi_j=\pi f_j$, and the inequality
  $\int|g(w+h)-g(w)|\,dA\le\int|f(w+h)-f(w)|\,dA$ is off by a factor $\pi$. This does not affect the
  conclusion $\to\infty$.
- **Fix:**
  - Write $f_j$ for $f*\varphi_j$ throughout the paragraph.
  - Replace "for $g=f*\varphi_j$" by "for $g=f_j$ (the regularization defined before
    Lemma~\ref{lem:ineq_regul}, an average of translates of $f$)".
  - Replace "$F_n(f)\geq F_n(f*\varphi_j)$" by "$F_n(f)\geq F_n(f_j)$".
  - Make the same replacement in the limit $c_R\int|\nabla f_j|\,dA$ and in "As $f_j\to f$ in
    $L^1$ … $\int|\nabla f_j|\,dA\to\infty$".

### 5. Lemma 1.4: the analytic continuation is used but not stated (minor)

- **Where:** p. 9, statement of Lemma 1.4. Referred to on p. 33 ("here $\phi$ is continued
  analytically across $\partial S_Q$, as in Lemma 1.4"). Changes 20–22 and 132.
- **Problem:** the corrected text uses Lemma 1.4 at interior points: the remark "Inside the droplet
  the integral is needed …", and Lemma 6.3 with $\eta<\delta$. There $\phi$ and $\mathcal S$ are
  defined only by analytic continuation. Lemma 1.4 does not say this, so the reference "as in
  Lemma 1.4" points to nothing.
- **Fix:** in Lemma 1.4, after "and $\mathcal S$ is the Szeg\H{o} kernel associated with $\partial
  S_Q$", insert "(for points inside $S_Q$, $\phi$ and $\mathcal S$ are continued analytically across
  the analytic curve $\partial S_Q$)".

### 6. Red version: deletions inside formulas are invisible (minor, presentation; item (3) of the brief)

- **Where:** the whole red PDF. 71 `math`/`mathlines` calls in `make_fixed.py`.
- **Problem:** for changes inside formulas, the red version shows only the new formula, in red. The
  printed formula is not shown. Examples that an author will want to see:
  - the factor $(\frac12+\mathcal O(\cdot))$ and the wrong-sign exponent of Lemma 1.3;
  - $|\phi'(z_0)||\phi'(w_0)|$ in $I_n$ and $|\phi'(z_0)|$ in Lemma 6.1;
  - every $\frac1{2\pi\sqrt\pi}$ of Section 5;
  - $+n\alpha^2/8$ in (27);
  - $H(x_-)$ in (31).

  So "struck-out red = deleted" holds only outside formulas. The design is deliberate and stated in
  `make_fixed.py`, but it is not stated in the PDF.
- **Fix (minimal):** append to the red version's first-page note: "In this red-marked version,
  inserted text is red and deleted text is struck out in red; inside formulas only the corrected
  formula is shown (in red), and the printed formula is the one of the journal version."
- **Better:** after each changed display, add a small "[Printed: …]" line, as is already done for
  `[Deleted: …]` blocks.

### 7. Introduction, law of large numbers: the inequality also uses the reproducing property (minor)

- **Where:** p. 3; change 5.
- **Problem:** "$\operatorname{Var}N_A^{(n)}\le\int_A\mathcal K_n(z,z)\,dA(z)$" follows from (9)
  together with $\int|\mathcal K_n(z,w)|^2dA(w)=\mathcal K_n(z,z)$. That identity is only stated in
  Section 2 (change 26).
- **Fix:** replace "by \eqref{eq:numberVarCorKerIntA} below" by "by \eqref{eq:numberVarCorKerIntA}
  and the reproducing property of the kernel (Section~\ref{sec:kernels})".

### Optional (not required by the NOTEBOOK)

- **p. 18, proof of Lemma 1.3:** "since we just proved 27" uses `\ref` instead of `\eqref`. The slip
  is in the print and sits next to change 59. Fix: replace `\ref{eq:eqLimitAlpha}` by
  `\eqref{eq:eqLimitAlpha}`.
- **New overfull lines (cosmetic):**
  - summation-by-parts display, p. 19: 7.7 pt;
  - first paragraph of the proof of Lemma 6.1: 8 pt;
  - remark on the weights, Section 4: 6.5 pt.

  The Lemma 5.7 display (26.6 pt) was already overfull in the base build (29.8 pt).

## Entries confirmed correct

"(num.)" means also checked numerically. Scripts are in
`/tmp/claude-1000/s/569030443773/scratchpad/rv7/`.

### Section 6 (N-08, N-10, N-18, N-23, N-28)

- **Arc length (changes 110–115, 136–137).**
  - The Jacobian of $(s,\xi)\mapsto z_0+\vec n\xi/\sqrt{n\Delta Q}$ is
    $\frac{1}{\sqrt{n\Delta Q}}\bigl(1+\kappa\xi/\sqrt{n\Delta Q}\bigr)$; the sign convention is
    correct, $\kappa>0$ where convex.
  - The integrand of $I_n$ is $n\sqrt{\Delta Q(z_0)\Delta Q(w_0)}(b+e)^2$.
  - With $d\mathcal H^1=|\phi'|^{-1}dt$ and $ds=|\phi'(z_0)|\,d\theta/\sqrt{n\Delta Q(z_0)}$, one
    gets $\sqrt n\,\frac{\sqrt{\Delta Q}}{|\phi'|}(b+e)^2\,d\theta\,dt$.
  - $d\le\sqrt{\log n/n}\iff|\theta|\le\theta_n$.
  - Cauchy–Schwarz with domain volume $\mathcal O(\log^{3/2}n)$ gives
    $\mathcal O(\log^{15/4}n/\sqrt n)\subset\mathcal O(\log^4n/\sqrt n)$.
  - Converting back to $z_0$ gives $\frac14\int\sqrt{\Delta Q}\,d\mathcal H^1$.
  - Final constant: $\frac1{4\pi^2}\frac\pi{\sqrt2}\int_{\sqrt2\delta}^\infty
    \operatorname{erfc}(t)\operatorname{erfc}(-t)\,dt=\frac{f(\sqrt2\delta)}{2\pi\sqrt\pi}$ (num., 3
    values of $\delta$). For Ginibre ($\int=2\pi$) this gives $f(\delta)/\sqrt\pi$, the result of
    Lacroix-A-Chez-Toine–Majumdar–Schehr.
  - **Independent recomputation:** elliptic Ginibre, $\tau=0.5$, $\delta=0$, exact
    $\operatorname{Tr}(G-G^2)$. I get $\operatorname{Var}/\sqrt n=0.34176$ ($n=50$) and $0.34333$
    ($n=100$), against the arc-length limit $0.34643$ and the printed (harmonic-measure) value
    $0.32574$. For $\tau\approx0$: $0.27799$, $0.27926$, limit $0.28209$. Identical to the NOTEBOOK
    N-08 table (`check4.py`).
- **The $\delta\to-\infty$ remark (change 12).** $f(-\infty)=1$, $f(0)=\frac12$, and
  $\int_{\mathbb R}\operatorname{erfc}(t)\operatorname{erfc}(-t)\,dt=2\sqrt2/\sqrt\pi$ (num.). The
  limit is the right-hand side of (10) for $A=S_Q$. The interpolation statement is correct.
- **Lemma 6.2.**
  - $\iint_{\xi>\delta>\eta}e^{-(\xi-\eta)^2}\,2\sqrt\pi\operatorname{erfc}(\xi+\eta)
    =\frac\pi{\sqrt2}\int_{\sqrt2\delta}^\infty\operatorname{erfc}(t)\operatorname{erfc}(-t)\,dt$
    (num.: $3.49220$, $1.77245$, $0.47803$ on both sides).
  - The $t$-derivative identity is correct.
- **(30) (changes 116–119).**
  - $|\operatorname{erfc}(w)|\le2\cdot\mathfrak 1_{\Re w<0}+2|e^{-w^2}|/(1+|w|)$: the maximal ratio
    on $[-6,6]^2$ is $1.000$ (num.).
  - The tail is $\le C(e^{-s^2}+e^{-T^2})/T$ with $C<2$ for $s\in[-6,2]$, $T\in[1,6]$. The printed
    bound fails: for $s=-6$, $T=3$ the true tail is $7.8\cdot10^{-5}$, the printed bound
    $7.7\cdot10^{-17}$ (num.).
  - The $n^{-c}$ term is negligible after integration over $|\xi|,|\eta|\le\epsilon_n$.
- **(31) (changes 120–124).**
  - Line 1: the half-line representation, with conjugate pairing.
  - Line 2: $X^2+Y^2=(x_++s)^2+x_-^2$, cross term $2i\theta x_-$.
  - Line 3: factor $2/\sqrt\pi$.
  - Fourier inversion at the continuity point $x_-=0$. The $\theta$-integral is absolutely
    convergent ($\hat g=\mathcal O(\theta^{-2})$, since $g$ has a kink).
  - The value $2\sqrt\pi\operatorname{erfc}(s)$ is confirmed (num., 5 values of $s$; the
    $\operatorname{erfc}(-s)$ alternative is excluded).
- **Lemma 6.3 (changes 127–132).** Apart from finding 1:
  - completing the square: $\Gamma$, $t_0$, $u$ (Lagrange identity);
  - the bound $(1+(t_0)_+)e^{-u^2-\Gamma(t_0)_-^2}$ (num.: ratio $\le1.33$);
  - the Jacobian $1/\sqrt\Gamma$;
  - $\phi'\vec n/\phi=|\phi'|$;
  - $|re^{i\tau}-1|\gtrsim|\tau|$;
  - $\int_{r\le|\theta|\le\pi}|e^{i\theta}-1|^{-2}d\theta=\cot(r/2)$ (num.);
  - the thresholds are now complementary ($\le$ / $\ge\sqrt{\log n/n}$).

### Sections 1 and 4 (N-05, N-06, N-07, N-09, N-17, N-21)

- **Lemma 1.3 (changes 15–17, 59).**
  - With $L$ purely imaginary,
    $-\frac12(\Re\xi-\Re\eta)^2-\frac{n\alpha^2}8=-\frac12|\xi-\eta+\sqrt{n\Delta Q}L/|\phi'||^2$.
  - The erfc argument equals $(\xi+\bar\eta)/\sqrt2+\sqrt{n\Delta Q}L/(\sqrt2|\phi'|)$.
  - The derivative bound $\mathcal O(\sqrt{\log n})$ justifies the Taylor step for an additive error
    ($e^{-\beta^2/8}$ cancels the growth of $\operatorname{erfc}'$).
  - Ginibre (num.): $\sqrt n\cdot$error $\approx$ constant ($-0.126,\dots,0.053$) for
    $n=400,4000,40000$. This includes complex $\xi,\eta$, $z_0\ne w_0$, and the zero of erfc at
    $\xi+\eta=-1.916$, $\theta=2.816$, where the formula is $0$ and $|\mathcal K_n|/n=0.021/\sqrt n$.
    So the error is additive.
  - Elliptic Ginibre $\tau=0.5$ with $|\phi'(z_0)|\in\{2,0.667,0.894,1.535\}$ (num., extended
    precision): error $\le0.15/\sqrt n$ at $n=400,1600$. This confirms the $|\phi'|$ scaling.
  - The printed exponent gives $14.4$ against the true $0.265$ (Ginibre, $c=2$).
- **Closed form and (27) (changes 48–54).**
  - Completing the square gives $-\frac{(a-b)^2}2-\frac{i\beta(a+b)}2-\frac{\beta^2}8$ and
    $\operatorname{erfc}(\sqrt2c)$ along the horizontal ray (num.: error $10^{-17}$; printed form off
    by $0.03$–$0.27$).
  - The factor $\frac12=\frac{\sqrt2}{\sqrt\pi}\cdot\frac{\sqrt\pi}{2\sqrt2}$ is correct.
  - The moduli of the terms have bounded sum ($\le\sqrt{\pi/2}$), so the relative errors become
    additive.
- **Lemma 4.2 (changes 45–47).**
  - The composite trapezoid identity, including the endpoint term
    $-\gamma_0f_n(0)/(2\sqrt n)=-\frac{|\phi'|}{4\sqrt{n\Delta Q}}e^{-(\Re\xi)^2-(\Re\eta)^2}$.
  - Error $\frac{m_n/\sqrt n}{12n}\sup|f_n''|$.
  - One-sided tail: $\Re\xi+\gamma_0t\ge\frac{\gamma_0}2\log n-\frac{\gamma_0}{\sqrt n}$.
  - Num.: with the endpoint term the residual is $10^{-16}$–$4\cdot10^{-6}$. Without it, it is
    $2.5\cdot10^{-3}$ at $\xi=\eta=0$, $n=10^4$. Outside the hypothesis ($\Re\xi=-1.5<-1.38$) the
    residual is not small, as expected.
- **Lemma 1.4 (changes 20–22, 60–63).**
  - Summation by parts: signs and indices.
  - $a_j$ with $\phi_{j/n}$ and the $\frac12$.
  - Each term's modulus is $\approx e^{-q(j/\sqrt n)}$, so no Cauchy–Schwarz is needed.
  - The Riemann sum is $\lesssim e^{-q(0)}+\int te^{-q}$; the boundary terms are dominated.
  - The remark: if $\gamma(z_0)\Re\xi+\gamma(w_0)\Re\eta\ge0$ then $\int te^{-q}\le
    e^{-q(0)}/(2\Gamma)$; the Ginibre example gives $\mathcal O(n^{-15/2})$.
  - Num., Ginibre: maximal ratio LHS/RHS $68\to18.6\to7.1$ ($n=400,3200,25600$), including deep
    inside and $z_0\ne w_0$.
  - Num., elliptic Ginibre $\tau=0.5$, where $\gamma(z_0)\ne\gamma(w_0)$ (ratio up to 3): for
    $\xi,\eta\in[-\sqrt{\log n},\sqrt{\log n}]$ the maximal ratio decreases $21\to8.6$
    ($n=100\ldots6400$) at the end of the major axis (curvature 6) and is $\approx3$ elsewhere.
    For $|\xi|,|\eta|\le2\sqrt{\log n}$ at curvature 6 the ratio is large at small $n$
    ($2\cdot10^8$ at $n=100$, $3.4\cdot10^3$ at $n=6400$, at points far outside the droplet where
    both sides are $\sim e^{-70}$). It decreases about tenfold per factor 4 in $n$. These are the
    $e^{\mathcal O(\xi^3/\sqrt n)}$ finite-$n$ effects of the edge expansion, which affect the
    printed lemma in the same way. They are consistent with the asymptotic statement, so this is
    not a finding (`check3.py`, `check7.py`, `check8.py`).
- **N-21 (changes 40, 42–44, 50).** The ratio of the weights is
  $e^{-\frac12n(Q-\mathcal Q)(z)}e^{-\frac12n\overline{(Q-\mathcal Q)(w)}}$, as stated. The front
  factor as a phase is consistent with the corrected closed form.
- **Expansion of $w_0-z_0$ (changes 55–58).** It is $\mathcal O(\log n/n)$, which gives the
  $\mathcal O(\log n/\sqrt n)$ in $\tilde\eta$. $\vec n(z_0)\overline{(w_0-z_0)}=L/|\phi'|$ is
  verified.
- **Remaining Section 1 changes.** Herglotz $1/(2\pi)$ and $d\mathcal H^1(\zeta)$; the $B_k$ as
  Cauchy numbers (with $B_k/k!=G_k$, the Gregory coefficients); erfc along the horizontal ray; the
  first zero of erfc at $-1.35481+1.99147i$.

### Sections 2 and 3 (N-02, N-12, N-19, N-20, N-24, N-25, N-26, N-27)

- **N-02 (changes 29–35).**
  - $\sup\{\int f\operatorname{div}\psi:|\psi|\le\omega\}=\int\omega\,d|Df|$.
  - The mollification proof is correct:
    $|\nabla(f*\rho_j)|\le|Df|*\rho_j$,
    $\int|\nabla f_j|\omega\le\int(\omega*\rho_j)\,d|Df|\to\int\omega\,d|Df|$, and lower
    semicontinuity as a supremum of $L^1$-continuous functionals.
  - With $dx\,dy$ there is no stray $1/\pi$ in (24) or Lemma 5.7. The domain caveat is finding 3.
- **(24) and Federer (changes 36–37).** $|D\mathfrak 1_A|=\mathcal H^1\llcorner\partial_*A$ for
  finite perimeter (De Giorgi and Federer). For infinite perimeter: the left side is $\ge
  c[\mathfrak1_A]=\infty$ (cut-off argument, $\omega\ge c$ on $\bar A$), and the right side is
  $\ge c\,\mathcal H^1(\partial_*A)=\infty$ by Federer 4.5.11. Correct. The punctuation slip is
  finding 2.
- **(21) (changes 27–28).** The relative error $\mathcal O(|z-w|)$ comes from $|B_0(w,\bar
  z)|^2$. The exchange $z\leftrightarrow w$ is justified.
- **(18) on $K$ (changes 25, 70).** Taking $w=z\in K$ in (17) gives it. No use of (18) off compacts
  of the bulk remains.
- **LLN (changes 4–5).** By Portmanteau, $\frac1n\mathbb EN_A\to\sigma_Q(A)$ for
  $\sigma_Q(\partial A)=0$. $\operatorname{Var}N_A\le\mathbb EN_A\le n$, and Chebyshev gives
  convergence in probability. The counterexample $A=B(0,2)$ is fixed by $A\cap S_Q$. The citation
  is finding 7.
- **N-24, N-26, the branch of $\log B_0$, and the reproducing property:** correct.

### Section 5 (N-01, N-03, N-04, N-11, N-13, N-15, N-22)

- **Constant (changes 65, 73–77, 81–83, 85, 89–90, 103, 106).**
  - $\frac1\pi\cdot4\cdot\frac{\sqrt\pi}4=\frac1{\sqrt\pi}$, then $dA=dx\,dy/\pi$ gives
    $\frac1{\pi\sqrt\pi}$.
  - Lemma 5.6: $\frac4\pi\Delta Q^2\int r^2e^{-\Delta Qr^2}dr=\sqrt{\Delta Q}/\sqrt\pi$.
  - With the $\frac12$ of (9), Theorem 1.1 keeps $\frac1{2\pi\sqrt\pi}$ (change 109).
- **Lemma 5.3 (changes 68–72).**
  - $|z-w|=|z|/\sqrt{n\Delta Q}$ gives $\mathcal O((|z|+|z|^3)/\sqrt n)$.
  - $Cn\cdot\|\nabla f\||z|/\sqrt n\cdot(1+|z|^3)/\sqrt n$ integrates to
    $\mathcal O(\|\nabla f\|_{L^1})$.
  - The $n^{-3}$ term contributes $\mathcal O(n^{-5/2}\log^3n)$.
- **Lemma 5.4 (change 74).** $g_n\le C\|\nabla f\|_\infty|z|e^{-|z|^2}$ is an $n$-independent
  integrable majorant. The overloaded $c_Q$ is gone.
- **Lemma 5.2 (changes 66–67):** $n_0$ and the trivial bound are correct.
- **Lemma 5.7 (changes 84–91, 139–142).** The error after division by $\sqrt n$ is
  $n^{3/2-\epsilon\delta}$, consistent with $\delta>3/(2\epsilon)$. The constant is uniform
  ($\|\nabla f_j\|\lesssim\|\nabla f_j\sqrt{\Delta Q}\|$ on $K'$).
- **Lemma 5.9 (changes 96–101, 144–146).**
  - $\mathcal K_n(u+v,u+v)-\mathcal K_n(v,v)=\mathcal O(n/j)+\mathcal O(1)$ by (16).
  - The translation estimate $\|f(\cdot+h)-f\|_{L^1}\le|h|[f]_{BV}$.
  - Lemmas 5.2–5.3 for BV $f$ via $|Df|(\mathbb C)$.
  - $\int\varphi_j\,dA=1$.
- **Corollary 5.8 (changes 92–95, 143).**
  - $\frac12\sqrt n\times$ (the fixed-$n$ last display of Lemma 5.7) gives
    $\frac{\sqrt n}{2\pi\sqrt\pi}[\mathfrak1_A]+\mathcal O([\mathfrak1_A])+\mathcal
    O(|A|n^{2-\epsilon\delta})$, and $\epsilon\delta\ge2$ makes the last term $\mathcal O(1)$.
  - $\operatorname{Var}\le\int_A\mathcal K_n(z,z)\,dA\le n<n_0$ for small $n$.
  - The uniformity over $A\subset K$ holds because the mollifiers lie in a fixed $K'$.
- **Proposition 5.1 (changes 102–108, 147).**
  - Finite case: the lower bound is now for the liminf, with the $n^{-1/2}$, and
    $[f_j]\to[f]$.
  - **$[f]=\infty$:**
    - $\mathcal K_n(w,w)B^{(w)}_n(z)\ge\frac12a_0^2n^2e^{-a_1n|z-w|^2}$ for
      $|z-w|\le R/\sqrt n$ and $n$ large: the $\mathcal O(n^{-2})$ of (21) is negligible.
    - $f(z)=f(w)=0$ for $w\notin\Omega$ ($\operatorname{dist}(w,K)\ge\frac12d_K$).
    - $F_n(f)\ge F_n(f_j)$ by Young's inequality with mass 1.
    - $\lim F_n(f_j)=c_R\int|\nabla f_j|\,dA$ by rotation invariance.
    - Lower semicontinuity gives $\to\infty$.
    - Everything is correct; the notation issue is finding 4.

### Items (2) and (3) of the brief

- **(2) Coverage.** Every E entry (N-01, 02, 03, 05, 06, 07, 08, 09, 12, 27) and every G entry
  (N-04, 10, 13, 15(a–c, e, f), 17, 18, 19, 20, 21, 22, 23, 28) has changes implementing it. This
  includes N-21's spurious $1/n$ (deleted with change 50), N-16's typo list, and the rv3–rv5
  additions (changes 139–147). Omissions are justified in `CHANGES.md`: N-14 S; N-15(d); the
  blueprint simplifications; N-25; N-16 p. 5. Every change carries a NOTEBOOK tag. I found no
  untagged or gratuitous change, and the new text follows the authors' notation and style.
- **(3) Red version.**
  - Stripping the markup from the red TeX reproduces the corrected TeX exactly, up to whitespace
    (`redcheck.py`).
  - A word-level comparison of the print with the base PDF shows only layout noise: running heads
    and hyphenation (`wdiff.py`).
  - The one limitation is finding 6.

### Residual gaps that `CHANGES.md` declares (not counted as findings)

- **Section 4 is heuristic.** It keeps the paper's structure (expansions of [36], [35], [8]); only
  its bookkeeping was repaired (N-21).
- **External input in Theorem 1.2.** The reduction of the variance to $I_n$ and $\tilde I_n$ uses
  the near-edge estimates of [9, Prop. 3.6] and [5]. A remark now states this (N-23). The decay
  needed for pairs where one point lies at depth $\epsilon_n/\sqrt n$ is Gaussian in $|z-w|$, which
  (17) does not give. The remark says so correctly.
