# Next Investigation Guide: Outer Pascal's Triangle and Singmaster's Conjecture

Actionable roadmap for follow-on mathematical research and Lean 4 formalization
starting from the verified `SingmastersConjecture` +
`SingmastersConjecture.Outer` package. See [Outer-Triangle
Investigation](outer_triangle_investigation.md) for the full proofs, audit
evidence, and citations behind every recommendation below.

## Recommended Next Tracks (Ranked by Tractability and Impact)

### Track A: Push the Unconditional Lean 4 Bound Through Zone E to Sub-Polynomial Growth (Highest-Leverage Formalization)

Our verified bound in
[StrongGlobalBound.lean](../SingmastersConjecture/Outer/StrongGlobalBound.lean)
reaches $`O(\log t \, (\log_3 t)^2 / (\log_2 t)^3)`$, matching Kane (2007)'s
$`(\log_2 t)^3`$ denominator up to one factor of $`\log_3 t`$. Two routes push
further unconditionally on top of `mrstt`:

1.  **Stretch 1 — Shave the single $`\log_3 t`$ factor to match Kane (2007)
    peer-reviewed $`O(\log t \, \log_3 t / (\log_2 t)^3)`$**:
    *   *Where to extend*: Reuse `curve_iteratedDeriv_bounds` from
        [ComplexCurve.lean](../SingmastersConjecture/Outer/StrongGlobalBound/ComplexCurve.lean)
        and the divided-difference machinery in
        [StrongGlobalBound.lean](../SingmastersConjecture/Outer/StrongGlobalBound.lean).
    *   *Missing ingredient*: Pair the Stage 2 factorial bound with explicit PNT
        prime-factor weighting on consecutive binomial blocks (as in Kane 2007,
        *Integers* 7, #A53) so the inner block parameter $`R`$ avoids the extra
        $`\log_3 t`$ loss.
2.  **Stretch 2 — Traverse all of Zone E via Bombieri–Pila + zero estimates to
    reach $`O((\log t)^{1/2 + o(1)})`$**:
    *   *Target signature*: Directly strengthens `multiplicity_isBigO_*` in
        `SingmastersConjecture.Outer` using `mrstt` (matching the claimed target
        exponent of Whitmore Nov 2026, `hexagon:2611.00106v1` /
        `github.com/benwh1/singmaster-bound`).
    *   *Important caveat*: Inspect and re-prove every step from scratch if
        following Whitmore's preprint, as it is non-peer-reviewed and was
        neither downloaded nor audited in this investigation.
    *   *Self-contained 4-part blueprint reusing our existing files*:
        1.  **Implicit curve estimates**: Reuse real-analytic `logFact` /
            `ImplicitCurve` (`Analytic/`) or `ComplexCurve.lean` to bound
            $`f_t(m)`$ and its Taylor remainders on short intervals
            $`I \subseteq [M, 2M]`$ of width $`\Delta < M`$.
        2.  **Integer interpolation determinant (`Matrix.det`)**: On a short
            interval $`I`$ with `|S ∩ I| ≥ D`, form the Bombieri–Pila
            determinant
            $`\Delta_{\mathrm{BP}} = \det(m_r^{i_s} f_t(m_r)^{j_s}) \in \mathbb{Z}`$
            for bidegree $`(d_m, d_n)`$. Show the Vandermonde factor
            $`(\Delta / M)^{\binom{D}{2}}`$ beats entry height
            $`\exp((L/M)\sum j_s)`$ once $`d_m \log(M/\Delta) \gtrsim L/M`$,
            forcing $`\Delta_{\mathrm{BP}} = 0`$ and a nonzero polynomial
            $`P(m, f_t(m)) = 0`$.
        3.  **Rolle / exponential-polynomial zero bound**: Prove that real zeros
            of $`P(m, f_t(m)) = 0`$ on $`I`$ are bounded by $`O(d_m L^{o(1)})`$
            using `divDiff` / iterated Rolle arguments already prototyped in
            `StrongGlobalBound.lean`.
        4.  **Dyadic balance at** $`M_0 = \sqrt{L}`$: Sum
            $`O(L/M \cdot L^{o(1)})`$ over $`M = 2^k \ge M_0`$ and add trivial
            column bound $`\le M_0`$.

### Track B: Solve and Formalize Class-I Genus-2 Pairs `(4, 5)` and `(2, 10)` + Effective H6 (Highest-Leverage Diophantine Win)

Under H2, our analysis identified **four new genus-2 targets** and a crucial
geometric vs. heuristic ranking distinction:

1.  **Target 1 — `(4, 5)` (`genus2_reduction_four_five`) — FORMALIZED
    CONDITIONAL ON MATVEEV (2000)**:
    *   *Completed conditional proof*:
        [Main.lean](../SingmastersConjecture/FourFive/Main.lean) proves
        `no_four_five_collision_of_matveev`: assuming
        `MatveevRealLinearFormBound`
        ([Matveev.lean](../SingmastersConjecture/FourFive/Matveev.lean),
        Matveev 2000 — passed explicitly as a `Prop` hypothesis rather than an
        `axiom`), the only solutions to `C(n, 4) = C(k, 5)` with `n ≥ 4, k ≥ 5`
        are `(4, 5)` and `(9, 9)`. All six pillars (quintic PID & units,
        square factorization, Baker–Matveev height bound, Jacobian rank-4
        Mordell–Weil basis, Kummer height/parity bound, and refined
        Mordell–Weil sieve) are verified in Lean 4 with only standard axioms
        `{propext, Classical.choice, Quot.sound}`.
    *   *Remaining step for an unconditional `(4, 5)` theorem*: Formalize
        `MatveevRealLinearFormBound` (Matveev 2000) — or a weaker fixed-`n`
        Baker bound tailored to the 7-logarithm setup — directly from Mathlib.
2.  **Target 2 — Solve `(2, 10)` and `(4, 10)` (`genus2_reduction_two_ten`,
    `genus2_reduction_four_ten`), plus `(2, 12)` and `(4, 12)`**:
    *   All four have explicit integral polynomial reductions to smooth genus-2
        hyperelliptic curves (degree 5 or 6, nonzero discriminants verified).
3.  **Target 3 — Formalize effective CCDN / Bombieri–Pila in Lean 4**:
    *   [Density.lean](../SingmastersConjecture/Outer/Density.lean)
        currently proves H6 conditional on `BombieriPilaPairBound` and
        `SolvedPairsFinite`. Formalizing Castryck–Cluckers–Dittmann–Nguyen
        (2020, Theorem 3) or Bombieri–Pila (1989, Theorem 5) for smooth
        irreducible plane curves of degree `d` — combined with a formal proof of
        our **Weighted-Resultant Irreducibility Theorem** (Theorem 8.2 in
        [outer_triangle_investigation.md](outer_triangle_investigation.md)) —
        would make `# {t ≤ X : N(t) ≥ 8} ≪ X^(1/35) log X` unconditional in Lean
        4 (since `N ≥ 7` does not even need `(2, 5)`!).
    *   Note on `(3, 5)`: Do **not** expect BMSST integral-point methods to
        solve `(3, 5)` via its new genus-2 quotient
        `Q_{3,5}: Z^2 = 400 w^6 + 200 w^3 - 80 w + 9`, because
        `w = (x - 1)/(y - 2)` is **rational**, not integral, and `Q_{3,5}(ℚ)`
        already exhibits at least 16 small rational points (pointing to Jacobian
        rank `≥ 2`, outside classical Chabauty).

### Track C: Conditional H4 Extensions (`Outer/Parametric.lean`)

Our 9-file audit + [Parametric.lean](../SingmastersConjecture/Outer/Parametric.lean)
revealed an asymmetric picture:

*   **Already solved**: Continuous `ScaleSelection`
    (`exists_good_continuous_scale`) works for **all** sub-exponential
    $`\beta \in (0, 1)`$ and polylogarithmic $`W = c \log L`$.
*   **Remaining conditional step for sub-exponential** $`\beta \in (0, 1)`$:
    Parameterizing `Equidistribution`, `Fourier2D`, `Covariance`, and
    `DistanceBound` in `Outer/Parametric/` so that assuming
    `VinogradovExpSumParam γ` (for arbitrary $`\gamma > 1`$) proves
    `Proposition1_9_param (1/γ)` and hence
    `N(t) = O(log t / (log log t)^(γ - δ))` directly in Lean 4 without
    touching the baseline modules.
*   **Do NOT try to push MRSTT's `DistanceBound`/`Covariance` to polylog
    $`m \ge (\log n)^A`$**: As proved in
    [outer_triangle_investigation.md](outer_triangle_investigation.md), that
    fails structurally for $`A_0 < 3`$ (triangle sum) and $`A_0 < 2`$ (even with
    $`j`$-cancellation), and hits RH short-interval barriers at $`A_0 \le 2`$.

### Track D: Attacking Zone C — Where Singmaster Actually Lives

All analytic, $`p`$-adic, and Bombieri–Pila methods stop at the Zone C wall
$`m \approx \sqrt{\log t}`$ ($`n \approx e^m`$). A genuine proof or disproof of
Singmaster's conjecture requires breaking **at least one** of three fronts in
Zone C:

1.  **Global rough-part / multi-block rigidity (beyond single-prime
    certificates)**:
    *   H3's single-prime certificate (`no_larger_column_of_large_prime`) misses
        $`1/e \approx 36.8\%`$ of blocks in Zone C.
    *   Instead of bounding the largest prime factor of one block, a
        breakthrough route must exploit the **joint** constraint that *every*
        factor in $`(n_1 - m_1, n_1]`$ is $`n_2`$-smooth
        (`smooth_block_of_choose_eq`) AND simultaneously yields a globally
        pairwise-coprime $`m_1 \times m_2`$ rough-part array
        (`coprime_array_of_choose_eq`) whose row and column multipliers are
        $`m_2`$-smooth. Notice empirically that even among close near-collisions
        to $`10^{15}`$, \~31.4% of disjoint nearest-neighbor pairs still satisfy
        $`n'`$-smoothness — so any proof along H3 must use the exact
        multiplicative/additive rigidity of consecutive integers across all
        primes $`p \le n_2`$, not smoothness alone.
2.  **Uniform height bounds for the `m = 2` triangular equation (H8 fallback)**:
    *   Because `(2, 7)` accounts for `> 98.6%` of the heuristic expectation
        above $`10^{60}`$, proving `H2a` (or even just a uniform bound
        $`\log n' \le (\log m')^{3/2 - \delta}`$ for `8 * C(n', m') + 1 = y^2`
        across all $`m' \ge 3`$) is the cleanest isolated testbed for Zone C.
    *   Even conditionally, finding a *non-tautological* arithmetic-geometry
        conjecture (stronger than fixed-genus Vojta or Uniform Mordell–Lang,
        which fail because
        $`g(C_{2,m'}) = \lfloor (m'-1)/2 \rfloor \to \infty`$) that implies
        uniform height bounds on hyperelliptic curves
        $`y^2 = 8 \binom{x}{m'} + 1`$ remains completely open.
3.  **Search / statistical continuation (`(2, 7)` and algebraic families)**:
    *   The dominant individual pair beyond our $`10^{68}`$ exhaustive check is
        `(2, 7)`, now cleared to $`10^{90}`$, leaving `(2, 9)` / `(2, 11)` as
        the next leading terms above $`10^{68}`$.
    *   If searching for a *counterexample* (`N(t) ≥ 10`), random collisions are
        negligible (residual `3.18e-30`), so only discovering a new parametric
        algebraic identity (generalizing Lind–Singmaster, or yielding a triple
        collision) could produce large $`N(t)`$.

## Do-Not-Repeat Dead-End Checklist

Before attempting a new proof in Lean or on paper, check these verified traps so
effort is not wasted:

*   **Lind–Singmaster `ε` and `δ` vacuity traps**:
    *   Never state `OuterUniqueness` for all $`\varepsilon \in (0, 1)`$:
        `not_outerUniquenessAt_of_ge_one_third` proves it is **false** for all
        $`\varepsilon \ge 1/3`$, and
        `not_sharpOuterUniquenessAt_of_ge_nineteen_hundredths` disproves the
        sharp `t > 24310` form for $`\varepsilon > 0.18449511`$.
    *   Never state `UniformCollisionHeightBound δ` for $`\delta \ge 1/2`$: the
        exact non-vacuous bijection is
        $`0 < \delta < 1/2 \leftrightarrow 0 < \varepsilon_*(\delta) < 1/3`$.
*   **Three proved Diophantine dead ends (H8)**:
    *   **Plain `abc` and midpoint power differences**: Always give quality
        $`q \approx 2/3 < 1`$ (for $`m = 2`$) or
        $`q \approx (1 + 1/m - 1/m')^{-1} < 1`$ generically. Note that
        `t / rad(t)` is bounded by `q^2` (not `q`!) for `q^2 | t`
        (counterexample `C(20000, 5)`).
    *   **Linear forms in logarithms (Matveev / Lang–Waldschmidt)**: The
        midpoint form $`\Lambda = m\log N - m'\log N' + \log(m'!/m!)`$ is
        $`\Theta(m'^3 / n'^2)`$, strictly larger than even conjectural
        Lang–Waldschmidt lower bounds $`(N')^{-(1 + m'/m)(1+\varepsilon)}`$
        (exponent $`1 + m'/m > 2`$).
    *   **Runge's method for binomials**: Never applies for any `2 ≤ m < m'`,
        because `m'!/m!` is never a $`p`$-th power (Erdős–Selfridge 1975 +
        Vahlen–Capelli), leaving a single $`\mathbb{Q}`$-place at infinity.
*   **Naive H3 formulas**:
    *   Do not state naive Lemma (iii) as `m_i ≤ (1 + o(1)) m_1 / θ` globally
        (fails in the interior); use `large_prime_column_bound`
        (`m₂ * log(n₁^θ / m₂) ≤ m₁ * log n₁`).
    *   Do not use `p > n^(m/(m+1))` as a large-prime certificate (fails at
        `C(15, 5) = 3003`, `p = 13`); use `choose p (m₁ + 1) > t`
        (`no_larger_column_of_large_prime`).
    *   In Gaussian binomials, `N_q(t) ≤ 2` has **zero** exceptions for all
        `q ≥ 2, t ≥ 2` (Zsigmondy's `(2, 6)` case is disjoint by finite
        check).
*   **H9 falling factorials as a shortcut**:
    *   Runge applies whenever `gcd(m, m') ≥ 2` (not just `m | m'`), yet on
        non-divisible pairs the height threshold explodes as `b^Ω(b)`, and the
        coprime slice `gcd(m, m') = 1` suffers the exact same Zone C wall as
        binomials.
*   **Bridging MRSTT with finite search (`H7 + MRSTT`)**:
    *   `T₀(ε)` in the baseline package is non-explicit due to compactness in
        `ZetaBounds.lean` AND a 4-exponential tower from `k ≥ 6.13e7`. Even an
        explicitized MRSTT could not meet `10^68` (or pure-kernel `10^15`).
*   **Pure-kernel Lean `Nat.choose` trap**:
    *   `@[csimp]` is ignored by the Lean kernel. Always use
        multiplicative-recurrence `fastChoose` (kernel GMP `Nat.mul`/`Nat.div`)
        and balanced binary trees, never `Nat.choose` or `native_decide`. (At
        $`10^{30}`$, even `m ≥ 4` has `73,007,490` rows, infeasible in the
        kernel without formalized Diophantine curves.)

## Lean 4 Engineering Rules for This Package

1.  Every `.lean` file MUST begin with `module`, use `public import ...`, and
    wrap declarations in `@[expose] public section`.
2.  **Never `import SingmastersConjecture`** from inside
    `SingmastersConjecture/Outer/` (circular import). Import `Outer.Basic` or
    baseline modules directly.
3.  Respect `warningAsError = true` and `weak.linter.mathlibStandardSet = true`:
    line length `≤ 100` chars, no `open Classical` (use `classical` tactic), no
    `set_option`, no `native_decide`, no `sorry`/`admit`/custom
    axioms/`@[extern]`/`@[implemented_by]`.
4.  Register every new module in
    [SingmastersConjecture.lean](../SingmastersConjecture.lean), add flagship
    theorems to `keyTheorems` in
    [AxiomAudit.lean](../SingmastersConjecture/AxiomAudit.lean), and verify the
    full package with `lake build`.
