# Singmaster's Conjecture in Lean 4

> [!IMPORTANT]
> **Full Singmaster's Conjecture Is Not Proven — Ongoing Project**
>
> This repository does **not** prove the full Singmaster's conjecture
> ($`N(t) = O(1)`$ uniformly for $`t \ge 2`$). Singmaster's conjecture remains
> **open**, and this is an ongoing research and Lean 4 formalization effort
> investigating the remaining **outer-triangle** regime beyond the
> Matomäki–Radziwiłł–Shao–Tao–Teräväinen (MRSTT 2022) interior theorem. No
> `sorry` or custom axioms are used anywhere: unformalized hypotheses (such as
> `MatveevRealLinearFormBound` in the `(4, 5)` classification,
> `BulkSmoothnessHypothesis`, or the H1/H2/H8 conditional reductions) are passed
> explicitly as `Prop` arguments.

Formal Lean 4 (Mathlib) and computational investigation of Singmaster's
conjecture — whether the multiplicity
$`N(t) = \#\{(n, m) \in \mathbb{N}^2 : \binom{n}{m} = t\}`$ is uniformly
bounded for $`t \ge 2`$ — building unconditionally on a baseline formalization of
Matomäki–Radziwiłł–Shao–Tao–Teräväinen (MRSTT 2022, arXiv:2106.03335, *Quart. J.
Math.* 73(3), 1137–1177).

## Status Overview

### Novel Proofs and Verifications

Beyond the baseline MRSTT interior theorem, this project proves and verifies the
following original Lean 4 theorems, structural refutations, and computational
certifications (all checked at compile time by
[AxiomAudit.lean](SingmastersConjecture/AxiomAudit.lean) across **298**
`keyTheorems` and every module constant strictly within
`{propext, Classical.choice, Quot.sound}`, with zero `sorry` and zero
`native_decide`):

*   **Strongest Unconditional Global Bound Verified in Lean 4** ($`N(t) = O(\sqrt{\log t})`$, explicit $`N(t) \le 420\sqrt{\log t}`$):
    [SharpHybridBound.lean](SingmastersConjecture/Outer/SharpHybridBound.lean),
    [SharpSqrtLogBound.lean](SingmastersConjecture/Outer/SharpSqrtLogBound.lean),
    [SqrtLogBound.lean](SingmastersConjecture/Outer/SqrtLogBound.lean), and ten
    sub-modules under `SingmastersConjecture/Outer/SqrtLogBound/` prove
    unconditionally from Mathlib + `mrstt` (via complex Bernoulli–Stirling
    curve continuation, type-II Hermite–Padé Wronskian stability, Pólya's
    extended Chebyshev theorem, linear $`d_n = 1`$ + quadratic $`d_n = 2`$
    shifted-binomial Bombieri–Pila determinants, recentered real Wronskian lower
    bounds, and $`(1 + 1/32)`$ geometric-shell summation) that

    $$N(t) = O(\sqrt{\log t})$$

    (`multiplicity_isBigO_sqrt_log`, sharpest explicit hybrid witness
    $`N(t) \le 420\sqrt{\log t}`$ in `multiplicity_le_420_sqrt_log` — **`67.6×`
    sharper** than the initial $`28{,}400\sqrt{\log t}`$ in
    `multiplicity_le_28400_sqrt_log`, alongside pure-$`d_n = 2`$
    $`N(t) \le 650\sqrt{\log t}`$ in `multiplicity_le_650_sqrt_log`), improving
    on Kane's (2007) best previously published unconditional bound
    $`O((\log t)(\log\log\log t) / (\log\log t)^3)`$ by cutting the exponent on
    $`\log t`$ from $`1`$ to $`1/2`$ (and unconditionally beating
    Abbott–Erdős–Hanson's 1974 Cramér-conditional $`O((\log t)^{2/3 + \varepsilon})`$
    bound), together with the conditional refinements $`N(t) = o(\sqrt{\log t})`$
    under `AllPrimesBulkSmoothnessHypothesis`
    (`multiplicity_isLittleO_sqrt_log_of_allPrimes_bsa`) and
    `BulkSmoothnessHypothesis` (`multiplicity_isLittleO_sqrt_log_of_BS`). See
    also [StrongGlobalBound.lean](SingmastersConjecture/Outer/StrongGlobalBound.lean)
    and
    [ComplexCurve.lean](SingmastersConjecture/Outer/StrongGlobalBound/ComplexCurve.lean)
    for the intermediate Picard–Cauchy divided-difference bound
    $`N(t) = O(\log t \, (\log\log\log t)^2 / (\log\log t)^3)`$
    (`multiplicity_le_strong_global_bound`, `C = 25000`, `T ≥ 16`). A
    concise, self-contained human-readable writeup of the
    $`N(t) = O(\sqrt{\log t})`$ proof architecture is available in
    [docs/sqrt_log_bound_proof.pdf](docs/sqrt_log_bound_proof.pdf) (29 pages,
    with an explicit Lean 4 correspondence table in Appendix B).

*   **Unconditional Prime-Anatomy Multiplicity Bounds & Two-Sided Pinch**:
    [PrimeAnatomyBounds.lean](SingmastersConjecture/Outer/PrimeAnatomyBounds.lean)
    proves unconditionally from Mathlib + `mrstt` that:
    1.  **Normal-Order Integers** ($`\omega(t) = O(\log\log t)`$, $`100\%`$
        asymptotic density by Hardy–Ramanujan):
        $`N(t) = O(\sqrt{\log\log t})`$
        (`multiplicity_isBigO_sqrt_loglog_of_omega_isBigO_loglog`).
    2.  **Largest Prime-Power Divisor $`Q^+(t) = \max_{p \mid t} p^{v_p(t)} > \log t`$**:
        $`N(t) \le \max(6, 2\log t / (\log Q^+(t) - \log\log t) + 2)`$ for all
        $`t \ge 16`$ (`multiplicity_le_of_maxPrimePow`, giving $`N(t) = O(1)`$
        whenever $`Q^+(t) \ge t^\delta`$ and $`N(t) = o(\sqrt{\log t})`$ whenever
        $`\log Q^+(t) / \sqrt{\log t} \to \infty`$).
    3.  **Sub-Primorial $`\omega(t)`$, Sub-Exponential Radical, & Rough Tail**:
        $`\omega(t) = o(\log t / \log\log t)`$, $`\log\operatorname{rad}(t) = o(\log t)`$,
        or $`\sqrt{\log t} = o(\log R_{\mathrm{all}}(t; (\log t)^A))`$ ($`\forall A \ge 2`$)
        each unconditionally imply $`N(t) = o(\sqrt{\log t})`$
        (`multiplicity_isLittleO_sqrt_log_of_omega_littleO`,
        `multiplicity_isLittleO_sqrt_log_of_log_radical_littleO`,
        `multiplicity_isLittleO_sqrt_log_of_allRoughPart`).
    4.  **Large-$`\Omega(t)`$ Polynomial Power Saving**: if $`K \ge 2`$,
        $`\varepsilon > 0`$, and
        $`\Omega(t) \ge (K + \varepsilon)\log t / \log\log t`$, then eventually
        $`N(t) \le 3(\log t)^{1/K - \varepsilon / (2K(2K + \varepsilon))}`$
        (`multiplicity_pow_saving_of_bigOmega_ge`).

*   **Universal All-Primes Kummer Carry-Duality, `BS_all` & Shifted-Factor Incidence**:
    [AllPrimesSmoothness.lean](SingmastersConjecture/Outer/AllPrimesSmoothness.lean)
    removes the $`p > m`$ restriction from arithmetic residue compression via
    exact Kummer carry-duality (`allPrimes_residue_and_bonus_valuation`,
    `allPrimes_boundary_eq_two_mul_val`, `two_allPrimePows_linear_bound`,
    `allPrimes_bulk_smoothness_dichotomy`, `bsa_implies_allPrimes_bsa`, and
    `multiplicity_isLittleO_sqrt_log_of_allPrimes_bsa`).
    [ShiftedFactorIncidence.lean](SingmastersConjecture/Outer/ShiftedFactorIncidence.lean)
    formalizes the intra-block balanced multiplicative kernel
    $`\mathcal{V}_0 \cap \ker(E^T)`$ (`shifted_factor_zpow_eq_one_iff`,
    `shifted_factor_one_sub_div_zpow_eq_one_iff`, `witness_24310_balanced_kernel`),
    Erdős's block smoothness cap (`erdos_smooth_factors_in_block_le`), and
    universal coprime/adjacent leading-form irreducibility blocking classical
    Runge's method (`adjacent_column_leading_form_irreducible_rat`).

*   **Arithmetic Compression, `BS(A)` Dichotomy & Relation Lattices**:
    [BulkSmoothness.lean](SingmastersConjecture/Outer/BulkSmoothness.lean)
    formalizes large-prime-power residue compression, CRT dot-product
    divisibility, the gap principle and two-large-prime-powers window collapse
    ($`O(\log\log t)`$ solutions), Gram–Hadamard determinant bounds and Siegel
    separation rank, the `bulk_smoothness_dichotomy` and mesoscopic
    $`o(\sqrt{\log t})`$ reduction under `BulkSmoothnessHypothesis`, and joint
    $`r`$-block relation-lattice divisibility and successive-minima lower bounds.

*   **Superelliptic Rigidity, Indecomposability & Coprime Irreducibility**:
    [Irreducibility.lean](SingmastersConjecture/Outer/Irreducibility.lean)
    proves inward-decreasing critical values of falling factorials, exact
    shifted-power classification
    $`(x)_m + c = Q(x)^r \iff r = 2 \land m \in \{2, 4\}`$
    (`descFactorial_add_const_eq_pow_iff`), impossibility of non-linear
    polynomial composition $`\binom{P(x)}{e} = \binom{y}{b}`$ via Bertrand's
    postulate (`no_poly_comp_binom_eq_binom`), Ehrenfeucht's bivariate
    irreducibility of $`\binom{x}{a} - \binom{y}{b}`$ for $`\gcd(a, b) = 1`$
    (`binom_sub_binom_irreducible_of_coprime`), and the sharp zero-sum height
    floor (`zero_sum_height_floor`).

*   **Pure-Kernel Small-Range Certification** ($`2 \le t < 10^{15}`$):
    [SmallRangeCert.lean](SingmastersConjecture/Outer/SmallRangeCert.lean)
    certifies inside the pure Lean 4 kernel (`small_range_singmaster_cert`,
    `17,511` candidate rows, zero `native_decide`, zero `set_option`, zero custom
    axioms) that for all $`2 \le t < 10^{15}`$, $`N(t) \le 8`$,
    $`N(t) = 8 \iff t = 3003`$, and $`N(t) \le 6`$ when $`t \neq 3003`$.

*   **Exhaustive Computational Search Record** ($`2 \le t \le 10^{68}`$, with
    Pass H9 to $`10^{72}`$): Documented in
    [docs/outer_triangle_investigation.md](docs/outer_triangle_investigation.md)
    (§9.1), the project's audited C++17/OpenMP/GMP modular sieve
    (`exp1_h7_sieve`, $`b_{\max} = 115`$, `208,165,244,045,451` candidates
    verified in `810.881 s`) extends the exhaustive search for Singmaster's
    conjecture to **$`t \le 10^{68}`$** — **8 orders of magnitude**
    ($`10^8\times`$) beyond the prior peer-reviewed journal record of
    Blokhuis–Brouwer–de Weger (2017, *Integers* 17, #A64, $`10^{60}`$) and **6
    orders of magnitude** ($`10^6\times`$) beyond the Ramirez / NthDS web
    certificate (Aug 2026, OEIS A003015, non-peer-reviewed, $`10^{62}`$). Across
    all $`2 \le t \le 10^{68}`$, there are **zero new collisions**: every
    $`t \le 10^{68}`$ with $`N(t) \ge 5`$ is strictly one of the 7 sporadic
    collisions $`t \le 24310`$ (unique maximum $`N(3003) = 8`$) or
    Lind–Singmaster $`i = 2`$ (`61218182743304701891431482520`, $`N = 6`$). In
    addition, Pass H9 ($`9 \le b \le 121`$) certifies to $`10^{72}`$ and targeted
    H2 pair searches (`exp2_h2_pairs`) cover selected unsolved pairs up to
    $`10^{80}`$–$`10^{130}`$ with zero new hits (cutting the combined
    random-model expected residual by $`1.14 \times 10^8\times`$ relative to
    $`10^{60}`$, down to $`3.177 \times 10^{-30}`$). Identically to
    Blokhuis–Brouwer–de Weger (2017), the $`10^{68}`$ certification combines
    the modular sieve with the 9 unconditional peer-reviewed solved Diophantine
    pairs, while unpruned sanity checks independently verify all pairs without
    external theorems up to $`10^{18}`$ ($`m \ge 3`$), $`10^{26}`$ ($`m \ge 5`$),
    and $`10^{32}`$ ($`m \ge 8`$). (This repository contains the Lean 4
    formalization and `docs/`; the C++ sieve benchmark runs and hashes are
    documented in `docs/outer_triangle_investigation.md` §9.1.)

*   **Classification of `(4, 5)` Pascal's Triangle Collisions** (conditional on
    Matveev 2000):
    [Main.lean](SingmastersConjecture/FourFive/Main.lean) proves
    `no_four_five_collision_of_matveev`: assuming Matveev's lower bound for
    real linear forms in logarithms
    ([MatveevRealLinearFormBound](SingmastersConjecture/FourFive/Matveev.lean),
    Matveev 2000 — passed explicitly as a `Prop` hypothesis, never an `axiom`),
    the only solutions to $`\binom{n}{4} = \binom{k}{5}`$ with $`n \ge 4`$ and
    $`k \ge 5`$ are $`(4, 5)`$ and $`(9, 9)`$. All six proof pillars (quintic
    number field PID & unit saturation, exact square factorization,
    Baker–Matveev height bound, Jacobian Mordell–Weil basis, Kummer coordinate
    bound & mod-2 parity, and refined Mordell–Weil sieve) are verified inside
    the pure Lean 4 kernel within `{propext, Classical.choice, Quot.sound}`.
    Proving `MatveevRealLinearFormBound` unconditionally from Mathlib is left as
    future work.

*   **Parameterized MRSTT Extension & Structural Polylog Refutation**:
    [Parametric.lean](SingmastersConjecture/Outer/Parametric.lean) proves
    `exists_good_continuous_scale` (showing continuous `ScaleSelection` survives
    for all $`\beta \in (0, 1)`$ and polylog widths $`W = c \log L`$) together
    with parameterized unconditional/conditional MRSTT chains, while
    pinpointing `DistanceBound` and `Covariance` as the structural obstructions
    blocking literal polylog extensions inside MRSTT.

*   **Outer-Triangle Structural Theorems, Refutations & Density Bounds**:
    Across `SingmastersConjecture/Outer/`, the project formally verifies exact
    pure-kernel multiplicities for all 7 sporadic collisions (`N 3003 = 8`),
    infinite Lind–Singmaster families (`six_le_multiplicity_lindSingmaster`),
    genus-2 reductions for `(4, 5)`, `(2, 10)`, and `(4, 10)`, conditional
    outer-uniqueness / height reductions paired with **provable refutations** of
    stronger conjectures (`not_outerUniquenessAt_of_ge_one_third`,
    `not_sharpOuterUniquenessAt_of_ge_nineteen_hundredths`, and refutation of
    `UniformCollisionHeightBound δ` for $`\delta \ge 1/2`$), smooth-block
    rigidity and exception-free large-prime certificates
    ([SmoothBlock.lean](SingmastersConjecture/Outer/SmoothBlock.lean)),
    statistical density bounds ($`O(X^{1/14+\varepsilon})`$ /
    $`O(X^{1/35+\varepsilon})`$ tail bounds and `PairwiseFiniteness`
    reductions in [Density.lean](SingmastersConjecture/Outer/Density.lean)), and
    the falling-factorial Runge rigidity contrast
    ([FallingFactorial.lean](SingmastersConjecture/Outer/FallingFactorial.lean)).

*   **H1–H9 Analytic Audits & Zone C Obstruction Map**: Proves a new
    genus-2 rational-point quotient $`Q_{3,5}`$ for `(3, 5)` and resolves the
    exact 3-tier Runge dichotomy for falling factorials alongside systematic
    audits of all nine outer-triangle hypotheses (H1–H9). See [Outer-Triangle
    Investigation (R1 and H1–H9)](docs/outer_triangle_investigation.md) and the
    [Next Investigation Guide](docs/next_investigation.md).

### Baseline Foundation & Open Frontier

*   **Unconditional Interior Bound (Baseline)**:
    [Statements.lean](SingmastersConjecture/Statements.lean) and
    [MainTheorem.lean](SingmastersConjecture/MainTheorem.lean) prove `MRSTT`,
    `Theorem1_3_interior`, `Theorem1_3_smaller`, and `Theorem1_3`
    unconditionally from Mathlib. For every $`\varepsilon \in (0, 1)`$ and
    $`t \ge T_0(\varepsilon)`$, there are at most 2 left-half interior solutions
    with $`m \ge \exp((\log n)^{2/3 + \varepsilon})`$, reducing Singmaster's
    conjecture to the outer triangle via $`N(t) \le 6 + 2\,O_\varepsilon(t)`$.

*   **Open Zone C Frontier**: Singmaster's conjecture ($`N(t) = O(1)`$) remains
    **open**, blocked in **Zone C** ($`2 \le m \lesssim \sqrt{\log t}`$,
    $`n \gtrsim e^m`$) where CRT periodicity, analytic curvature /
    interpolation-determinant blow-up, and degree/genus non-uniformity
    converge.

## Documentation

*   [Human-Readable Proof of N(t) = O(√(log t)) (PDF)](docs/sqrt_log_bound_proof.pdf):
    Concise 29-page mathematical exposition of the unconditional
    $`N(t) = O(\sqrt{\log t})`$ proof architecture (modulo cited published
    theorems), featuring an upfront All-Order Hermite–Padé Wronskian Stability
    theorem, full proofs of all new analytic, Bombieri–Pila, Hermite–Padé, and
    Pólya–ECT estimates, and a Lean 4 correspondence table in Appendix B.
*   [Agent Onboarding & Research Guide](AGENTS.md): Authoritative entrypoint for
    AI coding and research agents — verified Lean 4 state, mandatory Two-Door
    Frontier pre-flight rule, active tracks, Lean 4 compliance/license rules,
    and adversarial verification protocol.
*   [Closed Paths & Two-Door Frontier](docs/closed_paths_and_frontier.md):
    Complete **63-path closed-barrier ledger** (across 11 mathematical domains),
    the **Two-Door Frontier** for breaking $`N(t) = O(\sqrt{\log t})`$
    (Door A: multi-prime binomial value-set independence `LSQ(ε)` vs. Door B:
    single-block smoothness `BS_all` / Erdős #683), the newly discovered
    Lucas–CRT Squeeze (`IV.7`), and the independently audited Multi-Column
    Absolute Irreducibility + Uniform BCK/CCDN breakthrough surpassing
    Leshem–Sayag (`arXiv:2611.34736`).
*   [Next Investigation Guide](docs/next_investigation.md): Concrete Dec 2026
    continuation tracks for Lean 4 formalization (Multi-Column Irreducibility +
    BCK/CCDN density/rare-set/moment suite, unconditional `(4, 5)` via Matveev
    and Class-I genus-2 pairs `(2, 10)`/`(4, 10)`, the Two-Door Frontier, and
    finite-scale Lucas–CRT certificates), dead-end checklist, and Lean 4 package
    engineering rules.
*   [Outer-Triangle Investigation (R1 and
    H1–H9)](docs/outer_triangle_investigation.md): Full verified mathematical
    proofs, Zone C triple obstruction analysis, H1–H9 rubric evaluations,
    literature and dead-end audits (`abc`, Baker/Matveev, Runge), computational
    verification summaries (to $`10^{68}`$), and a self-contained Python
    verification suite.

## Package Layout

### Baseline Interior Modules (21 Mathematical Modules)

*   `SingmastersConjecture/Statements.lean`, `PascalsTriangle.lean`,
    `MainTheorem.lean`
*   `SingmastersConjecture/Analytic/{ImplicitCurve,KaneEstimate,LogFactorial}.lean`
*   `SingmastersConjecture/Distance/{Covariance,DistanceBound,SawtoothFourier,ScaleSelection}.lean`
*   `SingmastersConjecture/Equidistribution/{Equidistribution,Fourier2D,IntegerExpSum,OscillatoryIntegral,Vaughan,WeylBound}.lean`
*   `SingmastersConjecture/Prerequisites/{PerronFormula,StrongPNT,VinogradovExpSumProof,VinogradovMVT,ZetaBounds}.lean`

### Outer-Triangle Extension Modules (29 Modules under `SingmastersConjecture/Outer/`)

| Module                                           | Hypotheses      | Lines | Key Verified Results                                                                                                                                                                                                                                                       |
| :----------------------------------------------- | :-------------- | :---- | :------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------- |
| `Outer/Basic.lean`                               | Foundation      | 321   | Canonical `multiplicity` (`N`), `leftHalfSet`, `outerLeftSet`, `outerLeftCount`, symmetry bound, and `multiplicity_le_six_add_two_mul_outer` from `mrstt` and `theorem1_3_interior`.                                                                                       |
| `Outer/OuterUniqueness.lean`                     | H1, H2, H8      | 233   | `OuterUniquenessAt`, `SharpOuterUniquenessAt`, conditional `N t ≤ 8` eventually, `(H2a ∧ H2b) → Strong Singmaster`, and `UniformCollisionHeightBound` reduction (`0 < δ < 1/2`).                                                                                           |
| `Outer/Families.lean`                            | H1, H2          | 347   | Lind–Singmaster infinite family (`6 ≤ N (lindSingmaster i)`), refutations of `OuterUniquenessAt` for `ε ≥ 1/3` and sharp form for `ε ≥ 19/100`, pure-kernel `N t` for all 7 sporadics (`N 3003 = 8`), and genus-2 algebraic reductions for `(4, 5)`, `(2, 10)`, `(4, 10)`. |
| `Outer/SmoothBlock.lean`                         | H3              | 489   | Smooth-block Lemmas (i)–(iii), exact large-prime certificate (`choose p (m₁ + 1) > t`) + `3003` counterexample to `p > n^(m/(m+1))`, and rough-part coprime-array factorization.                                                                                           |
| `Outer/FallingFactorial.lean`                    | H9              | 215   | `descMultiplicity` (excluding trivial `m = 1`, `m = n`), finiteness, `m!`-free smooth-block rigidity, and 2-line Runge theorem `(n)_2 = (m)_4 → m ≤ 3`.                                                                                                                   |
| `Outer/GlobalBound.lean`                         | H5 (direct)     | 183   | Direct unconditional corollary `N(t) = O(log t / (log log t)^(3/2 - δ))` from `mrstt`.                                                                                                                                                                                     |
| `Outer/Density.lean`                             | H6              | 393   | Large-column tail bound, conditional `O(X^(1/14 + ε))` and `O(X^(1/35 + ε))` (independent of `(2, 5)`), and `PairwiseFiniteness → O(X^ε)`.                                                                                                                                 |
| `Outer/Parametric.lean`                          | H4              | 902   | Parameterized `VinogradovExpSumParam`, `Proposition1_12_{i,ii}_param`, `Proposition1_9_param`, `MRSTT_param`, `MRSTT_polylog`, exact recovery of `Statements.lean` at `β = 2/3, γ = 3/2`, continuous `exists_good_continuous_scale`, and conditional bounds.               |
| `Outer/SmallRangeCert.lean`                      | H7              | 408   | Pure-kernel `small_range_singmaster_cert` for `2 ≤ t < 10^15` (plus `10^12` and `10^9` corollaries) via multiplicative recurrence + balanced binary trees, zero `native_decide`.                                                                                           |
| `Outer/StrongGlobalBound/ComplexCurve.lean`      | H5 (Picard)     | 1092  | Complex Picard continuation of `Analytic.curve t` and Cauchy integral derivative bounds (`curve_iteratedDeriv_bounds`).                                                                                                                                                    |
| `Outer/StrongGlobalBound.lean`                   | H5 (Picard)     | 1040  | Divided-difference MVT, Vandermonde and factorial integer-point criteria, unconditional `N(t) = O(log t · (log₃ t)^2 / (log₂ t)^3)`, and Kane (2004) / `3 - δ` corollaries.                                                                                                |
| `Outer/BulkSmoothness.lean`                      | `BS(A)` / H3    | 2099  | Large-prime-power residue decomposition, CRT dot-product divisibility, gap principle, two-large-prime-powers `O(log log t)` window collapse, Gram–Hadamard & Siegel rank bounds, `bulk_smoothness_dichotomy`, `o(√(log t))` reduction, and `r`-block relation lattices.     |
| `Outer/Irreducibility.lean`                      | Zone C / H9     | 912   | Falling-factorial critical-value monotonicity, shifted-power classification `(x)_m + c = Q(x)^r ↔ r = 2 ∧ m ∈ {2, 4}`, `no_poly_comp_binom_eq_binom`, Ehrenfeucht coprime irreducibility of `C(x, a) - C(y, b)`, and `zero_sum_height_floor`.                              |
| `Outer/SqrtLogBound/BernoulliCurve.lean`         | `O(√(log t))`   | 2799  | Faulhaber–Bernoulli expansion, holomorphic Stirling–Bernoulli curve `nKC`, real-axis row approximation `abs_nat_sub_nKC_re_le`, and baseline + parametric-`η` perturbation bounds (`localPerturb_bounds`, `localPerturb_bounds_gen`).                                      |
| `Outer/SqrtLogBound/HermitePade.lean`            | `O(√(log t))`   | 2795  | Explicit type-II Hermite–Padé Wronskian identities for `(1, e^z, e^{2z})` and baseline + parametric-`(r₁, r₀)` Cauchy contour Wronskian stability (`wronskian_stability_dn1_gen`, `wronskian_stability_dn2_gen`).                                                          |
| `Outer/SqrtLogBound/PolyaECT.lean`               | `O(√(log t))`   | 521   | Real exponential Wronskian positivity, Pólya's extended Chebyshev theorem lower bound (`det_eval_ge_of_polya_ect`), and Cramer determinant elimination (`cramer_mul_det_le`).                                                                                              |
| `Outer/SqrtLogBound/BinomialBP.lean`             | `O(√(log t))`   | 829   | Chebyshev Vandermonde capacity bound (`abs_vandermonde_le_chebyshev`), shifted-binomial Bombieri–Pila determinant bound, integer quadratic relation extraction (`exists_int_quad_relation`), and explicit `stepABound_lt_half` / `stepAPert_lt_half` budgets.              |
| `Outer/SqrtLogBound/StepAB.lean`                 | `O(√(log t))`   | 1407  | Subinterval regime arithmetic (`regimeNum_of_inSubintervalRegime`), algebraic nullspace coefficient extraction (`exists_coeffs_dn1`, `exists_coeffs_dn2`), and local exponential-polynomial relation `stepAB_local_relation`.                                              |
| `Outer/SqrtLogBound/LocalWronskian.lean`         | `O(√(log t))`   | 722   | Affine recentering of real Wronskians, real-to-complex Wronskian determinant bridge, Pólya–Wronskian ratio lower bound (`det_ge_of_wronskian_factor`), and local Step D contradiction (`false_of_local_wronskian_ratio_dn1`, `false_of_local_wronskian_ratio_dn2`).        |
| `Outer/SqrtLogBound/DyadicSum.lean`              | `O(√(log t))`   | 656   | Dyadic interval covering of `[C √(log t), M₀]`, explicit tail constant `tailCoeff 3550 ≤ 14199`, global `multiplicity_le_28400_sqrt_log_of_subinterval`, and `o(√(log t))` synthesis with `BulkSmoothnessHypothesis`.                                                      |
| `Outer/SqrtLogBound.lean`                        | `O(√(log t))`   | 656   | End-to-end proof of `subintervalBoundProp_holds` and unconditional baseline theorems `multiplicity_le_28400_sqrt_log`, `multiplicity_le_sqrt_log`, `multiplicity_isBigO_sqrt_log`, plus `multiplicity_isLittleO_sqrt_log_of_BS`.                                           |
| `Outer/SqrtLogBound/SharpStepAB.lean`            | `650 √(log t)`  | 258   | Sharp `d_n = 2` Step A/B parameter budget (`cDisk = 27/250`, `epsParam = 137/1000`, `gammaWidth = 1201/10^6`, `190×` wider subintervals).                                                                                                                                  |
| `Outer/SqrtLogBound/SharpBinomialBP1.lean`       | `420 √(log t)`  | 99    | Linear (`d_n = 1`, `2m × 2m`) shifted-binomial Bombieri–Pila Vandermonde/Cauchy evaluation determinant bound and integer linear relation extraction.                                                                                                                       |
| `Outer/SqrtLogBound/SharpStepAB1.lean`           | `420 √(log t)`  | 389   | End-to-end linear (`d_n = 1`) Step A–D subinterval bound `sharp1SubintervalBoundProp_holds` (`r₁ = 9/4`, `r₀ = 237/100`, `ε = 103/500`, `γ = 93/5000`).                                                                                                                    |
| `Outer/SharpSqrtLogBound.lean`                   | `650 √(log t)`  | 151   | `(1 + 1/32)` geometric-shell covering and pure-`d_n = 2` unconditional bound `multiplicity_le_650_sqrt_log` (`N(t) ≤ 650 √(log t)`).                                                                                                                                       |
| `Outer/SharpHybridBound.lean`                    | `420 √(log t)`  | 257   | Hybrid `d_n = 1` (`[42√L, 2688√L]`) + `d_n = 2` (`[2688√L, M₀]`) synthesis proving `multiplicity_le_420_sqrt_log` (`N(t) ≤ 420 √(log t)`, `67.6×` sharper than `28,400`).                                                                                                  |
| `Outer/PrimeAnatomyBounds.lean`                  | Prime Anatomy   | 1310  | Unconditional `Q⁺(t)` bound (`multiplicity_le_of_maxPrimePow`), normal-order `O(√(log log t))`, sub-primorial `ω(t)` / `rad(t)` / rough-tail `o(√(log t))`, and large-`Ω(t)` polynomial power saving (`multiplicity_pow_saving_of_bigOmega_ge`).                           |
| `Outer/AllPrimesSmoothness.lean`                 | `BS_all`        | 282   | Universal all-primes Kummer carry-duality (`allPrimes_residue_and_bonus_valuation`), boundary valuation identity, `two_allPrimePows_linear_bound`, `allPrimes_bulk_smoothness_dichotomy`, and `multiplicity_isLittleO_sqrt_log_of_allPrimes_bsa`.                          |
| `Outer/ShiftedFactorIncidence.lean`              | `V₀ ∩ ker(Eᵀ)`  | 335   | Balanced shifted-factor multiplicative kernel equivalence (`shifted_factor_zpow_eq_one_iff`), `witness_24310_balanced_kernel`, Erdős block smoothness cap (`erdos_smooth_factors_in_block_le`), and universal coprime/adjacent Runge leading-form irreducibility.          |

### `(4, 5)` Collision Modules (463 Modules under `SingmastersConjecture/FourFive/`)

| Subtree / Module                           | Modules | Key Verified Results                                                                                                                                                                                             |
| :----------------------------------------- | :------ | :--------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------- |
| `FourFive/{Defs,Matveev,KummerFastDefs,HPolyDefs}.lean` | 4 | Shared definitions (`polyF45`, `curvePoly45`, `K45`, `ZTheta45`, `CoordRing45`, `J45`, `P1_45`..`P4_45`, `allowedCosets45`, `knownVectors45`) and the explicit Matveev (2000) hypothesis `MatveevRealLinearFormBound`. |
| `FourFive/Quintic/*` + `Quintic.lean`      | 7       | Pillar 1 (`quintic_ring_pid_and_units`): irreducibility, `ℤ[θ] = O_K`, PID, regulator lower bound, and unit prime saturation for `K45 = ℚ(θ)`.                                                                  |
| `FourFive/SquareFactorization.lean`        | 1       | Pillar 2 (`integral_point_exact_square_factorization`): descent `u - θ = (r - θ) β²` (`r ∈ {-2,-1,0,1,2}`) for integral points on `5Z² = u⁵ - 5u³ + 4u + 5`.                                                   |
| `FourFive/Baker/*` + `Baker.lean`          | 23      | Pillar 3 (`baker_matveev_height_bound`): conditional on `MatveevRealLinearFormBound`, proves `log u ≤ 10^120` via Remak/Hecke regulator bounds and HKZ unit reduction.                                          |
| `FourFive/Jacobian/*` + `Jacobian.lean`    | 50      | Pillar 4 (`jacobian_mw_basis`): Mumford representation, exact 2-descent, Kummer map & height bounds, 3-saturation, and `J45(ℚ) ≅ ℤ⁴` with basis `P1_45..P4_45`.                                                 |
| `FourFive/CoordBound/*` + `CoordBound.lean`| 22      | Pillar 5 (`integral_point_coord_bound_and_parity`): Tate canonical height quadratic form, Kummer quartic/biquadratic law, mod-2 cosets (`allowedCosets45`), and `‖m‖² ≤ 10^122`.                                |
| `FourFive/Sieve/*` + `Sieve.lean`          | 354     | Pillar 6 (`refined_mw_sieve_exclusion`): good reduction, Cantor arithmetic soundness, combinator soundness, Stage 1 bootstrap, Stage 2A scalar cascade, Stage 2B deep congruences, and shortest-vector lattice bound. |
| `FourFive/{RootReduction,Main}.lean`       | 2       | Final assembly (`no_four_five_collision_of_pillars`, `no_four_five_collision_of_matveev`): `C(n, 4) = C(k, 5)` (`n ≥ 4, k ≥ 5`) implies `(4, 5)` or `(9, 9)`, conditional on `MatveevRealLinearFormBound`.       |

### Integration and Axiom Gate

*   [SingmastersConjecture.lean](SingmastersConjecture.lean) re-exports all
    baseline, `Outer.*`, and `FourFive.*` modules.
*   [AxiomAudit.lean](SingmastersConjecture/AxiomAudit.lean) gates **298**
    `keyTheorems` plus a full module-prefix environment sweep via
    `Lean.collectAxioms`, allowing only `{propext, Classical.choice, Quot.sound}`.

## Build and Axiom Audit

Run all commands from the repository root with Lean 4 (`elan` / `lake`):

```shell
lake exe cache get
lake build
```

> NOTE: `lakefile.toml` sets `warningAsError = true` and
> `weak.linter.mathlibStandardSet = true`, and `AxiomAudit.lean` forbids
> `sorryAx`, `Lean.ofReduceBool` (`native_decide`), `Lean.trustCompiler`, custom
> axioms, `@[extern]`, and `@[implemented_by]`. Building `SingmastersConjecture`
> executes the compile-time axiom sweep automatically.

## License and Disclaimers

Licensed under the Apache License, Version 2.0 (see [LICENSE](LICENSE)).
See [CONTRIBUTING.md](CONTRIBUTING.md) for contributor guidelines.

This is not an officially supported Google product. This project is not eligible
for the [Google Open Source Software Vulnerability Rewards Program](https://bughunters.google.com/open-source-security).
This is an ongoing research project; issues and contributions are handled on a
best effort basis.
