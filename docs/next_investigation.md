# Next Investigation Guide: Singmaster's Conjecture (December 2026 Frontier)

Actionable roadmap for follow-on mathematical research and Lean 4 formalization
starting from the verified `SingmastersConjecture` + `SingmastersConjecture.Outer`
+ `SingmastersConjecture.FourFive` package (`515` Lean 4 files, `298` audited
`keyTheorems`, unconditional $N(t) \le 420\sqrt{\log t}$).

- See [Closed Paths & Two-Door Frontier](closed_paths_and_frontier.md) for the
  complete **63-path closed-barrier ledger**, the **Two-Door Frontier** for
  $o(\sqrt{\log t})$, and the audited Campaign 5 proof blueprint.
- See [Outer-Triangle Investigation](outer_triangle_investigation.md) for the
  historical H1–H9 audits and $10^{68}$ computational verification record.
- See [AGENTS.md](../AGENTS.md) for quick agent onboarding and Lean 4 compliance
  rules.

---

## Completed Milestones (Do Not Re-Prove)

The following tracks from earlier roadmaps are **already formalized and verified
in Lean 4** (zero `sorry`, standard axioms only):

- **Unconditional $N(t) = O(\sqrt{\log t})$** — surpassed the old Zone E target:
  proved $N(t) \le 420\sqrt{\log t}$ in
  [SharpHybridBound.lean](../SingmastersConjecture/Outer/SharpHybridBound.lean)
  (`67.6×` sharper than baseline `28,400`, beating Kane 2007 and
  Cramér-conditional Abbott–Erdős–Hanson 1974).
- **Unconditional Prime-Anatomy Pinch** — proved $O(\sqrt{\log\log t})$ for
  100%-density normal-order integers, $O(1)$ for $Q^+(t) \ge t^\delta$,
  $o(\sqrt{\log t})$ for sub-primorial $\omega(t)$ / $\operatorname{rad}(t)$ /
  rough tail, and polynomial power saving $3(\log t)^{1/K - \beta}$ for large
  $\Omega(t)$ in
  [PrimeAnatomyBounds.lean](../SingmastersConjecture/Outer/PrimeAnatomyBounds.lean).
- **Universal All-Primes Carry-Duality & `BS_all` Reduction** — formalized in
  [AllPrimesSmoothness.lean](../SingmastersConjecture/Outer/AllPrimesSmoothness.lean).
- **`(4, 5)` Classification Conditional on Matveev (2000)** — all 6 pillars
  formalized in [FourFive/Main.lean](../SingmastersConjecture/FourFive/Main.lean).

---

## Recommended Next Tracks (Ranked by Tractability and Impact)

### Track 1: Formalize Multi-Column Absolute Irreducibility + Uniform BCK/CCDN Density/Rare-Set/Moment Suite (Highest-Leverage Formalization)

Campaign 5 produced an **independently audited, gap-free proof** (detailed in
[closed_paths_and_frontier.md](closed_paths_and_frontier.md) §3) that upgrades
[Density.lean](../SingmastersConjecture/Outer/Density.lean) and surpasses
Leshem–Sayag (`arXiv:2611.34736`, Nov 25, 2026) across every theorem:

1. **Part A — Unconditional Lean 4 Proof of Multi-Column Absolute Irreducibility (`Theorem 2.1`, zero external axioms):**
   - *Statement:* For every $H \ge 2$ and every $2 \le m_1 < \dots < m_H$, the
     curve $C_{m_1,\dots,m_H} : \binom{X_1}{m_1} = \dots = \binom{X_H}{m_H}$ is
     geometrically irreducible of exact projective degree $d = m_2 \cdots m_H$.
   - *Direct reuse:* Builds on `descFactorialPoly_critical_points`,
     `odd_descFactorial_critical_values_injective`, `abs_eval_le_abs_eval_critPt`,
     `strictAntiOn_abs_eval_critPt`, and `eval_critPt_reflect` already proved in
     [Irreducibility.lean](../SingmastersConjecture/Outer/Irreducibility.lean).
   - *Key new Lean lemmas needed:* (i) odd-$m$ monodromy $S_m$ and even-$2k$
     halved monodromy $S_k$ via Jordan's theorem on primitive permutation groups;
     (ii) uniform midpoint separation
     $|f_{2r-1}(r - 3/2)|/|T_0(2r)| = \frac{4r}{2r-1} > 2$; (iii) subdirect-product
     normal-subgroup composition-factor induction for $m_i \ge 9$; (iv) pure-kernel
     exact resultant verification $\gcd(R_m(T), R_n(T)) = 1$ for $2 \le m < n \le 8$.
2. **Part B — Birational $\mathbb{A}^2$ Projection (`Theorem 2.2`) & Uniform BCK/CCDN Corollaries:**
   - Formalize the primitive-element projection
     $\pi_\lambda(X_1, \dots, X_H) = (X_1, \sum_{i=2}^H \lambda_i X_i)$
     ($\lambda_i \in \{1,\dots,d^2\}$) onto an irreducible plane curve of degree
     $d$ with box $B = (H-1)d^2 m_H x^{1/m_1}$, avoiding ambient-dimension blowup.
   - Pass BCK Corollary 8 (`arXiv:2401.03982`) / CCDN Theorem 3 & Corollary 5.2.4
     (`arXiv:1904.13109`) cleanly as explicit `Prop` hypotheses (or formalize
     CCDN Theorem 3 directly from scratch) to prove in Lean 4:
     - Effective fixed-threshold power laws (zero Rémond/Faltings):
       $O(x^{1/14})$ (no $\log x$, no $\varepsilon$) for $N(t) \ge 5$,
       $O(x^{1/105}\log x)$ for $N(t) \ge 7$,
       $O(x^{1/840}\log x)$ for $N(t) \ge 9$, and
       $O_H(x^{1/(H+1)!}\log x)$ in general.
     - Polylogarithmic high-multiplicity counts:
       $\#\{t \le x : N(t) \ge (\log t)^\alpha\} \ll_\alpha (\log x)^{\min(5h-3,\, 3h+11-12\alpha)}$
       ($h = \lceil 1/\alpha\rceil$) and
       $\#\{t \le x : N(t) \ge c\sqrt{\log t}\} \ll_c (\log x)^7$.
     - Sub-polylog rare sets:
       $\#\{t \le x : N(t) \ge C\sqrt{\log\log t}\} \le \exp(\log x / \exp((C/4+o(1))\sqrt{\log_2 x}\log_3 x))$.
     - Sub-polynomial $A_H(x)$ constant crash ($2.0 \to (\log 5)^{1/4}/H!$ via
       Rémond + Multi-BCK) and full moment / exponential-moment asymptotics up to
       $k \le (1-\varepsilon)\frac{\log x}{\log\log x}$ and
       $\theta \le \frac{1-\varepsilon}{420}\sqrt{\log x}$.

### Track 2: Unconditional `(4, 5)` via Matveev (2000) & Class-I Genus-2 Pairs `(2, 10)`, `(4, 10)` (Highest-Leverage Diophantine Win)

1. **Discharge `MatveevRealLinearFormBound` in [FourFive/Matveev.lean](../SingmastersConjecture/FourFive/Matveev.lean):**
   - Formalize Matveev (2000) — or a tailored 7-logarithm Baker–Wüstholz bound
     for the fixed quintic field `K45` — directly from Mathlib to make
     `no_four_five_collision_of_matveev` 100% unconditional.
2. **Solve and formalize `(2, 10)` and `(4, 10)` (plus `(2, 12)`, `(4, 12)`):**
   - Explicit smooth genus-2 hyperelliptic reductions (`genus2_reduction_two_ten`,
     `genus2_reduction_four_ten`) are already verified in
     [Families.lean](../SingmastersConjecture/Outer/Families.lean).
   - Note on `(3, 5)`: Do **not** expect BMSST integral-point methods on
     $Q_{3,5} : Z^2 = 400 w^6 + 200 w^3 - 80 w + 9$ to solve `(3, 5)`, because
     $w = (x - 1)/(y - 2)$ is rational (not integral) and $Q_{3,5}(\mathbb{Q})$
     has Jacobian rank $\ge 2$.

### Track 3: Attacking the Two-Door Frontier for Pointwise $N(t) = o(\sqrt{\log t})$ (Open-Problem-Grade Research)

All 63 non-door strategies in
[closed_paths_and_frontier.md](closed_paths_and_frontier.md) §4 are provably
blocked at $O(\sqrt{\log t})$ on primorial-like numbers. Any genuine attempt to
prove $N(t) = o(\sqrt{\log t})$ unconditionally must make progress on one of the
two remaining doors:

1. **Door A (`LSQ(ε)` — Multi-Prime Large-Degree Binomial Value-Set Independence in $\mathbb{F}_p$):**
   - Prove that for every $\varepsilon > 0$ there exist $k, C > 2k, \delta > 0$
     such that $> 2k/C + \delta$ of weighted $k$-tuples in $(2M, CL]^k$ satisfy
     $\max_{v_i \notin \{0,1\}} \#\{\text{even } m \in [M,2M] : v_i \in \operatorname{Im}_{p_i}(m)\ \forall i\} < \varepsilon M$.
   - *Must simultaneously clear:* Multiplicative-Shift Meta-Obstruction (error
     $< 1$), degree $m \asymp \sqrt{p}$ value sets, and sub-Burgess length
     $M = Q^{1/(2k)}$.
   - *Near-term concrete Lean formalization:* Formalize the rigorous finite-scale
     multi-prime certificate engine (`Lemma S-k`) and the Even-Column
     Half-Multiplicity Weil Bound (`closed_paths_and_frontier.md` §2).
2. **Door B (`BS_all` — Single-Block Smoothness / Erdős #683 Strength at $k \asymp \log n$):**
   - Prove `AllPrimesBulkSmoothnessHypothesis` in
     [AllPrimesSmoothness.lean](../SingmastersConjecture/Outer/AllPrimesSmoothness.lean):
     a block of $k \asymp \log X$ consecutive integers $(X-k, X]$ cannot have
     $1 - O(1/\log X)$ of its log-weight supported on prime powers
     $\le (\log X)^A$ (for arbitrary fixed $A \ge 2$).
   - *Must clear:* Tao (`arXiv:2603.27990`) eq. (4.4) square-root sieve barrier,
     Erdős #683 at $k \asymp \log n$, and the exact $3/4$ RST exponential-$abc$
     / Sylvester–Hadamard pole collision.

### Track 4: Constant Sharpening & Conditional MRSTT Extensions

- **Archimedean constant sharpening (optional):** Tightening `420√(log t)`
  toward the architecture infimum `27.07√(log t)` via unequal-weight Szegő /
  multi-degree LP (constant-factor only; cannot beat the $1/2$ exponent).
- **Parameterized MRSTT (`Outer/Parametric.lean`):** Parameterize
  `Equidistribution`, `Fourier2D`, `Covariance`, and `DistanceBound` so
  `VinogradovExpSumParam γ` ($\gamma > 1$) yields
  $N(t) = O(\log t / (\log\log t)^{\gamma - \delta})$ cleanly in Lean 4. Do
  **not** try to push MRSTT's `DistanceBound`/`Covariance` to polylog
  $m \ge (\log n)^A$ (structurally blocked for $A_0 \le 2$).

---

## Condensed Do-Not-Repeat Dead-End Checklist

*(See [closed_paths_and_frontier.md](closed_paths_and_frontier.md) §4 for the
full **63-path** quantitative ledger.)*

- **Hybrid adelic / $p$-adic determinant methods (`I.8`, `I.9`, `X.1–X.6`):**
  $C_t$ is $p$-adically 2-dimensional (Shadow Nullstellensatz gives $v_q(\det) = 0$
  for all $\deg_n < m_j$); full curve ideals have exchange rate
  $\log T / (L + \log m!) < 1$; congruence lattices are tautologically
  $\{P : T \mid P(n)\}$.
- **Pure curve-counting / o-minimality / Huxley (`I.1–I.5`, `XI.1–XI.3`):**
  Total Archimedean blindness for $m \le \sqrt{L/(2\pi)}$; curvature $2L/m^3$
  raises $|\Delta^k F|$ vs $2^x$; Wilkie $(\log H)^\kappa$ has $\kappa \ge 1$.
- **2025–2026 smooth/anatomy/unlikely-intersection papers (`VII.1–IX.3`):**
  Tao `2603.27990` stops at the exact same sieve square-root barrier eq. (4.4);
  Tao–Teräväinen `2512.01739` covers $u \le 4.7$ vs our $u \approx 2172$;
  BNPZ26 `2605.21221` Thm 1.2 needs $k \ge \exp((\log n)^{2/3+\varepsilon})$;
  Pascadi `2505.00653` needs $\kappa \ge 50.3 \gg 2A \in [1.5, 8]$;
  Campagna–Dill–Wilms `2607.15741` inherits Subspace Theorem $|S|$-blowup.
- **Density-to-pointwise leak-back (`VI.1`, `VI.2`, `VI.7`):**
  One outlier $t_0$ of multiplicity $r$ puts $\le 1$ point on each of
  $\binom{r}{h}$ distinct curves ($h$-Tuple Curve Fallacy).
- **Lind–Singmaster `ε`/`δ` vacuity, plain `abc`, Matveev, Runge, & kernel `Nat.choose`:**
  `OuterUniquenessAt` is false for $\varepsilon \ge 1/3$ (sharp form false for
  $\varepsilon > 0.18449511$); `UniformCollisionHeightBound` requires
  $0 < \delta < 1/2$; Runge never applies to binomials (`II.1`); use
  multiplicative-recurrence `fastChoose` inside the Lean kernel, never
  `Nat.choose` or `native_decide`.

---

## Lean 4 Engineering Rules for This Package

1. **Mandatory 15-line Apache 2.0 header** on every `.lean` file (exact template
   in [AGENTS.md](../AGENTS.md) §4).
2. Every `.lean` file MUST begin (after the header) with `module`, use
   `public import ...`, and wrap declarations in `@[expose] public section`.
3. **Never `import SingmastersConjecture`** from inside
   `SingmastersConjecture/Outer/` or `SingmastersConjecture/FourFive/` (circular
   import). Import `Outer.Basic` or specific submodules directly.
4. Respect `warningAsError = true` and `weak.linter.mathlibStandardSet = true`:
   line length `≤ 100` chars, no `open Classical` (use `classical` tactic), no
   `set_option`, no `native_decide`, no `sorry`/`admit`/custom
   axioms/`@[extern]`/`@[implemented_by]`.
5. Register every new module in
   [SingmastersConjecture.lean](../SingmastersConjecture.lean), add flagship
   theorems to `keyTheorems` in
   [AxiomAudit.lean](../SingmastersConjecture/AxiomAudit.lean), and verify the
   full package with `lake build`.
