# Singmaster's Conjecture: Verified Frontier, Two-Door Barrier Map, Audited Breakthroughs, & Complete 63-Path Closed-Paths Ledger

> **Purpose:** This document is the canonical research map for agents and contributors working on Singmaster's conjecture ($N(t) = O(1)$) in this repository. **Read this before proposing any new proof attempt aimed at beating $N(t) = O(\sqrt{\log t})$ pointwise**, so effort is not spent rediscovering any of the **63 already-closed barriers** across 11 mathematical domains.

---

## 1. Verified Lean 4 Frontier & The Primorial-Like Bottleneck

All theorems in the table below are verified in Lean 4 (Mathlib, zero `sorry`, zero `native_decide`, zero custom axioms — audited at compile time by [AxiomAudit.lean](../SingmastersConjecture/AxiomAudit.lean) across **298** `keyTheorems` strictly within `{propext, Classical.choice, Quot.sound}`):

| Milestone / Regime | Condition on $t$ | Multiplicity Bound $N(t)$ | Lean Module / Reference |
| :--- | :--- | :--- | :--- |
| **Kane (2007)** *(prior published record)* | All $t \ge 2$ (unconditional) | $O\!\left(\dfrac{\log t \cdot \log_3 t}{(\log_2 t)^3}\right)$ | *J. Number Theory* 124 (2007) |
| **Abbott–Erdős–Hanson (1974)** | Conditional on Cramér prime gaps | $O\!\left((\log t)^{2/3 + \varepsilon}\right)$ | *Amer. Math. Monthly* 81 (1974) |
| **Baseline $\sqrt{\log t}$** | All large $t$ (**unconditional**) | $N(t) \le \mathbf{28{,}400}\sqrt{\log t}$ | [SqrtLogBound.lean](../SingmastersConjecture/Outer/SqrtLogBound.lean) |
| **Sharp Pure-$d_n = 2$** | All large $t$ (**unconditional**) | $N(t) \le \mathbf{650}\sqrt{\log t}$ | [SharpSqrtLogBound.lean](../SingmastersConjecture/Outer/SharpSqrtLogBound.lean) |
| **Sharp Hybrid ($d_n = 1 + 2$)** *(current Lean record)* | All large $t$ (**unconditional**) | $N(t) \le \mathbf{420}\sqrt{\log t}$ | [SharpHybridBound.lean](../SingmastersConjecture/Outer/SharpHybridBound.lean) |
| **Architecture Infimum** *(not yet formalized)* | All large $t$ (unequal-weight Szegő + LP) | $N(t) \le \mathbf{27.07}\sqrt{\log t}$ | Campaign 4 constant optimization |
| **Normal-Order Integers** ($100\%$ density) | $\omega(t) = O(\log\log t)$ | $N(t) = \mathbf{O(\sqrt{\log\log t})}$ | [PrimeAnatomyBounds.lean](../SingmastersConjecture/Outer/PrimeAnatomyBounds.lean) |
| **Large Prime-Power Divisor** | $Q^+(t) = \max_{p \mid t} p^{v_p(t)} \ge t^\delta$ | $N(t) \le \mathbf{\max(6,\, 2/\delta + 2)}$ | [PrimeAnatomyBounds.lean](../SingmastersConjecture/Outer/PrimeAnatomyBounds.lean) |
| **Sub-Primorial $\omega(t)$ or Radical** | $\omega(t) = o\!\left(\frac{\log t}{\log_2 t}\right)$ or $\log\operatorname{rad}(t) = o(\log t)$ | $N(t) = \mathbf{o(\sqrt{\log t})}$ | [PrimeAnatomyBounds.lean](../SingmastersConjecture/Outer/PrimeAnatomyBounds.lean) |
| **Too Many Prime Factors** | $\Omega(t) \ge (K+\varepsilon)\frac{\log t}{\log_2 t}$ ($K \ge 2$) | $N(t) \le \mathbf{3(\log t)^{1/K - \beta}}$ | [PrimeAnatomyBounds.lean](../SingmastersConjecture/Outer/PrimeAnatomyBounds.lean) |
| **All-Primes Rough Tail** | $\sqrt{\log t} = o\bigl(\log R_{\mathrm{all}}(t; (\log t)^A)\bigr)$ ($\forall A \ge 2$) | $N(t) = \mathbf{o(\sqrt{\log t})}$ | [PrimeAnatomyBounds.lean](../SingmastersConjecture/Outer/PrimeAnatomyBounds.lean) |
| **Conditional Smooth-Block (`BS_all`)** | `AllPrimesBulkSmoothnessHypothesis` | $N(t) = \mathbf{o(\sqrt{\log t})}$ | [AllPrimesSmoothness.lean](../SingmastersConjecture/Outer/AllPrimesSmoothness.lean) |
| **Pure-Kernel Small Range** | $2 \le t < 10^{15}$ (**unconditional**) | $N(t) \le \mathbf{8}$ ($= 8 \iff t = 3003$) | [SmallRangeCert.lean](../SingmastersConjecture/Outer/SmallRangeCert.lean) |
| **Exhaustive Modular Sieve** | $2 \le t \le 10^{68}$ (Pass H9 to $10^{72}$) | $N(t) \le \mathbf{8}$ (`0` new hits) | [outer_triangle_investigation.md](outer_triangle_investigation.md) |
| **`(4, 5)` Classification** | Conditional on Matveev (2000) | Only `(4, 5)` and `(9, 9)` | [FourFive/Main.lean](../SingmastersConjecture/FourFive/Main.lean) |

### The Sole Surviving Corner: Primorial-Like Outliers at $m \asymp \sqrt{\log t}$

Let $L := \log t$. Combining [SharpHybridBound.lean](../SingmastersConjecture/Outer/SharpHybridBound.lean), [PrimeAnatomyBounds.lean](../SingmastersConjecture/Outer/PrimeAnatomyBounds.lean), and [AllPrimesSmoothness.lean](../SingmastersConjecture/Outer/AllPrimesSmoothness.lean) traps **every** hypothetical counterexample to $N(t) = o(\sqrt{\log t})$ inside a single razor-thin arithmetic corner:

1. **Mesoscopic columns:** $r = \Theta(\sqrt{L})$ representations $\binom{n_i}{m_i} = t$ sit in columns $m_i \in [c\sqrt{L}, C\sqrt{L}]$, where the row height is $\log n_i = \frac{L}{m_i} + \log m_i - 1 + o(1) \asymp \sqrt{L}$, hence **$m_i \asymp \log n_i$**.
2. **Primorial-like prime anatomy:** $\omega(t) \asymp \frac{L}{\log L}$, $\Omega(t) \le (2+o(1))\frac{L}{\log L}$, $\log\operatorname{rad}(t) = (1-o(1))L$, and all but $O(\sqrt{L})$ of $\log t$ is supported on prime powers $q = p^{v_p(t)} \le L^A$ (for every fixed $A \ge 2$). In short, $t$ behaves like the primorial $\prod_{p \le L} p \approx e^L$.
3. **Why every classical method stops here simultaneously:**
   - **Archimedean blindness (`XI.2`):** For $m \le \sqrt{L/(2\pi)} \approx 0.399\sqrt{L}$, the smooth real curve $F(x) = n_t(x)$ can be perturbed by a sinc-interpolated rounding error $\epsilon(z)$ so $G = F + \epsilon$ is integer-valued on **every** column yet analytically indistinguishable from $F$ across its domain of analyticity. Pure curve-counting (Bombieri–Pila, Huxley, o-minimality) cannot exclude a single column there.
   - **$p$-Adic 2-dimensionality (`I.8`):** Unlike an algebraic curve $F(x, y) = 0$ whose mod-$p$ reduction is 1-dimensional (the engine of Heath-Brown / Salberger / BCK), $C_t : \binom{y}{x} = t$ has no polynomial reduction mod $p$ of degree $< m_j$. Forced $p$-adic determinant divisibility is $O(D\log s)$ per point against an Archimedean deficit of $\frac{D-1}{2}\frac{\sqrt{L}}{\varepsilon}$ nats, while the curve equation itself has $T$-adic-to-Archimedean exchange rate $\frac{\log T}{L + \log m!} < 1$.
   - **Dual-scale capacity match:** At $m \asymp \sqrt{L} \asymp \log n$, block multiplicative capacity $n^m \approx t$ matches the primorial CRT product $\prod_{p \le L} p \approx t$ to within $\log m! = O(\sqrt{L}\log L)$, so every sieve, lattice-volume, entropy, incidence, and Hall-shift bound sits at exact equilibrium.

---

## 2. The Two-Door Frontier for Pointwise $N(t) = o(\sqrt{\log t})$

After 63 closed paths, **only two fundamentally distinct mathematical doors** remain open (not blocked by a known adversary) for proving $N(t) = o(\sqrt{\log t})$ unconditionally. Both are genuine open-problem-grade barriers.

### Door A: Multi-Prime Large-Degree Binomial Value-Set Independence in $\mathbb{F}_p$ (`LSQ(ε)`)
*(Uses primes **$p \nmid t$** across **many columns simultaneously** — Campaign 5 discovery `IV.7`)*

For any prime $p > 2M$ with $p \nmid t$, Lucas's theorem restricts $t \bmod p$ to the image intersection
$$I_p(S) \;:=\; \bigcap_{m \in S} \operatorname{Im}_p(m), \qquad \operatorname{Im}_p(m) := \left\{\binom{b}{m} \bmod p : m \le b \le p - 1\right\} \subseteq \mathbb{F}_p^\times.$$
Reflection symmetry $\binom{p+m-1-b}{m} \equiv (-1)^m\binom{b}{m} \pmod p$ yields two regimes:
- **Even $m = 2k$:** Exact 2-to-1 pairing forces $|\operatorname{Im}_p(2k)| \le \frac{p-2k+1}{2} < \frac{p}{2}$ (empirically $\approx (1 - e^{-1/2})p \approx 0.3935\,p$) and only $1$ is universal; hence $I_p(S_{\mathrm{even}}) \subseteq \{1\} \implies p \mid t(t-1) < e^{2L}$ (**budget $2L$**).
- **Odd $m$:** $|\operatorname{Im}_p(m)| \approx (1 - e^{-1})p \approx 0.6321\,p$ with universal residues $\{\pm 1\}$; hence $I_p(S) \subseteq \{\pm 1\} \implies p \mid t(t^2-1) < e^{3L}$ (**budget $3L$**).

**Why this breaks the old adversary model (`IV.7`):**
- If $\sum_{p \in (2M, X] :\, I_p(S) \subseteq \{\pm 1\}} \log p > 3L$ (or $> 2L$ for even $S$ with $I_p(S) \subseteq \{1\}$), **no integer $t \le e^L$ can appear in all columns of $S$**.
- Empirically, this **Lucas–CRT Squeeze** destroys every greedy and local-search adversary in $[M, 2M]$ at
  $$r^*(L) \;\approx\; \frac{\log(3L)}{\log(e/(e-1))} \;\approx\; 2.18\log(3L) \;=\; O(\log\log t)$$
  (and half that for even columns: $\approx 1.07\log(2L)$), proving that our Campaign 1–4 Hall-shift adversary (`V.2`/`V.5`) is **locally–globally inconsistent**.

**Exact Sufficient Conjecture `LSQ(ε)` ($\implies N(t) = o(\sqrt{\log t})$ unconditionally):**
Using the rigorous **Disjoint $k$-Tuple Multi-Prime Squeeze (`Lemma S-k`)** — if disjoint $k$-tuples $P_j = (p_{j,1}, \dots, p_{j,k}) \subset (2M, CL]^k$ with $R(P_j) := \max_{v_i \notin \{0,1\}} \#\{\text{even } m \in [M,2M] : v_i \in \operatorname{Im}_{p_{j,i}}(m)\ \forall i\} < r$ satisfy $\sum_j \min_{p \in P_j} \log p > 2L$, then $N_{[M,2M]\cap 2\mathbb{Z}}(t) < r$ for all $t \le e^L$ — we obtain:
> **`LSQ(ε)`:** For every $\varepsilon > 0$ there exist fixed $k \in \mathbb{N}$, $C > 2k$, and $\delta > 0$ such that for all sufficiently large $M = \lfloor\sqrt{L}\rfloor$, more than a $2k/C + \delta$ weighted fraction of $k$-tuples $(p_1, \dots, p_k) \in (2M, CL]^k$ satisfy $R(p_1, \dots, p_k) < \varepsilon M$.

**Six Rigorous Barriers Blocking an Unconditional Proof of `LSQ(ε)`:**
1. **(B1) Multiplicative-Shift / Planted-Residue Meta-Obstruction:** Scaling $\operatorname{Im}_p(m) \mapsto \lambda\operatorname{Im}_p(m)$ ($\lambda \neq \pm 1$) preserves all cardinalities $|\operatorname{Im}_p(m)|$, $|I_p(S)|$, moments, character-sum magnitudes, singular values of the incidence matrix $B_p$, and fiber-product point counts $\#C_S(\mathbb{F}_p)$ identically, yet shifts $1 \mapsto \lambda \notin \{0,\pm 1\}$ and forces $R_p = M+1$. Any scaling-invariant proof must prove $|I_p(S)| \le 1$ (even) or $\le 2$ (odd) with **absolute error strictly $< 1$**.
2. **(B2) Poisson(1) Expectation Wall on $C_S$:** For odd $m$, $\mathbb{E}_v[N_p(m; v)] \approx 1$, so $\#C_S(\mathbb{F}_p) = \sum_v \prod N_p(m; v)$ has main term $\approx p$ with **no decay in $r$** (and $v=1$ contributes $2^{\Omega(r)} \gg p$).
3. **(B3) Squeeze vs. Lang–Weil Window Disjointness (all $r \ge 1$):** The squeeze window $[3L, e^{c_0 r}]$ ($c_0 \in \{0.459, 0.933\}$) is strictly disjoint from the Lang–Weil window $[e^{2r\log M}, \infty)$ for every $r \ge 1$.
4. **(B4) Prime-Band Floor & Incidence Matrix Pseudorandomness:** Primorials absorb all $p \le L$; small primes $(2M, 2.5M]$ carry only $\sim 0.5\sqrt{L} \ll L$ log-weight ($0.13\%$ at $L=10^4$). In $(L, 4L]$, $B_p(m, v)$ matches an i.i.d. Bernoulli matrix to 3–4 digits (top SV `51.89` vs Marchenko–Pastur edge `51.94`, Legendre bias $\le 0.0007$).
5. **(B5) Degree-2 Paley / Burgess $1/4$ Benchmark:** Even replacing $\binom{x}{m}$ by degree-2 shifted squares $x^2 - m$, proving $R_{p_1,\dots,p_k} < \varepsilon M$ requires Burgess's character-sum bound on length $M = Q^{1/(2k)} \ll Q^{1/4}$ for $k \ge 3$ (**open since 1963 / GRH-level**).
6. **(B6) Finite-Field Literature Wall:** Garaev–Luca–Shparlinski, Klurman–Munsch, and Bourgain $\mathrm{SL}_2(\mathbb{F}_p)$ prove *lower* bounds on $|\{n! \bmod p\}|$; Wan–Turnwald saves only $O(\sqrt{p})$; BSD/Cohen fails for $m \gtrsim p^{1/4}$; Stepanov, Chevalley–Warning, Large Sieve ($\sqrt{T}$ wall), and Gallagher Larger Sieve all fail.

*(Positive by-products established alongside `IV.7`: (i) **Even-Column Half-Multiplicity Weil Bound**: for any fixed even $S = \{2k_1 < \dots < 2k_s\}$ and any good-reduction prime $p$ outside the finite exceptional set where branch loci of $g_{k_i}$ or $T_0(2k_i)$ collide mod $p$, $|I_p(S)\setminus\{1\}| \le \frac{p}{2^s} + O(s(\prod k_i)\sqrt{p})$, bypassing both B2 and $(M!)^s$ Chebotarev blowup; (ii) **Rigorous Finite-Scale Multi-Prime Certificates (`Lemma S-k`)**: e.g. at $L=2500$ ($51$ columns), $N_{[50,100]}(t) \le 39$ ($k=1$) $\to 33$ ($k=2$) $\to 30$ ($k=3$), even $\le 15/26$; (iii) **Universal-Root Budget Drop**: each column $m_j$ can sit on universal roots $n_j \equiv m_j, -1 \pmod p$ only at primes dividing $(n_j-m_j)(n_j+1)$ of total log-weight $\le 2L/m_j$, reducing the budget to $L + \sum_{m \in S} 2L/m$.)*

### Door B: Single-Block Smoothness / Erdős #683 Strength at $k \asymp \log n$ (`BS_all`)
*(Uses primes **$p \mid t$** inside a **single block** of $m$ consecutive integers)*

> **The Mesoscopic Smooth-Block Problem (`BS_all` at $k \asymp \log X$):**
> *Prove that for every fixed $A \ge 2$, as $X \to \infty$, a block of $k \asymp \log X$ consecutive integers $(X - k, X]$ cannot have fraction $1 - O(1/\log X)$ of its logarithmic weight $k\log X \asymp (\log X)^2$ supported on prime powers $p^a \le (\log X)^A$.*

- **Direct Lean 4 Hook:** Any proof of `BS_all` **immediately** triggers our already-verified theorem `multiplicity_isLittleO_sqrt_log_of_allPrimes_bsa` in [AllPrimesSmoothness.lean](../SingmastersConjecture/Outer/AllPrimesSmoothness.lean) to yield $N(t) = o(\sqrt{\log t})$ globally.
- **Equivalence to Famous Open Problems:**
  - **Erdős Problem #683:** $P^+(\binom{n}{k}) \ge \min(n - k + 1, k^{1+c})$ at $k \asymp \log n$ (where we need $P^+ > k^{2A}$, whereas Ramachandra–Shorey–Tijdeman / Langevin stall at $k\log k \cdot \frac{\log_2 k}{\log_3 k}$).
  - **Tao (`arXiv:2603.27990`, Mar 2026) eq. (4.4):** Our primorial-like blocks sit at *literally* Tao's hardest $F_3$ regime $a \asymp H\log N$, where Tao stops at $x^{1/2+o(1)}$ and writes that going further requires *"breaking the infamous square root barrier in sieve theory, which we do not know how to do."*
  - **BNPZ26 (`arXiv:2605.21221`, May 2026) Remark 1.6:** Shares the exact same phase transition $k \asymp \log n$ (Vinogradov/MRSTT/BNPZ26 positive theorems all require $k \ge \exp((\log n)^{2/3+\varepsilon})$).
  - **Exact $3/4$ Pole Collision (`VI.5`):** Cramér prime gaps only apply for $m \gg L^{2/3}$ (FGKMT prime-free intervals exceed $\log n$ unconditionally), Pascadi (`arXiv:2505.00653`) smooth APs require $\kappa \ge 50.3 \gg 2A \in [1.5, 8]$, and even the optimal Robert–Stewart–Tenenbaum exponential-$abc$ conjecture stalls at $L^{3/4-o(1)}$ — colliding at exact exponent $3/4$ with our Sylvester–Hadamard relation-lattice pole (`V.7`).

---

## 3. Audited Campaign 5 Breakthrough: Multi-Column Absolute Irreducibility + Uniform BCK/CCDN (Crushing Leshem–Sayag `arXiv:2611.34736`)

While pointwise $o(\sqrt{\log t})$ sits behind Doors A and B (and pointwise leak-back from density/moments is rigorously **closed** by the $h$-Tuple Curve Fallacy `VI.7`), Campaign 5 produced an **unconditional, independently audited breakthrough** in exceptional-set density, high-multiplicity rare sets, and exact moments that surpasses Leshem–Sayag (`arXiv:2611.34736`, Nov 25, 2026) across every theorem — and is **ready for Lean 4 formalization** directly on top of [Irreducibility.lean](../SingmastersConjecture/Outer/Irreducibility.lean) and [Density.lean](../SingmastersConjecture/Outer/Density.lean).

### 3.1 Core Algebraic & Geometric Theorems (Audited, Zero Gaps)

1. **Theorem 2.1 (Multi-Column Absolute Irreducibility & Exact Degree):**
   *For every $H \ge 2$ and every strictly increasing sequence $2 \le m_1 < m_2 < \dots < m_H$, the affine fiber-product curve*
   $$C_{m_1, \dots, m_H} \;:\; \binom{X_1}{m_1} = \binom{X_2}{m_2} = \dots = \binom{X_H}{m_H} \;\subset\; \mathbb{A}^H_{\mathbb{Q}}$$
   *is **geometrically (absolutely) irreducible** of exact projective degree $d = m_2 m_3 \cdots m_H$.*
   - **Self-contained proof blueprint (reusing [Irreducibility.lean](../SingmastersConjecture/Outer/Irreducibility.lean)):**
     1. *Monodromy:* Odd $m \ge 3$ has injective real critical values (`odd_descFactorial_critical_values_injective`), hence is indecomposable with primitive monodromy containing an $m$-cycle (at $\infty$) and a simple transposition (at any finite critical value), giving $G_m = S_m$ by Jordan's theorem. Even $m = 2k \ge 4$ factors as $f_{2k}(X) = g_k((X - \frac{2k-1}{2})^2)$, where $g_k$ has strictly distinct critical-value magnitudes (`strictAntiOn_abs_eval_critPt`), giving $\operatorname{Gal}(\widetilde{\mathbb{C}(w)}/\mathbb{C}(T)) = S_k$ with $g_k'(0) \neq 0$ and quadratic ramification at $w = 0$ over $T_0(2k) = \frac{(-1)^k}{2^{4k}}\binom{2k}{k}$.
     2. *Uniform midpoint separation:* For all even $2r < 2k$, $|T_0(2r)| > 4^{k-r}|T_0(2k)|$. For all odd $2r-1 < 2k$ ($r \le k$), evaluating at $x = r - \frac{3}{2}$ (`abs_eval_le_abs_eval_critPt`) gives $|f_{2r-1}(\xi_{r-2})| \ge \frac{4r}{2r-1}|T_0(2r)| > 2|T_0(2k)|$. Hence $T_0(2k) \notin \bigcup_{m < 2k} B_m$ unconditionally.
     3. *Inductive linear disjointness $[K_{m_i} L : L] = m_i$:*
        - Small $m_i \le 8$: exact resultant $\gcd(R_m(T), R_n(T)) = 1$ verified for all $2 \le m < n \le 30$, so $B_m$ are pairwise disjoint and Riemann–Hurwitz ($\pi_1(\mathbb{A}^1_{\mathbb{C}}) = \{1\}$) gives disjointness.
        - Odd $m_i \ge 5$: $A_{m_i}$ is larger than every simple composition factor of $\operatorname{Gal}(\widetilde{L}/\mathbb{C}(T)) \le \prod_{j < i} G_{m_j}$.
        - Even $m_i = 2k \ge 10$: $A_k$ can occur in the subdirect product $\Gamma = \operatorname{Gal}(\widetilde{L}/\mathbb{C}(T))$ at most once (only from $G_k$ if odd $k \in \{m_j\}$). Since $B_{g_k}$ is asymmetric around $0$ while $B_k = -B_k$ (`eval_critPt_reflect`) and $|B_{g_k}| = |B_k| = k-1$, there exists $b \in B_{g_k} \setminus B_k$; a loop around $b$ lies in $H := \ker(\Gamma \to G_k) \triangleleft \Gamma'$ (which has no $A_k$ composition factor, forcing trivial image in $S_k$) yet acts as a transposition in $\widetilde{\mathbb{C}(w)}$, contradiction! Thus $[L(w):L] = k$, and midpoint separation forces $[L(u):L(w)] = 2$.
     4. *Integral domain & degree:* Coordinate ring $R = \bigotimes_{\mathbb{C}[T]} \mathbb{C}[X_i]$ injects into the field $K_{m_1}\cdots K_{m_H}$; above $T = \infty$, $X_1$ has strictly steepest pole order, giving total degree $m_2 \cdots m_H$. (Independently checked by $\mathbb{F}_p$ point counts on 30 tuples up to genus 2215: $N_p/p \in [0.958, 1.081]$.)

2. **Theorem 2.2 (Zero-Overhead Birational $\mathbb{A}^2$ Projection + Uniform BCK/CCDN):**
   There exists $(\lambda_2, \dots, \lambda_H) \in \{1, \dots, d^2\}^{H-1}$ such that $Z_\lambda = \sum_{i=2}^H \lambda_i X_i$ generates $K_{m_1}\cdots K_{m_H}$ over $\mathbb{C}(X_1)$, yielding an absolutely irreducible plane curve $C'_\lambda \subset \mathbb{A}^2_{\mathbb{Q}}$ of exact degree $d = m_2 \cdots m_H$. Every $t \le x$ represented in columns $(m_1, \dots, m_H)$ maps **injectively** into $C'_\lambda(\mathbb{Z}, B)$ with $B = (H-1)d^2 m_H x^{1/m_1}$ ($B^{1/d} \le 4.33\, x^{1/(m_1 \cdots m_H)}$). Applying BCK Corollary 8 (`arXiv:2401.03982`, 100% uniform in curve coefficients!) and CCDN Theorem 3 (`arXiv:1904.13109`, plus Corollary 5.2.4 when $\gcd(r, s) = 1$) gives, with **absolute constants $c_1, c_2$ independent of $H$ and $m_i$**:
   $$\#\{t \le x : \text{rep. in cols } m_1 < \dots < m_H\} \;\le\; \min\!\Bigl(c_1\, d^2 x^{\frac{1}{m_1 \cdots m_H}} (\log B)^{12},\;\; c_2\, d^3 x^{\frac{1}{m_1 \cdots m_H}} (\log B + d)\Bigr).$$

### 3.2 Verified Quantitative Improvements Over Leshem–Sayag (`arXiv:2611.34736`)

| Target Quantity | Leshem–Sayag (`2611.34736`) / Prior Best | **Campaign 5 Unconditional Bound (Audited)** | Gain |
| :--- | :--- | :--- | :--- |
| Effective $N(t) \ge 5, 6$ (no Faltings/Rémond) | $O_\varepsilon(x^{1/6+\varepsilon})$ (Thm 1.1(1)) | **$O(x^{1/14})$** *(zero $\log x$, zero $\varepsilon$ via CCDN Cor 5.2.4 on $(2,7)$!)* | $2.33\times$ exponent + drops $\log x, \varepsilon$ |
| Effective $N(t) \ge 7, 8$ | $O_\varepsilon(x^{1/12+\varepsilon})$ | **$O(x^{1/105}\log x)$** *(minimizer $(3,5,7)$ with 9 `solvedPairs`)* | **$8.75\times$** exponent ($3\times$ over `Density.lean`) |
| Effective $N(t) \ge 9, 10$ | $O_\varepsilon(x^{1/20+\varepsilon})$ | **$O(x^{1/840}\log x)$** *(minimizer $(3,5,7,8)$)* | **$42\times$** exponent |
| Effective $N(t) \ge 2H+1$ (general $H$) | $O_{H,\varepsilon}(x^{1/(H(H+1))+\varepsilon})$ | **$O_H(x^{1/(H+1)!}\log x)$** *(even with 0 solved pairs!)* | **Factorial vs. quadratic** decay |
| Sub-polynomial $A_H(x)$ (with Rémond) | $\exp\!\left(\frac{2\log x}{(\log\log x)^{1/4}}\right)$ (Thm 1.1(2)) | $\exp\!\left(\frac{((\log 5)^{1/4}+o(1))\log x}{H!\,(\log\log x)^{1/4}}\right)$ | **$3.55\times$** ($H=2$), **$10.65\times$** ($H=3$), **$42.6\times$** ($H=4$) |
| High-multiplicity $N(t) \ge (\log t)^\alpha$ ($0 < \alpha < \frac{1}{2}$) | $x^{o(1)}$ via $A_2(x)$ | $O_\alpha\!\left((\log x)^{\min(5h-3,\, 3h+11-12\alpha)}\right)$ ($h = \lceil 1/\alpha\rceil$) | **Polylogarithmic in $x$** ($(\log x)^{12}$ at $\alpha = \frac{1}{3}$) |
| Near-ceiling $N(t) \ge c\sqrt{\log t}$ | $x^{o(1)}$ | **$O_c((\log x)^7)$** *(and $O(1)$ for $c > 420$)* | Exponential drop |
| Sub-polylog $N(t) \ge C\sqrt{\log\log t}$ | $\exp\!\left(\frac{2\log x}{C\sqrt{\log_2 x}}\right)$ | $\exp\!\left(\frac{\log x}{\exp((C/4+o(1))\sqrt{\log_2 x}\log_3 x)}\right)$ | Super-polynomial denominator gain |
| Moments $\sum_{2 \le t \le x} (N(t)-2)^k \sim 2^k\sqrt{2x}$ | Fixed $k$ (Thm 1.2(1)) | Unconditional up to **$k \le (1-\varepsilon)\frac{\log x}{\log\log x}$** | Exponentially growing moments |
| Exponential moment $\sum_{t \le x} e^{\theta N(t)} \sim e^{2\theta} x$ | $\theta = O((\log_2 x)^3/\log_3 x)$ (Kane) | Unconditional up to **$\theta \le \frac{1-\varepsilon}{420}\sqrt{\log x}$** | Matches pointwise $\sqrt{\log t}$ frontier |

*(Note on finite splitting for fixed-$H$ effective bounds: split at $M_H = P_{\min}(H) + 1$ so the tail $P_{M_H}(x) \ll_H x^{1/M_H} = o(x^{1/P_{\min}(H)})$ and the tuple sum stays finite; do not sum BCK/CCDN over all pairs up to $\log_2 x$, which introduces a $(\log x)^6$ prefactor. Also note Rémond's asymptotic branch activates only at $x \ge \exp(e^{1024}) \approx 10^{10^{444}}$, whereas BCK/CCDN needs no double-exponential threshold.)*

---

## 4. Complete 63-Path Closed-Paths Barrier Ledger (Campaigns 1–5)

Every path below has been mathematically analyzed and (where applicable) numerically stress-tested against explicit adversarial witnesses ($L := \log t$, $M \asymp \sqrt{L}$). **Do not reopen any path below unless you identify a concrete mathematical gap in the cited obstruction.**

### Family I: Archimedean Interpolation, Hermite–Padé, Hybrid Adelic Determinants, & Arakelov Geometry (`I.1`–`I.9`)

| ID | Vetted Approach / Mechanism | Target Regime | Exact Mathematical Wall / Obstruction | Sharpness Witness / Counterexample |
| :--- | :--- | :--- | :--- | :--- |
| **`I.1`** | Fixed-degree ($d_n \ge 2$) 1D Archimedean Bombieri–Pila + Hermite–Padé + Pólya ECT | $m \ge C_*\sqrt{L}$ | $\Delta_M(d_n) \asymp M^{\frac{d_n-1}{d_n+1}} L^{\frac{1}{d_n+1}} \implies \Theta(\sqrt{L})$ global sum for all fixed $d_n \ge 2$; Step A vacuous below $M_{\min}^{(A)}(d_n) > \sqrt{e(d_n+1)L}$ | Multi-degree Szegő infimum is $27.07\sqrt{L}$ (Lean record `420√L`) |
| **`I.2`** | Pure linear ($d_n = 1$) 1D Archimedean Bombieri–Pila | $[C_*\sqrt{L}, L^{2/3}]$ | Decay exponent $\frac{d_n-1}{d_n+1}\big|_{d_n=1} = 0$; each dyadic shell gives $\Theta(\sqrt{L})$, diverging globally to $\Theta(\sqrt{L}\log L)$ | Usable only on bounded ratio $[42\sqrt{L}, 2688\sqrt{L}]$ inside hybrid bound |
| **`I.3`** | Growing-degree ($d_n \to \infty$) BP + all-order Hermite–Padé | $m \asymp \sqrt{L}$ | Step A floor $M_{\min}^{(A)}(d_n) > \sqrt{e(d_n+1)L} \to \infty$; jointly with Step C, $M_{\min}^{(A+C)}/\sqrt{L} \ge \exp(\Omega(d_n))$ or $d_n/\sqrt{\log d_n}$ | Even with uniform $K_{\mathrm{op}}^{(d_n)} \le 4.3543$, growing $d_n$ worsens the $\sqrt{L}$ floor |
| **`I.4`** | Complex Bernstein ellipse / Joukowski potential theory | $m \le C\sqrt{L}$ | Branch cut $\operatorname{Re}(z) \le 0$ of $\log\Gamma(z+1)$ caps Joukowski parameter $\rho_{\max} \sim 4M/\Delta$; potential floor $M_{\min}^{\mathrm{Bern}} \ge \sqrt{2L}$ | Saves only a constant factor, never the $1/2$ exponent |
| **`I.5`** | Pure Archimedean Arakelov / Bost slope inequality on jet bundles | $m \asymp \sqrt{L}$ | Evaluation map $\varphi_r : \overline{E} \to \bigoplus\mathcal{J}^k$ yields slope inequality **term-by-term identical** to shifted-binomial BP determinant | Archimedean Green's function $\log(\Delta/(4R))$ matches Chebyshev–Vandermonde (`0` exponent gain) |
| **`I.6`** | Multivariate BP / Faltings product / Roth–Dyson index on $C_t^r$ | $r$-fold product $C_t^r$ | Tensor dimension $D^r$ vs simplex volume cancels $r$ under $r$-th roots; Faltings/Roth zero-estimates require $h(P_{a+1})/h(P_a) \gg d_a$ | All mesoscopic rows share comparable height $h(n_a) \asymp \sqrt{L}$ |
| **`I.7`** | Algebraic 2-term & $m_1$-term Riemann–Roch Padé on $C_{m_1, m_2}$ | $m_1 < m_2 \asymp \sqrt{L}$ | 2-term Siegel height $\ge m_1 m_2 N\log m_2 \gg N\log u_1$; $m_1$-term RR inflates Siegel exponent to $\frac{m_1 K}{K-g} > m_1$ (excess $+g\log u_1$) | Exact Padé remainder at $(3,4), N=1$ has denominator $\operatorname{lcm} = 34{,}918{,}884{,}000$ |
| **`I.8`** | Hybrid adelic / global determinant on $C_t$ (BCK / Salberger / Heath-Brown) | $m \asymp \sqrt{L}$ | $C_t$ is **$p$-adically 2-dimensional** ($\mu_P = D$); forced supply $O(D\log s)$/pt vs Archimedean need $\frac{D-1}{2}\sqrt{L}/\varepsilon$; Shadow Nullstellensatz (`Thm A/A'`), filtered degree $\ge x_1$ (`Lem B`), $\Psi=(y)_{x_1}/t$ loses $3.3\text{–}175\times$ | 567 exact curve determinants + oracle column-min test (`X_res2 > 0` for all $\varepsilon \le 0.5$); algebraic curves inherit 683–2248 nats while $C_t$ inherits 0 for $q > x_1$ |
| **`I.9`** | Adelic Lucas / carry-duality / two-step Bombieri–Vaaler shift elimination & mod-$q^2$ lifts | $m \asymp \sqrt{L}$ | Birkhoff–von Neumann + CN yield $v_q(\det)=0$ across all $q \mid t$; carry-duality cap $v_p(m) + v_p\binom{m-1}{r} \le \lfloor\log_p m\rfloor$ sums to $\le 2M \ll L$; two-step elimination recovers $\theta = 3/4$ (`V.7`); mod-$q^2$ lift still leaves $m^W$ CRT lifts | `200/200` full-rank primes mod $q$; `301,485/301,485` Kummer cap checks |

### Family II: Difference-Algebraic, Runge, Puiseux, & Runway Eliminations (`II.1`–`II.4`)

| ID | Vetted Approach / Mechanism | Target Regime | Exact Mathematical Wall / Obstruction | Sharpness Witness / Counterexample |
| :--- | :--- | :--- | :--- | :--- |
| **`II.1`** | Classical & generalized Runge's method on $C_{m, m+\delta}$ | All $m \ge 2, \delta \ge 1$ | Top form $(m+\delta)_\delta x^m - y^{m+\delta}$ is irreducible over $\mathbb{Q}$ (`#Q-orbits at ∞ = 1`) by Capelli + Erdős–Selfridge (1975); $\operatorname{ord}_\infty(P|_C) \le 0$ | Lean-verified for $\gcd(m,\delta)=1$ in [ShiftedFactorIncidence.lean](../SingmastersConjecture/Outer/ShiftedFactorIncidence.lean); `0/160` reducible |
| **`II.2`** | Centered Puiseux / fractional-binomial series & $u/v$ rational approximation | $m \sim C\sqrt{L}$, $\delta = O(1)$ | Leading term $v(v^\delta/(m+\delta)_\delta)^{1/m}$ is an irrational $m$-th root with conjugate norm $m^2 v^{m+\delta-2} \ggg 1$ | At $(15,16)$, $n_2 = 2296$ gives $n_1^{\mathrm{real}} = 3193.00000308$ |
| **`II.3`** | Overlapping-factorial ("Runway") cancellation $(n_1)_m / (n_2)_{m+\delta}$ | $m < (1-o(1))\frac{L}{\log L}$ | Overlap $n_1 - n_2 < m$ requires $m \ge (1-o(1))\frac{L}{\log L}$; at $m \sim C\sqrt{L}$, $h \asymp e^{\sqrt{L}/C} \ggg m$ | At $L=10^4, m=300, \delta=1$: $h = 3.41\times 10^{15} \ggg 300$ (`0` shared factors) |
| **`II.4`** | Shifted-power / superelliptic reduction of $(x)_m$ | $m \ge 3, m \ne 4$ | $(x)_m + c = Q(x)^r \iff r = 2 \land m \in \{2, 4\}$ (Lean-verified in [Irreducibility.lean](../SingmastersConjecture/Outer/Irreducibility.lean)) | Only $(x)_2$ and $(x)_4 = (x^2-3x+1)^2 - 1$ are shifted powers |

### Family III: Linear Forms in Logarithms & Quantitative Subspace Theorem (`III.1`–`III.3`)

| ID | Vetted Approach / Mechanism | Target Regime | Exact Mathematical Wall / Obstruction | Sharpness Witness / Counterexample |
| :--- | :--- | :--- | :--- | :--- |
| **`III.1`** | Hyperelliptic 2-descent ($m_1 \in \{2,4\}$ vs growing $m_2$) + Matveev | $m_1 \in \{2,4\}, m_2 \to \infty$ | Splitting field degree $D \sim m_2^2$, unit rank $r \sim \frac{1}{2}m_2^2 \asymp L$; Matveev blows up as $\exp(C m_2^2\log m_2)$, capping $m_2 \ll (\log_2 t/\log_3 t)^{1/3}$ | Unit-rank explosion defeats Matveev by $\exp(\Theta(L\log L))$ |
| **`III.2`** | Multi-column zero-sum lattice + Matveev / conjectural Lang–Waldschmidt | Any $k \ge 2$ cols in $[c\sqrt{L}, C\sqrt{L}]$ | Exact floor $S_+(\mathbf{c})/G(\mathbf{c}) \ge 2/m_{i_{\max}}$ (`zero_sum_height_floor` in `Irreducibility.lean`) caps $|\Lambda^{1/G}| \ge e^{-2\sqrt{L}/C}$, failing even Lang–Waldschmidt ($e^{-C_0 L/\log L}$) | Misses conjectural Lang–Waldschmidt by $\Omega(\sqrt{L}/\log L)$ (`0` violations on `21,798` vectors) |
| **`III.3`** | Quantitative Subspace Theorem (leading-power, $r$-jet, & $S_t$-unit) | $m_1 < m_2 \asymp \sqrt{L}$ | $r$-jet exponent $S_i/K_i = \frac{1}{2} + \frac{r}{m_i(2r-1)} \le \frac{5}{6} < 1$ ($m_i \ge 3$); $S_t$-unit subspace count $7^{2|S_t|} = \exp(\Theta(L/\log L)) \ggg \sqrt{L}$ | $|S_t| = \omega(t) \sim L/\log L$ blows up Evertse–Schlickewei |

### Family IV: $p$-Adic, $\mathbb{F}_p$, Kummer/Lucas Carry Methods, & Lucas–CRT Squeeze (`IV.1`–`IV.7`)

| ID | Vetted Approach / Mechanism | Target Regime | Exact Mathematical Wall / Obstruction | Sharpness Witness / Counterexample |
| :--- | :--- | :--- | :--- | :--- |
| **`IV.1`** | Single-row Coppersmith / Howgrave-Graham mod $m!t$ | Fixed $m$: $(n)_m \equiv 0 \pmod{m!t}$ | Root size $X = n \ge (m!t)^{1/m} = M_{\mathrm{mod}}^{1/m}$ sits at/above Coppersmith's $M_{\mathrm{mod}}^{1/m-\varepsilon}$ ceiling; dividing by $m!$ breaks $\mathbb{Z}[x]$ monicity | $(x)_m \equiv 0 \pmod{m!}$ holds tautologically for every $x \in \mathbb{Z}$ |
| **`IV.2`** | $p$-Adic Morita $\Gamma_p$, Diamond $\log_p\Gamma_p$, & Strassmann | $m \in [c\sqrt{L}, C\sqrt{L}]$ | Analyticity radius $|z-z_0|_p < p^{-1/(p-1)}$ partitions $[M,2M]$ into $p$ disks; $m \mapsto n_p(m)$ breaks across Kummer carries | Multiplies zero count by $p/(p-1) > 1$, strictly weaker than 1D BP |
| **`IV.3`** | Single-/multi-prime $\mathbb{F}_p$ falling-factorial curves / Weil wall | $m \ge 4, p > m$ | Pair curve $C_{m_1, m_2}(\mathbb{F}_p) = p + O(m_1 m_2\sqrt{p})$ is vacuous for $p \ll L^2$ and proves local solutions exist for $p \gg L^2$ | Local $\mathbb{F}_p$ solutions exist everywhere above $L^2$ |
| **`IV.4`** | Local Kummer/Lucas base-$p$ carry automata & CRT ($p \le 2M$) | $p \le 2M \asymp \sqrt{L}$ | Row base-$p$ depth $\asymp \sqrt{L}/\log p \gg$ column depth $O(\log L/\log p)$, leaving free top digits to engineer any carry vector | Explicit CRT realizes arbitrary $(v_p(t))_{p \le 2M}$ across $[M, 2M]$ |
| **`IV.5`** | Multi-point prime indicator sums ($P \in (2M, M^2]$ & $P > M^2$ VK/Fourier) | $p > 2M$ | $t$ can avoid $(2M, M^2]$ completely; on $P > M^2$, Fourier bandwidth $H \asymp P/M$ exceeds main term $M/\log P$ once $P \gg M^2/\log M$ | Explicit synthetic $t^*$ avoids $(2M, M^2]$ and hits $2\sqrt{L}$ columns |
| **`IV.6`** | Consecutive-block $P^+((X)_k)$ literature, single-block Matveev, & CRT paradox | $k = m \asymp \log X \asymp \sqrt{L}$ | Ramachandra–Shorey–Tijdeman stall at $(\log X)^{1+o(1)}$; Matveev misses by `24,657` orders of mag at $L=10^{10}$; CRT box $m^W \approx e^{L/2}$ matches capacity $n^m = e^L$ | Grimm's conjecture holds vacuously since $\omega(t) \sim L/\log L \gg \sqrt{L}$ |
| **`IV.7`** | **Lucas–CRT Value-Set Squeeze ($I_p(S) \subseteq \{\pm 1\}$)** *(Door A barrier)* | $p \nmid t$, $p \in (2M, CL]$ | Empirically kills Hall adversary at $r^* \approx 2.18\log(3L)$, but blocked unconditionally by 6 barriers: Multiplicative-Shift (error $< 1$), Poisson(1) wall, disjoint LW window, small-prime budget floor, sub-Burgess $M = Q^{1/(2k)}$, i.i.d. Marchenko–Pastur spectrum | See §2 (Door A) for `LSQ(ε)` equivalence & 3 rigorous positive by-products |

### Family V: Multiplicative Sieves, Divisor Incidence, & Relation Lattices (`V.1`–`V.10`)

| ID | Vetted Approach / Mechanism | Target Regime | Exact Mathematical Wall / Obstruction | Sharpness Witness / Counterexample |
| :--- | :--- | :--- | :--- | :--- |
| **`V.1`** | Montgomery Large Sieve & Selberg $\Lambda^2$-sieve $\sqrt{N}$-parity wall | Sieving $n_i \le N \asymp e^{\sqrt{L}/c}$ | Level of distribution $D \le \sqrt{n_1}$ tests $\le \frac{\sqrt{L}}{2c\log L}$ primes, capping $|S| \ll n_1^{1/2+o(1)} \ggg \sqrt{L}$ | Classical $\theta = 1/2$ sieve parity/level barrier |
| **`V.2`** | Gallagher's Larger Sieve & zero-collision shift matrices | $r$ rows $m_1 < \dots < m_r \asymp \sqrt{L}$ | Denominator $\le L(1/m_r - 1/m_1) < 0$; $m_i \ge i$ satisfies Hall's marriage condition, allowing **zero** shift collisions | Explicit $r = 101$ synthesis ($L=10^4, W=1{,}091$): denom $= -50.05$, `max_coll = 0` |
| **`V.3`** | Half-column primes $p \in (m/2, m]$ & cross-scale $(m_1, m_r]$ dichotomy | $m_1 < \dots < m_r \asymp \sqrt{L}$ | $v_p(m_i!) = 1$ does NOT force $p \nmid t$: setting $n_i \equiv m_i \pmod{p^2}$ gives $v_p(\binom{n_i}{m_i}) \ge 1$ at CRT cost $e^{2C\sqrt{L}}$ | Explicit CRT construction matching all $v_p$ for $p \le C\sqrt{L}$ |
| **`V.4`** | Squarefree, $B$-free, & odd-$t$ restrictions via Lucas | Squarefree / odd $t$ | Odd $t$ fixes $\le \log_2(C\sqrt{L})$ bits out of $\frac{\sqrt{L}}{c\log 2}$ bits (entropy ratio $O(\log L/\sqrt{L}) \to 0$) | Central $\binom{2n}{n}$ squarefreeness theorems completely evaporate at $m \asymp \sqrt{L}$ |
| **`V.5`** | Pairwise difference divisibilities $p \mid |n_i - n_k|$ & class merging $Q_v$ | $r$ rows, $p > m_r$ | Position classes fit inside $m_i$ bins of capacity $n_i^{m_i} \approx t$; Hall's theorem allows $j_{i,p} \ne j_{k,p}$ for every $p$ | Constructive shift matrix sets equal-shift gcd $= 1$ across all $\binom{101}{2}$ pairs |
| **`V.6`** | Uncentered & centered `Theorem R` relation-lattice Minkowski floor | Primorial-smooth $t$ ($q \le c_0 L$) | Eliminating $r \asymp \sqrt{L}$ centered rows requires prime-power scale $q \gg L^{5/4}$, missing $q \sim L$ | Explicit vectors achieve Minkowski product below $\log u_1$ for $q \le L^{5/4-\varepsilon}$ |
| **`V.7`** | Sylvester–Hadamard $\theta = 3/4$ linear wall & Veronese $d \ge 2$ collapse | Centered linear / degree-$d$ `Lemma V` | $\|J_q^{(1)}\|_2 \asymp r^{1/2}M \asymp L^{3/4}$ requires $q > L^{3/4+\delta}$ ($\theta = 3/4$); degree $d \ge 2$ worsens norm to $L^{(2d+1)/4} \ge L^{5/4}$ | Exact Gram singular-value floor $\sigma_{\min} \asymp L^{3/4}$ |
| **`V.8`** | Smooth-remainder $u_j v_j = x - j$ / Baker–Shorey / Evertse $S$-unit wall | $n_i - j = u_{i,j} v_{i,j}$ | At $Y \asymp L$, every $n_i - j$ can already be $Y$-smooth ($u_{i,j} \equiv 1$); Evertse blows up as $\exp(C\pi(Y))$ | Baker–Shorey stalls at $Y \le (\log n_i)^{1+o(1)} \asymp L^{1/2+o(1)}$ |
| **`V.9`** | Multi-row multiplicative kernel $\ker(E^T)$ Minkowski flooding & $e$-vs-$2$ wall | $N_{\mathrm{elem}} = \sum m_i \gg P$ | Un-subsampled shell flooded ($(8c^2 L)^r \ggg n_r$); $H$-separated blocks need $\log(C/c) \ge \frac{5}{2}+\sqrt{6} \approx 4.95$ vs quadratic-cancellation cap $\log 2 \approx 0.693$ (**$7.14\times$ clash**) | Explicit $d=2$ cancellation at $m_2 = 2m_1$: $n_1/n_2^2 \approx \frac{e}{4m_1} \ll m_r^3$ |
| **`V.10`** | Intra-block balanced kernel $\mathcal{V}_0 \cap \ker(E^T)$ (moment killing, Cramer, Padé) | $\Lambda_0 = \mathcal{V}_0 \cap \ker(E^T)$ | Universal ratio $\frac{\log B(S)}{\log B_{\min}(m_r, S)} \ge (1-o(1))\frac{P}{m_r} = \Omega(\frac{\sqrt{L}}{\log L}) \to \infty$ for **all** $S$ and **all** weights $D_W$; Cramer cofactor $\ge \frac{5}{4}\log n_{r'}$ | Verified across `207` discrete-Legendre Gram determinants (`0` mismatches) |

### Family VI: Arithmetic Geometry, Conditional Conjectures, & Density Leak-Back (`VI.1`–`VI.7`)

| ID | Vetted Approach / Mechanism | Target Regime | Exact Mathematical Wall / Obstruction | Sharpness Witness / Counterexample |
| :--- | :--- | :--- | :--- | :--- |
| **`VI.1`** | Quantitative Faltings (Rémond), Uniform Mordell (DGH/Kühne), & `Theorem G` average | $C_{m_1, m_2}$ & $t \le T$ | DGH/Kühne gives $\exp(\Theta(L\log L))$ points/curve; `Theorem G` $\sum_{t \le T}\binom{N_{\mathrm{outer}}(t)}{2} \ll (\log T)^{5/2}$ still allows $1$ outlier of multiplicity $\sqrt{\log T}$ | $\binom{\sqrt{L}}{2} = \Theta(L) \ll L^{5/2}$ |
| **`VI.2`** | Caporaso–Harris–Mazur & Vojta's conjecture genus-dependence barriers | $C_{m_1, m_2}$ ($g \asymp L$) | CHM bounds $|C(\mathbb{Q})| \le B(g)$ with $g \asymp L \to \infty$; Vojta allows $h(n_1) \asymp \sqrt{L}$ since curve height is $O(L^{3/2})$ | **Pairwise Curve Fallacy:** $r$ reps put $\le 1$ point on each of $\binom{r}{2}$ distinct curves |
| **`VI.3`** | Cramér / Granville prime gaps & Hardy–Littlewood $k$-tuple conjectures | Prime in $(n-m, n]$ | Cramér ($p_{k+1}-p_k \ll (\log p_k)^2$) only fires when $m \gg L^{2/3}$; at $m \asymp \sqrt{L}$, $m \asymp \log n \lll (\log n)^2$ | FGKMT (2016) prove prime-free intervals $> m$ **exist unconditionally** |
| **`VI.4`** | Single-block `BS(A)` Dickman / Hildebrand–Tenenbaum smoothness barrier | Block $(n-m, n]$, $m \asymp \log n$ | Needs ruling out $(\log X)^{2\gamma}$-smooth dominance for all $\gamma$, whereas unconditional bounds stall at $\kappa = 1$ (`IV.6`) | Saddle-point probability $t^{-1/(2\gamma)}$ stays nonzero without multi-block coupling |
| **`VI.5`** | Standard $abc$, Baker log-$abc$, & RST (2014) exponential-$abc$ pole collision | $(n-j_1)-(n-j_2)=j_2-j_1$ | Standard $abc$ & log-$abc$ allow $p \le L$; **RST exponential-$abc$** forces $P^+((n)_m) \gg L^{3/4-o(1)}$, colliding **exactly at $3/4$** with `V.7`! | Only a sub-$\sqrt{\log R}$ conjecture beyond RST's theoretical optimum crosses $L^{3/4}$ |
| **`VI.6`** | Balog–Wooley (1998) smooth-string existence guardrails | Smooth-free short intervals | Infinitely many blocks of $k \ll \frac{\log x}{\log\log x}$ consecutive $x^\varepsilon$-smooth integers exist unconditionally | Forbids naive smooth-interval conjectures stronger than $k \asymp \log x, y = (\log x)^{2+\delta}$ |
| **`VI.7`** | Pointwise leak-back from Multi-Column BCK / localized moments | $[T, T+H]$ & $C_{m_1,\dots,m_h}$ | **$h$-Tuple Curve Fallacy:** every curve count allows $\ge 1$ pt/curve, and one outlier $t_0$ places $\le 1$ pt on each of $\binom{r}{h}$ distinct curves; short intervals degenerate | No additive/multiplicative shift invariance of $\binom{n}{m}$ to amplify a single $t_0$ |

### Family VII: Tao (`arXiv:2603.27990`) & Tao–Teräväinen (`arXiv:2512.01739`) Consecutive-Integer Anatomy (`VII.1`–`VII.4`)

| ID | Vetted Approach / Mechanism | Target Regime | Exact Mathematical Wall / Obstruction | Sharpness Witness / Counterexample |
| :--- | :--- | :--- | :--- | :--- |
| **`VII.1`** | Tao `2603.27990` $F_3$ factorial-kernel intervals | $m \asymp \log n$, $P^+ \le L^A$ | Our bottleneck *is* Tao's hardest regime eq. (4.4) $a \asymp H\log N$; Lemma 4.3 coefficients $= e^{\Theta(\log n)}$ (vacuous); Thm 1.9 hits square-root sieve barrier $X^{1/2+o(1)}$ (`V.1`) | Tao explicitly states going further breaks the sieve square-root barrier |
| **`VII.2`** | Vinogradov equidistribution (Tao Thm 2.5 / Lemmas 3.1, 4.2) | Prime support $P \le L^A$ | Needs $P \ge \exp((\log n)^{2/3+\varepsilon})$ vs our $P \le (\log n)^{2A}$ | Off by factor $10^{916}$ at $L = 10^{10}$ |
| **`VII.3`** | Tao §6 anti-sieve & §5 character sums | Primorial-like blocks | Needs $\ge 1000$ random large prime factors $z^{1+o(1)}$ (absent); moment order $k_{\max} = k^*/m$; density-only log-power saving | $k^*/k_{\max} = m$ shortfall (`100×` at $L=10^4$, `10^5×` at $L=10^{10}$) |
| **`VII.4`** | Tao–Teräväinen `2512.01739` / Pilatte decoupling / Maynard sieve | Consecutive smooth/$\omega$ | Two points, almost-all scales, $u \le c\log_2 x/\log_3 x \approx 4.7$ vs our $u \approx 2172$; Maynard is existence-only; Erdős #679 explicitly out of reach | Main term $\varrho(u)^2 = 10^{-16454}$ drowned by $(\log x)^{-c}$ error |

### Family VIII: Sum-Product, Unlikely Intersections, & Prime-Block Graph (`VIII.1`–`VIII.4`)

| ID | Vetted Approach / Mechanism | Target Regime | Exact Mathematical Wall / Obstruction | Sharpness Witness / Counterexample |
| :--- | :--- | :--- | :--- | :--- |
| **`VIII.1`** | Sum-product, convexity, HRSZ few-primes, Pálvölgyi–Zhelezov, Mudgal higher energy | $U = \bigcup B_i$, $|U| \asymp L$ | $B_i$ is exact $k$-fold mult. Sidon; $\bar{\omega} \asymp \frac{\sqrt{L}}{\log L} \ggg (\log|U|)^{1-\varepsilon}$ violates HRSZ; $\Psi_S(n_1^k) \gg \binom{|U|+k}{k}$ | Scale-invariant witness $B = \{1,\dots,|U|\}$ strictly dominates $U$ on both $|B+B|$ and $\tau(\prod B)$ |
| **`VIII.2`** | Subset-product pigeonhole ($2^{|U|} > \tau(\prod U)$) & Prouhet–Tarry–Escott | $|U| > \frac{L}{2\log 2}$ | Exact $\{-1,0,1\}$ moment-killing relations in $\mathcal{V}_0 \cap \ker(E^T)$ hit multi-scale cascade $e^{\Theta(\sqrt{L}\log L)} \ggg n_{i^*}$ at all $K \le K_{\max}$ | Verified at $L = 10^6\text{–}10^{16}$; subsampling reproduces `V.9`–`V.10` |
| **`VIII.3`** | Campagna–Dill–Wilms `2607.15741`, BCZ/CZ GCD, hyperplane mult. dep. `2510.10855` | $S$-smooth blocks ($|S| \asymp L/\log L$) | `2607.15741` targets mod-$p$ units (not zeros) & incurs $2^{n-2}$; BCZ/CZ excludes $S$ and blows up in $|S|$ (`III.3`); `2510.10855` reduces to $C_{m_1, m_2}$ (`VI.2`) | Consecutive $Y$-smooth pairs achieve $h_{\gcd,S}/h_{\max} = 1.0000$ ($Y \in \{13,29,53,97\}$) |
| **`VIII.4`** | Bipartite prime-block graph $\mathcal{G}$ (KST / spectral) & pairwise GCD diagonals $D_d \mid (n_i-n_k)-d$ | $|U| \asymp L, W \asymp L/\log L$ | $|E| \ll |U|\sqrt{W}$ by $\sqrt{\log L}$; exact multi-block Jensen–Fejér diagonal floor $\sum 1/m_k$ lies below Archimedean cap $\log(n_i-n_k)$ by positive slack $\ge \log\log L - 1 \to +\infty$ | Permuted $\mathrm{AG}(2,q)$ is exact $C_4$-free biregular 2-SV witness; 8-block adversary attains `max_diag = 0.953 <= 1` |

### Family IX: BNPZ26 (`arXiv:2605.21221`) & Pascadi (`arXiv:2505.00653`) Smooth APs (`IX.1`–`IX.3`)

| ID | Vetted Approach / Mechanism | Target Regime | Exact Mathematical Wall / Obstruction | Sharpness Witness / Counterexample |
| :--- | :--- | :--- | :--- | :--- |
| **`IX.1`** | BNPZ26 `2605.21221` Thm 1.2 (positive divisor avoidance) | $m \asymp \sqrt{L}$ | Requires $k \ge \exp((\log n)^{2/3+\varepsilon})$, already inside our `MRSTT2022` interior cutoff $M_0 = 32L/(\log L)^{4/3}$ | At $L=10^{12}$, $\log k_{\min} \ge 10^4$ vs $\log m = 13.82$ |
| **`IX.2`** | BNPZ26 §§5–10 bilinear Kloosterman & $q$-vdC in reverse | $k = m \asymp \log X$ | 5 quantitative walls: no $n$-averaging, $k! \ggg X$, sieve dim $\kappa = k$ kills `Lem 7.1`, $k^{\omega(d)}$ explodes union bound, $\tau_k(F)$ loses $S^1$ in `Lem 9.2` & $q$-vdC saving $e^{-\Omega(\sqrt{L})}$ | BNPZ26 §5 covering instead *strengthens* small-prime adversaries ($M_k < n_i$ for $c < 1/\sqrt{3}$) |
| **`IX.3`** | Pascadi `2505.00653` unconditional $x^{5/8-o(1)}$ smooth-number distribution | $y = (\log X)^{2A}$, $A \in [3/4, 4]$ | Bare LP ceiling $\kappa_{\min} = 2/\delta_{\max} \ge 50.3$ (true $C(\varepsilon) > 10^3$), missing Singmaster window $\kappa = 2A \in [1.5, 8]$; $k \ge 3$ consecutive terms stay capped at $Q \le X^{5/8}$ | Even at $A = 20, L = 10^8$, leaves $e^{9593.8} \ggg 10^4$ smooth blocks |

### Family X: Multi-Point Coppersmith, ACD/CRT Decoding, & Finite-Place Arakelov (`X.1`–`X.6`)

| ID | Vetted Approach / Mechanism | Target Regime | Exact Mathematical Wall / Obstruction | Sharpness Witness / Counterexample |
| :--- | :--- | :--- | :--- | :--- |
| **`X.1`** | Full-box multi-point Coppersmith $(T, f_1(x_1),\dots,f_k(x_k))^K$ | $k \ge 1$ rows, any $K$ | Every nonzero $P \in I^K$ has weighted sup-norm $\ge T^K$ (`Thm 2`); exchange rate $\log T/(L + \log m!) < 1$; tensoring worsens deficit by $\approx L/2$ per row | `828/828` exact `fpylll` LLL runs hit `min norm = T^K` identically |
| **`X.2`** | Approximate common divisors / CRT list decoding on a block | Position classes $Q_a \mid n - a$ | $T$-exponent $K(K+1)/(2(d+1)) - K/m \ge 0$ for all $d < m$; crossover $m^* = \sqrt{L/\log m^*} = 0.31\text{–}0.50\sqrt{L}$; sits exactly at Johnson radius, short by $\log m!/L$ | `26,952` LLL vectors on 400 real blocks: all whole-block vanishing vectors have degree $m$ |
| **`X.3`** | $J$-adapted Veronese / nonlinear orthogonal lattice | Vanishing on actual $\omega$ residue vectors $J_q$ | Triggers with margin `+0.29L` to `+0.58L` (quadrics suffice for $r = \sqrt{L}$), **but** congruence lattice is tautologically $\{P : T \mid P(n)\}$, returning only ideal of $n$; $\theta_d = (2d+1)/4$, $A_d^{\mathrm{HC}} \ge A_1^{\mathrm{HC}}$ (linear optimal, ratio $\ge 10/9$) | Random $J'$ certifies `75/75` (to $1.5 T^{1/m}$) & `4/4` (to $5.6 T^{1/m}$); contradiction needs a zero estimate for true $J$ (= CRT restatement) |
| **`X.4`** | Two-row curve covers of the residue grid (footprint LP) | $[0, m_i) \times [0, m_k)$ | Footprint bound makes uniform weight an exact fractional model; every dominance-certified cover costs $\ge L$ | `1500` polynomial footprint checks, `0` violations |
| **`X.5`** | Prime-indexed lattice $\Lambda_T \subset \mathbb{Z}^{\omega + 1}$ | All $\omega \sim L/\log L$ primes | Minkowski-II constant $(\omega+1)! = T^{0.65\text{–}0.82} \to T^{1-o(1)}$ | Absorbs the entire modulus $T$ |
| **`X.6`** | Arakelov slope with finite places at $q \mid t$ | Determinants, box jets, $J$-sections | Determinants: finite term $= 0$ worst-case; box-divisor jets: rate $< 1$; $J$-adapted sections beat archimedean cost ($\times 42$) but target $n \in \mathbb{Z}^r$ has rank 1 | Slope inequality gives only kernel containment $\subset \ker(\mathrm{ev}_n)$ |

### Family XI: Blue-Sky Wildcards ($\Gamma$-Curvature, Huxley, o-Minimality, $\mathbb{F}_p$ Poly, Entropy) (`XI.1`–`XI.6`)

| ID | Vetted Approach / Mechanism | Target Regime | Exact Mathematical Wall / Obstruction | Sharpness Witness / Counterexample |
| :--- | :--- | :--- | :--- | :--- |
| **`XI.1`** | $\Gamma$-curvature & near-curve exponential sums (Huxley, B–I, F–T, H–S, B–W) | $m \asymp \sqrt{L}$ | All require $|F^{(k)}| < 1$, whereas $\log|F^{(k)}| \approx \lambda x + k\log\lambda > 0$; non-exponential curvature $2L/m^3$ *increases* $|\Delta^k F|$ vs $2^x$ | Exact 400-digit $F$: no $k \le 3m$ achieves $|\Delta^k F| < 1$ for $C \le 0.9$ |
| **`XI.2`** | Pure analytic curve bounds (**Archimedean Blindness Zone**) | $m \le \sqrt{L/(2\pi)} \approx 0.399\sqrt{L}$ | $G = F + \sum (a_s - F(s))\operatorname{sinc}(z - s)$ is integer on every column and satisfies $|\epsilon/F| \to 0$ on $|z-x| \le \eta x$ iff $\pi\eta(1+\eta) < \lambda$ | Explains rigorously why curve-only methods stop at $\Theta(\sqrt{L})$ despite $n_t \ne 2^x$ |
| **`XI.3`** | Sharp o-minimality (`2603.25380`) / Wilkie $(\log H)^\kappa$ counting | Definable family $\{n_t\}_t$ | Any class containing $2^x$ has $\kappa \ge 1$; trivial bound is already $\le \log H \asymp \sqrt{L}$; $\Gamma$ is non-Pfaffian (Hölder) | Optimal $\kappa = 1$ only reproduces $O(\sqrt{L})$ |
| **`XI.4`** | Higher-degree $\mathbb{F}_p$ polynomial method, slice rank / CLP, Chevalley–Warning | Residues $J_q$ in $\mathbb{F}_p$ | Auxiliary-polynomial capacity $(B+1)^N \le R'$ is tautologically tight; exact vanishing cheap only in degree 1 since $m^2 \asymp q$; CW off by factor $M$ | New exact row–column duality $V_m(p) = \{0\} \cup \{(-1)^{m+y}\binom{p-1-m}{y}\}$ gives near-prime squeeze only of weight $O(\sqrt{L}) \ll 3L$ |
| **`XI.5`** | $r$-way GCD tensor: entropy, Shearer, Marton, Brascamp–Lieb | $A(j_1,\dots,j_r) = \gcd(n_i - j_i)$ | Independent-uniform product coupling saturates but never violates any marginal/diagonal/level-set capacity | Max `(mass/capacity) = 1.0000` over all $c \in \{-2..2\}^6$ with $|\mathrm{supp}| \le 4$ |
| **`XI.6`** | Gap principle, difference blocks, cross-row mod-$q^2$ tangent coupling, Pólya–Pisot | Eliminating $t$ / continued fractions | Exact identities (0 violations on real collisions), but each constrains a distinct integer with no aggregation; Pólya/Pisot moves only constant $C_*$ | Gap principle $|\lambda \cdot n| \le \|\lambda\|_1 m$ or $\ge (t')^{1/(\|\lambda\|_1 m)}$ consistent with generic vectors |

---

## 5. Adversarial Verification Protocol for Future Agents

Before claiming **any** breakthrough on Singmaster's conjecture, every agent must pass four mandatory stress tests:

1. **No "Lazy Adversary" Clouds:** Never test a determinant, lattice, or sieve bound on a hand-built synthetic cloud with equal or structured shifts (e.g., $n_j \equiv s \pmod q$). That artificially puts all points on a $q$-adic horizontal line and fakes $v_q(\det) \in [7, 38]$ per prime. Always evaluate $\min$ over **adversarial Hall-distinct shifts** ($j_{i, q} \in [0, m_i)$) balanced to block capacities $\sum_{q: j_{i,q}=a} \log q \approx L/m_i$.
2. **Real-Collision Sanity Checks:** Every exact algebraic or modular identity must first be checked with zero failures against the 7 sporadic collisions (`120, 210, 1540, 3003, 7140, 11628, 24310`) and Lind–Singmaster $k = 2, 3$ (`C(104, 39) = C(103, 40)`, `C(714, 272) = C(713, 273)`).
3. **Asymptotic Exponent Check at $L = 10^4, 10^8, 10^{12}$:** Verify that the claimed saving strictly beats $O(\sqrt{L})$ as $L \to \infty$ (not merely at finite $L$ or via a constant factor on $C_*\sqrt{L}$), and check every hypothesis against the exact primorial-like corner ($m \asymp \sqrt{L}$, $\omega(t) \sim L/\log L$, $Q^+(t) \approx L^A$, $t \bmod p \in I_p(S)$ for $p \nmid t$).
4. **Characteristic-Zero vs. Mod-$p$ Good Reduction:** Never transport a characteristic-0 irreducibility theorem (such as Theorem 2.1) blindly to $\mathbb{F}_p$ at $p \ll \deg C$ without explicitly checking good reduction (no critical-value collisions mod $p$).
