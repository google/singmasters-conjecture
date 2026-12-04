# Agent Onboarding & Research Guide — Singmaster's Conjecture (Lean 4)

This file is the authoritative entrypoint for AI coding and mathematical research agents working in this repository (`SingmastersConjecture`).

## 1. Verified Current State (Read Before Acting)

- **Repository status:** `515` Lean 4 files, **298** kernel-audited `keyTheorems` in [AxiomAudit.lean](SingmastersConjecture/AxiomAudit.lean), strictly within `{propext, Classical.choice, Quot.sound}` (`0 sorry`, `0 native_decide`, `0 custom axioms`, `warningAsError = true`).
- **Strongest unconditional global bound verified in Lean 4:**
  `N(t) ≤ 420 * sqrt(log t)` (`multiplicity_le_420_sqrt_log` in [SharpHybridBound.lean](SingmastersConjecture/Outer/SharpHybridBound.lean)), with architecture infimum `27.07 * sqrt(log t)`.
- **Unconditional prime-anatomy pinch verified in Lean 4:**
  [PrimeAnatomyBounds.lean](SingmastersConjecture/Outer/PrimeAnatomyBounds.lean) proves `N(t) = O(sqrt(log log t))` for 100%-density normal-order integers, `N(t) = O(1)` for `Q⁺(t) ≥ t^δ`, `N(t) = o(sqrt(log t))` for sub-primorial `ω(t)`, sub-exponential `rad(t)`, or rough tail `R_all`, and polynomial power saving `N(t) ≤ 3 (log t)^(1/K - β)` for `Ω(t) ≥ (K + ε) log t / log log t` (`K ≥ 2`).
- **Conditional `o(sqrt(log t))` hook:**
  [AllPrimesSmoothness.lean](SingmastersConjecture/Outer/AllPrimesSmoothness.lean) proves `multiplicity_isLittleO_sqrt_log_of_allPrimes_bsa`.
- **Small-range & `(4, 5)` classifications:**
  Pure-kernel `N(t) ≤ 8` for `2 ≤ t < 10^15` ([SmallRangeCert.lean](SingmastersConjecture/Outer/SmallRangeCert.lean)), audited C++ sieve to `10^68`, and full `(4, 5)` classification conditional on `MatveevRealLinearFormBound` ([FourFive/Main.lean](SingmastersConjecture/FourFive/Main.lean)).

## 2. Mandatory Pre-Flight Rule: 63 Closed Paths & The Two-Door Frontier

**Do NOT propose or test any proof strategy aimed at pointwise `N(t) = o(sqrt(log t))` without first reading [docs/closed_paths_and_frontier.md](docs/closed_paths_and_frontier.md).**

63 distinct paths across 11 mathematical domains (`I.1–I.9`, `II.1–II.4`, `III.1–III.3`, `IV.1–IV.7`, `V.1–V.10`, `VI.1–VI.7`, `VII.1–VII.4`, `VIII.1–VIII.4`, `IX.1–IX.3`, `X.1–X.6`, `XI.1–XI.6`) have been rigorously closed against explicit adversarial witnesses. Every classical analytic, geometric, lattice, sieve, and combinatorial method stops at `O(sqrt(log t))` on **primorial-like outliers** (`m ≍ sqrt(L) ≍ log n`, `n^m ≈ t ≈ ∏_{p ≤ L} p`).

Breaking `N(t) = o(sqrt(log t))` unconditionally now requires opening one of **exactly two open-problem-grade doors** (the **Two-Door Frontier**, detailed in [docs/closed_paths_and_frontier.md](docs/closed_paths_and_frontier.md) §2):

- **Door A — Multi-Prime Large-Degree Binomial Value-Set Independence (`LSQ(ε)`):** Uses primes `p ∤ t` in `(2M, CL]` via Lucas images `I_p(S) = ⋂_{m ∈ S} Im_p(m)`. Empirically destroys our Hall-shift adversary at `r* ≈ 2.18 log(3L) = O(log log t)`, but an unconditional proof must simultaneously clear the Multiplicative-Shift Meta-Obstruction (absolute error `< 1`), large-degree `m ≍ sqrt(p)` value sets, and sub-Burgess `M = Q^(1/(2k))` (`IV.7`).
- **Door B — Single-Block Smoothness / Erdős #683 Strength at `k ≍ log n` (`BS_all`):** Uses primes `p | t` in a single block `(n - m, n]` of length `m ≍ log n` to rule out `(log n)^(2A)`-smooth dominance. Plugs directly into `multiplicity_isLittleO_sqrt_log_of_allPrimes_bsa`, and is equivalent to Erdős #683 at `k ≍ log n` and Tao (`arXiv:2603.27990`) eq. (4.4)'s sieve square-root barrier.

## 3. High-Leverage Actionable Tracks (No Open-Problem Blockers)

See [docs/next_investigation.md](docs/next_investigation.md) for full blueprints:

1. **Track 1 (Highest-Leverage Formalization): Multi-Column Absolute Irreducibility + Uniform BCK/CCDN Density/Rare-Set/Moment Suite.**
   - Audited proof blueprint is complete in [docs/closed_paths_and_frontier.md](docs/closed_paths_and_frontier.md) §3.
   - **Theorem 2.1** (absolute irreducibility & exact degree `d = m_2 ⋯ m_H` of `C_{m_1,...,m_H}` for all `H ≥ 2`, `2 ≤ m_1 < ... < m_H`) builds directly on [Irreducibility.lean](SingmastersConjecture/Outer/Irreducibility.lean) and needs **zero** new external axioms.
   - **Theorem 2.2** (birational `A²` projection `π_λ` + uniform BCK Cor 8 / CCDN Thm 3 / Cor 5.2.4) upgrades [Density.lean](SingmastersConjecture/Outer/Density.lean) to beat Leshem–Sayag (`arXiv:2611.34736`) on every theorem: polylogarithmic `#{t ≤ x : N(t) ≥ (log t)^α} ≪_α (log x)^(O_α(1))`, factorial effective bounds `x^(1/(H+1)!) log x` (including `O(x^(1/14))` with no `log x`/`ε` for `N ≥ 5`), `3.55×–42.6×` sharper `A_H(x)`, and moments up to `k ≤ (1-ε) log x / log log x` and `θ ≤ (1-ε)/420 * sqrt(log x)`.
2. **Track 2 (Diophantine): Unconditional `(4, 5)` via Matveev (2000) & Class-I Genus-2 Pairs `(2, 10)`, `(4, 10)`.**
   - Formalize `MatveevRealLinearFormBound` ([Matveev.lean](SingmastersConjecture/FourFive/Matveev.lean)) to discharge the sole explicit `Prop` hypothesis in `no_four_five_collision_of_matveev`.
3. **Track 3 (Two-Door Frontier & Finite-Scale Lucas–CRT Certificates):**
   - Formalize finite-scale `Lemma S-k` certificates (`N_{[M,2M]}(t) < r` for `t ≤ e^L`) or conduct targeted research explicitly framed around Door A (`LSQ(ε)`) or Door B (`BS_all`).

## 4. Lean 4 Engineering & Compliance Rules (Strictly Enforced)

1. **Mandatory License Header:** **Every** `.lean` file MUST begin with the exact 15-line Apache 2.0 header (required for Apache 2.0 license compliance):
   ```lean
   /-
   Copyright 2026 Google LLC

   Licensed under the Apache License, Version 2.0 (the "License");
   you may not use this file except in compliance with the License.
   You may obtain a copy of the License at

       https://www.apache.org/licenses/LICENSE-2.0

   Unless required by applicable law or agreed to in writing, software
   distributed under the License is distributed on an "AS IS" BASIS,
   WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
   See the License for the specific language governing permissions and
   limitations under the License.
   -/
   ```
2. **Module System:** Immediately after the license header, every `.lean` file MUST start with `module`, use `public import ...`, and wrap public declarations in `@[expose] public section`.
3. **No Circular Imports:** Never `import SingmastersConjecture` from inside `SingmastersConjecture/Outer/` or `SingmastersConjecture/FourFive/`. Import `Outer.Basic` or specific submodules.
4. **Strict Linter & Axiom Gate:** `lakefile.toml` enforces `warningAsError = true` and `weak.linter.mathlibStandardSet = true`.
   - Line length `≤ 100` characters.
   - No `open Classical` (use `classical` tactic inside proofs).
   - No `set_option`, `sorry`, `admit`, `native_decide`, custom `axiom`, `@[extern]`, or `@[implemented_by]`.
   - Pass unformalized published theorems explicitly as `Prop` hypotheses (never `axiom`).
5. **Registration & Verification:** Register every new module in [SingmastersConjecture.lean](SingmastersConjecture.lean), add flagship theorems to `keyTheorems` in [AxiomAudit.lean](SingmastersConjecture/AxiomAudit.lean), and verify with `lake build`.

## 5. Adversarial Red-Teaming Rules for Mathematical Scouts

1. **Beware the "Lazy Adversary" Trap:** Never evaluate `p`-adic determinant/lattice divisibility on equal-shift or rule-based synthetic clouds (they fake `v_q(det) = 7..38` per prime). Always minimize over **adversarial Hall-distinct shifts** balanced to block capacities (`Σ_{q: j=a} log q ≈ L/m`).
2. **Check Real Collisions First:** Verify every exact algebraic or modular identity with `0` failures on the 7 sporadic collisions (`120, 210, 1540, 3003, 7140, 11628, 24310`) and Lind–Singmaster (`C(104, 39)`, `C(714, 272)`).
3. **Check Asymptotic Scaling (`L = 10^4, 10^8, 10^12`):** Never mistake a finite-`L` improvement or constant-factor change on `C_* sqrt(L)` for an exponent breakthrough `o(sqrt(L))`.
4. **Watch Char-0 vs. Mod-`p` Good Reduction:** Never apply char-0 irreducibility over `F_p` at `p ≪ deg C` without an explicit good-reduction hypothesis.
