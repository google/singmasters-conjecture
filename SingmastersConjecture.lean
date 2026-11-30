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
module

public import SingmastersConjecture.PascalsTriangle
public import SingmastersConjecture.Statements
public import SingmastersConjecture.MainTheorem
public import SingmastersConjecture.Analytic.KaneEstimate
public import SingmastersConjecture.Distance.DistanceBound
public import SingmastersConjecture.Equidistribution.Equidistribution
public import SingmastersConjecture.Prerequisites.StrongPNT
public import SingmastersConjecture.Prerequisites.VinogradovExpSumProof
public import SingmastersConjecture.Outer.Basic
public import SingmastersConjecture.Outer.OuterUniqueness
public import SingmastersConjecture.Outer.Families
public import SingmastersConjecture.Outer.SmoothBlock
public import SingmastersConjecture.Outer.FallingFactorial
public import SingmastersConjecture.Outer.GlobalBound
public import SingmastersConjecture.Outer.Density
public import SingmastersConjecture.Outer.Parametric
public import SingmastersConjecture.Outer.SmallRangeCert
public import SingmastersConjecture.Outer.StrongGlobalBound.ComplexCurve
public import SingmastersConjecture.Outer.StrongGlobalBound
public import SingmastersConjecture.Outer.BulkSmoothness
public import SingmastersConjecture.Outer.Irreducibility
public import SingmastersConjecture.Outer.SqrtLogBound.BernoulliCurve
public import SingmastersConjecture.Outer.SqrtLogBound.HermitePade
public import SingmastersConjecture.Outer.SqrtLogBound.PolyaECT
public import SingmastersConjecture.Outer.SqrtLogBound.BinomialBP
public import SingmastersConjecture.Outer.SqrtLogBound.StepAB
public import SingmastersConjecture.Outer.SqrtLogBound.LocalWronskian
public import SingmastersConjecture.Outer.SqrtLogBound.DyadicSum
public import SingmastersConjecture.Outer.SqrtLogBound
public import SingmastersConjecture.FourFive.Defs
public import SingmastersConjecture.FourFive.Matveev
public import SingmastersConjecture.FourFive.KummerFastDefs
public import SingmastersConjecture.FourFive.HPolyDefs
public import SingmastersConjecture.FourFive.Quintic
public import SingmastersConjecture.FourFive.SquareFactorization
public import SingmastersConjecture.FourFive.Baker
public import SingmastersConjecture.FourFive.Jacobian
public import SingmastersConjecture.FourFive.CoordBound
public import SingmastersConjecture.FourFive.Sieve
public import SingmastersConjecture.FourFive.Main

/-!
# Singmaster's Conjecture in Pascal's Triangle

Unconditional Lean 4 formalization of **Theorem 1.3** of Matomäki–Radziwiłł–Shao–Tao–Teräväinen,
*Singmaster's conjecture in the interior of Pascal's triangle* (arXiv:2106.03335), together with
the unconditional global multiplicity bound `N(t) = O(√(log t))` (`N(t) ≤ 28400 * √(log t)` for
all sufficiently large `t`), the `BS(A)` arithmetic compression & relation-lattice suite, and
outer-triangle structural and classification theorems — built entirely from Mathlib with zero
`sorry` and only the standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

@[expose] public section

open scoped Asymptotics

namespace SingmastersConjecture

/-- **Proposition 1.12(i)** (unconditional): exponential-sum equidistribution over primes. -/
theorem proposition1_12_i_unconditional : Proposition1_12_i :=
  proposition1_12_i strong_pnt Prerequisites.vinogradov_exp_sum

/-- **Proposition 1.12(ii)** (unconditional): smooth `ℤ²`-periodic equidistribution over primes. -/
theorem proposition1_12_ii_unconditional : Proposition1_12_ii :=
  proposition1_12_ii proposition1_12_i_unconditional

/-- **Proposition 1.9** (unconditional): distance estimate between two left-half solutions. -/
theorem proposition1_9_unconditional : Proposition1_9 :=
  Distance.proposition1_9 strong_pnt
    proposition1_12_i_unconditional proposition1_12_ii_unconditional

/-- Full **Theorem 1.3** of Matomäki–Radziwiłł–Shao–Tao–Teräväinen (arXiv:2106.03335),
proved unconditionally from Mathlib. -/
theorem theorem1_3 : Theorem1_3 :=
  theorem1_3_of_propositions proposition1_9_unconditional proposition1_10 proposition1_10_ratio

/-- **Theorem 1.3 (left half)**, matching the exact `MRSTT` signature from
`benwh1/singmaster-bound/Challenge.lean`, proved unconditionally from Mathlib. -/
theorem mrstt : MRSTT :=
  theorem1_3.1

/-- **Theorem 1.3 (full interior)**: at most four solutions in
`exp((log n)^(2/3 + ε)) ≤ m ≤ n - exp((log n)^(2/3 + ε))`. -/
theorem theorem1_3_interior : Theorem1_3_interior :=
  theorem1_3.2.1

/-- **Theorem 1.3 (smaller interior)**: at most one solution in
`exp((log n)^(2/3 + ε)) ≤ m ≤ n / exp((log n)^(1 - ε'))` for `0 < ε' < ε / (2/3 + ε)`. -/
theorem theorem1_3_smaller : Theorem1_3_smaller :=
  theorem1_3.2.2

/-- **Unconditional explicit `√(log t)` bound (`28,400`)**: for all sufficiently large `t`,
the Pascal's triangle multiplicity satisfies `N(t) ≤ 28400 * √(log t)`. -/
theorem multiplicity_le_28400_sqrt_log :
    ∃ T : ℕ, ∀ t ≥ T, (N t : ℝ) ≤ 28400 * Real.sqrt (Real.log (t : ℝ)) :=
  Outer.multiplicity_le_28400_sqrt_log

/-- **Unconditional explicit `√(log t)` bound (`30,000`)**: for all sufficiently large `t`,
`N(t) ≤ 30000 * √(log t)`. -/
theorem multiplicity_le_sqrt_log :
    ∃ T : ℕ, ∀ t ≥ T, (N t : ℝ) ≤ 30000 * Real.sqrt (Real.log (t : ℝ)) :=
  Outer.multiplicity_le_sqrt_log

/-- **Unconditional asymptotic `O(√(log t))` bound**: `N(t) = O(√(log t))` as `t → ∞`,
breaking Abbott–Erdős–Hanson's 1974 record `O(log t / log log t)`. -/
theorem multiplicity_isBigO_sqrt_log :
    (fun t : ℕ => (N t : ℝ)) =O[Filter.atTop] (fun t : ℕ => Real.sqrt (Real.log (t : ℝ))) :=
  Outer.multiplicity_isBigO_sqrt_log

/-- **Conditional `o(√(log t))` bound under `BulkSmoothnessHypothesis`**: assuming `BS(A)`,
`N(t) = o(√(log t))` as `t → ∞`. -/
theorem multiplicity_isLittleO_sqrt_log_of_BS (hBS : Outer.BulkSmoothnessHypothesis) :
    (fun t : ℕ => (N t : ℝ)) =o[Filter.atTop] (fun t : ℕ => Real.sqrt (Real.log (t : ℝ))) :=
  Outer.multiplicity_isLittleO_sqrt_log_of_BS hBS

end SingmastersConjecture
