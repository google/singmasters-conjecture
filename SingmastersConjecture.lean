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
# Singmaster's Conjecture in the Interior of Pascal's Triangle

Unconditional Lean 4 formalization of **Theorem 1.3** of Matomäki–Radziwiłł–Shao–Tao–Teräväinen,
*Singmaster's conjecture in the interior of Pascal's triangle* (arXiv:2106.03335), built entirely
from Mathlib with zero `sorry` and only the standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

@[expose] public section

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

end SingmastersConjecture
