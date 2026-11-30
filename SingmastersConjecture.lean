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
public import SingmastersConjecture.Outer.SqrtLogBound.SharpStepAB
public import SingmastersConjecture.Outer.SqrtLogBound.SharpBinomialBP1
public import SingmastersConjecture.Outer.SqrtLogBound.SharpStepAB1
public import SingmastersConjecture.Outer.SharpSqrtLogBound
public import SingmastersConjecture.Outer.SharpHybridBound
public import SingmastersConjecture.Outer.PrimeAnatomyBounds
public import SingmastersConjecture.Outer.AllPrimesSmoothness
public import SingmastersConjecture.Outer.ShiftedFactorIncidence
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
the unconditional global multiplicity bound `N(t) = O(√(log t))` (`N(t) ≤ 420 * √(log t)` for
all sufficiently large `t`), unconditional prime-anatomy multiplicity bounds (`Q⁺(t)`, normal-order
`O(√(log log t))`, sub-primorial `ω(t)`, sub-exponential `rad(t)`, and large-`Ω(t)` power savings),
universal all-primes Kummer carry-duality & `BS_all(A)`, shifted-factor multiplicative incidence
kernels, and outer-triangle structural and classification theorems — built entirely from Mathlib
with zero `sorry` and only the standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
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

/-- **Hybrid unconditional explicit `√(log t)` bound (`420`)**: for all sufficiently large `t`,
the Pascal's triangle multiplicity satisfies `N(t) ≤ 420 * √(log t)`. -/
theorem multiplicity_le_420_sqrt_log :
    ∃ T : ℕ, ∀ t ≥ T, (N t : ℝ) ≤ 420 * Real.sqrt (Real.log (t : ℝ)) :=
  Outer.multiplicity_le_420_sqrt_log

/-- **Sharp pure-`d_n = 2` unconditional `√(log t)` bound (`650`)**: for all sufficiently large `t`,
`N(t) ≤ 650 * √(log t)`. -/
theorem multiplicity_le_650_sqrt_log :
    ∃ T : ℕ, ∀ t ≥ T, (N t : ℝ) ≤ 650 * Real.sqrt (Real.log (t : ℝ)) :=
  Outer.multiplicity_le_650_sqrt_log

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
breaking Kane's (2007) `O(log t · log₃ t / (log₂ t)^3)` record. -/
theorem multiplicity_isBigO_sqrt_log :
    (fun t : ℕ => (N t : ℝ)) =O[Filter.atTop] (fun t : ℕ => Real.sqrt (Real.log (t : ℝ))) :=
  Outer.multiplicity_isBigO_sqrt_log

/-- **Unconditional non-asymptotic largest prime-power `Q⁺(t)` bound**: for `t ≥ 16` with
`log t < maxPrimePow t`, `N(t) ≤ max 6 (2 * log t / (log (maxPrimePow t) - log (log t)) + 2)`. -/
theorem multiplicity_le_of_maxPrimePow {t : ℕ} (ht : 16 ≤ t)
    (hQ : Real.log (t : ℝ) < (Outer.maxPrimePow t : ℝ)) :
    (N t : ℝ) ≤ max 6
      (2 * Real.log (t : ℝ) /
        (Real.log (Outer.maxPrimePow t : ℝ) - Real.log (Real.log (t : ℝ))) + 2) :=
  Outer.multiplicity_le_of_maxPrimePow ht hQ

/-- **Unconditional normal-order `O(√(log log t))` bound**: along any sequence `a k → ∞` with
`ω(a k) = O(log log (a k))` (almost all integers by Hardy–Ramanujan),
`N(a k) = O(√(log log (a k)))`. -/
theorem multiplicity_isBigO_sqrt_loglog_of_omega_isBigO_loglog {a : ℕ → ℕ}
    (ha : Filter.Tendsto a Filter.atTop Filter.atTop)
    (hW : (fun k => (Outer.omegaNat (a k) : ℝ)) =O[Filter.atTop]
      (fun k => Real.log (Real.log (a k : ℝ)))) :
    (fun k => (N (a k) : ℝ)) =O[Filter.atTop]
      (fun k => Real.sqrt (Real.log (Real.log (a k : ℝ)))) :=
  Outer.multiplicity_isBigO_sqrt_loglog_of_omega_isBigO_loglog ha hW

/-- **Unconditional sub-primorial `ω(t)` bound**: if `ω(a k) = o(log (a k) / log log (a k))`,
then `N(a k) = o(√(log (a k)))`. -/
theorem multiplicity_isLittleO_sqrt_log_of_omega_littleO {a : ℕ → ℕ}
    (ha : Filter.Tendsto a Filter.atTop Filter.atTop)
    (hW : (fun k => (Outer.omegaNat (a k) : ℝ)) =o[Filter.atTop]
      (fun k => Real.log (a k : ℝ) / Real.log (Real.log (a k : ℝ)))) :
    (fun k => (N (a k) : ℝ)) =o[Filter.atTop]
      (fun k => Real.sqrt (Real.log (a k : ℝ))) :=
  Outer.multiplicity_isLittleO_sqrt_log_of_omega_littleO ha hW

/-- **Unconditional sub-exponential radical bound**: if `log (rad (a k)) = o(log (a k))`,
then `N(a k) = o(√(log (a k)))`. -/
theorem multiplicity_isLittleO_sqrt_log_of_log_radical_littleO {a : ℕ → ℕ}
    (ha : Filter.Tendsto a Filter.atTop Filter.atTop)
    (hrad : (fun k => Real.log (Outer.radical (a k) : ℝ)) =o[Filter.atTop]
      (fun k => Real.log (a k : ℝ))) :
    (fun k => (N (a k) : ℝ)) =o[Filter.atTop]
      (fun k => Real.sqrt (Real.log (a k : ℝ))) :=
  Outer.multiplicity_isLittleO_sqrt_log_of_log_radical_littleO ha hrad

/-- **Unconditional rough-tail `o(√(log t))` bound**: if
`√(log (a k)) = o(log (allRoughPart ((log (a k)) ^ A) (a k)))` for all `A ≥ 2`, then
`N(a k) = o(√(log (a k)))`. -/
theorem multiplicity_isLittleO_sqrt_log_of_allRoughPart {a : ℕ → ℕ}
    (ha : Filter.Tendsto a Filter.atTop Filter.atTop)
    (hR : ∀ A : ℝ, 2 ≤ A →
      (fun k => Real.sqrt (Real.log (a k : ℝ))) =o[Filter.atTop]
        (fun k => Real.log (Outer.allRoughPart (Real.log (a k : ℝ) ^ A) (a k) : ℝ))) :
    (fun k => (N (a k) : ℝ)) =o[Filter.atTop]
      (fun k => Real.sqrt (Real.log (a k : ℝ))) :=
  Outer.multiplicity_isLittleO_sqrt_log_of_allRoughPart ha hR

/-- **Unconditional large-`Ω(t)` power-saving bound**: if `K ≥ 2`, `ε > 0`, and eventually
`(K + ε) * log (a k) / log log (a k) ≤ Ω(a k)`, then eventually
`N(a k) ≤ 3 * (log (a k)) ^ (1 / K - ε / (2 * K * (2 * K + ε)))`. -/
theorem multiplicity_pow_saving_of_bigOmega_ge {K ε : ℝ} (hK : 2 ≤ K) (hε : 0 < ε)
    {a : ℕ → ℕ} (ha : Filter.Tendsto a Filter.atTop Filter.atTop)
    (hOm : ∀ᶠ k in Filter.atTop,
      (K + ε) * Real.log (a k : ℝ) / Real.log (Real.log (a k : ℝ)) ≤
        (Outer.bigOmegaNat (a k) : ℝ)) :
    ∀ᶠ k in Filter.atTop,
      (N (a k) : ℝ) ≤ 3 * (Real.log (a k : ℝ)) ^ (1 / K - ε / (2 * K * (2 * K + ε))) :=
  Outer.multiplicity_pow_saving_of_bigOmega_ge hK hε ha hOm

/-- **Conditional `o(√(log t))` bound under `AllPrimesBulkSmoothnessHypothesis` (`BS_all`)**:
strictly weaker hypothesis than `BulkSmoothnessHypothesis`. -/
theorem multiplicity_isLittleO_sqrt_log_of_allPrimes_bsa
    (hBS : Outer.AllPrimesBulkSmoothnessHypothesis) :
    (fun t : ℕ => (N t : ℝ)) =o[Filter.atTop] (fun t : ℕ => Real.sqrt (Real.log (t : ℝ))) :=
  Outer.multiplicity_isLittleO_sqrt_log_of_allPrimes_bsa hBS

/-- **Conditional `o(√(log t))` bound under `BulkSmoothnessHypothesis`**: assuming `BS(A)`,
`N(t) = o(√(log t))` as `t → ∞`. -/
theorem multiplicity_isLittleO_sqrt_log_of_BS (hBS : Outer.BulkSmoothnessHypothesis) :
    (fun t : ℕ => (N t : ℝ)) =o[Filter.atTop] (fun t : ℕ => Real.sqrt (Real.log (t : ℝ))) :=
  Outer.multiplicity_isLittleO_sqrt_log_of_BS hBS

end SingmastersConjecture
