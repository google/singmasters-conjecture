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

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.NumberTheory.Chebyshev

/-!
# Statements for Matomäki–Radziwiłł–Shao–Tao–Teräväinen (arXiv:2106.03335)

This module collects the exact formal statements of Theorem 1.3 (including the `MRSTT`
formulation matching `benwh1/singmaster-bound`), the intermediate propositions of the paper
(Propositions 1.9, 1.10, and 1.12), and the two classical analytic number theory prerequisites
(`StrongPNT` and `VinogradovExpSum`).
-/

@[expose] public section

open Real

namespace SingmastersConjecture

/-- The standard additive character `e(x) = exp(2πix)`. -/
noncomputable def eChar (x : ℝ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * x)

@[simp]
lemma eChar_zero : eChar 0 = 1 := by
  simp [eChar]

lemma norm_eChar (x : ℝ) : ‖eChar x‖ = 1 := by
  unfold eChar
  have h : (2 * Real.pi * Complex.I * (x : ℂ)) = ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

lemma eChar_add (x y : ℝ) : eChar (x + y) = eChar x * eChar y := by
  unfold eChar
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma eChar_neg (x : ℝ) : eChar (-x) = star (eChar x) := by
  unfold eChar
  rw [Complex.star_def, ← Complex.exp_conj]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, map_ofNat, Complex.conj_I]
  push_cast
  ring

lemma eChar_int (k : ℤ) : eChar (k : ℝ) = 1 := by
  unfold eChar
  have h : (2 * Real.pi * Complex.I * ((k : ℝ) : ℂ)) = (k : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast; ring
  rw [h, Complex.exp_int_mul_two_pi_mul_I]

lemma eChar_add_int (x : ℝ) (k : ℤ) : eChar (x + k) = eChar x := by
  rw [eChar_add, eChar_int, mul_one]

/-! ## Target Statements: Theorem 1.3 and `MRSTT` -/

/-- **Theorem 1.3 (left half)** of Matomäki–Radziwiłł–Shao–Tao–Teräväinen (arXiv:2106.03335),
using the exact signature `MRSTT` from `benwh1/singmaster-bound/Challenge.lean`.
For `0 < ε < 1` and `t` sufficiently large depending on `ε`, there are at most two solutions
`(n, m)` to `C(n, m) = t` with `exp((log n)^(2/3 + ε)) ≤ m ≤ n / 2`. -/
def MRSTT : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < 1 → ∃ t₁ : ℕ, ∀ t : ℕ, t₁ ≤ t →
    {p : ℕ × ℕ | p.1.choose p.2 = t ∧ exp (log p.1 ^ ((2 : ℝ) / 3 + ε)) ≤ p.2 ∧
      2 * p.2 ≤ p.1}.ncard ≤ 2

/-- **Theorem 1.3 (full interior)**: by symmetry `C(n, m) = C(n, n - m)`, there are at most four
solutions to `C(n, m) = t` in `exp((log n)^(2/3 + ε)) ≤ m ≤ n - exp((log n)^(2/3 + ε))`. -/
def Theorem1_3_interior : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < 1 → ∃ t₁ : ℕ, ∀ t : ℕ, t₁ ≤ t →
    {p : ℕ × ℕ | p.1.choose p.2 = t ∧ exp (log p.1 ^ ((2 : ℝ) / 3 + ε)) ≤ p.2 ∧
      (p.2 : ℝ) ≤ (p.1 : ℝ) - exp (log p.1 ^ ((2 : ℝ) / 3 + ε))}.ncard ≤ 4

/-- **Theorem 1.3 (smaller interior region)**: for `0 < ε < 1` and `0 < ε' < ε / (2/3 + ε)`,
when `t` is sufficiently large depending on `ε` and `ε'`, there is at most one solution to
`C(n, m) = t` in `exp((log n)^(2/3 + ε)) ≤ m ≤ n / exp((log n)^(1 - ε'))`. -/
def Theorem1_3_smaller : Prop :=
  ∀ ε ε' : ℝ, 0 < ε → ε < 1 → 0 < ε' → ε' < ε / ((2 : ℝ) / 3 + ε) →
    ∃ t₁ : ℕ, ∀ t : ℕ, t₁ ≤ t →
      {p : ℕ × ℕ | p.1.choose p.2 = t ∧ exp (log p.1 ^ ((2 : ℝ) / 3 + ε)) ≤ p.2 ∧
        (p.2 : ℝ) ≤ (p.1 : ℝ) / exp (log p.1 ^ (1 - ε'))}.ncard ≤ 1

/-- Full **Theorem 1.3** of Matomäki–Radziwiłł–Shao–Tao–Teräväinen (arXiv:2106.03335). -/
def Theorem1_3 : Prop :=
  MRSTT ∧ Theorem1_3_interior ∧ Theorem1_3_smaller

/-! ## Classical Analytic Number Theory Prerequisites (Discharged in Phase 2) -/

/-- Prime Number Theorem with super-polynomial logarithmic error term:
for every `A > 0`, `|ψ(x) - x| ≤ C x / (log x)^A` for all `x ≥ 2`. -/
def StrongPNT : Prop :=
  ∀ A : ℝ, 0 < A → ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 2 ≤ x →
    |Chebyshev.psi x - x| ≤ C * x / (log x) ^ A

/-- **Lemma 4.1** (Vinogradov's exponential sum estimate, Iwaniec–Kowalski Theorem 8.25):
for smooth `f` on `I = [a, b] ⊂ [X, 2X]` with `F ≥ X^4`, `α ≥ 1`, and derivative bounds
`α^(-r^3) F ≤ (t^r / r!) |f^(r)(t)| ≤ α^(r^3) F` for `1 ≤ r ≤ 10 ⌈log F / log X⌉ + 1`
under `(log α)(log F)^2 / (log X)^3 < 10^(-3)`, one has
`|∑_{n ∈ I} e(f(n))| ≤ C α X exp(-2^(-18) (log X)^3 / (log F)^2)`. -/
def VinogradovExpSum : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ (X F α a b : ℝ) (f : ℝ → ℝ),
      2 ≤ X → X ^ (4 : ℕ) ≤ F → 1 ≤ α →
      X ≤ a → a ≤ b → b ≤ 2 * X →
      (∀ r : ℕ, 1 ≤ r → r ≤ 10 * ⌈log F / log X⌉₊ + 1 →
        ∀ t ∈ Set.Icc a b,
          α ^ (-(r ^ 3 : ℤ)) * F ≤
            (t ^ r / (r.factorial : ℝ)) * |iteratedDeriv r f t| ∧
          (t ^ r / (r.factorial : ℝ)) * |iteratedDeriv r f t| ≤
            α ^ (r ^ 3 : ℕ) * F) →
      ContDiffOn ℝ (10 * ⌈log F / log X⌉₊ + 1) f (Set.Icc a b) →
      log α * (log F) ^ 2 / (log X) ^ 3 < (10 : ℝ) ^ (-3 : ℤ) →
      ‖∑ n ∈ Finset.Icc ⌈a⌉₊ ⌊b⌋₊, eChar (f n)‖ ≤
        C * α * X * exp (- (2 : ℝ) ^ (-18 : ℤ) * (log X) ^ 3 / (log F) ^ 2)

/-! ## Core Intermediate Propositions of arXiv:2106.03335 -/

/-- **Proposition 1.12(i)** (Exponential-sum equidistribution over primes). -/
def Proposition1_12_i : Prop :=
  ∀ (ε A K : ℝ), 0 < ε → 0 < A → 0 < K →
    ∃ C : ℝ, 0 < C ∧
      ∀ (P a b N M : ℝ) (j : ℕ),
        2 ≤ P → P ≤ a → a ≤ b → b ≤ 2 * P → 1 ≤ j →
        |N| ≤ K * exp (log P ^ ((3 : ℝ) / 2 - ε)) →
        |M| ≤ K * exp (log P ^ ((3 : ℝ) / 2 - ε)) →
        ‖(∑ p ∈ (Finset.Icc ⌈a⌉₊ ⌊b⌋₊).filter Nat.Prime,
            eChar (N / (p : ℝ) + M / (p : ℝ) ^ j)) -
          ∫ t in a..b, eChar (N / t + M / t ^ j) / (log t : ℂ)‖ ≤
        C * P / (log P) ^ A

/-- A `ℤ²`-periodic function `W : ℝ → ℝ → ℂ` with uniform `C³` bound `B` along each coordinate. -/
structure SmoothPeriodic2D (W : ℝ → ℝ → ℂ) (B : ℝ) : Prop where
  nonneg_B : 0 ≤ B
  continuous_W : Continuous (Function.uncurry W)
  periodic_x : ∀ x y : ℝ, W (x + 1) y = W x y
  periodic_y : ∀ x y : ℝ, W x (y + 1) = W x y
  contDiff_x : ∀ y : ℝ, ContDiff ℝ 3 (fun x => W x y)
  contDiff_y : ∀ x : ℝ, ContDiff ℝ 3 (fun y => W x y)
  bound_x : ∀ k ≤ 3, ∀ x y : ℝ, ‖iteratedDeriv k (fun u => W u y) x‖ ≤ B
  bound_y : ∀ k ≤ 3, ∀ x y : ℝ, ‖iteratedDeriv k (fun v => W x v) y‖ ≤ B

/-- **Proposition 1.12(ii)** (Smooth `ℤ²`-periodic equidistribution over primes). -/
def Proposition1_12_ii : Prop :=
  ∀ (ε A K : ℝ), 0 < ε → 0 < A → 0 < K →
    ∃ C : ℝ, 0 < C ∧
      ∀ (P a b N M B : ℝ) (j : ℕ) (W : ℝ → ℝ → ℂ),
        2 ≤ P → P ≤ a → a ≤ b → b ≤ 2 * P → 1 ≤ j →
        |N| ≤ K * exp (log P ^ ((3 : ℝ) / 2 - ε)) →
        |M| ≤ K * exp (log P ^ ((3 : ℝ) / 2 - ε)) →
        SmoothPeriodic2D W B →
        ‖(∑ p ∈ (Finset.Icc ⌈a⌉₊ ⌊b⌋₊).filter Nat.Prime,
            W (N / (p : ℝ)) (M / (p : ℝ) ^ j)) -
          ∫ t in a..b, W (N / t) (M / t ^ j) / (log t : ℂ)‖ ≤
        C * B * P / (log P) ^ A

/-- **Proposition 1.9** (Distance estimate between two solutions in the left half). -/
def Proposition1_9 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
    ∀ (t n m n' m' : ℕ),
      2 ≤ t →
      n.choose m = t → n'.choose m' = t →
      1 ≤ m → 2 * m ≤ n →
      1 ≤ m' → 2 * m' ≤ n' →
      (|(m' : ℝ) - m| ≤ C * exp (log ((n + n' : ℕ) : ℝ) ^ ((2 : ℝ) / 3 + ε))) ∧
      (exp (log ((n + n' : ℕ) : ℝ) ^ ((2 : ℝ) / 3 + ε)) ≤ (m : ℝ) →
       exp (log ((n + n' : ℕ) : ℝ) ^ ((2 : ℝ) / 3 + ε)) ≤ (m' : ℝ) →
       |(n' : ℝ) - n| ≤ C * exp (log ((n + n' : ℕ) : ℝ) ^ ((2 : ℝ) / 3 + ε)))

/-- **Proposition 1.10 (ratio bound)**: two close solutions in the interior force `n / m` to be
bounded by `exp(log(n)^(1 - ε'))`, which yields the smaller-interior uniqueness part of
Theorem 1.3. -/
def Proposition1_10_ratio : Prop :=
  ∀ (ε ε' ε'' C₁ : ℝ), 0 < ε → ε < 1 → 0 < ε' → ε' < ε'' → ε'' < 1 → 0 < C₁ →
    ∃ t₁ : ℕ, ∀ (t n m n' m' : ℕ), t₁ ≤ t →
      n.choose m = t → n'.choose m' = t →
      exp (log n ^ ((2 : ℝ) / 3 + ε)) ≤ (m : ℝ) → 2 * m ≤ n →
      exp (log n' ^ ((2 : ℝ) / 3 + ε)) ≤ (m' : ℝ) → 2 * m' ≤ n' →
      m' < m → n < n' →
      (n' : ℝ) - n ≤ exp (C₁ * (log (log t)) ^ (1 - ε'')) →
      (n : ℝ) / exp (log n ^ (1 - ε')) < (m : ℝ)

/-- **Proposition 1.10** (Kane-type estimate): for any solution `(n, m)` in the interior of the
left half, there is at most one other solution `(n', m')` with `m' < m`, `n' > n`, and
`(m - m') + (n' - n) ≤ exp(C₁ (log log t)^(1 - ε'))`. -/
def Proposition1_10 : Prop :=
  ∀ (ε ε' C₁ : ℝ), 0 < ε → ε < 1 → 0 < ε' → ε' < 1 → 0 < C₁ →
    ∃ t₁ : ℕ, ∀ (t n m : ℕ), t₁ ≤ t →
      n.choose m = t →
      exp (log n ^ ((2 : ℝ) / 3 + ε)) ≤ (m : ℝ) → 2 * m ≤ n →
      {p : ℕ × ℕ | p.1.choose p.2 = t ∧ p.2 < m ∧ n < p.1 ∧ 2 * p.2 ≤ p.1 ∧
        ((m : ℝ) - p.2) + ((p.1 : ℝ) - n) ≤ exp (C₁ * (log (log t)) ^ (1 - ε'))}.ncard ≤ 1

end SingmastersConjecture
