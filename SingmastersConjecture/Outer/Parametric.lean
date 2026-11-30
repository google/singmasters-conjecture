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

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import SingmastersConjecture.Outer.Basic
public import SingmastersConjecture.Equidistribution.Fourier2D

/-!
# Parameterized Interior Framework for Singmaster's Conjecture (H4)

This module formalizes the parameterized MRSTT interior framework (Hypothesis H4) without modifying
any of the read-only baseline modules (`Statements.lean`, `MainTheorem.lean`, `Analytic/*`,
`Distance/*`, `Equidistribution/*`, `Prerequisites/*`):

1. **Parameterized Predicates**:
   - Sub-exponential regime `β ∈ (0, 1)`, dual `γ = 1 / β > 1`:
     `VinogradovExpSumParam γ`, `Proposition1_12_i_param γ`, `Proposition1_12_ii_param γ`,
     `Proposition1_9_param β`, `Proposition1_10_ratio_param β`, `Proposition1_10_param β`,
     `MRSTT_param β`, `Theorem1_3_interior_param β`, `Theorem1_3_smaller_param β`.
   - Polylogarithmic regime `A > 0`: `MRSTT_polylog A`.
2. **Exact Recovery of `Statements.lean` at `β = 2 / 3`, `γ = 3 / 2`**:
   Proves exact `↔` equivalence with `VinogradovExpSum`, `Proposition1_12_i`, `Proposition1_12_ii`,
   `Proposition1_9`, `Proposition1_10_ratio`, `Proposition1_10`, `MRSTT`, `Theorem1_3_interior`,
   and `Theorem1_3_smaller`, plus unconditional instantiation at `β = 2 / 3`, `γ = 3 / 2`.
3. **Unconditional Internal Chain**:
   - `proposition1_12_ii_param_of_i`: `Proposition1_12_i_param γ → Proposition1_12_ii_param γ`
     for every `γ > 1`.
   - `exists_good_continuous_scale`: continuous `log P ∈ [W, 2W]` scale-selection theorem working
     for every large `W` (covering all `β ∈ (0, 1)` and polylog `W = c log L`, eliminating the
     discrete dyadic `β = 1/2` grid artifact).
   - `proposition1_10_ratio_param` and `proposition1_10_param` unconditionally for all `β > 0`.
   - `mrstt_param_of_proposition1_9_param`: `Proposition1_9_param β → MRSTT_param β` (and
     `Theorem1_3_interior_param β`, `Theorem1_3_smaller_param β`) for all `β ∈ (0, 1)`.
4. **Conditional Global Multiplicity Bounds**:
   - `MRSTT_param β → N(t) =O[atTop] log t / (log log t)^(1 / β - δ)` for every `δ > 0`.
   - `MRSTT_polylog A → N(t) =O[atTop] (log t)^(A / (A + 1))` for every `A > 0`.
-/

@[expose] public section

open Real Filter MeasureTheory intervalIntegral
open scoped BigOperators

namespace SingmastersConjecture

/-! ## Section 1: Parameterized Predicates (H4) -/

/-- Parameterized Vinogradov exponential-sum hypothesis with ratio exponent `γ`
(`(log X)^(2 * γ) / (log F)^2`, recovering `VinogradovExpSum` at `γ = 3 / 2`). -/
def VinogradovExpSumParam (γ : ℝ) : Prop :=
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
      log α * (log F) ^ 2 / (log X) ^ (2 * γ) < (10 : ℝ) ^ (-3 : ℤ) →
      ‖∑ n ∈ Finset.Icc ⌈a⌉₊ ⌊b⌋₊, eChar (f n)‖ ≤
        C * α * X * exp (- (2 : ℝ) ^ (-18 : ℤ) * (log X) ^ (2 * γ) / (log F) ^ 2)

/-- Parameterized Proposition 1.12(i): exponential-sum equidistribution over primes up to
`exp((log P)^(γ - ε))`. -/
def Proposition1_12_i_param (γ : ℝ) : Prop :=
  ∀ (ε A K : ℝ), 0 < ε → 0 < A → 0 < K →
    ∃ C : ℝ, 0 < C ∧
      ∀ (P a b N M : ℝ) (j : ℕ),
        2 ≤ P → P ≤ a → a ≤ b → b ≤ 2 * P → 1 ≤ j →
        |N| ≤ K * exp (log P ^ (γ - ε)) →
        |M| ≤ K * exp (log P ^ (γ - ε)) →
        ‖(∑ p ∈ (Finset.Icc ⌈a⌉₊ ⌊b⌋₊).filter Nat.Prime,
            eChar (N / (p : ℝ) + M / (p : ℝ) ^ j)) -
          ∫ t in a..b, eChar (N / t + M / t ^ j) / (log t : ℂ)‖ ≤
        C * P / (log P) ^ A

/-- Parameterized Proposition 1.12(ii): smooth `ℤ²`-periodic equidistribution over primes up to
`exp((log P)^(γ - ε))`. -/
def Proposition1_12_ii_param (γ : ℝ) : Prop :=
  ∀ (ε A K : ℝ), 0 < ε → 0 < A → 0 < K →
    ∃ C : ℝ, 0 < C ∧
      ∀ (P a b N M B : ℝ) (j : ℕ) (W : ℝ → ℝ → ℂ),
        2 ≤ P → P ≤ a → a ≤ b → b ≤ 2 * P → 1 ≤ j →
        |N| ≤ K * exp (log P ^ (γ - ε)) →
        |M| ≤ K * exp (log P ^ (γ - ε)) →
        SmoothPeriodic2D W B →
        ‖(∑ p ∈ (Finset.Icc ⌈a⌉₊ ⌊b⌋₊).filter Nat.Prime,
            W (N / (p : ℝ)) (M / (p : ℝ) ^ j)) -
          ∫ t in a..b, W (N / t) (M / t ^ j) / (log t : ℂ)‖ ≤
        C * B * P / (log P) ^ A

/-- Parameterized Proposition 1.9: distance estimate between left-half solutions at threshold
`exp((log (n + n'))^(β + ε))`. -/
def Proposition1_9_param (β : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
    ∀ (t n m n' m' : ℕ),
      2 ≤ t →
      n.choose m = t → n'.choose m' = t →
      1 ≤ m → 2 * m ≤ n →
      1 ≤ m' → 2 * m' ≤ n' →
      (|(m' : ℝ) - m| ≤ C * exp (log ((n + n' : ℕ) : ℝ) ^ (β + ε))) ∧
      (exp (log ((n + n' : ℕ) : ℝ) ^ (β + ε)) ≤ (m : ℝ) →
       exp (log ((n + n' : ℕ) : ℝ) ^ (β + ε)) ≤ (m' : ℝ) →
       |(n' : ℝ) - n| ≤ C * exp (log ((n + n' : ℕ) : ℝ) ^ (β + ε)))

/-- Parameterized Proposition 1.10 (ratio bound) at threshold `exp((log n)^(β + ε))`. -/
def Proposition1_10_ratio_param (β : ℝ) : Prop :=
  ∀ (ε ε' ε'' C₁ : ℝ), 0 < ε → ε < 1 → 0 < ε' → ε' < ε'' → ε'' < 1 → 0 < C₁ →
    ∃ t₁ : ℕ, ∀ (t n m n' m' : ℕ), t₁ ≤ t →
      n.choose m = t → n'.choose m' = t →
      exp (log n ^ (β + ε)) ≤ (m : ℝ) → 2 * m ≤ n →
      exp (log n' ^ (β + ε)) ≤ (m' : ℝ) → 2 * m' ≤ n' →
      m' < m → n < n' →
      (n' : ℝ) - n ≤ exp (C₁ * (log (log t)) ^ (1 - ε'')) →
      (n : ℝ) / exp (log n ^ (1 - ε')) < (m : ℝ)

/-- Parameterized Proposition 1.10 (Kane-type local estimate) at threshold
`exp((log n)^(β + ε))`. -/
def Proposition1_10_param (β : ℝ) : Prop :=
  ∀ (ε ε' C₁ : ℝ), 0 < ε → ε < 1 → 0 < ε' → ε' < 1 → 0 < C₁ →
    ∃ t₁ : ℕ, ∀ (t n m : ℕ), t₁ ≤ t →
      n.choose m = t →
      exp (log n ^ (β + ε)) ≤ (m : ℝ) → 2 * m ≤ n →
      {p : ℕ × ℕ | p.1.choose p.2 = t ∧ p.2 < m ∧ n < p.1 ∧ 2 * p.2 ≤ p.1 ∧
        ((m : ℝ) - p.2) + ((p.1 : ℝ) - n) ≤ exp (C₁ * (log (log t)) ^ (1 - ε'))}.ncard ≤ 1

/-- Parameterized `MRSTT` (left-half interior bound `≤ 2`) at sub-exponential threshold
`exp((log n)^(β + ε))`. -/
def MRSTT_param (β : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < 1 → ∃ t₁ : ℕ, ∀ t : ℕ, t₁ ≤ t →
    {p : ℕ × ℕ | p.1.choose p.2 = t ∧ exp (log p.1 ^ (β + ε)) ≤ p.2 ∧
      2 * p.2 ≤ p.1}.ncard ≤ 2

/-- Parameterized `Theorem1_3_interior` (full-interior bound `≤ 4`) at threshold
`exp((log n)^(β + ε))`. -/
def Theorem1_3_interior_param (β : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < 1 → ∃ t₁ : ℕ, ∀ t : ℕ, t₁ ≤ t →
    {p : ℕ × ℕ | p.1.choose p.2 = t ∧ exp (log p.1 ^ (β + ε)) ≤ p.2 ∧
      (p.2 : ℝ) ≤ (p.1 : ℝ) - exp (log p.1 ^ (β + ε))}.ncard ≤ 4

/-- Parameterized `Theorem1_3_smaller` (smaller-interior bound `≤ 1`) at threshold
`exp((log n)^(β + ε))`. -/
def Theorem1_3_smaller_param (β : ℝ) : Prop :=
  ∀ ε ε' : ℝ, 0 < ε → ε < 1 → 0 < ε' → ε' < ε / (β + ε) →
    ∃ t₁ : ℕ, ∀ t : ℕ, t₁ ≤ t →
      {p : ℕ × ℕ | p.1.choose p.2 = t ∧ exp (log p.1 ^ (β + ε)) ≤ p.2 ∧
        (p.2 : ℝ) ≤ (p.1 : ℝ) / exp (log p.1 ^ (1 - ε'))}.ncard ≤ 1

/-- Polylogarithmic interior bound `MRSTT_polylog A`: for all sufficiently large `t`, there are at
most two left-half solutions `(n, m)` to `C(n, m) = t` with `(log n)^A ≤ m ≤ n / 2`. -/
def MRSTT_polylog (A : ℝ) : Prop :=
  ∃ t₁ : ℕ, ∀ t : ℕ, t₁ ≤ t →
    {p : ℕ × ℕ | p.1.choose p.2 = t ∧ (log (p.1 : ℝ)) ^ A ≤ (p.2 : ℝ) ∧
      2 * p.2 ≤ p.1}.ncard ≤ 2

/-- Parameterized outer left-half solution set at sub-exponential threshold `β + ε`. -/
def outerLeftSetParam (β ε : ℝ) (t : ℕ) : Set (ℕ × ℕ) :=
  {p : ℕ × ℕ | p.1.choose p.2 = t ∧ 2 ≤ p.2 ∧
    (p.2 : ℝ) < exp (log (p.1 : ℝ) ^ (β + ε)) ∧ 2 * p.2 ≤ p.1}

/-- Polylogarithmic outer left-half solution set `2 ≤ m < (log n)^A`. -/
def outerLeftSetPolylog (A : ℝ) (t : ℕ) : Set (ℕ × ℕ) :=
  {p : ℕ × ℕ | p.1.choose p.2 = t ∧ 2 ≤ p.2 ∧
    (p.2 : ℝ) < (log (p.1 : ℝ)) ^ A ∧ 2 * p.2 ≤ p.1}

/-! ## Section 2: Exact Specialization Recovering `Statements.lean` at `β = 2/3`, `γ = 3/2` -/

private lemma log_rpow_two_mul_three_halves {X : ℝ} :
    (log X) ^ (2 * ((3 : ℝ) / 2)) = (log X) ^ (3 : ℕ) := by
  have h : (2 : ℝ) * ((3 : ℝ) / 2) = ((3 : ℕ) : ℝ) := by norm_num
  rw [h, Real.rpow_natCast]

/-- Exact recovery of `VinogradovExpSum` from `VinogradovExpSumParam (3 / 2)`. -/
theorem vinogradovExpSumParam_three_halves_iff :
    VinogradovExpSumParam ((3 : ℝ) / 2) ↔ VinogradovExpSum := by
  constructor
  · rintro ⟨C, hC, h⟩
    refine ⟨C, hC, fun X F α a b f hX hF hα ha hab hb hder hcd hcond => ?_⟩
    have hr := log_rpow_two_mul_three_halves (X := X)
    rw [← hr] at hcond
    simpa only [hr] using h X F α a b f hX hF hα ha hab hb hder hcd hcond
  · rintro ⟨C, hC, h⟩
    refine ⟨C, hC, fun X F α a b f hX hF hα ha hab hb hder hcd hcond => ?_⟩
    have hr := log_rpow_two_mul_three_halves (X := X)
    rw [hr] at hcond
    simpa only [hr] using h X F α a b f hX hF hα ha hab hb hder hcd hcond

/-- Exact recovery of `Proposition1_12_i` from `Proposition1_12_i_param (3 / 2)`. -/
theorem proposition1_12_i_param_three_halves_iff :
    Proposition1_12_i_param ((3 : ℝ) / 2) ↔ Proposition1_12_i :=
  Iff.rfl

/-- Exact recovery of `Proposition1_12_ii` from `Proposition1_12_ii_param (3 / 2)`. -/
theorem proposition1_12_ii_param_three_halves_iff :
    Proposition1_12_ii_param ((3 : ℝ) / 2) ↔ Proposition1_12_ii :=
  Iff.rfl

/-- Exact recovery of `Proposition1_9` from `Proposition1_9_param (2 / 3)`. -/
theorem proposition1_9_param_two_thirds_iff :
    Proposition1_9_param ((2 : ℝ) / 3) ↔ Proposition1_9 :=
  Iff.rfl

/-- Exact recovery of `Proposition1_10_ratio` from `Proposition1_10_ratio_param (2 / 3)`. -/
theorem proposition1_10_ratio_param_two_thirds_iff :
    Proposition1_10_ratio_param ((2 : ℝ) / 3) ↔ Proposition1_10_ratio :=
  Iff.rfl

/-- Exact recovery of `Proposition1_10` from `Proposition1_10_param (2 / 3)`. -/
theorem proposition1_10_param_two_thirds_iff :
    Proposition1_10_param ((2 : ℝ) / 3) ↔ Proposition1_10 :=
  Iff.rfl

/-- Exact recovery of `MRSTT` from `MRSTT_param (2 / 3)`. -/
theorem mrstt_param_two_thirds_iff :
    MRSTT_param ((2 : ℝ) / 3) ↔ MRSTT :=
  Iff.rfl

/-- Exact recovery of `Theorem1_3_interior` from `Theorem1_3_interior_param (2 / 3)`. -/
theorem theorem1_3_interior_param_two_thirds_iff :
    Theorem1_3_interior_param ((2 : ℝ) / 3) ↔ Theorem1_3_interior :=
  Iff.rfl

/-- Exact recovery of `Theorem1_3_smaller` from `Theorem1_3_smaller_param (2 / 3)`. -/
theorem theorem1_3_smaller_param_two_thirds_iff :
    Theorem1_3_smaller_param ((2 : ℝ) / 3) ↔ Theorem1_3_smaller :=
  Iff.rfl

/-- Unconditional baseline instantiation of `VinogradovExpSumParam (3 / 2)`. -/
theorem vinogradovExpSumParam_three_halves : VinogradovExpSumParam ((3 : ℝ) / 2) :=
  vinogradovExpSumParam_three_halves_iff.mpr Prerequisites.vinogradov_exp_sum

/-- Unconditional baseline instantiation of `MRSTT_param (2 / 3)`. -/
theorem mrstt_param_two_thirds : MRSTT_param ((2 : ℝ) / 3) :=
  mrstt_param_two_thirds_iff.mpr mrstt_base

/-! ## Section 3: Unconditional Internal Chain for Sub-Exponential `β ∈ (0, 1)`, `γ > 1` -/

/-- Parameterized **Proposition 1.12(ii)** deduced from parameterized **Proposition 1.12(i)**
for every exponent `γ > 1` via 2D Fourier inversion (`Equidistribution.Fourier2D`). -/
theorem proposition1_12_ii_param_of_i (γ : ℝ) (hγ : 1 < γ)
    (h1 : Proposition1_12_i_param γ) : Proposition1_12_ii_param γ := by
  intro ε A K hε hA hK
  set ε' : ℝ := min ε ((γ - 1) / 2)
  have hε'_pos : 0 < ε' := lt_min hε (by linarith)
  have hε'_le : ε' ≤ ε := min_le_left _ _
  have hγ_sub_pos : 0 < γ - ε' / 2 := by
    have hle : ε' ≤ (γ - 1) / 2 := min_le_right _ _
    linarith
  obtain ⟨C₁, hC₁_pos, hprop1⟩ := h1 (ε' / 2) A K (by positivity) hA hK
  obtain ⟨P₁, hP₁3, hP₁⟩ := Equidistribution.exists_log_pow_le_exp_rpow (C := 1) (p := 2 * A)
    (q := γ - ε' / 2) (c := 1 / 2) hγ_sub_pos (by norm_num)
  set U₀ : ℝ := max (2 ^ (2 / ε')) 3
  set P₀ : ℝ := max P₁ (Real.exp U₀)
  have hP₀3 : 3 ≤ P₀ := hP₁3.trans (le_max_left _ _)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  set C_small : ℝ := (3 + 1 / Real.log 2) * (Real.log P₀) ^ A
  set C : ℝ := max (25 * C₁ + 150) C_small
  refine ⟨C, by positivity, fun P a b N M B j W hP2 hPa hab hb2P hj hN hM hW => ?_⟩
  have hP_pos : 0 < P := by linarith
  have hlogP_pos : 0 < Real.log P := Real.log_pos (by linarith)
  have hB : 0 ≤ B := hW.nonneg_B
  have hW_bound : ∀ x y : ℝ, ‖W x y‖ ≤ B := fun x y => by
    simpa using hW.bound_x 0 (by norm_num) x y
  set primes := (Finset.Icc ⌈a⌉₊ ⌊b⌋₊).filter Nat.Prime
  have hprimes_card : (primes.card : ℝ) ≤ 3 * P := by
    have h1' : primes.card ≤ (Finset.Icc ⌈a⌉₊ ⌊b⌋₊).card := Finset.card_filter_le _ _
    have h2' : ((Finset.Icc ⌈a⌉₊ ⌊b⌋₊).card : ℝ) ≤ 3 * P := by
      by_cases hne : ⌈a⌉₊ ≤ ⌊b⌋₊
      · have hc : ((Finset.Icc ⌈a⌉₊ ⌊b⌋₊).card : ℝ) = (⌊b⌋₊ : ℝ) - (⌈a⌉₊ : ℝ) + 1 := by
          rw [Nat.card_Icc]
          have : ⌊b⌋₊ + 1 - ⌈a⌉₊ = (⌊b⌋₊ - ⌈a⌉₊) + 1 := by omega
          rw [this, Nat.cast_add, Nat.cast_sub hne, Nat.cast_one]
        rw [hc]
        have hfl : (⌊b⌋₊ : ℝ) ≤ b := Nat.floor_le (by linarith)
        have hcl : a ≤ (⌈a⌉₊ : ℝ) := Nat.le_ceil a
        linarith
      · rw [Finset.Icc_eq_empty hne, Finset.card_empty, Nat.cast_zero]; positivity
    exact (Nat.cast_le.mpr h1').trans h2'
  by_cases hP_small : P < P₀
  · have hsum_bd : ‖∑ p ∈ primes, W (N / (p : ℝ)) (M / (p : ℝ) ^ j)‖ ≤ 3 * B * P := by
      calc _ ≤ ∑ p ∈ primes, ‖W (N / (p : ℝ)) (M / (p : ℝ) ^ j)‖ := norm_sum_le _ _
        _ ≤ ∑ _p ∈ primes, B := Finset.sum_le_sum (fun p _ => hW_bound _ _)
        _ = (primes.card : ℝ) * B := by simp
        _ ≤ (3 * P) * B := mul_le_mul_of_nonneg_right hprimes_card hB
        _ = 3 * B * P := by ring
    have hint_bd : ‖∫ t in a..b, W (N / t) (M / t ^ j) / (Real.log t : ℂ)‖ ≤
        (1 / Real.log 2) * B * P := by
      calc ‖∫ t in a..b, W (N / t) (M / t ^ j) / (Real.log t : ℂ)‖
          ≤ (B / Real.log 2) * |b - a| := by
            refine norm_integral_le_of_norm_le_const (fun t ht => ?_)
            rw [Set.uIoc_of_le hab] at ht
            have ht2 : 2 ≤ t := by linarith [ht.1]
            have hlt : Real.log 2 ≤ Real.log t := Real.log_le_log two_pos ht2
            rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (hlog2_pos.le.trans hlt)]
            exact div_le_div₀ hB (hW_bound _ _) hlog2_pos hlt
        _ = (B / Real.log 2) * (b - a) := by rw [abs_of_nonneg (sub_nonneg.mpr hab)]
        _ ≤ (B / Real.log 2) * P := by gcongr; linarith
        _ = (1 / Real.log 2) * B * P := by ring
    have hlog_le : (Real.log P) ^ A ≤ (Real.log P₀) ^ A :=
      Real.rpow_le_rpow hlogP_pos.le (Real.log_le_log hP_pos hP_small.le) hA.le
    calc ‖(∑ p ∈ primes, W (N / (p : ℝ)) (M / (p : ℝ) ^ j)) -
            ∫ t in a..b, W (N / t) (M / t ^ j) / (Real.log t : ℂ)‖
        ≤ 3 * B * P + (1 / Real.log 2) * B * P :=
          (norm_sub_le _ _).trans (add_le_add hsum_bd hint_bd)
      _ = (3 + 1 / Real.log 2) * B * P := by ring
      _ ≤ (3 + 1 / Real.log 2) * B * P * ((Real.log P₀) ^ A / (Real.log P) ^ A) := by
          refine le_mul_of_one_le_right (by positivity) ?_
          exact (one_le_div (Real.rpow_pos_of_pos hlogP_pos A)).mpr hlog_le
      _ = C_small * B * P / (Real.log P) ^ A := by simp only [C_small]; ring
      _ ≤ C * B * P / (Real.log P) ^ A := by
          have : C_small ≤ C := le_max_right _ _
          gcongr
  push Not at hP_small
  have hP_ge1 : P₁ ≤ P := (le_max_left _ _).trans hP_small
  have hlogP_geU : U₀ ≤ Real.log P := by
    have h1' := Real.log_le_log (Real.exp_pos U₀) ((le_max_right _ _).trans hP_small)
    rwa [Real.log_exp] at h1'
  have hlogP_ge3 : 3 ≤ Real.log P := (le_max_right _ _).trans hlogP_geU
  set L : ℕ := ⌊(Real.log P) ^ (2 * A)⌋₊
  have hlog2A_ge1 : 1 ≤ (Real.log P) ^ (2 * A) := Real.one_le_rpow (by linarith) (by positivity)
  have hL1 : 1 ≤ L := Nat.le_floor (by norm_cast : ((1 : ℕ) : ℝ) ≤ (Real.log P) ^ (2 * A))
  have hL_le : (L : ℝ) ≤ (Real.log P) ^ (2 * A) := Nat.floor_le (by positivity)
  have hL_ge : (Real.log P) ^ (2 * A) / 2 ≤ (L : ℝ) := by
    have h1' : (Real.log P) ^ (2 * A) < (L : ℝ) + 1 := Nat.lt_floor_add_one _
    have h2' : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL1
    linarith
  set S_L : Finset (ℤ × ℤ) := Finset.Icc (-(L : ℤ)) L ×ˢ Finset.Icc (-(L : ℤ)) L
  let W_L : ℝ → ℝ → ℂ := fun x y =>
    ∑ nm ∈ S_L, Equidistribution.fourierCoeff2D W nm * eChar ((nm.1 : ℝ) * x + (nm.2 : ℝ) * y)
  have htrunc : ∀ x y : ℝ, ‖W x y - W_L x y‖ ≤ 24 * B / (Real.log P) ^ (2 * A) := by
    intro x y
    refine (Equidistribution.norm_sub_fourierTrunc2D_le hW hL1 x y).trans ?_
    have h1' : 12 * B / (L : ℝ) ≤ 12 * B / ((Real.log P) ^ (2 * A) / 2) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hL_ge
    linarith [show 12 * B / ((Real.log P) ^ (2 * A) / 2) = 24 * B / (Real.log P) ^ (2 * A) by ring]
  have hcont_inv_log : ContinuousOn (fun t : ℝ => ((Real.log t : ℂ))⁻¹) (Set.Icc a b) := by
    refine (Complex.continuous_ofReal.comp_continuousOn
      (Real.continuousOn_log.mono (fun t ht => by
        simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
        linarith [ht.1]))).inv₀ (fun t ht => ?_)
    exact Complex.ofReal_ne_zero.mpr (Real.log_pos (by linarith [ht.1])).ne'
  have hcont_phase : ContinuousOn (fun t : ℝ => (N / t, M / t ^ j)) (Set.Icc a b) := by
    refine ContinuousOn.prodMk ?_ ?_
    · exact continuousOn_const.div continuousOn_id (fun t ht => by linarith [ht.1])
    · exact continuousOn_const.div (continuousOn_id.pow j)
        (fun t ht => pow_ne_zero j (by linarith [ht.1]))
  have hint_W :
      IntervalIntegrable (fun t => W (N / t) (M / t ^ j) / (Real.log t : ℂ)) volume a b := by
    have h1' : ContinuousOn (fun t => W (N / t) (M / t ^ j) * ((Real.log t : ℂ))⁻¹)
        (Set.Icc a b) :=
      (hW.continuous_W.comp_continuousOn hcont_phase).mul hcont_inv_log
    exact (h1'.congr (fun t _ => (div_eq_mul_inv _ _).symm)).intervalIntegrable_of_Icc hab
  have hcont_term : ∀ nm : ℤ × ℤ,
      ContinuousOn (fun t => eChar (((nm.1 : ℝ) * N) / t + ((nm.2 : ℝ) * M) / t ^ j) /
        (Real.log t : ℂ)) (Set.Icc a b) := by
    intro nm
    have h1' : ContinuousOn (fun t => eChar (((nm.1 : ℝ) * N) / t + ((nm.2 : ℝ) * M) / t ^ j) *
        ((Real.log t : ℂ))⁻¹) (Set.Icc a b) := by
      refine (Equidistribution.continuous_eChar.comp_continuousOn ?_).mul hcont_inv_log
      exact (continuousOn_const.div continuousOn_id
          (fun t ht => by simp only [id_eq]; linarith [ht.1])).add
        (continuousOn_const.div (continuousOn_id.pow j)
          (fun t ht => pow_ne_zero j (by linarith [ht.1])))
    exact h1'.congr (fun t _ => (div_eq_mul_inv _ _).symm)
  have hint_term : ∀ nm : ℤ × ℤ,
      IntervalIntegrable (fun t => eChar (((nm.1 : ℝ) * N) / t + ((nm.2 : ℝ) * M) / t ^ j) /
        (Real.log t : ℂ)) volume a b :=
    fun nm => (hcont_term nm).intervalIntegrable_of_Icc hab
  have hint_WL :
      IntervalIntegrable (fun t => W_L (N / t) (M / t ^ j) / (Real.log t : ℂ)) volume a b := by
    have heq : (fun t => W_L (N / t) (M / t ^ j) / (Real.log t : ℂ)) =
        fun t => ∑ nm ∈ S_L, Equidistribution.fourierCoeff2D W nm *
          (eChar (((nm.1 : ℝ) * N) / t + ((nm.2 : ℝ) * M) / t ^ j) / (Real.log t : ℂ)) := by
      ext t
      simp only [W_L, Finset.sum_div]
      refine Finset.sum_congr rfl (fun nm _ => ?_)
      rw [mul_div_assoc]; congr 3; ring
    rw [heq]
    exact (continuousOn_finsetSum S_L
      (fun nm _ => continuousOn_const.mul (hcont_term nm))).intervalIntegrable_of_Icc hab
  have hlog2A_ge_A : (Real.log P) ^ A ≤ (Real.log P) ^ (2 * A) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  have herr_sum : ‖(∑ p ∈ primes, W (N / (p : ℝ)) (M / (p : ℝ) ^ j)) -
        ∑ p ∈ primes, W_L (N / (p : ℝ)) (M / (p : ℝ) ^ j)‖ ≤
      72 * B * P / (Real.log P) ^ A := by
    rw [← Finset.sum_sub_distrib]
    calc _ ≤ ∑ p ∈ primes,
            ‖W (N / (p : ℝ)) (M / (p : ℝ) ^ j) - W_L (N / (p : ℝ)) (M / (p : ℝ) ^ j)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ _p ∈ primes, (24 * B / (Real.log P) ^ (2 * A)) :=
          Finset.sum_le_sum (fun p _ => htrunc _ _)
      _ = (primes.card : ℝ) * (24 * B / (Real.log P) ^ (2 * A)) := by simp
      _ ≤ (3 * P) * (24 * B / (Real.log P) ^ A) := by
          refine mul_le_mul hprimes_card ?_ (by positivity) (by positivity)
          exact div_le_div_of_nonneg_left (by positivity)
            (Real.rpow_pos_of_pos hlogP_pos A) hlog2A_ge_A
      _ = 72 * B * P / (Real.log P) ^ A := by ring
  have herr_int : ‖(∫ t in a..b, W (N / t) (M / t ^ j) / (Real.log t : ℂ)) -
        ∫ t in a..b, W_L (N / t) (M / t ^ j) / (Real.log t : ℂ)‖ ≤
      24 * B * P / (Real.log P) ^ A := by
    rw [← intervalIntegral.integral_sub hint_W hint_WL]
    calc ‖∫ t in a..b, (W (N / t) (M / t ^ j) / (Real.log t : ℂ) -
            W_L (N / t) (M / t ^ j) / (Real.log t : ℂ))‖
        ≤ (24 * B / (Real.log P) ^ (2 * A)) * |b - a| := by
          refine norm_integral_le_of_norm_le_const (fun t ht => ?_)
          rw [Set.uIoc_of_le hab] at ht
          rw [← sub_div, norm_div, Complex.norm_real]
          have hlt : 1 ≤ Real.log t := by
            have h1' : Real.log P ≤ Real.log t := Real.log_le_log hP_pos (hPa.trans ht.1.le)
            linarith
          rw [Real.norm_of_nonneg (by linarith)]
          exact (div_le_self (norm_nonneg _) hlt).trans (htrunc _ _)
      _ = (24 * B / (Real.log P) ^ (2 * A)) * (b - a) := by
          rw [abs_of_nonneg (sub_nonneg.mpr hab)]
      _ ≤ (24 * B / (Real.log P) ^ A) * P := by
          refine mul_le_mul ?_ (by linarith) (sub_nonneg.mpr hab) (by positivity)
          exact div_le_div_of_nonneg_left (by positivity)
            (Real.rpow_pos_of_pos hlogP_pos A) hlog2A_ge_A
      _ = 24 * B * P / (Real.log P) ^ A := by ring
  have hfreq_bound : ∀ (n : ℤ) (X : ℝ), |((n : ℝ))| ≤ (Real.log P) ^ (2 * A) →
      |X| ≤ K * Real.exp ((Real.log P) ^ (γ - ε)) →
      |(n : ℝ) * X| ≤ K * Real.exp ((Real.log P) ^ (γ - ε' / 2)) := by
    intro n X hn hX
    have hexp_le : Real.exp ((Real.log P) ^ (γ - ε)) ≤
        Real.exp ((Real.log P) ^ (γ - ε')) :=
      Real.exp_le_exp.mpr (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith))
    have hgap :
        (Real.log P) ^ (γ - ε') + (1 / 2) * (Real.log P) ^ (γ - ε' / 2) ≤
        (Real.log P) ^ (γ - ε' / 2) := by
      have h2_le : (2 : ℝ) ≤ (Real.log P) ^ (ε' / 2) := by
        have hU : (2 : ℝ) ^ (2 / ε') ≤ Real.log P := (le_max_left _ _).trans hlogP_geU
        calc (2 : ℝ) = ((2 : ℝ) ^ (2 / ε')) ^ (ε' / 2) := by
              rw [← Real.rpow_mul (by norm_num)]
              have : (2 / ε') * (ε' / 2) = 1 := by field_simp [hε'_pos.ne']
              rw [this, Real.rpow_one]
          _ ≤ (Real.log P) ^ (ε' / 2) := Real.rpow_le_rpow (by positivity) hU (by positivity)
      have hratio : 2 * (Real.log P) ^ (γ - ε') ≤ (Real.log P) ^ (γ - ε' / 2) := by
        calc 2 * (Real.log P) ^ (γ - ε')
            ≤ (Real.log P) ^ (ε' / 2) * (Real.log P) ^ (γ - ε') := by gcongr
          _ = (Real.log P) ^ (γ - ε' / 2) := by
              rw [← Real.rpow_add hlogP_pos]; congr 1; ring
      linarith
    have hlog2A_exp : (Real.log P) ^ (2 * A) ≤
        Real.exp ((1 / 2) * (Real.log P) ^ (γ - ε' / 2)) := by
      simpa using hP₁ P hP_ge1
    rw [abs_mul]
    calc |(n : ℝ)| * |X|
        ≤ (Real.log P) ^ (2 * A) * (K * Real.exp ((Real.log P) ^ (γ - ε'))) :=
          mul_le_mul hn (hX.trans (mul_le_mul_of_nonneg_left hexp_le hK.le))
            (abs_nonneg _) (by positivity)
      _ ≤ Real.exp ((1 / 2) * (Real.log P) ^ (γ - ε' / 2)) *
            (K * Real.exp ((Real.log P) ^ (γ - ε'))) := by gcongr
      _ = K * Real.exp ((Real.log P) ^ (γ - ε') +
            (1 / 2) * (Real.log P) ^ (γ - ε' / 2)) := by
          rw [Real.exp_add]; ring
      _ ≤ K * Real.exp ((Real.log P) ^ (γ - ε' / 2)) := by gcongr
  have hmain_WL : ‖(∑ p ∈ primes, W_L (N / (p : ℝ)) (M / (p : ℝ) ^ j)) -
        ∫ t in a..b, W_L (N / t) (M / t ^ j) / (Real.log t : ℂ)‖ ≤
      25 * C₁ * B * P / (Real.log P) ^ A := by
    have hsum_swap : ∑ p ∈ primes, W_L (N / (p : ℝ)) (M / (p : ℝ) ^ j) =
        ∑ nm ∈ S_L, Equidistribution.fourierCoeff2D W nm *
          ∑ p ∈ primes, eChar (((nm.1 : ℝ) * N) / (p : ℝ) + ((nm.2 : ℝ) * M) / (p : ℝ) ^ j) := by
      simp only [W_L]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun nm _ => ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun p _ => by congr 2; ring)
    have hint_swap : ∫ t in a..b, W_L (N / t) (M / t ^ j) / (Real.log t : ℂ) =
        ∑ nm ∈ S_L, Equidistribution.fourierCoeff2D W nm *
          ∫ t in a..b,
            eChar (((nm.1 : ℝ) * N) / t + ((nm.2 : ℝ) * M) / t ^ j) / (Real.log t : ℂ) := by
      have heq : (fun t => W_L (N / t) (M / t ^ j) / (Real.log t : ℂ)) =
          fun t => ∑ nm ∈ S_L, Equidistribution.fourierCoeff2D W nm *
            (eChar (((nm.1 : ℝ) * N) / t + ((nm.2 : ℝ) * M) / t ^ j) / (Real.log t : ℂ)) := by
        ext t; simp only [W_L, Finset.sum_div]
        refine Finset.sum_congr rfl (fun nm _ => ?_)
        rw [mul_div_assoc]; congr 3; ring
      rw [heq, intervalIntegral.integral_finsetSum (fun nm _ => (hint_term nm).const_mul _)]
      refine Finset.sum_congr rfl (fun nm _ => intervalIntegral.integral_const_mul _ _)
    rw [hsum_swap, hint_swap, ← Finset.sum_sub_distrib]
    have hL1 := (Equidistribution.summable_fourierCoeff2D hW).2.1 S_L
    calc ‖∑ nm ∈ S_L, (Equidistribution.fourierCoeff2D W nm *
            ∑ p ∈ primes, eChar (((nm.1 : ℝ) * N) / (p : ℝ) + ((nm.2 : ℝ) * M) / (p : ℝ) ^ j) -
          Equidistribution.fourierCoeff2D W nm *
            ∫ t in a..b,
              eChar (((nm.1 : ℝ) * N) / t + ((nm.2 : ℝ) * M) / t ^ j) / (Real.log t : ℂ))‖
        ≤ ∑ nm ∈ S_L, ‖Equidistribution.fourierCoeff2D W nm‖ * (C₁ * P / (Real.log P) ^ A) := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun nm hnm => ?_))
          rw [← mul_sub, norm_mul]
          refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
          rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hnm
          have hn_le : |(nm.1 : ℝ)| ≤ (Real.log P) ^ (2 * A) := by
            have h1' : |(nm.1 : ℝ)| ≤ (L : ℝ) := by
              rw [abs_le]; exact ⟨by exact_mod_cast hnm.1.1, by exact_mod_cast hnm.1.2⟩
            exact h1'.trans hL_le
          have hm_le : |(nm.2 : ℝ)| ≤ (Real.log P) ^ (2 * A) := by
            have h1' : |(nm.2 : ℝ)| ≤ (L : ℝ) := by
              rw [abs_le]; exact ⟨by exact_mod_cast hnm.2.1, by exact_mod_cast hnm.2.2⟩
            exact h1'.trans hL_le
          exact hprop1 P a b ((nm.1 : ℝ) * N) ((nm.2 : ℝ) * M) j hP2 hPa hab hb2P hj
            (hfreq_bound nm.1 N hn_le hN) (hfreq_bound nm.2 M hm_le hM)
      _ = (∑ nm ∈ S_L, ‖Equidistribution.fourierCoeff2D W nm‖) * (C₁ * P / (Real.log P) ^ A) :=
          (Finset.sum_mul _ _ _).symm
      _ ≤ (25 * B) * (C₁ * P / (Real.log P) ^ A) := by gcongr
      _ = 25 * C₁ * B * P / (Real.log P) ^ A := by ring
  have hsplit : (∑ p ∈ primes, W (N / (p : ℝ)) (M / (p : ℝ) ^ j)) -
        ∫ t in a..b, W (N / t) (M / t ^ j) / (Real.log t : ℂ) =
      ((∑ p ∈ primes, W (N / (p : ℝ)) (M / (p : ℝ) ^ j)) -
        ∑ p ∈ primes, W_L (N / (p : ℝ)) (M / (p : ℝ) ^ j)) +
      ((∑ p ∈ primes, W_L (N / (p : ℝ)) (M / (p : ℝ) ^ j)) -
        ∫ t in a..b, W_L (N / t) (M / t ^ j) / (Real.log t : ℂ)) -
      ((∫ t in a..b, W (N / t) (M / t ^ j) / (Real.log t : ℂ)) -
        ∫ t in a..b, W_L (N / t) (M / t ^ j) / (Real.log t : ℂ)) := by ring
  have hC_ge : 25 * C₁ + 150 ≤ C := le_max_left _ _
  calc ‖(∑ p ∈ primes, W (N / (p : ℝ)) (M / (p : ℝ) ^ j)) -
          ∫ t in a..b, W (N / t) (M / t ^ j) / (Real.log t : ℂ)‖
      ≤ 72 * B * P / (Real.log P) ^ A + 25 * C₁ * B * P / (Real.log P) ^ A +
          24 * B * P / (Real.log P) ^ A := by
        rw [hsplit]
        calc _ ≤ ‖((∑ p ∈ primes, W (N / (p : ℝ)) (M / (p : ℝ) ^ j)) -
                  ∑ p ∈ primes, W_L (N / (p : ℝ)) (M / (p : ℝ) ^ j)) +
                ((∑ p ∈ primes, W_L (N / (p : ℝ)) (M / (p : ℝ) ^ j)) -
                  ∫ t in a..b, W_L (N / t) (M / t ^ j) / (Real.log t : ℂ))‖ +
              ‖(∫ t in a..b, W (N / t) (M / t ^ j) / (Real.log t : ℂ)) -
                ∫ t in a..b, W_L (N / t) (M / t ^ j) / (Real.log t : ℂ)‖ := norm_sub_le _ _
          _ ≤ ‖(∑ p ∈ primes, W (N / (p : ℝ)) (M / (p : ℝ) ^ j)) -
                ∑ p ∈ primes, W_L (N / (p : ℝ)) (M / (p : ℝ) ^ j)‖ +
              ‖(∑ p ∈ primes, W_L (N / (p : ℝ)) (M / (p : ℝ) ^ j)) -
                ∫ t in a..b, W_L (N / t) (M / t ^ j) / (Real.log t : ℂ)‖ +
              ‖(∫ t in a..b, W (N / t) (M / t ^ j) / (Real.log t : ℂ)) -
                ∫ t in a..b, W_L (N / t) (M / t ^ j) / (Real.log t : ℂ)‖ := by
              gcongr; exact norm_add_le _ _
          _ ≤ _ := by linarith
    _ = (25 * C₁ + 96) * B * P / (Real.log P) ^ A := by ring
    _ ≤ C * B * P / (Real.log P) ^ A := by
        have : 25 * C₁ + 96 ≤ C := by linarith
        gcongr

/-! ### Continuous Scale Selection (Eliminating the Discrete Dyadic `β = 1/2` Artifact) -/

/-- The resonant set in continuous log-scale `[W, 2W]` for a single target `y ≥ 0` and width `δ`:
`{u ∈ [W, 2W] | ∃ j ≥ 1, |j * u - y| < δ}`. -/
def continuousBadScaleSet (W δ y : ℝ) : Set ℝ :=
  {u ∈ Set.Icc W (2 * W) | ∃ j : ℕ, 1 ≤ j ∧ |(j : ℝ) * u - y| < δ}

/-- Dyadic active-`j` measure bound: for any `W > 0`, `0 < δ ≤ W / 4`, and `y ≥ 0`, the Lebesgue
measure of `continuousBadScaleSet W δ y` is at most `10 * δ`, completely independent of `y` and
any upper cutoff `J_max`. -/
theorem volume_continuousBadScaleSet_le {W δ y : ℝ}
    (hW : 0 < W) (hδ0 : 0 < δ) (hδW : δ ≤ W / 4) (hy : 0 ≤ y) :
    volume (continuousBadScaleSet W δ y) ≤ ENNReal.ofReal (10 * δ) := by
  have hsub_band : ∀ j : ℕ, 1 ≤ j →
      {u : ℝ | |(j : ℝ) * u - y| < δ} ⊆ Set.Ioo ((y - δ) / (j : ℝ)) ((y + δ) / (j : ℝ)) := by
    intro j hj u hu
    have hjpos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [Set.mem_ofPred_eq, abs_lt] at hu
    rw [Set.mem_Ioo, div_lt_iff₀ hjpos, lt_div_iff₀ hjpos]
    constructor <;> linarith
  by_cases hyW : y < W
  · have hsub1 : continuousBadScaleSet W δ y ⊆ Set.Ioo (y - δ) (y + δ) := by
      rintro u ⟨⟨huW, _⟩, ⟨j, hj1, hju⟩⟩
      have hlt : (j : ℝ) * u < y + δ := (abs_lt.mp hju).2 |> fun h => by linarith
      have hj_le1 : j = 1 := by
        by_contra hne
        have hj2 : (2 : ℝ) ≤ (j : ℝ) := by exact_mod_cast (by omega : 2 ≤ j)
        have h2W : 2 * W ≤ (j : ℝ) * u := by nlinarith
        linarith
      subst hj_le1
      have hmem := hsub_band 1 le_rfl hju
      simpa using hmem
    calc volume (continuousBadScaleSet W δ y)
        ≤ volume (Set.Ioo (y - δ) (y + δ)) := measure_mono hsub1
      _ = ENNReal.ofReal ((y + δ) - (y - δ)) := Real.volume_Ioo
      _ = ENNReal.ofReal (2 * δ) := by congr 1; ring
      _ ≤ ENNReal.ofReal (10 * δ) := ENNReal.ofReal_le_ofReal (by linarith)
  · push Not at hyW
    set r : ℝ := y / W
    have hr1 : 1 ≤ r := (one_le_div hW).mpr hyW
    set a : ℕ := ⌊r / 2 - 1 / 8⌋₊ + 1
    set b : ℕ := ⌊r + 1 / 4⌋₊
    set J : Finset ℕ := Finset.Icc a b
    have hactive : ∀ u ∈ continuousBadScaleSet W δ y,
        ∃ j ∈ J, u ∈ Set.Ioo ((y - δ) / (j : ℝ)) ((y + δ) / (j : ℝ)) := by
      rintro u ⟨⟨huW, hu2W⟩, ⟨j, hj1, hju⟩⟩
      have hju' := abs_lt.mp hju
      have hj_gt : r / 2 - 1 / 8 < (j : ℝ) := by
        have h1 : y - δ < (j : ℝ) * (2 * W) := by nlinarith
        have h2 : (y - δ) / (2 * W) < (j : ℝ) := (div_lt_iff₀ (by positivity)).mpr h1
        have h3 : r / 2 - 1 / 8 ≤ (y - δ) / (2 * W) := by
          have heq : (y - δ) / (2 * W) = r / 2 - δ / (2 * W) := by
            simp only [r]; field_simp [hW.ne']
          rw [heq]
          have hdiv : δ / (2 * W) ≤ 1 / 8 := by
            rw [div_le_iff₀ (by positivity)]
            linarith
          linarith
        linarith
      have hj_lt : (j : ℝ) < r + 1 / 4 := by
        have h1 : (j : ℝ) * W < y + δ := by nlinarith
        have h2 : (j : ℝ) < (y + δ) / W := (lt_div_iff₀ hW).mpr h1
        have h3 : (y + δ) / W ≤ r + 1 / 4 := by
          have heq : (y + δ) / W = r + δ / W := by
            simp only [r]; field_simp [hW.ne']
          rw [heq]
          have hdiv : δ / W ≤ 1 / 4 := (div_le_iff₀ hW).mpr (by linarith)
          linarith
        linarith
      have hja : a ≤ j := by
        have hfl : (⌊r / 2 - 1 / 8⌋₊ : ℝ) ≤ r / 2 - 1 / 8 := Nat.floor_le (by linarith)
        have hlt_nat : ⌊r / 2 - 1 / 8⌋₊ < j := by exact_mod_cast (lt_of_le_of_lt hfl hj_gt)
        omega
      have hjb : j ≤ b := Nat.le_floor hj_lt.le
      exact ⟨j, Finset.mem_Icc.mpr ⟨hja, hjb⟩, hsub_band j hj1 hju⟩
    have hsubU : continuousBadScaleSet W δ y ⊆
        ⋃ j ∈ J, Set.Ioo ((y - δ) / (j : ℝ)) ((y + δ) / (j : ℝ)) := by
      intro u hu
      obtain ⟨j, hj, hmem⟩ := hactive u hu
      exact Set.mem_biUnion hj hmem
    have hj_lo : ∀ j ∈ J, (3 / 8 : ℝ) * r ≤ (j : ℝ) := by
      intro j hj
      have hja : a ≤ j := (Finset.mem_Icc.mp hj).1
      have hlt : r / 2 - 1 / 8 < (a : ℝ) := by
        have := Nat.lt_floor_add_one (r / 2 - 1 / 8)
        simpa [a] using this
      have hjaR : (a : ℝ) ≤ (j : ℝ) := by exact_mod_cast hja
      linarith
    have hJ_card : (J.card : ℝ) ≤ (15 / 8 : ℝ) * r := by
      by_cases hab : a ≤ b
      · have hcard : (J.card : ℝ) = (b : ℝ) - (a : ℝ) + 1 := by
          rw [Nat.card_Icc]
          have : b + 1 - a = (b - a) + 1 := by omega
          rw [this, Nat.cast_add, Nat.cast_sub hab, Nat.cast_one]
        rw [hcard]
        have hbR : (b : ℝ) ≤ r + 1 / 4 := Nat.floor_le (by linarith)
        have haR : r / 2 - 1 / 8 < (a : ℝ) := by
          have := Nat.lt_floor_add_one (r / 2 - 1 / 8)
          simpa [a] using this
        linarith
      · simp only [J, Finset.Icc_eq_empty hab, Finset.card_empty, Nat.cast_zero]
        linarith
    have hterm : ∀ j ∈ J,
        volume (Set.Ioo ((y - δ) / (j : ℝ)) ((y + δ) / (j : ℝ))) ≤
          ENNReal.ofReal (2 * δ / ((3 / 8 : ℝ) * r)) := by
      intro j hj
      rw [Real.volume_Ioo]
      have hjge : (3 / 8 : ℝ) * r ≤ (j : ℝ) := hj_lo j hj
      have hjpos : (0 : ℝ) < (j : ℝ) := by linarith
      have hdiff : (y + δ) / (j : ℝ) - (y - δ) / (j : ℝ) = 2 * δ / (j : ℝ) := by
        field_simp [hjpos.ne']; ring
      rw [hdiff]
      exact ENNReal.ofReal_le_ofReal
        (div_le_div_of_nonneg_left (by positivity) (by positivity) hjge)
    calc volume (continuousBadScaleSet W δ y)
        ≤ volume (⋃ j ∈ J, Set.Ioo ((y - δ) / (j : ℝ)) ((y + δ) / (j : ℝ))) :=
          measure_mono hsubU
      _ ≤ ∑ j ∈ J, volume (Set.Ioo ((y - δ) / (j : ℝ)) ((y + δ) / (j : ℝ))) :=
          measure_biUnion_finset_le J _
      _ ≤ ∑ _j ∈ J, ENNReal.ofReal (2 * δ / ((3 / 8 : ℝ) * r)) := Finset.sum_le_sum hterm
      _ = (J.card : ENNReal) * ENNReal.ofReal (2 * δ / ((3 / 8 : ℝ) * r)) := by simp
      _ = ENNReal.ofReal ((J.card : ℝ) * (2 * δ / ((3 / 8 : ℝ) * r))) := by
          rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
      _ ≤ ENNReal.ofReal (10 * δ) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have h1 : (J.card : ℝ) * (2 * δ / ((3 / 8 : ℝ) * r)) ≤
              ((15 / 8 : ℝ) * r) * (2 * δ / ((3 / 8 : ℝ) * r)) := by
            gcongr
          have h2 : ((15 / 8 : ℝ) * r) * (2 * δ / ((3 / 8 : ℝ) * r)) = 10 * δ := by
            field_simp [show r ≠ 0 by linarith]; ring
          linarith

/-- Continuous-scale selection theorem (Theorem 6.1): for any finite target set `Y` of non-negative
real numbers (e.g., `log |a*m + a'*m' + b*n + b'*n'|` over all nonzero tuples in `[-K, K]^4`), if
`0 < δ ≤ W / 4` and `10 * δ * Y.card < W`, then there exists a continuous log-scale
`u ∈ [W, 2W]` avoiding every resonance `|j * u - y| < δ` for all `y ∈ Y` and ALL `j ≥ 1`. -/
theorem exists_good_continuous_scale {W δ : ℝ} (Y : Finset ℝ)
    (hW : 0 < W) (hδ0 : 0 < δ) (hδW : δ ≤ W / 4)
    (hYnn : ∀ y ∈ Y, 0 ≤ y) (hsmall : (Y.card : ℝ) * (10 * δ) < W) :
    ∃ u ∈ Set.Icc W (2 * W), ∀ y ∈ Y, ∀ j : ℕ, 1 ≤ j → δ ≤ |(j : ℝ) * u - y| := by
  set B : Set ℝ := ⋃ y ∈ Y, continuousBadScaleSet W δ y
  have hB_le : volume B ≤ ENNReal.ofReal ((Y.card : ℝ) * (10 * δ)) := by
    calc volume B ≤ ∑ y ∈ Y, volume (continuousBadScaleSet W δ y) := measure_biUnion_finset_le Y _
      _ ≤ ∑ _y ∈ Y, ENNReal.ofReal (10 * δ) :=
          Finset.sum_le_sum (fun y hy => volume_continuousBadScaleSet_le hW hδ0 hδW (hYnn y hy))
      _ = (Y.card : ENNReal) * ENNReal.ofReal (10 * δ) := by simp
      _ = ENNReal.ofReal ((Y.card : ℝ) * (10 * δ)) := by
          rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  have hvolIcc : volume (Set.Icc W (2 * W)) = ENNReal.ofReal W := by
    rw [Real.volume_Icc]
    congr 1; ring
  have hlt : volume B < volume (Set.Icc W (2 * W)) := by
    rw [hvolIcc]
    exact lt_of_le_of_lt hB_le ((ENNReal.ofReal_lt_ofReal_iff hW).mpr hsmall)
  have hne : (Set.Icc W (2 * W) \ B).Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hempty
    exact not_lt_of_ge (measure_mono hempty) hlt
  obtain ⟨u, huIcc, huNotB⟩ := hne
  refine ⟨u, huIcc, fun y hy j hj => ?_⟩
  by_contra hlt'
  push Not at hlt'
  exact huNotB (Set.mem_biUnion hy ⟨huIcc, j, hj, hlt'⟩)

/-! ### Unconditional Parameterized Kane Estimates and Deduction of `MRSTT_param β` -/

/-- Parameterized ratio bound (extending `ratio_bound_of_close_solution` to every `β > 0`). -/
lemma ratio_bound_of_close_solution_param {β ε ε' ε'' C₁ : ℝ}
    (hβ : 0 < β) (hε : 0 < ε) (_hε1 : ε < 1)
    (hε' : 0 < ε') (hε'ε'' : ε' < ε'') (hε''1 : ε'' < 1) (hC₁ : 0 < C₁) :
    ∃ t₁ : ℕ, ∀ (t n m n' m' : ℕ), t₁ ≤ t →
      n.choose m = t → n'.choose m' = t →
      exp (log n ^ (β + ε)) ≤ (m : ℝ) → 2 * m ≤ n →
      m' < m → n < n' →
      (n' : ℝ) - n ≤ exp (C₁ * (log (log t)) ^ (1 - ε'')) →
      (n : ℝ) / exp (log n ^ (1 - ε')) < (m : ℝ) := by
  have h1e''_lt : 1 - ε'' < 1 - ε' := by linarith
  have h1e''_nn : 0 ≤ 1 - ε'' := by linarith
  have hα_pos : 0 < β + ε := by linarith
  set K : ℝ := log 146 + C₁ + 1
  obtain ⟨X₁, _, hX₁⟩ :=
    mul_rpow_le_rpow_eventually (a := 1 - ε'') (b := 1 - ε') (C := K) h1e''_lt
  set L₀ : ℝ := max (max X₁ 2) (log 10 ^ ((β + ε)⁻¹ : ℝ))
  have hL₀_ge2 : 2 ≤ L₀ := le_trans (le_max_right _ _) (le_max_left _ _)
  set T₀ : ℝ := exp (exp L₀)
  refine ⟨max 2 (⌈T₀⌉₊ + 1), fun t n m n' m' ht hch hch' hm_lo h2m hm'_lt _ hclose => ?_⟩
  have ht2 : 2 ≤ t := le_trans (le_max_left _ _) ht
  have ht1 : (1 : ℝ) < (t : ℝ) := by exact_mod_cast (show 1 < t by omega)
  have hT₀_le : T₀ ≤ (t : ℝ) := by
    have : (⌈T₀⌉₊ : ℝ) ≤ (t : ℝ) := by
      exact_mod_cast (show ⌈T₀⌉₊ ≤ t by have := le_trans (le_max_right _ _) ht; omega)
    exact le_trans (Nat.le_ceil T₀) this
  have hlogt_ge : exp L₀ ≤ log t := by
    simpa [T₀, log_exp] using log_le_log (exp_pos _) hT₀_le
  have hllt_ge : L₀ ≤ log (log t) := by
    simpa [log_exp] using log_le_log (exp_pos _) hlogt_ge
  have hlogt_pos : 0 < log t := lt_of_lt_of_le (exp_pos _) hlogt_ge
  have hllt_ge2 : 2 ≤ log (log t) := le_trans hL₀_ge2 hllt_ge
  have hllt_le_logn : log (log t) ≤ log n :=
    log_le_log hlogt_pos (log_t_le_n ht2 hch)
  have hlogn_ge_L₀ : L₀ ≤ log n := le_trans hllt_ge hllt_le_logn
  have hlogn_ge2 : 2 ≤ log n := le_trans hL₀_ge2 hlogn_ge_L₀
  have hlogn_ge_X₁ : X₁ ≤ log n :=
    le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hlogn_ge_L₀
  have hm_ge10 : (10 : ℝ) ≤ (m : ℝ) := by
    have hlog10_pos : 0 ≤ log 10 := log_nonneg (by norm_num)
    have h1 : log 10 ^ ((β + ε)⁻¹ : ℝ) ≤ log n :=
      le_trans (le_max_right _ _) hlogn_ge_L₀
    have h2 := Real.rpow_le_rpow (Real.rpow_nonneg hlog10_pos _) h1 hα_pos.le
    rw [← Real.rpow_mul hlog10_pos, inv_mul_cancel₀ hα_pos.ne', Real.rpow_one] at h2
    calc (10 : ℝ) = exp (log 10) := (exp_log (by norm_num)).symm
      _ ≤ exp (log n ^ (β + ε)) := exp_le_exp.mpr h2
      _ ≤ (m : ℝ) := hm_lo
  have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
  obtain ⟨hm_ge1, hmn_lt, _⟩ := solution_bounds ht2 hch
  obtain ⟨hm'_ge1, hm'n'_lt, _⟩ := solution_bounds ht2 hch'
  have hn_eq : Analytic.curve (t : ℝ) (m : ℝ) = (n : ℝ) :=
    Analytic.curve_nat_eq ht2 hm_ge1 hmn_lt.le hch
  have hn'_eq : Analytic.curve (t : ℝ) (m' : ℝ) = (n' : ℝ) :=
    Analytic.curve_nat_eq ht2 hm'_ge1 hm'n'_lt.le hch'
  have h2m_curve : 2 * (m : ℝ) ≤ Analytic.curve (t : ℝ) (m : ℝ) := by
    rw [hn_eq]; exact_mod_cast h2m
  have hm'_pos : (0 : ℝ) < (m' : ℝ) := by exact_mod_cast (show 0 < m' by omega)
  have hm'_ltR : (m' : ℝ) < (m : ℝ) := by exact_mod_cast hm'_lt
  have hconv := Analytic.curve_sub_gt_neg_deriv_mul ht1 hm'_pos hm'_ltR h2m_curve
  rw [hn_eq, hn'_eq] at hconv
  have hdiff_ge1 : (1 : ℝ) ≤ (m : ℝ) - (m' : ℝ) := by
    have hcast : (m' : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast (show m' + 1 ≤ m from hm'_lt)
    linarith
  have hderiv_nn : 0 ≤ -Analytic.curveDeriv (t : ℝ) (m : ℝ) :=
    neg_nonneg.mpr (Analytic.curveDeriv_nonpos ht1 hm_pos h2m_curve)
  have hstep1 : -Analytic.curveDeriv (t : ℝ) (m : ℝ) ≤ (n' : ℝ) - (n : ℝ) := by
    have hmul : -Analytic.curveDeriv (t : ℝ) (m : ℝ) ≤
        -Analytic.curveDeriv (t : ℝ) (m : ℝ) * ((m : ℝ) - m') :=
      le_mul_of_one_le_right hderiv_nn hdiff_ge1
    linarith
  have hprop1 := (Analytic.prop2_1_deriv1 ht1 hm_ge10 h2m_curve).1
  rw [hn_eq] at hprop1
  have hlogt_div_m : (1 / 2 : ℝ) < log t / (m : ℝ) := by
    have hm_le := le_log_div_log_two_of_choose_eq ht2 hch h2m
    have hlog2_pos : 0 < log 2 := log_pos (by norm_num)
    have hlog2_gt : (1 / 2 : ℝ) < log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
    rw [le_div_iff₀ hlog2_pos] at hm_le
    rw [lt_div_iff₀ hm_pos]
    nlinarith
  have hratio_sub : (1 / 144 : ℝ) * ((n : ℝ) / (m : ℝ) - 2) ≤ (n' : ℝ) - (n : ℝ) := by
    have hn2m_nn : 0 ≤ (n : ℝ) - 2 * (m : ℝ) := by exact_mod_cast (by omega : 0 ≤ n - 2 * m)
    have h1 : (1 / 144 : ℝ) * ((n : ℝ) / (m : ℝ) - 2) ≤
        (1 / 72 : ℝ) * ((n : ℝ) - 2 * (m : ℝ)) * (log t / (m : ℝ) ^ 2) := by
      have heq1 : (1 / 144 : ℝ) * ((n : ℝ) / (m : ℝ) - 2) =
          (1 / 72 : ℝ) * (((n : ℝ) - 2 * (m : ℝ)) / (m : ℝ)) * (1 / 2) := by
        field_simp [hm_pos.ne']; ring
      have heq2 : (1 / 72 : ℝ) * ((n : ℝ) - 2 * (m : ℝ)) * (log t / (m : ℝ) ^ 2) =
          (1 / 72 : ℝ) * (((n : ℝ) - 2 * (m : ℝ)) / (m : ℝ)) * (log t / (m : ℝ)) := by
        field_simp [hm_pos.ne']
      rw [heq1, heq2]
      gcongr
    linarith
  have hexp_ge1 : (1 : ℝ) ≤ exp (C₁ * (log (log t)) ^ (1 - ε'')) := by
    rw [Real.one_le_exp_iff]
    exact mul_nonneg hC₁.le (Real.rpow_nonneg (by linarith) _)
  have hratio_hi : (n : ℝ) / (m : ℝ) ≤ 146 * exp (C₁ * (log (log t)) ^ (1 - ε'')) := by linarith
  have hpow_le : (log (log t)) ^ (1 - ε'') ≤ (log n) ^ (1 - ε'') :=
    Real.rpow_le_rpow (by linarith) hllt_le_logn h1e''_nn
  have hlogn_pow_ge1 : (1 : ℝ) ≤ (log n) ^ (1 - ε'') :=
    Real.one_le_rpow (by linarith) h1e''_nn
  have hexp_lt : 146 * exp (C₁ * (log (log t)) ^ (1 - ε'')) < exp (log n ^ (1 - ε')) := by
    have hlog146_nn : 0 ≤ log 146 := log_nonneg (by norm_num)
    have hsum_lt : log 146 + C₁ * (log (log t)) ^ (1 - ε'') < log n ^ (1 - ε') := by
      have h1 : log 146 + C₁ * (log (log t)) ^ (1 - ε'') < K * (log n) ^ (1 - ε'') := by
        have h1a : log 146 ≤ log 146 * (log n) ^ (1 - ε'') :=
          le_mul_of_one_le_right hlog146_nn hlogn_pow_ge1
        have h1b : C₁ * (log (log t)) ^ (1 - ε'') ≤ C₁ * (log n) ^ (1 - ε'') :=
          mul_le_mul_of_nonneg_left hpow_le hC₁.le
        have h1c : (log 146 + C₁) * (log n) ^ (1 - ε'') + 1 ≤ K * (log n) ^ (1 - ε'') := by
          have : K * (log n) ^ (1 - ε'') =
              (log 146 + C₁) * (log n) ^ (1 - ε'') + (log n) ^ (1 - ε'') := by
            dsimp only [K]; ring
          linarith
        linarith
      exact lt_of_lt_of_le h1 (hX₁ (log n) hlogn_ge_X₁)
    calc 146 * exp (C₁ * (log (log t)) ^ (1 - ε''))
        = exp (log 146 + C₁ * (log (log t)) ^ (1 - ε'')) := by
          rw [Real.exp_add, Real.exp_log (by norm_num)]
      _ < exp (log n ^ (1 - ε')) := exp_lt_exp.mpr hsum_lt
  have hnm_lt : (n : ℝ) / (m : ℝ) < exp (log n ^ (1 - ε')) := lt_of_le_of_lt hratio_hi hexp_lt
  rw [div_lt_iff₀ (exp_pos _)]
  rw [div_lt_iff₀ hm_pos] at hnm_lt
  linarith

/-- Unconditional parameterized **Proposition 1.10 (ratio bound)** for every `β > 0`. -/
theorem proposition1_10_ratio_param (β : ℝ) (hβ : 0 < β) : Proposition1_10_ratio_param β := by
  intro ε ε' ε'' C₁ hε hε1 hε' hε'ε'' hε''1 hC₁
  obtain ⟨t₁, ht₁⟩ := ratio_bound_of_close_solution_param hβ hε hε1 hε' hε'ε'' hε''1 hC₁
  exact ⟨t₁, fun t n m n' m' ht hch hch' hm h2m _ _ hm' hn' hclose =>
    ht₁ t n m n' m' ht hch hch' hm h2m hm' hn' hclose⟩

/-- Unconditional parameterized **Proposition 1.10** (Kane-type local estimate) for every
`β > 0`. -/
theorem proposition1_10_param (β : ℝ) (hβ : 0 < β) : Proposition1_10_param β := by
  intro ε ε' C₁ hε hε1 hε' hε'1 hC₁
  set ε₀ : ℝ := ε' / 2
  have hε₀_pos : 0 < ε₀ := by positivity
  have hε₀_lt : ε₀ < ε' := by dsimp only [ε₀]; linarith
  obtain ⟨t₁, ht₁⟩ := ratio_bound_of_close_solution_param hβ hε hε1 hε₀_pos hε₀_lt hε'1 hC₁
  obtain ⟨t₂, ht₂⟩ := corollary2_3 (ε := (2 : ℝ) / 5) (by norm_num) (by norm_num)
  obtain ⟨X₁, _, hX₁⟩ :=
    mul_rpow_le_rpow_eventually (a := 1 - ε₀) (b := 1) (C := 10) (by linarith)
  obtain ⟨X₂, _, hX₂⟩ :=
    mul_rpow_le_rpow_eventually (a := 1 - ε') (b := 1) (C := (250 / 9) * C₁) (by linarith)
  set L₀ : ℝ := max (max X₁ X₂) 2
  set T₀ : ℝ := exp (exp L₀)
  refine ⟨max (max 2 (⌈T₀⌉₊ + 1)) (max t₁ t₂), fun t n m ht hch hm_lo h2m => ?_⟩
  have ht2 : 2 ≤ t := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) ht)
  have htt₁ : t₁ ≤ t := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) ht)
  have htt₂ : t₂ ≤ t := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) ht)
  have hT₀_le : T₀ ≤ (t : ℝ) := by
    have : (⌈T₀⌉₊ : ℝ) ≤ (t : ℝ) := by
      exact_mod_cast (show ⌈T₀⌉₊ ≤ t by
        have := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) ht); omega)
    exact le_trans (Nat.le_ceil T₀) this
  set S : Set (ℕ × ℕ) :=
    {p : ℕ × ℕ | p.1.choose p.2 = t ∧ p.2 < m ∧ n < p.1 ∧ 2 * p.2 ≤ p.1 ∧
      ((m : ℝ) - p.2) + ((p.1 : ℝ) - n) ≤ exp (C₁ * (log (log t)) ^ (1 - ε'))}
  rcases S.eq_empty_or_nonempty with hSempty | ⟨⟨n₀, m₀⟩, hp₀⟩
  · simp [hSempty]
  dsimp [S] at hp₀
  have hclose₀ : (n₀ : ℝ) - n ≤ exp (C₁ * (log (log t)) ^ (1 - ε')) := by
    have hm₀_nn : (0 : ℝ) ≤ (m : ℝ) - m₀ := by
      have : (m₀ : ℝ) ≤ (m : ℝ) := by exact_mod_cast hp₀.2.1.le
      linarith
    linarith [hp₀.2.2.2.2]
  have hratio : (n : ℝ) / exp (log n ^ (1 - ε₀)) < (m : ℝ) :=
    ht₁ t n m n₀ m₀ htt₁ hch hp₀.1 hm_lo h2m hp₀.2.1 hp₀.2.2.1 hclose₀
  have hlogt_ge : exp L₀ ≤ log t := by
    simpa [T₀, log_exp] using log_le_log (exp_pos _) hT₀_le
  have hllt_ge : L₀ ≤ log (log t) := by
    simpa [log_exp] using log_le_log (exp_pos _) hlogt_ge
  have hlogt_pos : 0 < log t := lt_of_lt_of_le (exp_pos _) hlogt_ge
  have hllt_le_logn : log (log t) ≤ log n := log_le_log hlogt_pos (log_t_le_n ht2 hch)
  have hlogn_ge_L₀ : L₀ ≤ log n := le_trans hllt_ge hllt_le_logn
  have hlogn_ge_X₁ : X₁ ≤ log n :=
    le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hlogn_ge_L₀
  have hlogn_ge_X₂ : X₂ ≤ log n :=
    le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hlogn_ge_L₀
  have hllt_ge2 : 2 ≤ log (log t) := le_trans (le_max_right _ _) hllt_ge
  have hlogn_ge2 : 2 ≤ log n := le_trans (le_max_right _ _) hlogn_ge_L₀
  obtain ⟨hm_ge1, hmn_lt, _⟩ := solution_bounds ht2 hch
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hexp_le_n10 : exp (log n ^ (1 - ε₀)) ≤ (n : ℝ) ^ ((1 : ℝ) / 10) := by
    have h1 := hX₁ (log n) hlogn_ge_X₁
    rw [Real.rpow_one] at h1
    have h2 : log n ^ (1 - ε₀) ≤ (1 / 10 : ℝ) * log n := by linarith
    calc exp (log n ^ (1 - ε₀))
        ≤ exp ((1 / 10 : ℝ) * log n) := exp_le_exp.mpr h2
      _ = (n : ℝ) ^ ((1 : ℝ) / 10) := by rw [Real.rpow_def_of_pos hn_pos]; congr 1; ring
  have hm_ge_n910 : (n : ℝ) ^ ((1 : ℝ) / 2 + (2 : ℝ) / 5) ≤ (m : ℝ) := by
    have h910 : (n : ℝ) ^ ((1 : ℝ) / 2 + (2 : ℝ) / 5) = (n : ℝ) / (n : ℝ) ^ ((1 : ℝ) / 10) := by
      rw [eq_div_iff (Real.rpow_pos_of_pos hn_pos _).ne', ← Real.rpow_add hn_pos]
      norm_num
    rw [h910]
    have hdiv : (n : ℝ) / (n : ℝ) ^ ((1 : ℝ) / 10) ≤ (n : ℝ) / exp (log n ^ (1 - ε₀)) :=
      div_le_div_of_nonneg_left hn_pos.le (exp_pos _) hexp_le_n10
    exact le_trans hdiv hratio.le
  have hcor := ht₂ t n m htt₂ hch h2m hm_ge_n910
  set CSet : Set (ℕ × ℕ) :=
    {p : ℕ × ℕ | p.1.choose p.2 = t ∧ p.2 < m ∧
      (m : ℝ) - (m : ℝ) ^ (((2 : ℝ) / 5) / 10) ≤ (p.2 : ℝ)}
  have hCfin : CSet.Finite := (finite_solutions ht2).subset (fun p hp => hp.1)
  have hsub : S ⊆ CSet := by
    rintro ⟨n', m'⟩ ⟨hch', hm'_lt, hn'_gt, _, hclose'⟩
    refine ⟨hch', hm'_lt, ?_⟩
    have hm_sub : (m : ℝ) - (m' : ℝ) ≤ exp (C₁ * (log (log t)) ^ (1 - ε')) := by
      have hn'_nn : (0 : ℝ) ≤ (n' : ℝ) - n := by
        have : (n : ℝ) ≤ (n' : ℝ) := by exact_mod_cast hn'_gt.le
        linarith
      linarith
    have hexp_le_m : exp (C₁ * (log (log t)) ^ (1 - ε')) ≤
        (m : ℝ) ^ (((2 : ℝ) / 5) / 10) := by
      have hlogm_ge : (9 / 10 : ℝ) * log n ≤ log m := by
        have h1 := log_le_log (Real.rpow_pos_of_pos hn_pos _) hm_ge_n910
        rw [Real.log_rpow hn_pos] at h1
        linarith
      have hpow_le : (log (log t)) ^ (1 - ε') ≤ (log n) ^ (1 - ε') :=
        Real.rpow_le_rpow (by linarith) hllt_le_logn (by linarith)
      have hX2_le := hX₂ (log n) hlogn_ge_X₂
      rw [Real.rpow_one] at hX2_le
      have hcoeff : C₁ * (log (log t)) ^ (1 - ε') ≤ (((2 : ℝ) / 5) / 10) * log m := by
        have h1 : C₁ * (log (log t)) ^ (1 - ε') ≤ C₁ * (log n) ^ (1 - ε') :=
          mul_le_mul_of_nonneg_left hpow_le hC₁.le
        linarith
      calc exp (C₁ * (log (log t)) ^ (1 - ε'))
          ≤ exp ((((2 : ℝ) / 5) / 10) * log m) := exp_le_exp.mpr hcoeff
        _ = (m : ℝ) ^ (((2 : ℝ) / 5) / 10) := by rw [Real.rpow_def_of_pos hm_pos]; congr 1; ring
    linarith
  exact le_trans (Set.ncard_le_ncard hsub hCfin) hcor

/-- Parameterized upper bound on `log n` from `exp((log n)^(β + ε)) ≤ m ≤ log t / log 2`. -/
theorem log_n_le_of_interior_param {β ε : ℝ} (hβ : 0 < β) (hε : 0 < ε) {t n m : ℕ}
    (ht : 2 ≤ t) (hlogt : (log 2)⁻¹ ≤ log t) (h : n.choose m = t)
    (hm_lo : exp (log n ^ (β + ε)) ≤ (m : ℝ)) (h2m : 2 * m ≤ n) :
    log n ≤ (2 * log (log t)) ^ ((β + ε)⁻¹ : ℝ) := by
  have hm_hi : (m : ℝ) ≤ log t / log 2 := le_log_div_log_two_of_choose_eq ht h h2m
  have hlog2_pos : 0 < log 2 := log_pos (by norm_num : (1 : ℝ) < 2)
  have hlogt_pos : 0 < log t := lt_of_lt_of_le (inv_pos.mpr hlog2_pos) hlogt
  have hlogm_le : log m ≤ 2 * log (log t) := by
    have hmpos : (0 : ℝ) < (m : ℝ) := lt_of_lt_of_le (exp_pos _) hm_lo
    have hdiv : log t / log 2 ≤ (log t) ^ 2 := by
      rw [div_eq_mul_inv, sq]
      exact mul_le_mul_of_nonneg_left hlogt hlogt_pos.le
    calc log m ≤ log ((log t) ^ 2) := log_le_log hmpos (le_trans hm_hi hdiv)
      _ = 2 * log (log t) := by rw [log_pow]; norm_num
  have hexp_le : log n ^ (β + ε) ≤ log m := by
    have := log_le_log (exp_pos _) hm_lo
    rwa [log_exp] at this
  have hpow : log n ^ (β + ε) ≤ 2 * log (log t) := le_trans hexp_le hlogm_le
  have hlogn_nn : 0 ≤ log n := by
    obtain ⟨_, hlt, _⟩ := solution_bounds ht h
    exact log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))
  have hα : 0 < β + ε := by linarith
  have hr := Real.rpow_le_rpow (Real.rpow_nonneg hlogn_nn _) hpow (inv_nonneg.mpr hα.le)
  rw [← Real.rpow_mul hlogn_nn, mul_inv_cancel₀ hα.ne', Real.rpow_one] at hr
  exact hr

/-- Parameterized interior localization from `Proposition1_9_param β` (for all `β > 0`). -/
theorem interior_solutions_close_param {β : ℝ} (hβ : 0 < β) (hDist : Proposition1_9_param β)
    {ε ε' : ℝ} (hε : 0 < ε) (_hε1 : ε < 1) (_hε' : 0 < ε')
    (hε'_lt : ε' < ε / (β + ε)) :
    ∃ t₁ : ℕ, ∀ (t n m n' m' : ℕ), t₁ ≤ t →
      n.choose m = t → n'.choose m' = t →
      exp (log n ^ (β + ε)) ≤ (m : ℝ) → 2 * m ≤ n →
      exp (log n' ^ (β + ε)) ≤ (m' : ℝ) → 2 * m' ≤ n' →
      m' < m →
      ((m : ℝ) - m') + ((n' : ℝ) - n) ≤ exp ((log (log t)) ^ (1 - ε')) := by
  have hden : 0 < β + ε := by linarith
  have hfrac : β / (β + ε) < 1 - ε' := by
    have : 1 - ε / (β + ε) = β / (β + ε) := by field_simp [hden.ne']; ring
    linarith
  set δ : ℝ := min (ε / 2) (((1 - ε') * (β + ε) - β) / 2)
  have hδ_pos : 0 < δ := by
    apply lt_min (by linarith)
    have : β < (1 - ε') * (β + ε) := (div_lt_iff₀ hden).mp hfrac
    linarith
  have hδ_lt_ε : δ < ε := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hθ_lt : (β + δ) / (β + ε) < 1 - ε' := by
    rw [div_lt_iff₀ hden]
    have hle : δ ≤ ((1 - ε') * (β + ε) - β) / 2 := min_le_right _ _
    have hgt : β < (1 - ε') * (β + ε) := (div_lt_iff₀ hden).mp hfrac
    linarith
  obtain ⟨C, hC_pos, hC⟩ := hDist δ hδ_pos
  obtain ⟨X₁, _, hX₁⟩ := mul_rpow_le_rpow_eventually
    (a := β + δ) (b := β + ε) (C := (2 : ℝ) ^ (β + δ)) (by linarith)
  set θ : ℝ := (β + δ) / (β + ε)
  set K : ℝ := (3 : ℝ) ^ (β + δ) * (2 : ℝ) ^ θ + |log (2 * C)| + 1
  obtain ⟨X₂, _, hX₂⟩ := mul_rpow_le_rpow_eventually (a := θ) (b := 1 - ε') (C := K) hθ_lt
  set L₀ : ℝ := max (max X₁ (log 2)) 2
  set T₀ : ℝ := max (max (exp (exp (max X₂ 2))) (exp (exp L₀))) (exp (log 2)⁻¹)
  refine ⟨max 2 (⌈T₀⌉₊ + 1), fun t n m n' m' ht hn hn' hm h2m hm' h2m' hlt => ?_⟩
  have ht2 : 2 ≤ t := le_trans (le_max_left _ _) ht
  have hT₀_le : T₀ ≤ (t : ℝ) := by
    have : (⌈T₀⌉₊ : ℝ) ≤ (t : ℝ) := by
      exact_mod_cast (show ⌈T₀⌉₊ ≤ t by have := le_trans (le_max_right _ _) ht; omega)
    exact le_trans (Nat.le_ceil T₀) this
  have hlogt_ge : (log 2)⁻¹ ≤ log t := by
    have h1 : exp (log 2)⁻¹ ≤ (t : ℝ) := le_trans (le_max_right _ _) hT₀_le
    simpa [log_exp] using log_le_log (exp_pos _) h1
  have hllt_ge : max X₂ 2 ≤ log (log t) := by
    have h1 : exp (exp (max X₂ 2)) ≤ (t : ℝ) :=
      le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hT₀_le
    have h2 : exp (max X₂ 2) ≤ log t := by
      simpa [log_exp] using log_le_log (exp_pos _) h1
    simpa [log_exp] using log_le_log (exp_pos _) h2
  have hllt_ge2 : (2 : ℝ) ≤ log (log t) := le_trans (le_max_right _ _) hllt_ge
  have hllt_geX₂ : X₂ ≤ log (log t) := le_trans (le_max_left _ _) hllt_ge
  obtain ⟨hm'_ge1, _, _⟩ := solution_bounds ht2 hn'
  obtain ⟨hm_ge1, _, _⟩ := solution_bounds ht2 hn
  have hnn' : n < n' := lt_of_choose_eq_of_lt hn hn' h2m hlt
  have hlog_n'_ge : L₀ ≤ log n' := by
    have h1 : exp (exp L₀) ≤ (t : ℝ) :=
      le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hT₀_le
    have h2 : exp L₀ ≤ log t := by
      simpa [log_exp] using log_le_log (exp_pos _) h1
    have h3 : exp L₀ ≤ (n' : ℝ) := le_trans h2 (log_t_le_n ht2 hn')
    simpa [log_exp] using log_le_log (exp_pos _) h3
  have hlog_n'_pos : 0 < log n' :=
    lt_of_lt_of_le (by norm_num : (0 : ℝ) < 2) (le_trans (le_max_right _ _) hlog_n'_ge)
  have hsum_le : ((n + n' : ℕ) : ℝ) ≤ 2 * (n' : ℝ) := by
    push_cast; norm_cast; omega
  have hlog_sum_le : log ((n + n' : ℕ) : ℝ) ≤ 2 * log n' := by
    have hn'pos : (0 : ℝ) < (n' : ℝ) := by exact_mod_cast (show 0 < n' by omega)
    have hsum_pos : (0 : ℝ) < ((n + n' : ℕ) : ℝ) := by exact_mod_cast (show 0 < n + n' by omega)
    calc log ((n + n' : ℕ) : ℝ) ≤ log (2 * (n' : ℝ)) := log_le_log hsum_pos hsum_le
      _ = log 2 + log n' := log_mul (by norm_num) hn'pos.ne'
      _ ≤ log n' + log n' := by
        have : log 2 ≤ log n' :=
          le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hlog_n'_ge
        linarith
      _ = 2 * log n' := by ring
  have hlog_sum_nn : 0 ≤ log ((n + n' : ℕ) : ℝ) :=
    log_nonneg (by exact_mod_cast (show 1 ≤ n + n' by omega))
  have hpow_le : log ((n + n' : ℕ) : ℝ) ^ (β + δ) ≤ log n' ^ (β + ε) := by
    have h1 : log ((n + n' : ℕ) : ℝ) ^ (β + δ) ≤ (2 * log n') ^ (β + δ) :=
      Real.rpow_le_rpow hlog_sum_nn hlog_sum_le (by linarith)
    rw [Real.mul_rpow (by norm_num) hlog_n'_pos.le] at h1
    have hX1_le : X₁ ≤ log n' :=
      le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hlog_n'_ge
    exact le_trans h1 (hX₁ (log n') hX1_le)
  have hm'_big : exp (log ((n + n' : ℕ) : ℝ) ^ (β + δ)) ≤ (m' : ℝ) :=
    le_trans (exp_le_exp.mpr hpow_le) hm'
  have hm_big : exp (log ((n + n' : ℕ) : ℝ) ^ (β + δ)) ≤ (m : ℝ) :=
    le_trans hm'_big (by exact_mod_cast hlt.le)
  obtain ⟨hdist_m, hdist_n⟩ := hC t n m n' m' ht2 hn hn' hm_ge1 h2m hm'_ge1 h2m'
  have hdist_n' := hdist_n hm_big hm'_big
  have hm_sub : (m : ℝ) - m' ≤ C * exp (log ((n + n' : ℕ) : ℝ) ^ (β + δ)) := by
    have : |(m' : ℝ) - m| = (m : ℝ) - m' := by
      rw [abs_of_nonpos]
      · ring
      · have : (m' : ℝ) ≤ (m : ℝ) := by exact_mod_cast hlt.le
        linarith
    linarith
  have hn_sub : (n' : ℝ) - n ≤ C * exp (log ((n + n' : ℕ) : ℝ) ^ (β + δ)) := by
    have : |(n' : ℝ) - n| = (n' : ℝ) - n := by
      rw [abs_of_nonneg]
      have : (n : ℝ) ≤ (n' : ℝ) := by exact_mod_cast hnn'.le
      linarith
    linarith
  have hlog_n'_hi : log n' ≤ (2 * log (log t)) ^ ((β + ε)⁻¹ : ℝ) :=
    log_n_le_of_interior_param hβ hε ht2 hlogt_ge hn' hm' h2m'
  have hlog_sum_hi : log ((n + n' : ℕ) : ℝ) ≤ 3 * (2 * log (log t)) ^ ((β + ε)⁻¹ : ℝ) := by
    linarith [Real.rpow_nonneg (by linarith : (0 : ℝ) ≤ 2 * log (log t)) ((β + ε)⁻¹ : ℝ)]
  have hpow_hi : log ((n + n' : ℕ) : ℝ) ^ (β + δ) ≤
      (3 : ℝ) ^ (β + δ) * (2 : ℝ) ^ θ * (log (log t)) ^ θ := by
    have h1 := Real.rpow_le_rpow hlog_sum_nn hlog_sum_hi (by linarith : 0 ≤ β + δ)
    rw [Real.mul_rpow (by norm_num) (Real.rpow_nonneg (by linarith) _),
      ← Real.rpow_mul (by linarith : (0 : ℝ) ≤ 2 * log (log t)),
      Real.mul_rpow (by norm_num) (by linarith)] at h1
    have hexp : (β + ε)⁻¹ * (β + δ) = θ := by
      simp only [θ, div_eq_mul_inv, mul_comm]
    rw [hexp] at h1
    linarith
  have hllt_pow_ge1 : (1 : ℝ) ≤ (log (log t)) ^ θ := by
    have hθ_nn : 0 ≤ θ := div_nonneg (by linarith) hden.le
    exact Real.one_le_rpow (by linarith) hθ_nn
  have hlog_2C : log (2 * C) + log ((n + n' : ℕ) : ℝ) ^ (β + δ) ≤
      (log (log t)) ^ (1 - ε') := by
    have hK_le : log (2 * C) + log ((n + n' : ℕ) : ℝ) ^ (β + δ) ≤
        K * (log (log t)) ^ θ := by
      have h1 : log (2 * C) ≤ |log (2 * C)| + 1 := by linarith only [le_abs_self (log (2 * C))]
      have h2 : log (2 * C) ≤ (|log (2 * C)| + 1) * (log (log t)) ^ θ :=
        le_trans h1 (le_mul_of_one_le_right (by positivity) hllt_pow_ge1)
      have h3 : ((3 : ℝ) ^ (β + δ) * (2 : ℝ) ^ θ + (|log (2 * C)| + 1)) *
          (log (log t)) ^ θ = K * (log (log t)) ^ θ := by simp only [K]; ring
      rw [← h3, add_mul]
      linarith only [h2, hpow_hi]
    exact le_trans hK_le (hX₂ (log (log t)) hllt_geX₂)
  calc ((m : ℝ) - m') + ((n' : ℝ) - n)
      ≤ 2 * C * exp (log ((n + n' : ℕ) : ℝ) ^ (β + δ)) := by linarith
    _ = exp (log (2 * C) + log ((n + n' : ℕ) : ℝ) ^ (β + δ)) := by
      rw [Real.exp_add, Real.exp_log (by positivity)]
    _ ≤ exp ((log (log t)) ^ (1 - ε')) := exp_le_exp.mpr hlog_2C

/-- Unconditional deduction of `MRSTT_param β` from `Proposition1_9_param β` for every
`β ∈ (0, 1)`. -/
theorem mrstt_param_of_proposition1_9_param (β : ℝ) (hβ0 : 0 < β) (_hβ1 : β < 1)
    (hDist : Proposition1_9_param β) : MRSTT_param β := by
  intro ε hε hε1
  set ε' : ℝ := ε / (2 * (β + ε))
  have hden : 0 < β + ε := by linarith
  have hε'_pos : 0 < ε' := by positivity
  have hε'_lt : ε' < ε / (β + ε) := by
    simp only [ε']
    have hpos : 0 < ε / (β + ε) := div_pos hε hden
    have heq : ε / (2 * (β + ε)) = (ε / (β + ε)) / 2 := by field_simp [hden.ne']
    linarith
  have hε'_lt1 : ε' < 1 := by
    have : ε / (β + ε) < 1 := (div_lt_one hden).mpr (by linarith)
    linarith
  obtain ⟨t₁, ht₁⟩ := interior_solutions_close_param hβ0 hDist hε hε1 hε'_pos hε'_lt
  obtain ⟨t₂, ht₂⟩ := proposition1_10_param β hβ0 ε ε' 1 hε hε1 hε'_pos hε'_lt1 zero_lt_one
  refine ⟨max 2 (max t₁ t₂), fun t ht => ?_⟩
  have ht2 : 2 ≤ t := le_trans (le_max_left _ _) ht
  have htt₁ : t₁ ≤ t := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) ht
  have htt₂ : t₂ ≤ t := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) ht
  set S : Set (ℕ × ℕ) :=
    {p : ℕ × ℕ | p.1.choose p.2 = t ∧ exp (log p.1 ^ (β + ε)) ≤ p.2 ∧ 2 * p.2 ≤ p.1}
  have hSfin : S.Finite := (finite_solutions ht2).subset (fun p hp => hp.1)
  rcases S.eq_empty_or_nonempty with hSempty | hSne
  · simp [hSempty]
  · have hne_fin : hSfin.toFinset.Nonempty := by
      rwa [Set.Finite.toFinset_nonempty]
    obtain ⟨p₀, hp₀_mem, hp₀_max⟩ := Finset.exists_max_image hSfin.toFinset Prod.snd hne_fin
    have hp₀ : p₀ ∈ S := (Set.Finite.mem_toFinset hSfin).mp hp₀_mem
    rcases p₀ with ⟨n, m⟩
    dsimp [S] at hp₀
    set K : Set (ℕ × ℕ) :=
      {p : ℕ × ℕ | p.1.choose p.2 = t ∧ p.2 < m ∧ n < p.1 ∧ 2 * p.2 ≤ p.1 ∧
        ((m : ℝ) - p.2) + ((p.1 : ℝ) - n) ≤ exp (1 * (log (log t)) ^ (1 - ε'))}
    have hKcard : K.ncard ≤ 1 := ht₂ t n m htt₂ hp₀.1 hp₀.2.1 hp₀.2.2
    have hKfin : K.Finite := (finite_solutions ht2).subset (fun p hp => hp.1)
    have hsub : S ⊆ insert (n, m) K := by
      intro p hp
      rcases p with ⟨n', m'⟩
      dsimp [S] at hp
      by_cases hmeq : m' = m
      · subst m'
        left
        exact Prod.ext (choose_eq_imp_left_eq ht2 hp.1 hp₀.1) rfl
      · right
        have hle : m' ≤ m := hp₀_max (n', m') ((Set.Finite.mem_toFinset hSfin).mpr hp)
        have hlt : m' < m := lt_of_le_of_ne hle hmeq
        have hnn' : n < n' := lt_of_choose_eq_of_lt hp₀.1 hp.1 hp₀.2.2 hlt
        have hclose := ht₁ t n m n' m' htt₁ hp₀.1 hp.1 hp₀.2.1 hp₀.2.2 hp.2.1 hp.2.2 hlt
        refine ⟨hp.1, hlt, hnn', hp.2.2, ?_⟩
        simpa [one_mul] using hclose
    calc S.ncard ≤ (insert (n, m) K).ncard := Set.ncard_le_ncard hsub (hKfin.insert _)
      _ ≤ K.ncard + 1 := Set.ncard_insert_le _ _
      _ ≤ 1 + 1 := Nat.add_le_add_right hKcard 1
      _ = 2 := by norm_num

/-- Deduction of `Theorem1_3_interior_param β` from `MRSTT_param β` via reflection symmetry. -/
theorem theorem1_3_interior_param_of_mrstt_param (β : ℝ) (hM : MRSTT_param β) :
    Theorem1_3_interior_param β := by
  intro ε hε hε1
  obtain ⟨t₁, ht₁⟩ := hM ε hε hε1
  refine ⟨max 2 t₁, fun t ht => ?_⟩
  have ht2 : 2 ≤ t := le_trans (le_max_left _ _) ht
  have htt₁ : t₁ ≤ t := le_trans (le_max_right _ _) ht
  set L : Set (ℕ × ℕ) :=
    {p : ℕ × ℕ | p.1.choose p.2 = t ∧ exp (log p.1 ^ (β + ε)) ≤ p.2 ∧ 2 * p.2 ≤ p.1}
  set S : Set (ℕ × ℕ) :=
    {p : ℕ × ℕ | p.1.choose p.2 = t ∧ exp (log p.1 ^ (β + ε)) ≤ p.2 ∧
      (p.2 : ℝ) ≤ (p.1 : ℝ) - exp (log p.1 ^ (β + ε))}
  have hLfin : L.Finite := (finite_solutions ht2).subset (fun p hp => hp.1)
  have hLcard : L.ncard ≤ 2 := ht₁ t htt₁
  have hsub : S ⊆ L ∪ swapCoord '' L := by
    rintro ⟨n, m⟩ ⟨hch, hm_lo, hm_hi⟩
    dsimp at hch hm_lo hm_hi
    by_cases h2m : 2 * m ≤ n
    · exact Or.inl ⟨hch, hm_lo, h2m⟩
    · right
      have hmn : m ≤ n := (solution_bounds ht2 hch).2.1.le
      refine ⟨(n, n - m), ?_, ?_⟩
      · refine ⟨?_, ?_, by omega⟩
        · dsimp; rwa [Nat.choose_symm hmn]
        · dsimp
          rw [Nat.cast_sub hmn]
          linarith
      · simp only [swapCoord, Prod.mk.injEq, true_and]
        omega
  calc S.ncard ≤ (L ∪ swapCoord '' L).ncard :=
        Set.ncard_le_ncard hsub (hLfin.union (hLfin.image swapCoord))
    _ ≤ L.ncard + (swapCoord '' L).ncard := Set.ncard_union_le L (swapCoord '' L)
    _ ≤ L.ncard + L.ncard := Nat.add_le_add_left (Set.ncard_image_le hLfin) _
    _ ≤ 2 + 2 := Nat.add_le_add hLcard hLcard
    _ = 4 := by norm_num

/-- Deduction of `Theorem1_3_smaller_param β` from `Proposition1_9_param β` for every `β > 0`. -/
theorem theorem1_3_smaller_param_of_proposition1_9_param (β : ℝ) (hβ0 : 0 < β)
    (hDist : Proposition1_9_param β) : Theorem1_3_smaller_param β := by
  intro ε ε' hε hε1 hε' hε'_lt
  set ε'' : ℝ := (ε' + ε / (β + ε)) / 2
  have hden : 0 < β + ε := by linarith
  have hε'_lt_ε'' : ε' < ε'' := by simp only [ε'']; linarith
  have hε''_pos : 0 < ε'' := lt_trans hε' hε'_lt_ε''
  have hε''_lt : ε'' < ε / (β + ε) := by simp only [ε'']; linarith
  have hε''_lt1 : ε'' < 1 := by
    have : ε / (β + ε) < 1 := (div_lt_one hden).mpr (by linarith)
    linarith
  obtain ⟨t₁, ht₁⟩ := interior_solutions_close_param hβ0 hDist hε hε1 hε''_pos hε''_lt
  obtain ⟨t₂, ht₂⟩ :=
    proposition1_10_ratio_param β hβ0 ε ε' ε'' 1 hε hε1 hε' hε'_lt_ε'' hε''_lt1 zero_lt_one
  set T₂ : ℝ := exp (exp (max 2 (log 2 ^ (1 - ε')⁻¹)))
  refine ⟨max 2 (max (max t₁ t₂) (⌈T₂⌉₊ + 1)), fun t ht => ?_⟩
  have ht2 : 2 ≤ t := le_trans (le_max_left _ _) ht
  have htt₁ : t₁ ≤ t :=
    le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _)) |>.trans ht
  have htt₂ : t₂ ≤ t :=
    le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _)) |>.trans ht
  have hT₂_le : T₂ ≤ (t : ℝ) := by
    have : (⌈T₂⌉₊ : ℝ) ≤ (t : ℝ) := by
      exact_mod_cast (show ⌈T₂⌉₊ ≤ t by
        have := le_trans (le_max_right _ _) (le_max_right _ _) |>.trans ht; omega)
    exact le_trans (Nat.le_ceil T₂) this
  set S : Set (ℕ × ℕ) :=
    {p : ℕ × ℕ | p.1.choose p.2 = t ∧ exp (log p.1 ^ (β + ε)) ≤ p.2 ∧
      (p.2 : ℝ) ≤ (p.1 : ℝ) / exp (log p.1 ^ (1 - ε'))}
  have hSfin : S.Finite := (finite_solutions ht2).subset (fun p hp => hp.1)
  have h2m_of_mem : ∀ p ∈ S, 2 * p.2 ≤ p.1 := by
    rintro ⟨n, m⟩ ⟨hch, _, hm_hi⟩
    dsimp at hch hm_hi
    have hlogn_ge : max 2 (log 2 ^ (1 - ε')⁻¹) ≤ log n := by
      have h1 : exp (max 2 (log 2 ^ (1 - ε')⁻¹)) ≤ log t := by
        simpa [log_exp] using log_le_log (exp_pos _) hT₂_le
      simpa [log_exp] using log_le_log (exp_pos _) (le_trans h1 (log_t_le_n ht2 hch))
    have hexp_ge2 : (2 : ℝ) ≤ exp (log n ^ (1 - ε')) := by
      have h1e : 0 < 1 - ε' := by linarith
      have hpow : log 2 ≤ log n ^ (1 - ε') := by
        have hle : log 2 ^ (1 - ε')⁻¹ ≤ log n := le_trans (le_max_right _ _) hlogn_ge
        have hr := Real.rpow_le_rpow (Real.rpow_nonneg (log_nonneg (by norm_num)) _) hle h1e.le
        rwa [← Real.rpow_mul (log_nonneg (by norm_num)), inv_mul_cancel₀ h1e.ne',
          Real.rpow_one] at hr
      calc (2 : ℝ) = exp (log 2) := (exp_log (by norm_num)).symm
        _ ≤ exp (log n ^ (1 - ε')) := exp_le_exp.mpr hpow
    have hdiv : (n : ℝ) / exp (log n ^ (1 - ε')) ≤ (n : ℝ) / 2 :=
      div_le_div_of_nonneg_left (by positivity) (by norm_num) hexp_ge2
    have : (2 : ℝ) * (m : ℝ) ≤ (n : ℝ) := by linarith
    exact_mod_cast this
  have hsub : S.Subsingleton := by
    intro p₁ hp₁ p₂ hp₂
    rcases p₁ with ⟨n₁, m₁⟩
    rcases p₂ with ⟨n₂, m₂⟩
    have h2m₁ := h2m_of_mem (n₁, m₁) hp₁
    have h2m₂ := h2m_of_mem (n₂, m₂) hp₂
    dsimp [S] at hp₁ hp₂ h2m₁ h2m₂
    rcases lt_trichotomy m₁ m₂ with hlt | heq | hgt
    · have hn₂n₁ : n₂ < n₁ := lt_of_choose_eq_of_lt hp₂.1 hp₁.1 h2m₂ hlt
      have hclose := ht₁ t n₂ m₂ n₁ m₁ htt₁ hp₂.1 hp₁.1 hp₂.2.1 h2m₂ hp₁.2.1 h2m₁ hlt
      have hn_sub : (n₁ : ℝ) - n₂ ≤ exp (1 * (log (log t)) ^ (1 - ε'')) := by
        have hm_nn : (0 : ℝ) ≤ (m₂ : ℝ) - m₁ := by
          have : (m₁ : ℝ) ≤ (m₂ : ℝ) := by exact_mod_cast hlt.le
          linarith
        simpa [one_mul] using le_trans (le_add_of_nonneg_left hm_nn) hclose
      have hcontra :=
        ht₂ t n₂ m₂ n₁ m₁ htt₂ hp₂.1 hp₁.1 hp₂.2.1 h2m₂ hp₁.2.1 h2m₁ hlt hn₂n₁ hn_sub
      linarith [hp₂.2.2]
    · subst heq
      exact Prod.ext (choose_eq_imp_left_eq ht2 hp₁.1 hp₂.1) rfl
    · have hn₁n₂ : n₁ < n₂ := lt_of_choose_eq_of_lt hp₁.1 hp₂.1 h2m₁ hgt
      have hclose := ht₁ t n₁ m₁ n₂ m₂ htt₁ hp₁.1 hp₂.1 hp₁.2.1 h2m₁ hp₂.2.1 h2m₂ hgt
      have hn_sub : (n₂ : ℝ) - n₁ ≤ exp (1 * (log (log t)) ^ (1 - ε'')) := by
        have hm_nn : (0 : ℝ) ≤ (m₁ : ℝ) - m₂ := by
          have : (m₂ : ℝ) ≤ (m₁ : ℝ) := by exact_mod_cast hgt.le
          linarith
        simpa [one_mul] using le_trans (le_add_of_nonneg_left hm_nn) hclose
      have hcontra :=
        ht₂ t n₁ m₁ n₂ m₂ htt₂ hp₁.1 hp₂.1 hp₁.2.1 h2m₁ hp₂.2.1 h2m₂ hgt hn₁n₂ hn_sub
      linarith [hp₁.2.2]
  exact (Set.ncard_le_one hSfin).mpr hsub

/-! ## Section 4: Conditional Global Multiplicity Bounds (Sub-Exponential & Polylog) -/

/-- Master outer-region multiplicity reduction from `MRSTT_param β`. -/
theorem multiplicity_le_six_add_two_mul_outerParam {β : ℝ} (hM : MRSTT_param β)
    (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ T : ℕ, ∀ t ≥ T, N t ≤ 6 + 2 * (outerLeftSetParam β ε t).ncard := by
  obtain ⟨t₁, ht₁⟩ := hM ε hε0 hε1
  refine ⟨max 2 t₁, fun t ht => ?_⟩
  have ht2 : 2 ≤ t := le_trans (le_max_left _ _) ht
  have htt₁ : t₁ ≤ t := le_trans (le_max_right _ _) ht
  set I : Set (ℕ × ℕ) :=
    {p : ℕ × ℕ | p.1.choose p.2 = t ∧ exp (log (p.1 : ℝ) ^ (β + ε)) ≤ (p.2 : ℝ) ∧ 2 * p.2 ≤ p.1}
  have hIfin : I.Finite := (finite_solutions ht2).subset fun _ hp => hp.1
  have hOfin : (outerLeftSetParam β ε t).Finite := (finite_solutions ht2).subset fun _ hp => hp.1
  have hIcard : I.ncard ≤ 2 := ht₁ t htt₁
  have hsub : leftHalfSet t ⊆ ({(t, 1)} ∪ outerLeftSetParam β ε t) ∪ I := by
    rintro ⟨n, m⟩ ⟨hch, h2m⟩
    have hm1 : 1 ≤ m := (solution_bounds ht2 hch).1
    rcases eq_or_lt_of_le hm1 with rfl | hm2
    · left; left
      rw [Nat.choose_one_right] at hch
      subst hch
      exact Set.mem_singleton _
    · by_cases hlt : (m : ℝ) < exp (log (n : ℝ) ^ (β + ε))
      · exact Or.inl (Or.inr ⟨hch, hm2, hlt, h2m⟩)
      · exact Or.inr ⟨hch, le_of_not_gt hlt, h2m⟩
  have hfinU : (({(t, 1)} ∪ outerLeftSetParam β ε t) ∪ I).Finite :=
    ((Set.finite_singleton _).union hOfin).union hIfin
  have hle1 := Set.ncard_le_ncard hsub hfinU
  have hle2 := Set.ncard_union_le ({(t, 1)} ∪ outerLeftSetParam β ε t) I
  have hle3 := Set.ncard_union_le ({(t, 1)} : Set (ℕ × ℕ)) (outerLeftSetParam β ε t)
  have hsing : ({(t, 1)} : Set (ℕ × ℕ)).ncard = 1 := Set.ncard_singleton (t, 1)
  have hmult : N t ≤ 2 * (leftHalfSet t).ncard := multiplicity_le_two_mul_leftHalf t ht2
  omega

/-- Master outer-region multiplicity reduction from `MRSTT_polylog A`. -/
theorem multiplicity_le_six_add_two_mul_outerPolylog {A : ℝ} (hM : MRSTT_polylog A) :
    ∃ T : ℕ, ∀ t ≥ T, N t ≤ 6 + 2 * (outerLeftSetPolylog A t).ncard := by
  obtain ⟨t₁, ht₁⟩ := hM
  refine ⟨max 2 t₁, fun t ht => ?_⟩
  have ht2 : 2 ≤ t := le_trans (le_max_left _ _) ht
  have htt₁ : t₁ ≤ t := le_trans (le_max_right _ _) ht
  set I : Set (ℕ × ℕ) :=
    {p : ℕ × ℕ | p.1.choose p.2 = t ∧ (log (p.1 : ℝ)) ^ A ≤ (p.2 : ℝ) ∧ 2 * p.2 ≤ p.1}
  have hIfin : I.Finite := (finite_solutions ht2).subset fun _ hp => hp.1
  have hOfin : (outerLeftSetPolylog A t).Finite := (finite_solutions ht2).subset fun _ hp => hp.1
  have hIcard : I.ncard ≤ 2 := ht₁ t htt₁
  have hsub : leftHalfSet t ⊆ ({(t, 1)} ∪ outerLeftSetPolylog A t) ∪ I := by
    rintro ⟨n, m⟩ ⟨hch, h2m⟩
    have hm1 : 1 ≤ m := (solution_bounds ht2 hch).1
    rcases eq_or_lt_of_le hm1 with rfl | hm2
    · left; left
      rw [Nat.choose_one_right] at hch
      subst hch
      exact Set.mem_singleton _
    · by_cases hlt : (m : ℝ) < (log (n : ℝ)) ^ A
      · exact Or.inl (Or.inr ⟨hch, hm2, hlt, h2m⟩)
      · exact Or.inr ⟨hch, le_of_not_gt hlt, h2m⟩
  have hfinU : (({(t, 1)} ∪ outerLeftSetPolylog A t) ∪ I).Finite :=
    ((Set.finite_singleton _).union hOfin).union hIfin
  have hle1 := Set.ncard_le_ncard hsub hfinU
  have hle2 := Set.ncard_union_le ({(t, 1)} ∪ outerLeftSetPolylog A t) I
  have hle3 := Set.ncard_union_le ({(t, 1)} : Set (ℕ × ℕ)) (outerLeftSetPolylog A t)
  have hsing : ({(t, 1)} : Set (ℕ × ℕ)).ncard = 1 := Set.ncard_singleton (t, 1)
  have hmult : N t ≤ 2 * (leftHalfSet t).ncard := multiplicity_le_two_mul_leftHalf t ht2
  omega

/-- Explicit conditional global bound from `MRSTT_param β` (`β ∈ (0, 1)`): for every `δ > 0`,
`N t ≤ C * (log t / (log (log t)) ^ (1 / β - δ))` for all sufficiently large `t ≥ 3`. -/
theorem multiplicity_le_of_mrstt_param (β : ℝ) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hM : MRSTT_param β) (δ : ℝ) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∃ T : ℕ, 3 ≤ T ∧ ∀ t : ℕ, T ≤ t →
      (N t : ℝ) ≤ C * (log (t : ℝ) / (log (log (t : ℝ))) ^ (1 / β - δ)) := by
  have hinv_gt1 : 1 < 1 / β := (one_lt_div hβ0).mpr hβ1
  set γ₀ : ℝ := max 1 (1 / β - δ)
  have hγ₀_ge1 : 1 ≤ γ₀ := le_max_left _ _
  have hγ₀_pos : 0 < γ₀ := by linarith
  have hγ₀_lt : γ₀ < 1 / β := max_lt hinv_gt1 (by linarith)
  have hβ_lt_inv : β < γ₀⁻¹ := by
    have h1 : γ₀ * β < 1 := (lt_div_iff₀ hβ0).mp hγ₀_lt
    rw [inv_eq_one_div, lt_div_iff₀ hγ₀_pos]
    linarith
  set ε : ℝ := min ((1 - β) / 2) ((γ₀⁻¹ - β) / 2)
  have hε0 : 0 < ε := lt_min (by linarith) (by linarith)
  have hβε_lt1 : β + ε < 1 := by
    have : ε ≤ (1 - β) / 2 := min_le_left _ _
    linarith
  have hε1 : ε < 1 := by linarith
  have hβε_pos : 0 < β + ε := by linarith
  set α : ℝ := (β + ε)⁻¹
  have hα_pos : 0 < α := inv_pos.mpr hβε_pos
  have hα_ge_γ₀ : γ₀ ≤ α := by
    have hle : β + ε ≤ γ₀⁻¹ := by
      have : ε ≤ (γ₀⁻¹ - β) / 2 := min_le_right _ _
      linarith
    have hmul : γ₀ * (β + ε) ≤ 1 := by
      have := mul_le_mul_of_nonneg_left hle hγ₀_pos.le
      rwa [mul_inv_cancel₀ hγ₀_pos.ne'] at this
    rw [show α = 1 / (β + ε) by simp [α, one_div], le_div_iff₀ hβε_pos]
    exact hmul
  have hα_ge_target : 1 / β - δ ≤ α := le_trans (le_max_right _ _) hα_ge_γ₀
  obtain ⟨T₁, hT₁⟩ := multiplicity_le_six_add_two_mul_outerParam hM ε hε0 hε1
  obtain ⟨X₁, _, hX₁⟩ :=
    mul_rpow_le_rpow_eventually (a := β + ε) (b := 1) (C := 2) hβε_lt1
  set C₁ : ℝ := (2 * α) ^ α
  have hC₁_pos : 0 < C₁ := Real.rpow_pos_of_pos (by positivity) α
  set K₀ : ℝ := max (2 ^ (α + 1)) C₁
  have hK₀_pos : 0 < K₀ := lt_of_lt_of_le (Real.rpow_pos_of_pos (by norm_num) _) (le_max_left _ _)
  set L₀ : ℝ := max X₁ 2
  set T₀ : ℝ := max (exp (exp L₀)) (exp (exp 2))
  set T : ℕ := max (max 3 T₁) (⌈T₀⌉₊ + 1)
  set C : ℝ := 2 * K₀ + 6 * C₁
  refine ⟨C, by positivity, T, le_trans (le_max_left _ _) (le_max_left _ _), fun t ht => ?_⟩
  have ht3 : 3 ≤ t := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) ht
  have ht2 : 2 ≤ t := by omega
  have htT₁ : T₁ ≤ t := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) ht
  have hT₀_le : T₀ ≤ (t : ℝ) := by
    have : (⌈T₀⌉₊ : ℝ) ≤ (t : ℝ) := by
      exact_mod_cast (show ⌈T₀⌉₊ ≤ t by have := le_trans (le_max_right _ _) ht; omega)
    exact le_trans (Nat.le_ceil T₀) this
  have hlogt_ge_expL₀ : exp L₀ ≤ log (t : ℝ) := by
    have h1 : exp (exp L₀) ≤ (t : ℝ) := le_trans (le_max_left _ _) hT₀_le
    simpa [log_exp] using log_le_log (exp_pos _) h1
  have hllt_ge2 : (2 : ℝ) ≤ log (log (t : ℝ)) := by
    have h1 : exp (exp 2) ≤ (t : ℝ) := le_trans (le_max_right _ _) hT₀_le
    have h2 : exp 2 ≤ log (t : ℝ) := by simpa [log_exp] using log_le_log (exp_pos _) h1
    simpa [log_exp] using log_le_log (exp_pos _) h2
  have hlogt_pos : 0 < log (t : ℝ) := lt_of_lt_of_le (exp_pos _) hlogt_ge_expL₀
  have hlogt_ge1 : (1 : ℝ) ≤ log (t : ℝ) := by
    have : (1 : ℝ) ≤ exp L₀ := Real.one_le_exp (by linarith [le_max_right X₁ 2])
    linarith
  have hllt_pos : 0 < log (log (t : ℝ)) := by linarith
  -- Bound `(log (log t)) ^ α ≤ C₁ * (log t) ^ (1 / 2)`
  have hllt_rpow_le : (log (log (t : ℝ))) ^ α ≤ C₁ * (log (t : ℝ)) ^ ((1 : ℝ) / 2) := by
    have hlog := log_le_rpow_div hlogt_pos (by positivity : 0 < 1 / (2 * α))
    have hlog' : log (log (t : ℝ)) ≤ (2 * α) * (log (t : ℝ)) ^ (1 / (2 * α)) := by
      have : (log (t : ℝ)) ^ (1 / (2 * α)) / (1 / (2 * α)) =
          (2 * α) * (log (t : ℝ)) ^ (1 / (2 * α)) := by field_simp [hα_pos.ne']
      linarith
    have hpow := Real.rpow_le_rpow hllt_pos.le hlog' hα_pos.le
    rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hlogt_pos.le _),
      ← Real.rpow_mul hlogt_pos.le] at hpow
    have hexp : 1 / (2 * α) * α = (1 : ℝ) / 2 := by field_simp [hα_pos.ne']
    rwa [hexp] at hpow
  -- Bound `m ≤ K₀ * log t / (log (log t)) ^ α` for every `(n, m) ∈ outerLeftSetParam β ε t`
  set M_bd : ℝ := K₀ * (log (t : ℝ) / (log (log (t : ℝ))) ^ α)
  have hM_bd_nn : 0 ≤ M_bd := by positivity
  have hm_le_Mbd : ∀ p ∈ outerLeftSetParam β ε t, p.2 ≤ ⌊M_bd⌋₊ := by
    rintro ⟨n, m⟩ ⟨hch, hm2, hlt_exp, h2m⟩
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    have hm_ge2R : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
    have hlogm_pos : 0 < log (m : ℝ) := log_pos (by linarith)
    have hlogn_ge_L₀ : L₀ ≤ log (n : ℝ) := by
      have h1 : exp L₀ ≤ (n : ℝ) := le_trans hlogt_ge_expL₀ (log_t_le_n ht2 hch)
      simpa [log_exp] using log_le_log (exp_pos _) h1
    have hlogn_ge_X₁ : X₁ ≤ log (n : ℝ) := le_trans (le_max_left _ _) hlogn_ge_L₀
    have hlogn_pos : 0 < log (n : ℝ) :=
      lt_of_lt_of_le (by norm_num) (le_trans (le_max_right _ _) hlogn_ge_L₀)
    have hlogm_lt : log (m : ℝ) < log (n : ℝ) ^ (β + ε) := by
      have h1 := log_lt_log hm_pos hlt_exp
      rwa [log_exp] at h1
    have hlogm_le_half : log (m : ℝ) ≤ log (n : ℝ) / 2 := by
      have h1 := hX₁ (log (n : ℝ)) hlogn_ge_X₁
      rw [Real.rpow_one] at h1
      linarith
    have hlog_div : log (n : ℝ) / 2 ≤ log ((n : ℝ) / (m : ℝ)) := by
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      rw [Real.log_div hn_pos.ne' hm_pos.ne']
      linarith
    have hlogm_rpow : (log (m : ℝ)) ^ α ≤ log (n : ℝ) := by
      have h1 := Real.rpow_le_rpow hlogm_pos.le hlogm_lt.le hα_pos.le
      rwa [← Real.rpow_mul hlogn_pos.le, mul_inv_cancel₀ hβε_pos.ne', Real.rpow_one] at h1
    have hchoose_log : (m : ℝ) * log ((n : ℝ) / (m : ℝ)) ≤ log (t : ℝ) := by
      have hpow : ((n : ℝ) / (m : ℝ)) ^ m ≤ (t : ℝ) := by
        rw [← hch]; exact div_pow_le_choose (by omega)
      have hdiv_pos : 0 < (n : ℝ) / (m : ℝ) := div_pos (by exact_mod_cast (by omega : 0 < n)) hm_pos
      calc (m : ℝ) * log ((n : ℝ) / (m : ℝ))
          = log (((n : ℝ) / (m : ℝ)) ^ m) := (Real.log_pow _ m).symm
        _ ≤ log (t : ℝ) := log_le_log (pow_pos hdiv_pos m) hpow
    have htrade : (m : ℝ) * (log (m : ℝ)) ^ α ≤ 2 * log (t : ℝ) := by
      have h1 : (m : ℝ) * (log (n : ℝ) / 2) ≤ log (t : ℝ) :=
        le_trans (mul_le_mul_of_nonneg_left hlog_div hm_pos.le) hchoose_log
      have h2 : (m : ℝ) * (log (m : ℝ)) ^ α ≤ (m : ℝ) * log (n : ℝ) :=
        mul_le_mul_of_nonneg_left hlogm_rpow hm_pos.le
      linarith
    have hm_leR : (m : ℝ) ≤ M_bd := by
      by_cases hmsq : (m : ℝ) ≤ (log (t : ℝ)) ^ ((1 : ℝ) / 2)
      · have hsq_le : (log (t : ℝ)) ^ ((1 : ℝ) / 2) ≤
            C₁ * (log (t : ℝ) / (log (log (t : ℝ))) ^ α) := by
          rw [mul_div_assoc', le_div_iff₀ (Real.rpow_pos_of_pos hllt_pos α)]
          calc (log (t : ℝ)) ^ ((1 : ℝ) / 2) * (log (log (t : ℝ))) ^ α
              ≤ (log (t : ℝ)) ^ ((1 : ℝ) / 2) * (C₁ * (log (t : ℝ)) ^ ((1 : ℝ) / 2)) := by
                gcongr
            _ = C₁ * ((log (t : ℝ)) ^ ((1 : ℝ) / 2) * (log (t : ℝ)) ^ ((1 : ℝ) / 2)) := by ring
            _ = C₁ * log (t : ℝ) := by
                rw [← Real.rpow_add hlogt_pos]; norm_num
        have hC₁_le : C₁ ≤ K₀ := le_max_right _ _
        have hK₀_le : C₁ * (log (t : ℝ) / (log (log (t : ℝ))) ^ α) ≤ M_bd := by
          dsimp only [M_bd]; gcongr
        exact le_trans hmsq (le_trans hsq_le hK₀_le)
      · push Not at hmsq
        have hlogm_ge : log (log (t : ℝ)) / 2 ≤ log (m : ℝ) := by
          have h1 := log_lt_log (Real.rpow_pos_of_pos hlogt_pos _) hmsq
          rw [Real.log_rpow hlogt_pos] at h1
          linarith
        have hrpow_ge : (log (log (t : ℝ))) ^ α / (2 : ℝ) ^ α ≤ (log (m : ℝ)) ^ α := by
          have h1 := Real.rpow_le_rpow (by positivity) hlogm_ge hα_pos.le
          rwa [Real.div_rpow hllt_pos.le (by norm_num)] at h1
        have hmul : (m : ℝ) * ((log (log (t : ℝ))) ^ α / (2 : ℝ) ^ α) ≤ 2 * log (t : ℝ) :=
          le_trans (mul_le_mul_of_nonneg_left hrpow_ge hm_pos.le) htrade
        have hdiv : (m : ℝ) ≤ (2 : ℝ) ^ (α + 1) * (log (t : ℝ) / (log (log (t : ℝ))) ^ α) := by
          rw [mul_div_assoc', le_div_iff₀ (Real.rpow_pos_of_pos hllt_pos α)]
          have hpow1 : (2 : ℝ) ^ (α + 1) = (2 : ℝ) ^ α * 2 := by
            rw [Real.rpow_add (by norm_num), Real.rpow_one]
          rw [hpow1]
          have h2pos : (0 : ℝ) < (2 : ℝ) ^ α := Real.rpow_pos_of_pos (by norm_num) α
          have hmul' := mul_le_mul_of_nonneg_right hmul h2pos.le
          have heq : (m : ℝ) * ((log (log (t : ℝ))) ^ α / (2 : ℝ) ^ α) * (2 : ℝ) ^ α =
              (m : ℝ) * (log (log (t : ℝ))) ^ α := by
            field_simp [h2pos.ne']
          linarith
        have hK₀_ge : (2 : ℝ) ^ (α + 1) ≤ K₀ := le_max_left _ _
        exact le_trans hdiv (by dsimp only [M_bd]; gcongr)
    exact Nat.le_floor hm_leR
  have hO_sub : outerLeftSetParam β ε t ⊆ leftHalfSet t := fun _ hp => ⟨hp.1, hp.2.2.2⟩
  have hO_card : (outerLeftSetParam β ε t).ncard ≤ ⌊M_bd⌋₊ :=
    ncard_le_of_subset_leftHalfSet_of_snd_le ht2 hO_sub hm_le_Mbd
  have hN_le : N t ≤ 6 + 2 * ⌊M_bd⌋₊ := le_trans (hT₁ t htT₁) (by omega)
  have hN_leR : (N t : ℝ) ≤ 6 + 2 * M_bd := by
    have h1 : (N t : ℝ) ≤ 6 + 2 * (⌊M_bd⌋₊ : ℝ) := by exact_mod_cast hN_le
    linarith [Nat.floor_le hM_bd_nn]
  have hone_le_ratio : (1 : ℝ) ≤ C₁ * (log (t : ℝ) / (log (log (t : ℝ))) ^ α) := by
    rw [mul_div_assoc', le_div_iff₀ (Real.rpow_pos_of_pos hllt_pos α)]
    have hsq_le_log : (log (t : ℝ)) ^ ((1 : ℝ) / 2) ≤ log (t : ℝ) := by
      calc (log (t : ℝ)) ^ ((1 : ℝ) / 2) ≤ (log (t : ℝ)) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hlogt_ge1 (by norm_num)
        _ = log (t : ℝ) := Real.rpow_one _
    calc 1 * (log (log (t : ℝ))) ^ α = (log (log (t : ℝ))) ^ α := one_mul _
      _ ≤ C₁ * (log (t : ℝ)) ^ ((1 : ℝ) / 2) := hllt_rpow_le
      _ ≤ C₁ * log (t : ℝ) := mul_le_mul_of_nonneg_left hsq_le_log hC₁_pos.le
  have hdenom_le : (log (log (t : ℝ))) ^ (1 / β - δ) ≤ (log (log (t : ℝ))) ^ α :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) hα_ge_target
  have hfrac_le : log (t : ℝ) / (log (log (t : ℝ))) ^ α ≤
      log (t : ℝ) / (log (log (t : ℝ))) ^ (1 / β - δ) :=
    div_le_div_of_nonneg_left hlogt_pos.le (Real.rpow_pos_of_pos hllt_pos _) hdenom_le
  calc (N t : ℝ) ≤ 6 + 2 * M_bd := hN_leR
    _ ≤ 6 * (C₁ * (log (t : ℝ) / (log (log (t : ℝ))) ^ α)) +
          2 * (K₀ * (log (t : ℝ) / (log (log (t : ℝ))) ^ α)) := by
        dsimp only [M_bd]; linarith
    _ = C * (log (t : ℝ) / (log (log (t : ℝ))) ^ α) := by dsimp only [C]; ring
    _ ≤ C * (log (t : ℝ) / (log (log (t : ℝ))) ^ (1 / β - δ)) := by gcongr

/-- Conditional `Asymptotics.IsBigO` global bound from `MRSTT_param β` (`β ∈ (0, 1)`):
`N(t) =O[atTop] log t / (log log t)^(1 / β - δ)` for every `δ > 0`. -/
theorem multiplicity_isBigO_of_mrstt_param (β : ℝ) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hM : MRSTT_param β) (δ : ℝ) (hδ : 0 < δ) :
    (fun t : ℕ => (N t : ℝ)) =O[atTop]
      (fun t : ℕ => log (t : ℝ) / (log (log (t : ℝ))) ^ (1 / β - δ)) := by
  obtain ⟨C, hC_pos, T, hT3, hT⟩ := multiplicity_le_of_mrstt_param β hβ0 hβ1 hM δ hδ
  rw [Asymptotics.isBigO_iff]
  refine ⟨C, Filter.eventually_atTop.mpr ⟨max T 16, fun t ht => ?_⟩⟩
  have htT : T ≤ t := le_trans (le_max_left _ _) ht
  have ht16 : 16 ≤ t := le_trans (le_max_right _ _) ht
  have hlogt_gt1 : 1 < log (t : ℝ) := one_lt_log_of_three_le (by omega)
  have hlogt_pos : 0 < log (t : ℝ) := by linarith
  have hllt_pos : 0 < log (log (t : ℝ)) := log_pos hlogt_gt1
  have hrhs_nn : 0 ≤ log (t : ℝ) / (log (log (t : ℝ))) ^ (1 / β - δ) :=
    div_nonneg hlogt_pos.le (Real.rpow_pos_of_pos hllt_pos _).le
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg hrhs_nn]
  exact hT t htT

/-- Explicit conditional global bound from `MRSTT_polylog A` (`A > 0`):
`N t ≤ C * (log t) ^ (A / (A + 1))` for all sufficiently large `t ≥ 2` (approaching
`(log t) ^ (1 / 2 + ε)` as `A → 1+`). -/
theorem multiplicity_le_of_mrstt_polylog (A : ℝ) (hA : 0 < A) (hM : MRSTT_polylog A) :
    ∃ C : ℝ, 0 < C ∧ ∃ T : ℕ, 2 ≤ T ∧ ∀ t : ℕ, T ≤ t →
      (N t : ℝ) ≤ C * (log (t : ℝ)) ^ (A / (A + 1)) := by
  obtain ⟨T₁, hT₁⟩ := multiplicity_le_six_add_two_mul_outerPolylog hM
  set L₀ : ℝ := max ((4 * A) ^ 2 + 1) 2
  set T₀ : ℝ := max (exp (exp L₀)) (exp 1)
  set T : ℕ := max (max 2 T₁) (⌈T₀⌉₊ + 1)
  set C : ℝ := 2 * (2 : ℝ) ^ (A / (A + 1)) + 6
  refine ⟨C, by positivity, T, le_trans (le_max_left _ _) (le_max_left _ _), fun t ht => ?_⟩
  have ht2 : 2 ≤ t := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) ht
  have htT₁ : T₁ ≤ t := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) ht
  have hT₀_le : T₀ ≤ (t : ℝ) := by
    have : (⌈T₀⌉₊ : ℝ) ≤ (t : ℝ) := by
      exact_mod_cast (show ⌈T₀⌉₊ ≤ t by have := le_trans (le_max_right _ _) ht; omega)
    exact le_trans (Nat.le_ceil T₀) this
  have hlogt_ge_expL₀ : exp L₀ ≤ log (t : ℝ) := by
    have h1 : exp (exp L₀) ≤ (t : ℝ) := le_trans (le_max_left _ _) hT₀_le
    simpa [log_exp] using log_le_log (exp_pos _) h1
  have hlogt_ge1 : (1 : ℝ) ≤ log (t : ℝ) := by
    have h1 : exp 1 ≤ (t : ℝ) := le_trans (le_max_right _ _) hT₀_le
    simpa [log_exp] using log_le_log (exp_pos _) h1
  have hlogt_pos : 0 < log (t : ℝ) := by linarith
  set M_bd : ℝ := (2 * log (t : ℝ)) ^ (A / (A + 1))
  have hM_bd_nn : 0 ≤ M_bd := Real.rpow_nonneg (by linarith) _
  have hm_le_Mbd : ∀ p ∈ outerLeftSetPolylog A t, p.2 ≤ ⌊M_bd⌋₊ := by
    rintro ⟨n, m⟩ ⟨hch, hm2, hlt_poly, h2m⟩
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hlogn_ge_L₀ : L₀ ≤ log (n : ℝ) := by
      have h1 : exp L₀ ≤ (n : ℝ) := le_trans hlogt_ge_expL₀ (log_t_le_n ht2 hch)
      simpa [log_exp] using log_le_log (exp_pos _) h1
    have hlogn_pos : 0 < log (n : ℝ) :=
      lt_of_lt_of_le (by norm_num) (le_trans (le_max_right _ _) hlogn_ge_L₀)
    have hlogm_le_half : log (m : ℝ) ≤ log (n : ℝ) / 2 := by
      have h1 : log (m : ℝ) < A * log (log (n : ℝ)) := by
        have hlt' := log_lt_log hm_pos hlt_poly
        rwa [Real.log_rpow hlogn_pos] at hlt'
      have h2 : log (log (n : ℝ)) ≤ 2 * (log (n : ℝ)) ^ ((1 : ℝ) / 2) := by
        have := log_le_rpow_div hlogn_pos (by norm_num : (0 : ℝ) < 1 / 2)
        linarith
      have h3 : 4 * A ≤ (log (n : ℝ)) ^ ((1 : ℝ) / 2) := by
        have hsq : (4 * A) ^ 2 ≤ log (n : ℝ) := by
          have : (4 * A) ^ 2 + 1 ≤ L₀ := le_max_left _ _
          linarith
        have hr := Real.rpow_le_rpow (sq_nonneg _) hsq (by norm_num : (0 : ℝ) ≤ 1 / 2)
        have hsq_rpow : ((4 * A) ^ 2) ^ ((1 : ℝ) / 2) = 4 * A := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
          norm_num
        rwa [hsq_rpow] at hr
      have h4 : 2 * A * (log (n : ℝ)) ^ ((1 : ℝ) / 2) ≤ log (n : ℝ) / 2 := by
        have hmul := mul_le_mul_of_nonneg_right h3
          (Real.rpow_nonneg hlogn_pos.le ((1 : ℝ) / 2))
        have hadd : (log (n : ℝ)) ^ ((1 : ℝ) / 2) * (log (n : ℝ)) ^ ((1 : ℝ) / 2) =
            log (n : ℝ) := by
          rw [← Real.rpow_add hlogn_pos]; norm_num
        rw [hadd] at hmul
        linarith
      nlinarith
    have hlog_div : log (n : ℝ) / 2 ≤ log ((n : ℝ) / (m : ℝ)) := by
      rw [Real.log_div hn_pos.ne' hm_pos.ne']
      linarith
    have hm_rpow_le : (m : ℝ) ^ (1 / A) ≤ log (n : ℝ) := by
      have h1 := Real.rpow_le_rpow hm_pos.le hlt_poly.le (by positivity : 0 ≤ 1 / A)
      rw [← Real.rpow_mul hlogn_pos.le, mul_one_div_cancel hA.ne', Real.rpow_one] at h1
      exact h1
    have hchoose_log : (m : ℝ) * log ((n : ℝ) / (m : ℝ)) ≤ log (t : ℝ) := by
      have hpow : ((n : ℝ) / (m : ℝ)) ^ m ≤ (t : ℝ) := by
        rw [← hch]; exact div_pow_le_choose (by omega)
      calc (m : ℝ) * log ((n : ℝ) / (m : ℝ))
          = log (((n : ℝ) / (m : ℝ)) ^ m) := (Real.log_pow _ m).symm
        _ ≤ log (t : ℝ) := log_le_log (pow_pos (div_pos hn_pos hm_pos) m) hpow
    have hpow_trade : (m : ℝ) ^ ((A + 1) / A) ≤ 2 * log (t : ℝ) := by
      have h1 : (m : ℝ) * (log (n : ℝ) / 2) ≤ log (t : ℝ) :=
        le_trans (mul_le_mul_of_nonneg_left hlog_div hm_pos.le) hchoose_log
      have h2 : (m : ℝ) * (m : ℝ) ^ (1 / A) ≤ (m : ℝ) * log (n : ℝ) :=
        mul_le_mul_of_nonneg_left hm_rpow_le hm_pos.le
      have h3 : (m : ℝ) ^ ((A + 1) / A) = (m : ℝ) * (m : ℝ) ^ (1 / A) := by
        have hexp : (A + 1) / A = 1 + 1 / A := by field_simp [hA.ne']
        rw [hexp, Real.rpow_add hm_pos, Real.rpow_one]
      linarith
    have hm_leR : (m : ℝ) ≤ M_bd := by
      have h1 := Real.rpow_le_rpow (Real.rpow_nonneg hm_pos.le _) hpow_trade
        (by positivity : 0 ≤ A / (A + 1))
      rw [← Real.rpow_mul hm_pos.le] at h1
      have hcan : (A + 1) / A * (A / (A + 1)) = 1 := by
        field_simp [hA.ne', show A + 1 ≠ 0 by linarith]
      rwa [hcan, Real.rpow_one] at h1
    exact Nat.le_floor hm_leR
  have hO_sub : outerLeftSetPolylog A t ⊆ leftHalfSet t := fun _ hp => ⟨hp.1, hp.2.2.2⟩
  have hO_card : (outerLeftSetPolylog A t).ncard ≤ ⌊M_bd⌋₊ :=
    ncard_le_of_subset_leftHalfSet_of_snd_le ht2 hO_sub hm_le_Mbd
  have hN_le : N t ≤ 6 + 2 * ⌊M_bd⌋₊ := le_trans (hT₁ t htT₁) (by omega)
  have hN_leR : (N t : ℝ) ≤ 6 + 2 * M_bd := by
    have h1 : (N t : ℝ) ≤ 6 + 2 * (⌊M_bd⌋₊ : ℝ) := by exact_mod_cast hN_le
    linarith [Nat.floor_le hM_bd_nn]
  have hM_eq : M_bd = (2 : ℝ) ^ (A / (A + 1)) * (log (t : ℝ)) ^ (A / (A + 1)) :=
    Real.mul_rpow (by norm_num) hlogt_pos.le
  have hone_le_rpow : (1 : ℝ) ≤ (log (t : ℝ)) ^ (A / (A + 1)) :=
    Real.one_le_rpow hlogt_ge1 (by positivity)
  calc (N t : ℝ) ≤ 6 + 2 * M_bd := hN_leR
    _ = 6 + 2 * ((2 : ℝ) ^ (A / (A + 1)) * (log (t : ℝ)) ^ (A / (A + 1))) := by rw [hM_eq]
    _ ≤ 6 * (log (t : ℝ)) ^ (A / (A + 1)) +
          2 * ((2 : ℝ) ^ (A / (A + 1)) * (log (t : ℝ)) ^ (A / (A + 1))) := by linarith
    _ = C * (log (t : ℝ)) ^ (A / (A + 1)) := by dsimp only [C]; ring

/-- Conditional `Asymptotics.IsBigO` global bound from `MRSTT_polylog A` (`A > 0`):
`N(t) =O[atTop] (log t) ^ (A / (A + 1))`. -/
theorem multiplicity_isBigO_of_mrstt_polylog (A : ℝ) (hA : 0 < A) (hM : MRSTT_polylog A) :
    (fun t : ℕ => (N t : ℝ)) =O[atTop] (fun t : ℕ => (log (t : ℝ)) ^ (A / (A + 1))) := by
  obtain ⟨C, _, T, _, hT⟩ := multiplicity_le_of_mrstt_polylog A hA hM
  rw [Asymptotics.isBigO_iff]
  refine ⟨C, Filter.eventually_atTop.mpr ⟨max T 3, fun t ht => ?_⟩⟩
  have htT : T ≤ t := le_trans (le_max_left _ _) ht
  have ht3 : 3 ≤ t := le_trans (le_max_right _ _) ht
  have hlogt_nn : 0 ≤ log (t : ℝ) := (one_lt_log_of_three_le ht3).le.trans' (by norm_num)
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _),
    Real.norm_of_nonneg (Real.rpow_nonneg hlogt_nn _)]
  exact hT t htT

end SingmastersConjecture
