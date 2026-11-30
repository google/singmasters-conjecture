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

public import SingmastersConjecture.Outer.Basic
public import Mathlib.Data.Nat.Choose.Factorization
public import Mathlib.Data.Nat.Factorial.BigOperators
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.GCD.BigOperators
public import Mathlib.Data.Nat.Prime.Factorial

/-!
# Smooth-Block Rigidity and Coprime-Array Reformulation (H3)

This module formalizes Hypothesis H3 for binomial collisions `C(n₁, m₁) = t = C(n₂, m₂)`:

1. **Lemma (i)**: `pow_padicValNat_le_of_choose_eq` (`p ^ padicValNat p t ≤ n` for `1 ≤ n`),
   `prime_le_of_dvd_choose`, and ordered two-solution corollaries.
2. **Lemma (ii)**: `smooth_block_of_choose_eq` (every integer `x ∈ (n₁ - m₁, n₁]` has all prime
   divisors `p ≤ n₂`) together with explicit two-sided power and `Real.rpow` scale comparisons
   relating `n₂` and `n₁ ^ (m₁ / m₂)`.
3. **Lemma (iii)**: exact unconditional `large_prime_column_bound`
   (`m₂ * log (n₁ ^ θ / m₂) ≤ m₁ * log n₁`), ratio bound `large_prime_column_ratio_bound`
   (`m₂ ≤ m₁ / (θ - η)` when `m₂ ≤ n₁ ^ η`), and sharp outer-region `(1 + δ) m₁ / θ` corollary
   `large_prime_outer_column_bound` (`0 < ε < 1 / 3`).
4. **Exact large-prime certificate**: `no_larger_column_of_large_prime`
   (`p.Prime → p ∣ t → t < p.choose (m₁ + 1) → ∀ n₂ m₂, n₂.choose m₂ = t → 2 * m₂ ≤ n₂ → m₂ ≤ m₁`)
   and pure-kernel counterexample `large_prime_asymptotic_counterexample_3003` showing that
   `p > n ^ (m / (m + 1))` fails at `C(15, 5) = C(14, 6) = 3003` with `p = 13`.
5. **Coprime-array reformulation**: `roughPart`, abstract and binomial rough-part coprime-array
   decomposition theorems (`coprime_array_of_prod_eq`, `coprime_array_of_choose_eq`), plus
   verified concrete examples at `t = 120` (`C(16, 2) = C(10, 3)`) and `t = 3003`
   (`C(78, 2) = C(15, 5)`).
-/

@[expose] public section

namespace SingmastersConjecture

/-! ## Helper -/

/-- If `n.choose m = t` with `1 ≤ t`, then `m ≤ n`. -/
lemma le_of_choose_eq_of_one_le {n m t : ℕ} (ht : 1 ≤ t) (h : n.choose m = t) : m ≤ n := by
  refine le_of_not_gt fun hlt => ?_
  rw [Nat.choose_eq_zero_of_lt hlt] at h
  omega

/-! ## Section 1: H3 Lemma (i) — Prime-Power Bound `p ^ ν_p(t) ≤ n` -/

/-- H3 Lemma (i): if `p` is prime, `1 ≤ n`, and `n.choose m = t`, then
`p ^ padicValNat p t ≤ n`. -/
theorem pow_padicValNat_le_of_choose_eq {p n m t : ℕ} (hp : p.Prime) (hn : 1 ≤ n)
    (h : n.choose m = t) : p ^ padicValNat p t ≤ n := by
  rw [← h, ← Nat.factorization_def (n.choose m) hp]
  exact Nat.pow_factorization_choose_le (by omega)

/-- Any prime divisor `p` of a positive binomial coefficient `t = n.choose m` satisfies `p ≤ n`. -/
theorem prime_le_of_dvd_choose {p n m t : ℕ} (hp : p.Prime) (hdvd : p ∣ t) (ht : 1 ≤ t)
    (h : n.choose m = t) : p ≤ n := by
  refine le_of_not_gt fun hlt => ?_
  have hpos : 0 < t.factorization p := hp.factorization_pos_of_dvd (by omega) hdvd
  rw [← h, Nat.factorization_choose_eq_zero_of_lt hlt] at hpos
  omega

/-- Two-solution form of H3 Lemma (i): if `n₁.choose m₁ = n₂.choose m₂` and `1 ≤ n₂`, then
`p ^ padicValNat p (n₁.choose m₁) ≤ n₂` for every prime `p`. -/
theorem pow_padicValNat_le_of_choose_eq_choose {p n₁ m₁ n₂ m₂ : ℕ} (hp : p.Prime)
    (hn₂ : 1 ≤ n₂) (heq : n₁.choose m₁ = n₂.choose m₂) :
    p ^ padicValNat p (n₁.choose m₁) ≤ n₂ :=
  pow_padicValNat_le_of_choose_eq hp hn₂ heq.symm

/-- Two-solution prime divisor bound: every prime dividing a positive `n₁.choose m₁ = n₂.choose m₂`
satisfies `p ≤ n₂`. -/
theorem prime_le_of_dvd_of_choose_eq_choose {p n₁ m₁ n₂ m₂ : ℕ} (hp : p.Prime)
    (hdvd : p ∣ n₁.choose m₁) (hpos : 1 ≤ n₁.choose m₁)
    (heq : n₁.choose m₁ = n₂.choose m₂) : p ≤ n₂ :=
  prime_le_of_dvd_choose hp hdvd hpos heq.symm

/-- Symmetric two-solution bound: `p ^ padicValNat p t ≤ min n₁ n₂`. -/
theorem pow_padicValNat_le_min_of_choose_eq {p n₁ m₁ n₂ m₂ t : ℕ} (hp : p.Prime)
    (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂) (h₁ : n₁.choose m₁ = t) (h₂ : n₂.choose m₂ = t) :
    p ^ padicValNat p t ≤ min n₁ n₂ :=
  le_min (pow_padicValNat_le_of_choose_eq hp hn₁ h₁)
    (pow_padicValNat_le_of_choose_eq hp hn₂ h₂)

/-- Ordered left-half corollary of H3 Lemma (i): if `(n₁, m₁)` and `(n₂, m₂)` are left-half
solutions for `t ≥ 2` with `m₁ < m₂`, then `p ^ padicValNat p t ≤ n₂` and `n₂ < n₁`. -/
theorem pow_padicValNat_le_of_leftHalf_lt {p t n₁ m₁ n₂ m₂ : ℕ} (hp : p.Prime) (ht : 2 ≤ t)
    (h₁ : (n₁, m₁) ∈ leftHalfSet t) (h₂ : (n₂, m₂) ∈ leftHalfSet t) (hlt : m₁ < m₂) :
    p ^ padicValNat p t ≤ n₂ ∧ n₂ < n₁ := by
  have hn₂ : 1 ≤ n₂ := by
    have := (solution_bounds ht h₂.1).2.1
    omega
  exact ⟨pow_padicValNat_le_of_choose_eq hp hn₂ h₂.1,
    lt_of_choose_eq_of_lt h₂.1 h₁.1 h₂.2 hlt⟩

/-! ## Section 2: H3 Lemma (ii) — Smooth Block & Quantitative Scale Comparison -/

/-- H3 Lemma (ii) (`n₂`-smoothness): if `n₁.choose m₁ = t = n₂.choose m₂` with `m₁ ≤ n₂` and
`m₂ ≤ n₂`, then every prime divisor `p` of every integer `x ∈ (n₁ - m₁, n₁]` satisfies `p ≤ n₂`.
Note: only prime divisors `p` (not prime powers for `p ≤ m₁`) are bounded by `n₂`. -/
theorem smooth_block_of_choose_eq {n₁ m₁ n₂ m₂ t x p : ℕ}
    (h₁ : n₁.choose m₁ = t) (h₂ : n₂.choose m₂ = t)
    (hm₁n₂ : m₁ ≤ n₂) (hm₂n₂ : m₂ ≤ n₂)
    (hx_lo : n₁ - m₁ < x) (hx_hi : x ≤ n₁)
    (hp : p.Prime) (hpx : p ∣ x) : p ≤ n₂ := by
  have ht : 1 ≤ t := h₂ ▸ Nat.choose_pos hm₂n₂
  have hm₁n₁ : m₁ ≤ n₁ := le_of_choose_eq_of_one_le ht h₁
  have hi_lt : n₁ - x < m₁ := by omega
  have hsub : n₁ - (n₁ - x) = x := by omega
  have hx_dvd_desc : x ∣ n₁.descFactorial m₁ := by
    rw [Nat.descFactorial_eq_prod_range, ← hsub]
    exact Finset.dvd_prod_of_mem (fun j => n₁ - j) (Finset.mem_range.mpr hi_lt)
  have hp_dvd_mul : p ∣ m₁.factorial * t := by
    rw [← h₁, ← Nat.descFactorial_eq_factorial_mul_choose]
    exact dvd_trans hpx hx_dvd_desc
  rcases hp.dvd_mul.mp hp_dvd_mul with hp_fac | hp_t
  · exact le_trans (hp.dvd_factorial.mp hp_fac) hm₁n₂
  · exact prime_le_of_dvd_choose hp hp_t ht h₂

/-- Ordered-column specialization of `smooth_block_of_choose_eq` for `m₁ ≤ m₂ ≤ n₂`. -/
theorem smooth_block_of_choose_eq_of_le {n₁ m₁ n₂ m₂ t x p : ℕ}
    (h₁ : n₁.choose m₁ = t) (h₂ : n₂.choose m₂ = t)
    (hm₁₂ : m₁ ≤ m₂) (hm₂n₂ : m₂ ≤ n₂)
    (hx_lo : n₁ - m₁ < x) (hx_hi : x ≤ n₁)
    (hp : p.Prime) (hpx : p ∣ x) : p ≤ n₂ :=
  smooth_block_of_choose_eq h₁ h₂ (le_trans hm₁₂ hm₂n₂) hm₂n₂ hx_lo hx_hi hp hpx

/-- Prime-free-interval corollary: no prime `p > n₂` lies in the block `(n₁ - m₁, n₁]`. -/
theorem no_prime_gt_in_block_of_choose_eq {n₁ m₁ n₂ m₂ t p : ℕ}
    (h₁ : n₁.choose m₁ = t) (h₂ : n₂.choose m₂ = t)
    (hm₁n₂ : m₁ ≤ n₂) (hm₂n₂ : m₂ ≤ n₂)
    (hp : p.Prime) (hp_lo : n₁ - m₁ < p) (hp_hi : p ≤ n₁) : p ≤ n₂ :=
  smooth_block_of_choose_eq h₁ h₂ hm₁n₂ hm₂n₂ hp_lo hp_hi hp dvd_rfl

/-- One-sided power scale bound: `((n₂ : ℝ) / m₂) ^ m₂ ≤ (n₁ : ℝ) ^ m₁ / m₁!`. -/
theorem div_pow_le_pow_div_factorial_of_choose_eq {n₁ m₁ n₂ m₂ t : ℕ}
    (h₁ : n₁.choose m₁ = t) (h₂ : n₂.choose m₂ = t) (hm₂ : m₂ ≤ n₂) :
    ((n₂ : ℝ) / (m₂ : ℝ)) ^ m₂ ≤ (n₁ : ℝ) ^ m₁ / (m₁.factorial : ℝ) := by
  calc ((n₂ : ℝ) / (m₂ : ℝ)) ^ m₂
      ≤ (n₂.choose m₂ : ℝ) := div_pow_le_choose hm₂
    _ = (n₁.choose m₁ : ℝ) := by rw [h₁, h₂]
    _ ≤ (n₁ : ℝ) ^ m₁ / (m₁.factorial : ℝ) := choose_le_pow_div_factorial n₁ m₁

/-- Two-sided power scale comparison for `n₁.choose m₁ = t = n₂.choose m₂` (`1 ≤ t`). -/
theorem choose_eq_scale_pow_bounds {n₁ m₁ n₂ m₂ t : ℕ}
    (h₁ : n₁.choose m₁ = t) (h₂ : n₂.choose m₂ = t) (ht : 1 ≤ t) :
    ((n₂ : ℝ) / (m₂ : ℝ)) ^ m₂ ≤ (n₁ : ℝ) ^ m₁ / (m₁.factorial : ℝ) ∧
    ((n₁ : ℝ) / (m₁ : ℝ)) ^ m₁ ≤ (n₂ : ℝ) ^ m₂ / (m₂.factorial : ℝ) :=
  ⟨div_pow_le_pow_div_factorial_of_choose_eq h₁ h₂ (le_of_choose_eq_of_one_le ht h₂),
   div_pow_le_pow_div_factorial_of_choose_eq h₂ h₁ (le_of_choose_eq_of_one_le ht h₁)⟩

/-- Explicit two-sided `Real.rpow` scale comparison relating `n₂` and `n₁ ^ (m₁ / m₂)` with
explicit `(m₁, m₂, m₁!, m₂!)` prefactors. -/
theorem choose_eq_scale_rpow_bounds {n₁ m₁ n₂ m₂ t : ℕ}
    (h₁ : n₁.choose m₁ = t) (h₂ : n₂.choose m₂ = t) (ht : 1 ≤ t) (hm₂ : 1 ≤ m₂) :
    ((m₂.factorial : ℝ) ^ ((m₂ : ℝ)⁻¹) / (m₁ : ℝ) ^ ((m₁ : ℝ) / (m₂ : ℝ))) *
        (n₁ : ℝ) ^ ((m₁ : ℝ) / (m₂ : ℝ)) ≤ (n₂ : ℝ) ∧
    (n₂ : ℝ) ≤
      ((m₂ : ℝ) / (m₁.factorial : ℝ) ^ ((m₂ : ℝ)⁻¹)) *
        (n₁ : ℝ) ^ ((m₁ : ℝ) / (m₂ : ℝ)) := by
  have hm₂_pos : (0 : ℝ) < (m₂ : ℝ) := Nat.cast_pos.mpr hm₂
  have hm₂_ne : m₂ ≠ 0 := by omega
  obtain ⟨hup_pow, hlo_pow⟩ := choose_eq_scale_pow_bounds h₁ h₂ ht
  constructor
  · have hfac_pos : (0 : ℝ) < (m₂.factorial : ℝ) := by positivity
    have hmul : (m₂.factorial : ℝ) * ((n₁ : ℝ) / (m₁ : ℝ)) ^ m₁ ≤ (n₂ : ℝ) ^ m₂ := by
      rw [le_div_iff₀ hfac_pos] at hlo_pow
      linarith
    have hrpow := Real.rpow_le_rpow (by positivity) hmul (by positivity : (0 : ℝ) ≤ (m₂ : ℝ)⁻¹)
    rw [Real.pow_rpow_inv_natCast (Nat.cast_nonneg n₂) hm₂_ne] at hrpow
    rw [Real.mul_rpow (by positivity) (by positivity)] at hrpow
    rw [← Real.rpow_natCast ((n₁ : ℝ) / (m₁ : ℝ)) m₁,
      ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ (n₁ : ℝ) / (m₁ : ℝ)),
      ← div_eq_mul_inv,
      Real.div_rpow (Nat.cast_nonneg n₁) (Nat.cast_nonneg m₁)] at hrpow
    calc ((m₂.factorial : ℝ) ^ ((m₂ : ℝ)⁻¹) / (m₁ : ℝ) ^ ((m₁ : ℝ) / (m₂ : ℝ))) *
            (n₁ : ℝ) ^ ((m₁ : ℝ) / (m₂ : ℝ))
        = (m₂.factorial : ℝ) ^ ((m₂ : ℝ)⁻¹) *
            ((n₁ : ℝ) ^ ((m₁ : ℝ) / (m₂ : ℝ)) / (m₁ : ℝ) ^ ((m₁ : ℝ) / (m₂ : ℝ))) := by ring
      _ ≤ (n₂ : ℝ) := hrpow
  · have hrpow := Real.rpow_le_rpow (by positivity) hup_pow (by positivity : (0 : ℝ) ≤ (m₂ : ℝ)⁻¹)
    rw [Real.pow_rpow_inv_natCast (by positivity : (0 : ℝ) ≤ (n₂ : ℝ) / (m₂ : ℝ)) hm₂_ne] at hrpow
    rw [Real.div_rpow (by positivity) (by positivity),
      ← Real.rpow_natCast (n₁ : ℝ) m₁,
      ← Real.rpow_mul (Nat.cast_nonneg n₁),
      ← div_eq_mul_inv,
      div_le_iff₀ hm₂_pos] at hrpow
    calc (n₂ : ℝ)
        ≤ (n₁ : ℝ) ^ ((m₁ : ℝ) / (m₂ : ℝ)) /
            (m₁.factorial : ℝ) ^ ((m₂ : ℝ)⁻¹) * (m₂ : ℝ) := hrpow
      _ = ((m₂ : ℝ) / (m₁.factorial : ℝ) ^ ((m₂ : ℝ)⁻¹)) *
            (n₁ : ℝ) ^ ((m₁ : ℝ) / (m₂ : ℝ)) := by ring

/-! ## Section 3: H3 Lemma (iii) — Large-Prime Column Compression -/

/-- Exact unconditional H3 Lemma (iii): if `p ∣ t = n₁.choose m₁ = n₂.choose m₂` (`1 ≤ t`)
with prime `p ≥ n₁ ^ θ`, then `m₂ * log (n₁ ^ θ / m₂) ≤ m₁ * log n₁`. -/
theorem large_prime_column_bound {n₁ m₁ n₂ m₂ t p : ℕ} {θ : ℝ}
    (h₁ : n₁.choose m₁ = t) (h₂ : n₂.choose m₂ = t)
    (ht : 1 ≤ t) (hp : p.Prime) (hdvd : p ∣ t)
    (hp_lo : (n₁ : ℝ) ^ θ ≤ (p : ℝ)) :
    (m₂ : ℝ) * Real.log ((n₁ : ℝ) ^ θ / (m₂ : ℝ)) ≤ (m₁ : ℝ) * Real.log (n₁ : ℝ) := by
  have hm₂n₂ : m₂ ≤ n₂ := le_of_choose_eq_of_one_le ht h₂
  have hm₂ : 1 ≤ m₂ := by
    rcases Nat.eq_zero_or_pos m₂ with rfl | hpos
    · simp only [Nat.choose_zero_right] at h₂
      exact absurd (h₂ ▸ hdvd) hp.not_dvd_one
    · exact hpos
  have hp_le_n₁ : p ≤ n₁ := prime_le_of_dvd_choose hp hdvd ht h₁
  have hp_le_n₂ : p ≤ n₂ := prime_le_of_dvd_choose hp hdvd ht h₂
  have hn₁_pos : (0 : ℝ) < (n₁ : ℝ) := by
    have := hp.two_le
    exact_mod_cast (show 0 < n₁ by omega)
  have hm₂_pos : (0 : ℝ) < (m₂ : ℝ) := Nat.cast_pos.mpr hm₂
  have hbase_pos : 0 < (n₁ : ℝ) ^ θ / (m₂ : ℝ) :=
    div_pos (Real.rpow_pos_of_pos hn₁_pos θ) hm₂_pos
  have hstep1 : (n₁ : ℝ) ^ θ / (m₂ : ℝ) ≤ (n₂ : ℝ) / (m₂ : ℝ) :=
    div_le_div_of_nonneg_right (le_trans hp_lo (Nat.cast_le.mpr hp_le_n₂)) hm₂_pos.le
  have hstep2 : ((n₁ : ℝ) ^ θ / (m₂ : ℝ)) ^ m₂ ≤ ((n₂ : ℝ) / (m₂ : ℝ)) ^ m₂ :=
    pow_le_pow_left₀ hbase_pos.le hstep1 m₂
  have hstep3 : ((n₂ : ℝ) / (m₂ : ℝ)) ^ m₂ ≤ (n₁ : ℝ) ^ m₁ / (m₁.factorial : ℝ) :=
    div_pow_le_pow_div_factorial_of_choose_eq h₁ h₂ hm₂n₂
  have hfac1 : (1 : ℝ) ≤ (m₁.factorial : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt (Nat.factorial_pos m₁)
  have hstep4 : (n₁ : ℝ) ^ m₁ / (m₁.factorial : ℝ) ≤ (n₁ : ℝ) ^ m₁ :=
    div_le_self (by positivity) hfac1
  have hpow : ((n₁ : ℝ) ^ θ / (m₂ : ℝ)) ^ m₂ ≤ (n₁ : ℝ) ^ m₁ :=
    hstep2.trans (hstep3.trans hstep4)
  have hlog := Real.log_le_log (pow_pos hbase_pos m₂) hpow
  rwa [Real.log_pow, Real.log_pow] at hlog

/-- Ratio form of H3 Lemma (iii): if additionally `m₂ ≤ n₁ ^ η` with `η < θ`, then
`m₂ ≤ m₁ / (θ - η)`. -/
theorem large_prime_column_ratio_bound {n₁ m₁ n₂ m₂ t p : ℕ} {θ η : ℝ}
    (h₁ : n₁.choose m₁ = t) (h₂ : n₂.choose m₂ = t)
    (ht : 1 ≤ t) (hp : p.Prime) (hdvd : p ∣ t)
    (hp_lo : (n₁ : ℝ) ^ θ ≤ (p : ℝ))
    (hm₂_hi : (m₂ : ℝ) ≤ (n₁ : ℝ) ^ η) (hηθ : η < θ) :
    (m₂ : ℝ) ≤ (m₁ : ℝ) / (θ - η) := by
  have hmain := large_prime_column_bound h₁ h₂ ht hp hdvd hp_lo
  have hm₂ : 1 ≤ m₂ := by
    rcases Nat.eq_zero_or_pos m₂ with rfl | hpos
    · simp only [Nat.choose_zero_right] at h₂
      exact absurd (h₂ ▸ hdvd) hp.not_dvd_one
    · exact hpos
  have hp_le_n₁ : p ≤ n₁ := prime_le_of_dvd_choose hp hdvd ht h₁
  have hn₁_gt1 : (1 : ℝ) < (n₁ : ℝ) := by
    have := hp.two_le
    exact_mod_cast (show 1 < n₁ by omega)
  have hn₁_pos : (0 : ℝ) < (n₁ : ℝ) := by linarith
  have hlog_pos : 0 < Real.log (n₁ : ℝ) := Real.log_pos hn₁_gt1
  have hm₂_pos : (0 : ℝ) < (m₂ : ℝ) := Nat.cast_pos.mpr hm₂
  have hlog_m₂ : Real.log (m₂ : ℝ) ≤ η * Real.log (n₁ : ℝ) := by
    calc Real.log (m₂ : ℝ) ≤ Real.log ((n₁ : ℝ) ^ η) := Real.log_le_log hm₂_pos hm₂_hi
      _ = η * Real.log (n₁ : ℝ) := Real.log_rpow hn₁_pos η
  have hlog_div : Real.log ((n₁ : ℝ) ^ θ / (m₂ : ℝ)) =
      θ * Real.log (n₁ : ℝ) - Real.log (m₂ : ℝ) := by
    rw [Real.log_div (Real.rpow_pos_of_pos hn₁_pos θ).ne' hm₂_pos.ne', Real.log_rpow hn₁_pos θ]
  have hlog_lb : (θ - η) * Real.log (n₁ : ℝ) ≤ Real.log ((n₁ : ℝ) ^ θ / (m₂ : ℝ)) := by
    rw [hlog_div]
    linarith
  have hprod : (m₂ : ℝ) * (θ - η) * Real.log (n₁ : ℝ) ≤ (m₁ : ℝ) * Real.log (n₁ : ℝ) := by
    calc (m₂ : ℝ) * (θ - η) * Real.log (n₁ : ℝ)
        = (m₂ : ℝ) * ((θ - η) * Real.log (n₁ : ℝ)) := by ring
      _ ≤ (m₂ : ℝ) * Real.log ((n₁ : ℝ) ^ θ / (m₂ : ℝ)) :=
          mul_le_mul_of_nonneg_left hlog_lb (Nat.cast_nonneg m₂)
      _ ≤ (m₁ : ℝ) * Real.log (n₁ : ℝ) := hmain
  have hmul : (m₂ : ℝ) * (θ - η) ≤ (m₁ : ℝ) := le_of_mul_le_mul_right hprod hlog_pos
  exact (le_div_iff₀ (sub_pos.mpr hηθ)).mpr hmul

/-- Outer-region `(1 + δ) m₁ / θ` corollary of H3 Lemma (iii).
The hypothesis `ε < 1/3` (so `2/3 + ε < 1`) is sharp: for `ε ≥ 1/3`, `outerLeftSet ε t`
admits interior solutions `m₂ ≍ n₂` where `m₂ ≤ (1 + δ) m₁ / θ` fails. -/
theorem large_prime_outer_column_bound (ε θ δ : ℝ)
    (hε0 : 0 < ε) (hε1 : ε < (1 : ℝ) / 3) (hθ : 0 < θ) (hδ : 0 < δ) :
    ∃ N₀ : ℕ, ∀ (n₁ m₁ n₂ m₂ t p : ℕ), N₀ ≤ n₁ →
      n₁.choose m₁ = t → (n₂, m₂) ∈ outerLeftSet ε t →
      p.Prime → p ∣ t → (n₁ : ℝ) ^ θ ≤ (p : ℝ) →
      (m₂ : ℝ) ≤ (1 + δ) * (m₁ : ℝ) / θ := by
  set η : ℝ := δ * θ / (1 + δ)
  have h1δ : (0 : ℝ) < 1 + δ := by linarith
  have hη_pos : 0 < η := div_pos (mul_pos hδ hθ) h1δ
  have hsub : θ - η = θ / (1 + δ) := by
    dsimp only [η]
    field_simp
    ring
  have hηθ : η < θ := by
    have : 0 < θ - η := by rw [hsub]; exact div_pos hθ h1δ
    linarith
  obtain ⟨X, _, hX⟩ := mul_rpow_le_rpow_eventually
    (a := (2 : ℝ) / 3 + ε) (b := 1) (C := η⁻¹) (by linarith)
  refine ⟨max 2 ⌈Real.exp X⌉₊, fun n₁ m₁ n₂ m₂ t p hn₁ h₁ h₂ hp hdvd hp_lo => ?_⟩
  have ht2 : 2 ≤ t := by
    have hm2 : 2 ≤ m₂ := h₂.2.1
    have h2m : 2 * m₂ ≤ n₂ := h₂.2.2.2
    have hle : n₂ ≤ n₂.choose m₂ := le_choose_of_one_le_of_lt (by omega) (by omega)
    rw [h₂.1] at hle
    omega
  have ht1 : 1 ≤ t := by omega
  rcases le_or_gt m₁ m₂ with hm₁₂ | hm₂₁
  · have hn₂_le : n₂ ≤ n₁ := by
      rcases eq_or_lt_of_le hm₁₂ with rfl | hlt
      · exact (choose_eq_imp_left_eq ht2 h₁ h₂.1).ge
      · exact (lt_of_choose_eq_of_lt h₂.1 h₁ h₂.2.2.2 hlt).le
    have hn₂_ge1 : 1 ≤ n₂ := by
      have := h₂.2.1
      have := h₂.2.2.2
      omega
    have hn₁_pos : (0 : ℝ) < (n₁ : ℝ) := by
      have : 2 ≤ n₁ := le_trans (le_max_left _ _) hn₁
      exact_mod_cast (show 0 < n₁ by omega)
    have hceil : ⌈Real.exp X⌉₊ ≤ n₁ := le_trans (le_max_right _ _) hn₁
    have hexp_le : Real.exp X ≤ (n₁ : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast hceil)
    have hX_le : X ≤ Real.log (n₁ : ℝ) := by
      simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos X) hexp_le
    have hstep := hX (Real.log (n₁ : ℝ)) hX_le
    rw [Real.rpow_one] at hstep
    have hrpow_le_mul : Real.log (n₁ : ℝ) ^ ((2 : ℝ) / 3 + ε) ≤ η * Real.log (n₁ : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_left hstep hη_pos.le
      rwa [← mul_assoc, mul_inv_cancel₀ hη_pos.ne', one_mul] at hmul
    have hlog_le : Real.log (n₂ : ℝ) ≤ Real.log (n₁ : ℝ) :=
      Real.log_le_log (by exact_mod_cast (show 0 < n₂ by omega)) (by exact_mod_cast hn₂_le)
    have hlog_n₂_nn : 0 ≤ Real.log (n₂ : ℝ) :=
      Real.log_nonneg (by exact_mod_cast hn₂_ge1)
    have hrpow_mono : Real.log (n₂ : ℝ) ^ ((2 : ℝ) / 3 + ε) ≤
        Real.log (n₁ : ℝ) ^ ((2 : ℝ) / 3 + ε) :=
      Real.rpow_le_rpow hlog_n₂_nn hlog_le (by linarith)
    have hm₂_le : (m₂ : ℝ) ≤ (n₁ : ℝ) ^ η := by
      calc (m₂ : ℝ) ≤ Real.exp (Real.log (n₂ : ℝ) ^ ((2 : ℝ) / 3 + ε)) := h₂.2.2.1.le
        _ ≤ Real.exp (Real.log (n₁ : ℝ) ^ ((2 : ℝ) / 3 + ε)) := Real.exp_le_exp.mpr hrpow_mono
        _ ≤ Real.exp (η * Real.log (n₁ : ℝ)) := Real.exp_le_exp.mpr hrpow_le_mul
        _ = Real.exp (Real.log (n₁ : ℝ) * η) := by rw [mul_comm]
        _ = (n₁ : ℝ) ^ η := (Real.rpow_def_of_pos hn₁_pos η).symm
    have hratio := large_prime_column_ratio_bound h₁ h₂.1 ht1 hp hdvd hp_lo hm₂_le hηθ
    rw [hsub, div_div_eq_mul_div, mul_comm (m₁ : ℝ) (1 + δ)] at hratio
    exact hratio
  · have hp_le_n₁ : p ≤ n₁ := prime_le_of_dvd_choose hp hdvd ht1 h₁
    have hn₁_gt1 : (1 : ℝ) < (n₁ : ℝ) := by
      have := hp.two_le
      exact_mod_cast (show 1 < n₁ by omega)
    have hpow_le : (n₁ : ℝ) ^ θ ≤ (n₁ : ℝ) ^ (1 : ℝ) := by
      rw [Real.rpow_one]
      exact le_trans hp_lo (Nat.cast_le.mpr hp_le_n₁)
    have hθ1 : θ ≤ 1 := (Real.rpow_le_rpow_left_iff hn₁_gt1).mp hpow_le
    have hm_le : (m₁ : ℝ) ≤ (1 + δ) * (m₁ : ℝ) := by
      simpa only [one_mul] using
        mul_le_mul_of_nonneg_right (by linarith : (1 : ℝ) ≤ 1 + δ) (Nat.cast_nonneg m₁)
    calc (m₂ : ℝ) ≤ (m₁ : ℝ) := by exact_mod_cast hm₂₁.le
      _ ≤ (1 + δ) * (m₁ : ℝ) := hm_le
      _ ≤ (1 + δ) * (m₁ : ℝ) / θ := le_div_self (by positivity) hθ hθ1

/-! ## Section 4: Exact Large-Prime Certificate & `3003` Counterexample -/

/-- Exact large-prime certificate ("Zsigmondy substitute"): if a prime `p ∣ t` satisfies
`t < p.choose (m₁ + 1)`, then every left-half representation `n₂.choose m₂ = t` (`2 * m₂ ≤ n₂`)
must satisfy `m₂ ≤ m₁`. Note: `2 * m₂ ≤ n₂` automatically enforces `1 ≤ t`, so `t = 0` is safe. -/
theorem no_larger_column_of_large_prime {p m₁ t : ℕ} (hp : p.Prime) (hdvd : p ∣ t)
    (hlt : t < p.choose (m₁ + 1)) :
    ∀ n₂ m₂ : ℕ, n₂.choose m₂ = t → 2 * m₂ ≤ n₂ → m₂ ≤ m₁ := by
  intro n₂ m₂ h₂ h2m₂
  refine le_of_not_gt fun hgt => ?_
  have ht : 1 ≤ t := h₂ ▸ Nat.choose_pos (by omega : m₂ ≤ n₂)
  have hp_le_n₂ : p ≤ n₂ := prime_le_of_dvd_choose hp hdvd ht h₂
  have hstep1 : p.choose (m₁ + 1) ≤ n₂.choose (m₁ + 1) := Nat.choose_le_choose (m₁ + 1) hp_le_n₂
  have hstep2 : n₂.choose (m₁ + 1) ≤ n₂.choose m₂ := by
    rcases eq_or_lt_of_le (show m₁ + 1 ≤ m₂ by omega) with heq | hlt'
    · rw [heq]
    · exact (choose_strictMono_right_half hlt' h2m₂).le
  omega

/-- Confirmation that the exact certificate does not fire on `3003` at `p = 13, m₁ = 5`
(`13.choose 6 = 1716 < 3003`). -/
theorem choose_13_6_lt_3003 : Nat.choose 13 6 < 3003 := by
  rw [Nat.choose_eq_descFactorial_div_factorial]
  decide

/-- Pure-kernel counterexample showing the asymptotic condition `p > n ^ (m / (m + 1))` does NOT
universally rule out larger columns: for `t = 3003 = C(15, 5) = C(14, 6)`, the prime `p = 13`
satisfies `13 > 15 ^ (5 / 6)` yet column `6 > 5` still occurs. -/
theorem large_prime_asymptotic_counterexample_3003 :
    Nat.Prime 13 ∧ 13 ∣ 3003 ∧ (15 : ℝ) ^ ((5 : ℝ) / 6) < (13 : ℝ) ∧
    Nat.choose 15 5 = 3003 ∧ Nat.choose 14 6 = 3003 ∧ 5 < 6 := by
  have hp13 : Nat.Prime 13 := by decide
  have hdvd : 13 ∣ 3003 := ⟨231, by norm_num⟩
  have hrpow : (15 : ℝ) ^ ((5 : ℝ) / 6) < (13 : ℝ) := by
    rw [← Real.rpow_lt_rpow_iff (by positivity) (by positivity) (by norm_num : (0 : ℝ) < 6)]
    rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 15)]
    have hexp : ((5 : ℝ) / 6) * 6 = 5 := by norm_num
    rw [hexp, Real.rpow_ofNat, Real.rpow_ofNat]
    norm_num
  have h15 : Nat.choose 15 5 = 3003 := by
    rw [Nat.choose_eq_descFactorial_div_factorial]
    decide
  have h14 : Nat.choose 14 6 = 3003 := by
    rw [Nat.choose_eq_descFactorial_div_factorial]
    decide
  exact ⟨hp13, hdvd, hrpow, h15, h14, by decide⟩

/-! ## Section 5: Rough Parts and Coprime-Array Reformulation -/

/-- The `B`-rough part of `n`: the product of `p ^ (n.factorization p)` over all primes
`p > B` dividing `n`. For `n = 0` or `n = 1`, `roughPart B n = 1`. -/
def roughPart (B n : ℕ) : ℕ :=
  ∏ p ∈ n.primeFactors.filter (fun p => B < p), p ^ (n.factorization p)

/-- The `B`-rough part of any natural number is positive. -/
theorem roughPart_pos (B n : ℕ) : 0 < roughPart B n := by
  unfold roughPart
  refine Finset.prod_pos fun p hp => ?_
  exact pow_pos (Nat.pos_of_mem_primeFactors (Finset.mem_filter.mp hp).1) _

/-- The `B`-rough part of any natural number is nonzero. -/
theorem roughPart_ne_zero (B n : ℕ) : roughPart B n ≠ 0 :=
  (roughPart_pos B n).ne'

/-- `roughPart B 1 = 1`. -/
@[simp]
theorem roughPart_one (B : ℕ) : roughPart B 1 = 1 := by
  simp only [roughPart, Nat.primeFactors_one, Finset.filter_empty, Finset.prod_empty]

/-- `roughPart B n` divides `n`. -/
theorem roughPart_dvd (B n : ℕ) : roughPart B n ∣ n := by
  rcases eq_or_ne n 0 with rfl | hn
  · exact dvd_zero _
  · conv_rhs =>
      rw [← Nat.prod_factorization_pow_eq_self hn, Nat.prod_factorization_eq_prod_primeFactors]
    exact Finset.prod_dvd_prod_of_subset _ _ (fun p => p ^ n.factorization p)
      (Finset.filter_subset _ _)

/-- Exact prime factorization of `roughPart B n`: it retains `n.factorization q` for `q > B`
and zeroes out all primes `q ≤ B`. -/
theorem factorization_roughPart (B n q : ℕ) :
    (roughPart B n).factorization q = if B < q then n.factorization q else 0 := by
  unfold roughPart
  rw [Nat.factorization_prod_apply fun p hp =>
    (pow_pos (Nat.pos_of_mem_primeFactors (Finset.mem_filter.mp hp).1) _).ne']
  have hcongr :
      ∑ p ∈ n.primeFactors.filter (fun p => B < p), (p ^ n.factorization p).factorization q =
      ∑ p ∈ n.primeFactors.filter (fun p => B < p),
        if p = q then n.factorization p else 0 := by
    refine Finset.sum_congr rfl fun p hp => ?_
    have hprime : p.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
    rw [hprime.factorization_pow, Finsupp.single_apply]
  rw [hcongr, Finset.sum_ite_eq']
  by_cases hBq : B < q
  · rw [if_pos hBq]
    by_cases hq : q ∈ n.primeFactors
    · rw [if_pos (Finset.mem_filter.mpr ⟨hq, hBq⟩)]
    · rw [if_neg (fun h => hq (Finset.mem_filter.mp h).1)]
      exact (Finsupp.notMem_support_iff.mp hq).symm
  · rw [if_neg hBq, if_neg (fun h => hBq (Finset.mem_filter.mp h).2)]

/-- Every prime divisor of `roughPart B n` satisfies `B < p`. -/
theorem prime_gt_of_dvd_roughPart {B n p : ℕ} (hp : p.Prime) (hdvd : p ∣ roughPart B n) :
    B < p := by
  have hpos : 0 < (roughPart B n).factorization p :=
    hp.factorization_pos_of_dvd (roughPart_ne_zero B n) hdvd
  rw [factorization_roughPart] at hpos
  split_ifs at hpos with h
  · exact h
  · omega

/-- Smooth-times-rough decomposition: for `n ≠ 0`, every prime divisor of `n / roughPart B n`
is `≤ B`, and `(n / roughPart B n) * roughPart B n = n`. -/
theorem smooth_div_roughPart_of_ne_zero {B n : ℕ} (hn : n ≠ 0) :
    (n / roughPart B n) * roughPart B n = n ∧
      ∀ p : ℕ, p.Prime → p ∣ n / roughPart B n → p ≤ B := by
  have hmul : (n / roughPart B n) * roughPart B n = n :=
    Nat.div_mul_cancel (roughPart_dvd B n)
  refine ⟨hmul, fun p hp hdvd => ?_⟩
  have hs0 : n / roughPart B n ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hmul
    exact hn hmul.symm
  have hfac : (n / roughPart B n).factorization p + (roughPart B n).factorization p =
      n.factorization p := by
    have := congr_arg (fun f : ℕ →₀ ℕ => f p)
      (Nat.factorization_mul hs0 (roughPart_ne_zero B n))
    rw [hmul, Finsupp.add_apply] at this
    exact this.symm
  have hpos : 0 < (n / roughPart B n).factorization p := hp.factorization_pos_of_dvd hs0 hdvd
  by_contra hgt
  have hBp : B < p := by omega
  rw [factorization_roughPart, if_pos hBp] at hfac
  omega

/-- Multiplicativity of `roughPart B` on nonzero natural numbers. -/
theorem roughPart_mul (B : ℕ) {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    roughPart B (a * b) = roughPart B a * roughPart B b := by
  refine Nat.eq_of_factorization_eq (roughPart_ne_zero B (a * b))
    (mul_ne_zero (roughPart_ne_zero B a) (roughPart_ne_zero B b)) fun q => ?_
  rw [Nat.factorization_mul (roughPart_ne_zero B a) (roughPart_ne_zero B b), Finsupp.add_apply,
    factorization_roughPart, factorization_roughPart, factorization_roughPart,
    Nat.factorization_mul ha hb, Finsupp.add_apply]
  split_ifs <;> rfl

/-- Multiplicativity of `roughPart B` over finite products of nonzero natural numbers. -/
theorem roughPart_prod {ι : Type*} {s : Finset ι} {f : ι → ℕ} (B : ℕ)
    (hf : ∀ i ∈ s, f i ≠ 0) :
    roughPart B (∏ i ∈ s, f i) = ∏ i ∈ s, roughPart B (f i) := by
  have hprod_ne : ∏ i ∈ s, f i ≠ 0 := Finset.prod_ne_zero_iff.mpr hf
  have hrough_ne : ∏ i ∈ s, roughPart B (f i) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => roughPart_ne_zero B (f i)
  refine Nat.eq_of_factorization_eq (roughPart_ne_zero B _) hrough_ne fun q => ?_
  rw [factorization_roughPart, Nat.factorization_prod_apply hf,
    Nat.factorization_prod_apply (fun i _ => roughPart_ne_zero B (f i))]
  simp_rw [factorization_roughPart]
  split_ifs
  · rfl
  · exact (Finset.sum_const_zero).symm

/-- If every prime factor of `n` is `≤ B`, then `roughPart B n = 1`. -/
theorem roughPart_eq_one_of_le_smooth {B n : ℕ}
    (h : ∀ p : ℕ, p.Prime → p ∣ n → p ≤ B) : roughPart B n = 1 := by
  refine Nat.eq_of_factorization_eq (roughPart_ne_zero B n) one_ne_zero fun q => ?_
  rw [factorization_roughPart, Nat.factorization_one, Finsupp.zero_apply]
  split_ifs with hBq
  · by_cases hq : q.Prime
    · by_cases hdvd : q ∣ n
      · exact absurd (h q hq hdvd) (by omega)
      · exact Nat.factorization_eq_zero_of_not_dvd hdvd
    · exact Nat.factorization_eq_zero_of_not_prime n hq
  · rfl

/-- For `m ≤ B`, the factorial `m!` is `B`-smooth, so `roughPart B m.factorial = 1`. -/
theorem roughPart_factorial_eq_one {B m : ℕ} (hm : m ≤ B) :
    roughPart B m.factorial = 1 :=
  roughPart_eq_one_of_le_smooth fun _ hp hdvd => le_trans (hp.dvd_factorial.mp hdvd) hm

/-- If every prime factor of `r ≠ 0` exceeds `B`, then `roughPart B r = r`. -/
theorem roughPart_eq_self_of_gt_rough {B r : ℕ} (hr0 : r ≠ 0)
    (hr : ∀ p : ℕ, p.Prime → p ∣ r → B < p) : roughPart B r = r := by
  refine Nat.eq_of_factorization_eq (roughPart_ne_zero B r) hr0 fun q => ?_
  rw [factorization_roughPart]
  split_ifs with hBq
  · rfl
  · by_cases hq : q.Prime
    · by_cases hdvd : q ∣ r
      · exact absurd (hr q hq hdvd) hBq
      · exact (Nat.factorization_eq_zero_of_not_dvd hdvd).symm
    · exact (Nat.factorization_eq_zero_of_not_prime r hq).symm

/-- The `B`-rough parts of distinct elements of a consecutive block `(n - m, n]` of length `m ≤ B`
are pairwise coprime. -/
theorem roughPart_coprime_of_sub_lt {n m B i₁ i₂ : ℕ}
    (hmB : m ≤ B) (hmn : m ≤ n) (hi₁ : i₁ < m) (hi₂ : i₂ < m) (hne : i₁ ≠ i₂) :
    (roughPart B (n - i₁)).Coprime (roughPart B (n - i₂)) := by
  by_contra hnc
  set d : ℕ := Nat.gcd (roughPart B (n - i₁)) (roughPart B (n - i₂))
  have hd1 : d ≠ 1 := hnc
  set p : ℕ := d.minFac
  have hp : p.Prime := Nat.minFac_prime hd1
  have hp_d : p ∣ d := Nat.minFac_dvd d
  have hp_r1 : p ∣ roughPart B (n - i₁) := dvd_trans hp_d (Nat.gcd_dvd_left _ _)
  have hp_r2 : p ∣ roughPart B (n - i₂) := dvd_trans hp_d (Nat.gcd_dvd_right _ _)
  have hBp : B < p := prime_gt_of_dvd_roughPart hp hp_r1
  have hp1 : p ∣ n - i₁ := dvd_trans hp_r1 (roughPart_dvd B _)
  have hp2 : p ∣ n - i₂ := dvd_trans hp_r2 (roughPart_dvd B _)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hsub : (n - i₁) - (n - i₂) = i₂ - i₁ := by omega
    have hpd : p ∣ i₂ - i₁ := hsub ▸ Nat.dvd_sub hp1 hp2
    have hle : p ≤ i₂ - i₁ := Nat.le_of_dvd (by omega) hpd
    omega
  · have hsub : (n - i₂) - (n - i₁) = i₁ - i₂ := by omega
    have hpd : p ∣ i₁ - i₂ := hsub ▸ Nat.dvd_sub hp2 hp1
    have hle : p ≤ i₁ - i₂ := Nat.le_of_dvd (by omega) hpd
    omega

private lemma gcd_prod_of_pairwise_coprime {ι : Type*} (s : Finset ι)
    (c : ι → ℕ) (x : ℕ)
    (hc : ∀ j₁ ∈ s, ∀ j₂ ∈ s, j₁ ≠ j₂ → (c j₁).Coprime (c j₂)) :
    ∏ j ∈ s, Nat.gcd x (c j) = Nat.gcd x (∏ j ∈ s, c j) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, Nat.gcd_one_right]
  | @insert j s hj ih =>
    have hc_sub : ∀ j₁ ∈ s, ∀ j₂ ∈ s, j₁ ≠ j₂ → (c j₁).Coprime (c j₂) :=
      fun j₁ hj₁ j₂ hj₂ hne =>
        hc j₁ (Finset.mem_insert_of_mem hj₁) j₂ (Finset.mem_insert_of_mem hj₂) hne
    have hcop : (c j).Coprime (∏ j' ∈ s, c j') :=
      Nat.Coprime.prod_right fun j' hj' =>
        hc j (Finset.mem_insert_self j s) j' (Finset.mem_insert_of_mem hj')
          (fun heq => hj (heq ▸ hj'))
    rw [Finset.prod_insert hj, Finset.prod_insert hj, hcop.gcd_mul x, ih hc_sub]

/-- Abstract coprime-array decomposition: if `r` on `Finset.range m` and `c` on `Finset.range m'`
are pairwise coprime sequences with equal products, then `a i j = Nat.gcd (r i) (c j)` is a
globally pairwise coprime `m × m'` array with row products `r i` and column products `c j`. -/
theorem coprime_array_of_prod_eq {m m' : ℕ} {r c : ℕ → ℕ}
    (hprod : ∏ i ∈ Finset.range m, r i = ∏ j ∈ Finset.range m', c j)
    (hr : ∀ i₁ ∈ Finset.range m, ∀ i₂ ∈ Finset.range m, i₁ ≠ i₂ → (r i₁).Coprime (r i₂))
    (hc : ∀ j₁ ∈ Finset.range m', ∀ j₂ ∈ Finset.range m', j₁ ≠ j₂ → (c j₁).Coprime (c j₂)) :
    let a : ℕ → ℕ → ℕ := fun i j => Nat.gcd (r i) (c j)
    (∀ i ∈ Finset.range m, ∏ j ∈ Finset.range m', a i j = r i) ∧
    (∀ j ∈ Finset.range m', ∏ i ∈ Finset.range m, a i j = c j) ∧
    (∀ i₁ ∈ Finset.range m, ∀ j₁ ∈ Finset.range m',
      ∀ i₂ ∈ Finset.range m, ∀ j₂ ∈ Finset.range m',
      (i₁, j₁) ≠ (i₂, j₂) → (a i₁ j₁).Coprime (a i₂ j₂)) := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · intro i hi
    rw [gcd_prod_of_pairwise_coprime (Finset.range m') c (r i) hc, ← hprod]
    exact Nat.gcd_eq_left (Finset.dvd_prod_of_mem r hi)
  · intro j hj
    have hcomm : ∏ i ∈ Finset.range m, Nat.gcd (r i) (c j) =
        ∏ i ∈ Finset.range m, Nat.gcd (c j) (r i) :=
      Finset.prod_congr rfl fun i _ => Nat.gcd_comm (r i) (c j)
    rw [hcomm, gcd_prod_of_pairwise_coprime (Finset.range m) r (c j) hr, hprod]
    exact Nat.gcd_eq_left (Finset.dvd_prod_of_mem c hj)
  · intro i₁ hi₁ j₁ hj₁ i₂ hi₂ j₂ hj₂ hne
    by_cases hi : i₁ = i₂
    · have hj : j₁ ≠ j₂ := fun h => hne (Prod.ext hi h)
      exact ((hc j₁ hj₁ j₂ hj₂ hj).coprime_dvd_left (Nat.gcd_dvd_right _ _)).coprime_dvd_right
        (Nat.gcd_dvd_right _ _)
    · exact ((hr i₁ hi₁ i₂ hi₂ hi).coprime_dvd_left (Nat.gcd_dvd_left _ _)).coprime_dvd_right
        (Nat.gcd_dvd_left _ _)

/-- Rough-part product equality for a binomial collision `n.choose m = n'.choose m'` at any cutoff
`B` satisfying `m ≤ B` and `m' ≤ B`. -/
theorem roughPart_prod_eq_of_choose_eq {n m n' m' B : ℕ}
    (h : n.choose m = n'.choose m')
    (hmB : m ≤ B) (hm'B : m' ≤ B) (hmn : m ≤ n) (hm'n' : m' ≤ n') :
    ∏ i ∈ Finset.range m, roughPart B (n - i) =
      ∏ j ∈ Finset.range m', roughPart B (n' - j) := by
  have hc1 : n.choose m ≠ 0 := (Nat.choose_pos hmn).ne'
  have hc2 : n'.choose m' ≠ 0 := (Nat.choose_pos hm'n').ne'
  have h1 : ∏ i ∈ Finset.range m, roughPart B (n - i) = roughPart B (n.choose m) := by
    rw [← roughPart_prod B (fun i hi => by rw [Finset.mem_range] at hi; omega),
      ← Nat.descFactorial_eq_prod_range, Nat.descFactorial_eq_factorial_mul_choose,
      roughPart_mul B (Nat.factorial_ne_zero m) hc1, roughPart_factorial_eq_one hmB, one_mul]
  have h2 : ∏ j ∈ Finset.range m', roughPart B (n' - j) = roughPart B (n'.choose m') := by
    rw [← roughPart_prod B (fun j hj => by rw [Finset.mem_range] at hj; omega),
      ← Nat.descFactorial_eq_prod_range, Nat.descFactorial_eq_factorial_mul_choose,
      roughPart_mul B (Nat.factorial_ne_zero m') hc2, roughPart_factorial_eq_one hm'B, one_mul]
  rw [h1, h2, h]

/-- H3 Coprime-Array Reformulation for `C(n, m) = C(n', m')` (`m ≤ m'`, `m ≤ n`, `m' ≤ n'`):
the `m × m'` array `a i j = Nat.gcd (roughPart m' (n - i)) (roughPart m' (n' - j))` is globally
pairwise coprime with row products `roughPart m' (n - i)` and column products
`roughPart m' (n' - j)` (the `m'`-rough parts of the two consecutive blocks). -/
theorem coprime_array_of_choose_eq {n m n' m' : ℕ}
    (h : n.choose m = n'.choose m')
    (hmm' : m ≤ m') (hmn : m ≤ n) (hm'n' : m' ≤ n') :
    let a : ℕ → ℕ → ℕ := fun i j => Nat.gcd (roughPart m' (n - i)) (roughPart m' (n' - j))
    (∀ i ∈ Finset.range m, ∏ j ∈ Finset.range m', a i j = roughPart m' (n - i)) ∧
    (∀ j ∈ Finset.range m', ∏ i ∈ Finset.range m, a i j = roughPart m' (n' - j)) ∧
    (∀ i₁ ∈ Finset.range m, ∀ j₁ ∈ Finset.range m',
      ∀ i₂ ∈ Finset.range m, ∀ j₂ ∈ Finset.range m',
      (i₁, j₁) ≠ (i₂, j₂) → (a i₁ j₁).Coprime (a i₂ j₂)) :=
  coprime_array_of_prod_eq
    (roughPart_prod_eq_of_choose_eq h hmm' le_rfl hmn hm'n')
    (fun _ hi₁ _ hi₂ hne =>
      roughPart_coprime_of_sub_lt hmm' hmn (Finset.mem_range.mp hi₁) (Finset.mem_range.mp hi₂) hne)
    (fun _ hj₁ _ hj₂ hne =>
      roughPart_coprime_of_sub_lt le_rfl hm'n' (Finset.mem_range.mp hj₁)
        (Finset.mem_range.mp hj₂) hne)

/-! ## Section 6: Verified Concrete Sanity Examples (`t = 120` and `t = 3003`) -/

private lemma roughPart_prime_of_le {B p : ℕ} (hp : p.Prime) (hle : p ≤ B) :
    roughPart B p = 1 :=
  roughPart_eq_one_of_le_smooth fun q hq hqp => by
    have heq : q = p := (Nat.prime_dvd_prime_iff_eq hq hp).mp hqp
    omega

private lemma roughPart_prime_of_gt {B p : ℕ} (hp : p.Prime) (hgt : B < p) :
    roughPart B p = p :=
  roughPart_eq_self_of_gt_rough hp.ne_zero fun q hq hqp => by
    have heq : q = p := (Nat.prime_dvd_prime_iff_eq hq hp).mp hqp
    omega

private lemma roughPart_pow_of_prime_le {B p k : ℕ} (hp : p.Prime) (hle : p ≤ B) :
    roughPart B (p ^ k) = 1 :=
  roughPart_eq_one_of_le_smooth fun q hq hqp => by
    have heq : q = p := (Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow hqp)
    omega

/-- Verified `t = 120` coprime-array sanity example (`C(16, 2) = C(10, 3) = 120`):
rows `(16, 15)` have `3`-rough parts `(1, 5)`, columns `(10, 9, 8)` have `3`-rough parts
`(5, 1, 1)`, and the `2 × 3` coprime array places the unique rough factor `5` at cell `(1, 0)`. -/
theorem coprime_array_example_120 :
    Nat.choose 16 2 = 120 ∧ Nat.choose 10 3 = 120 ∧
    roughPart 3 16 = 1 ∧ roughPart 3 15 = 5 ∧
    roughPart 3 10 = 5 ∧ roughPart 3 9 = 1 ∧ roughPart 3 8 = 1 ∧
    Nat.gcd (roughPart 3 15) (roughPart 3 10) = 5 := by
  have hp2 : Nat.Prime 2 := by decide
  have hp3 : Nat.Prime 3 := by decide
  have hp5 : Nat.Prime 5 := by decide
  have h16 : roughPart 3 16 = 1 := by
    rw [show (16 : ℕ) = 2 ^ 4 by decide]
    exact roughPart_pow_of_prime_le (B := 3) (k := 4) hp2 (by decide)
  have h15 : roughPart 3 15 = 5 := by
    rw [show (15 : ℕ) = 3 * 5 by decide, roughPart_mul 3 (by decide) (by decide),
      roughPart_prime_of_le hp3 (by decide), roughPart_prime_of_gt hp5 (by decide), one_mul]
  have h10 : roughPart 3 10 = 5 := by
    rw [show (10 : ℕ) = 2 * 5 by decide, roughPart_mul 3 (by decide) (by decide),
      roughPart_prime_of_le hp2 (by decide), roughPart_prime_of_gt hp5 (by decide), one_mul]
  have h9 : roughPart 3 9 = 1 := by
    rw [show (9 : ℕ) = 3 ^ 2 by decide]
    exact roughPart_pow_of_prime_le (B := 3) (k := 2) hp3 (by decide)
  have h8 : roughPart 3 8 = 1 := by
    rw [show (8 : ℕ) = 2 ^ 3 by decide]
    exact roughPart_pow_of_prime_le (B := 3) (k := 3) hp2 (by decide)
  have hc1 : Nat.choose 16 2 = 120 := by
    rw [Nat.choose_eq_descFactorial_div_factorial]
    decide
  have hc2 : Nat.choose 10 3 = 120 := by
    rw [Nat.choose_eq_descFactorial_div_factorial]
    decide
  refine ⟨hc1, hc2, h16, h15, h10, h9, h8, ?_⟩
  rw [h15, h10]
  decide

/-- Verified multi-prime `t = 3003` coprime-array example (`C(78, 2) = C(15, 5) = 3003`):
the `5`-rough parts of rows `(78, 77)` are `(13, 77)` and of columns `(15, 14, 13, 12, 11)` are
`(1, 7, 13, 1, 11)`, realizing three distinct prime entries `13`, `7`, `11` in the `2 × 5`
coprime array. -/
theorem coprime_array_example_3003 :
    Nat.choose 78 2 = 3003 ∧ Nat.choose 15 5 = 3003 ∧
    roughPart 5 78 = 13 ∧ roughPart 5 77 = 77 ∧
    roughPart 5 14 = 7 ∧ roughPart 5 13 = 13 ∧ roughPart 5 11 = 11 ∧
    Nat.gcd (roughPart 5 78) (roughPart 5 13) = 13 ∧
    Nat.gcd (roughPart 5 77) (roughPart 5 14) = 7 ∧
    Nat.gcd (roughPart 5 77) (roughPart 5 11) = 11 := by
  have hp2 : Nat.Prime 2 := by decide
  have hp3 : Nat.Prime 3 := by decide
  have hp7 : Nat.Prime 7 := by decide
  have hp11 : Nat.Prime 11 := by decide
  have hp13 : Nat.Prime 13 := by decide
  have h78 : roughPart 5 78 = 13 := by
    rw [show (78 : ℕ) = 2 * (3 * 13) by decide,
      roughPart_mul 5 (by decide) (by decide),
      roughPart_mul 5 (by decide) (by decide),
      roughPart_prime_of_le hp2 (by decide),
      roughPart_prime_of_le hp3 (by decide),
      roughPart_prime_of_gt hp13 (by decide), one_mul, one_mul]
  have h77 : roughPart 5 77 = 77 := by
    rw [show (77 : ℕ) = 7 * 11 by decide,
      roughPart_mul 5 (by decide) (by decide),
      roughPart_prime_of_gt hp7 (by decide),
      roughPart_prime_of_gt hp11 (by decide)]
  have h14 : roughPart 5 14 = 7 := by
    rw [show (14 : ℕ) = 2 * 7 by decide,
      roughPart_mul 5 (by decide) (by decide),
      roughPart_prime_of_le hp2 (by decide),
      roughPart_prime_of_gt hp7 (by decide), one_mul]
  have h13 : roughPart 5 13 = 13 := roughPart_prime_of_gt hp13 (by decide)
  have h11 : roughPart 5 11 = 11 := roughPart_prime_of_gt hp11 (by decide)
  have hc1 : Nat.choose 78 2 = 3003 := by
    rw [Nat.choose_eq_descFactorial_div_factorial]
    decide
  have hc2 : Nat.choose 15 5 = 3003 := by
    rw [Nat.choose_eq_descFactorial_div_factorial]
    decide
  refine ⟨hc1, hc2, h78, h77, h14, h13, h11, ?_, ?_, ?_⟩
  · rw [h78, h13]; decide
  · rw [h77, h14]; decide
  · rw [h77, h11]; decide

end SingmastersConjecture
