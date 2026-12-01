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

Formalizes Hypothesis H3 for binomial collisions `C(n₁, m₁) = t = C(n₂, m₂)`: prime-power bounds
`p ^ ν_p(t) ≤ n`, block smoothness, quantitative `Real.rpow` and large-prime column bounds, the
exact large-prime certificate (`no_larger_column_of_large_prime`) and `3003` counterexample, and
the `roughPart` coprime-array decomposition (`coprime_array_of_choose_eq`).
-/

@[expose] public section

namespace SingmastersConjecture

lemma le_of_choose_eq_of_one_le {n m t : ℕ} (ht : 1 ≤ t) (h : n.choose m = t) : m ≤ n :=
  le_of_not_gt fun hlt => by rw [Nat.choose_eq_zero_of_lt hlt] at h; omega

/-- H3 Lemma (i): if `p` is prime, `1 ≤ n`, and `n.choose m = t`, then `p ^ ν_p(t) ≤ n`. -/
theorem pow_padicValNat_le_of_choose_eq {p n m t : ℕ} (hp : p.Prime) (hn : 1 ≤ n)
    (h : n.choose m = t) : p ^ padicValNat p t ≤ n := by
  rw [← h, ← Nat.factorization_def (n.choose m) hp]
  exact Nat.pow_factorization_choose_le (by omega)

theorem prime_le_of_dvd_choose {p n m t : ℕ} (hp : p.Prime) (hdvd : p ∣ t) (ht : 1 ≤ t)
    (h : n.choose m = t) : p ≤ n :=
  le_of_not_gt fun hlt => by
    have hpos := hp.factorization_pos_of_dvd (by omega) hdvd
    rw [← h, Nat.factorization_choose_eq_zero_of_lt hlt] at hpos; omega

theorem pow_padicValNat_le_of_choose_eq_choose {p n₁ m₁ n₂ m₂ : ℕ} (hp : p.Prime)
    (hn₂ : 1 ≤ n₂) (heq : n₁.choose m₁ = n₂.choose m₂) :
    p ^ padicValNat p (n₁.choose m₁) ≤ n₂ :=
  pow_padicValNat_le_of_choose_eq hp hn₂ heq.symm

theorem prime_le_of_dvd_of_choose_eq_choose {p n₁ m₁ n₂ m₂ : ℕ} (hp : p.Prime)
    (hdvd : p ∣ n₁.choose m₁) (hpos : 1 ≤ n₁.choose m₁)
    (heq : n₁.choose m₁ = n₂.choose m₂) : p ≤ n₂ :=
  prime_le_of_dvd_choose hp hdvd hpos heq.symm

theorem pow_padicValNat_le_min_of_choose_eq {p n₁ m₁ n₂ m₂ t : ℕ} (hp : p.Prime)
    (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂) (h₁ : n₁.choose m₁ = t) (h₂ : n₂.choose m₂ = t) :
    p ^ padicValNat p t ≤ min n₁ n₂ :=
  le_min (pow_padicValNat_le_of_choose_eq hp hn₁ h₁) (pow_padicValNat_le_of_choose_eq hp hn₂ h₂)

theorem pow_padicValNat_le_of_leftHalf_lt {p t n₁ m₁ n₂ m₂ : ℕ} (hp : p.Prime) (ht : 2 ≤ t)
    (h₁ : (n₁, m₁) ∈ leftHalfSet t) (h₂ : (n₂, m₂) ∈ leftHalfSet t) (hlt : m₁ < m₂) :
    p ^ padicValNat p t ≤ n₂ ∧ n₂ < n₁ :=
  ⟨pow_padicValNat_le_of_choose_eq hp (by have := (solution_bounds ht h₂.1).2.1; omega) h₂.1,
    lt_of_choose_eq_of_lt h₂.1 h₁.1 h₂.2 hlt⟩

/-- H3 Lemma (ii): every integer `x ∈ (n₁ - m₁, n₁]` has all prime divisors `p ≤ n₂`. -/
theorem smooth_block_of_choose_eq {n₁ m₁ n₂ m₂ t x p : ℕ}
    (h₁ : n₁.choose m₁ = t) (h₂ : n₂.choose m₂ = t)
    (hm₁n₂ : m₁ ≤ n₂) (hm₂n₂ : m₂ ≤ n₂)
    (hx_lo : n₁ - m₁ < x) (hx_hi : x ≤ n₁)
    (hp : p.Prime) (hpx : p ∣ x) : p ≤ n₂ := by
  have ht : 1 ≤ t := h₂ ▸ Nat.choose_pos hm₂n₂
  have hm₁n₁ := le_of_choose_eq_of_one_le ht h₁
  have hx_dvd : x ∣ n₁.descFactorial m₁ := by
    rw [Nat.descFactorial_eq_prod_range, show x = n₁ - (n₁ - x) by omega]
    exact Finset.dvd_prod_of_mem (fun j => n₁ - j) (Finset.mem_range.mpr (by omega))
  have hp_dvd : p ∣ m₁.factorial * t := by
    rw [← h₁, ← Nat.descFactorial_eq_factorial_mul_choose]; exact dvd_trans hpx hx_dvd
  exact (hp.dvd_mul.mp hp_dvd).elim (fun hf => (hp.dvd_factorial.mp hf).trans hm₁n₂)
    (fun hpt => prime_le_of_dvd_choose hp hpt ht h₂)

theorem smooth_block_of_choose_eq_of_le {n₁ m₁ n₂ m₂ t x p : ℕ}
    (h₁ : n₁.choose m₁ = t) (h₂ : n₂.choose m₂ = t)
    (hm₁₂ : m₁ ≤ m₂) (hm₂n₂ : m₂ ≤ n₂)
    (hx_lo : n₁ - m₁ < x) (hx_hi : x ≤ n₁)
    (hp : p.Prime) (hpx : p ∣ x) : p ≤ n₂ :=
  smooth_block_of_choose_eq h₁ h₂ (hm₁₂.trans hm₂n₂) hm₂n₂ hx_lo hx_hi hp hpx

theorem no_prime_gt_in_block_of_choose_eq {n₁ m₁ n₂ m₂ t p : ℕ}
    (h₁ : n₁.choose m₁ = t) (h₂ : n₂.choose m₂ = t)
    (hm₁n₂ : m₁ ≤ n₂) (hm₂n₂ : m₂ ≤ n₂)
    (hp : p.Prime) (hp_lo : n₁ - m₁ < p) (hp_hi : p ≤ n₁) : p ≤ n₂ :=
  smooth_block_of_choose_eq h₁ h₂ hm₁n₂ hm₂n₂ hp_lo hp_hi hp dvd_rfl

theorem div_pow_le_pow_div_factorial_of_choose_eq {n₁ m₁ n₂ m₂ t : ℕ}
    (h₁ : n₁.choose m₁ = t) (h₂ : n₂.choose m₂ = t) (hm₂ : m₂ ≤ n₂) :
    ((n₂ : ℝ) / (m₂ : ℝ)) ^ m₂ ≤ (n₁ : ℝ) ^ m₁ / (m₁.factorial : ℝ) :=
  (div_pow_le_choose hm₂).trans ((by simp [h₁, h₂] : (n₂.choose m₂ : ℝ) = n₁.choose m₁).trans_le
    (choose_le_pow_div_factorial n₁ m₁))

theorem choose_eq_scale_pow_bounds {n₁ m₁ n₂ m₂ t : ℕ}
    (h₁ : n₁.choose m₁ = t) (h₂ : n₂.choose m₂ = t) (ht : 1 ≤ t) :
    ((n₂ : ℝ) / (m₂ : ℝ)) ^ m₂ ≤ (n₁ : ℝ) ^ m₁ / (m₁.factorial : ℝ) ∧
    ((n₁ : ℝ) / (m₁ : ℝ)) ^ m₁ ≤ (n₂ : ℝ) ^ m₂ / (m₂.factorial : ℝ) :=
  ⟨div_pow_le_pow_div_factorial_of_choose_eq h₁ h₂ (le_of_choose_eq_of_one_le ht h₂),
   div_pow_le_pow_div_factorial_of_choose_eq h₂ h₁ (le_of_choose_eq_of_one_le ht h₁)⟩

/-- Two-sided `Real.rpow` scale comparison relating `n₂` and `n₁ ^ (m₁ / m₂)`. -/
theorem choose_eq_scale_rpow_bounds {n₁ m₁ n₂ m₂ t : ℕ}
    (h₁ : n₁.choose m₁ = t) (h₂ : n₂.choose m₂ = t) (ht : 1 ≤ t) (hm₂ : 1 ≤ m₂) :
    ((m₂.factorial : ℝ) ^ ((m₂ : ℝ)⁻¹) / (m₁ : ℝ) ^ ((m₁ : ℝ) / (m₂ : ℝ))) *
        (n₁ : ℝ) ^ ((m₁ : ℝ) / (m₂ : ℝ)) ≤ (n₂ : ℝ) ∧
    (n₂ : ℝ) ≤
      ((m₂ : ℝ) / (m₁.factorial : ℝ) ^ ((m₂ : ℝ)⁻¹)) *
        (n₁ : ℝ) ^ ((m₁ : ℝ) / (m₂ : ℝ)) := by
  have hm₂_pos : (0 : ℝ) < (m₂ : ℝ) := Nat.cast_pos.mpr hm₂
  have hm₂_ne : m₂ ≠ 0 := by omega
  obtain ⟨hup, hlo⟩ := choose_eq_scale_pow_bounds h₁ h₂ ht
  constructor
  · have hmul : (m₂.factorial : ℝ) * ((n₁ : ℝ) / (m₁ : ℝ)) ^ m₁ ≤ (n₂ : ℝ) ^ m₂ := by
      rw [le_div_iff₀ (by positivity)] at hlo; linarith
    have hr := Real.rpow_le_rpow (by positivity) hmul (inv_nonneg.mpr hm₂_pos.le)
    rw [Real.pow_rpow_inv_natCast (Nat.cast_nonneg n₂) hm₂_ne, Real.mul_rpow (by positivity)
      (by positivity), ← Real.rpow_natCast _ m₁, ← Real.rpow_mul (by positivity), ← div_eq_mul_inv,
      Real.div_rpow (Nat.cast_nonneg n₁) (Nat.cast_nonneg m₁)] at hr
    linarith [show ((m₂.factorial : ℝ) ^ ((m₂ : ℝ)⁻¹) / (m₁ : ℝ) ^ ((m₁ : ℝ) / (m₂ : ℝ))) *
      (n₁ : ℝ) ^ ((m₁ : ℝ) / (m₂ : ℝ)) = (m₂.factorial : ℝ) ^ ((m₂ : ℝ)⁻¹) *
      ((n₁ : ℝ) ^ ((m₁ : ℝ) / (m₂ : ℝ)) / (m₁ : ℝ) ^ ((m₁ : ℝ) / (m₂ : ℝ))) by ring]
  · have hr := Real.rpow_le_rpow (by positivity) hup (inv_nonneg.mpr hm₂_pos.le)
    rw [Real.pow_rpow_inv_natCast (by positivity) hm₂_ne, Real.div_rpow (by positivity)
      (by positivity), ← Real.rpow_natCast (n₁ : ℝ) m₁, ← Real.rpow_mul (Nat.cast_nonneg n₁),
      ← div_eq_mul_inv, div_le_iff₀ hm₂_pos] at hr
    linarith [show ((m₂ : ℝ) / (m₁.factorial : ℝ) ^ ((m₂ : ℝ)⁻¹)) *
      (n₁ : ℝ) ^ ((m₁ : ℝ) / (m₂ : ℝ)) =
      (n₁ : ℝ) ^ ((m₁ : ℝ) / (m₂ : ℝ)) / (m₁.factorial : ℝ) ^ ((m₂ : ℝ)⁻¹) * (m₂ : ℝ) by ring]

/-- H3 Lemma (iii): if prime `p ∣ t` satisfies `p ≥ n₁ ^ θ`, then
`m₂ * log (n₁ ^ θ / m₂) ≤ m₁ * log n₁`. -/
theorem large_prime_column_bound {n₁ m₁ n₂ m₂ t p : ℕ} {θ : ℝ}
    (h₁ : n₁.choose m₁ = t) (h₂ : n₂.choose m₂ = t)
    (ht : 1 ≤ t) (hp : p.Prime) (hdvd : p ∣ t)
    (hp_lo : (n₁ : ℝ) ^ θ ≤ (p : ℝ)) :
    (m₂ : ℝ) * Real.log ((n₁ : ℝ) ^ θ / (m₂ : ℝ)) ≤ (m₁ : ℝ) * Real.log (n₁ : ℝ) := by
  have hm₂ : 1 ≤ m₂ := Nat.pos_of_ne_zero fun h0 => by
    subst h0; rw [Nat.choose_zero_right] at h₂; exact hp.not_dvd_one (h₂ ▸ hdvd)
  have hn₁_pos : (0 : ℝ) < (n₁ : ℝ) := by
    have := prime_le_of_dvd_choose hp hdvd ht h₁; have := hp.two_le
    exact_mod_cast (by omega : 0 < n₁)
  have hm₂_pos : (0 : ℝ) < (m₂ : ℝ) := Nat.cast_pos.mpr hm₂
  have hb_pos : 0 < (n₁ : ℝ) ^ θ / (m₂ : ℝ) := div_pos (Real.rpow_pos_of_pos hn₁_pos θ) hm₂_pos
  have hp_n₂ : (p : ℝ) ≤ (n₂ : ℝ) := Nat.cast_le.mpr (prime_le_of_dvd_choose hp hdvd ht h₂)
  have hpow : ((n₁ : ℝ) ^ θ / (m₂ : ℝ)) ^ m₂ ≤ (n₁ : ℝ) ^ m₁ :=
    (pow_le_pow_left₀ hb_pos.le
      (div_le_div_of_nonneg_right (hp_lo.trans hp_n₂) hm₂_pos.le) m₂).trans
      ((div_pow_le_pow_div_factorial_of_choose_eq h₁ h₂ (le_of_choose_eq_of_one_le ht h₂)).trans
        (div_le_self (by positivity) (by exact_mod_cast Nat.factorial_pos m₁)))
  simpa only [Real.log_pow] using Real.log_le_log (pow_pos hb_pos m₂) hpow

theorem large_prime_column_ratio_bound {n₁ m₁ n₂ m₂ t p : ℕ} {θ η : ℝ}
    (h₁ : n₁.choose m₁ = t) (h₂ : n₂.choose m₂ = t)
    (ht : 1 ≤ t) (hp : p.Prime) (hdvd : p ∣ t)
    (hp_lo : (n₁ : ℝ) ^ θ ≤ (p : ℝ))
    (hm₂_hi : (m₂ : ℝ) ≤ (n₁ : ℝ) ^ η) (hηθ : η < θ) :
    (m₂ : ℝ) ≤ (m₁ : ℝ) / (θ - η) := by
  have hmain := large_prime_column_bound h₁ h₂ ht hp hdvd hp_lo
  have hm₂ : 1 ≤ m₂ := Nat.pos_of_ne_zero fun h0 => by
    subst h0; rw [Nat.choose_zero_right] at h₂; exact hp.not_dvd_one (h₂ ▸ hdvd)
  have hn₁_gt1 : (1 : ℝ) < (n₁ : ℝ) := by
    have := prime_le_of_dvd_choose hp hdvd ht h₁
    have := hp.two_le; exact_mod_cast (by omega : 1 < n₁)
  have hn₁_pos : (0 : ℝ) < (n₁ : ℝ) := by linarith
  have hm₂_pos : (0 : ℝ) < (m₂ : ℝ) := Nat.cast_pos.mpr hm₂
  have hlog_m₂ : Real.log (m₂ : ℝ) ≤ η * Real.log (n₁ : ℝ) :=
    (Real.log_le_log hm₂_pos hm₂_hi).trans_eq (Real.log_rpow hn₁_pos η)
  rw [Real.log_div (Real.rpow_pos_of_pos hn₁_pos θ).ne' hm₂_pos.ne',
    Real.log_rpow hn₁_pos θ] at hmain
  rw [le_div_iff₀ (sub_pos.mpr hηθ)]
  exact le_of_mul_le_mul_right (a := Real.log (n₁ : ℝ))
    (by nlinarith [Real.log_pos hn₁_gt1]) (Real.log_pos hn₁_gt1)

/-- Outer-region `(1 + δ) m₁ / θ` corollary of H3 Lemma (iii) (`0 < ε < 1/3`). -/
theorem large_prime_outer_column_bound (ε θ δ : ℝ)
    (hε0 : 0 < ε) (hε1 : ε < (1 : ℝ) / 3) (hθ : 0 < θ) (hδ : 0 < δ) :
    ∃ N₀ : ℕ, ∀ (n₁ m₁ n₂ m₂ t p : ℕ), N₀ ≤ n₁ →
      n₁.choose m₁ = t → (n₂, m₂) ∈ outerLeftSet ε t →
      p.Prime → p ∣ t → (n₁ : ℝ) ^ θ ≤ (p : ℝ) →
      (m₂ : ℝ) ≤ (1 + δ) * (m₁ : ℝ) / θ := by
  set η : ℝ := δ * θ / (1 + δ)
  have h1δ : (0 : ℝ) < 1 + δ := by linarith
  have hη_pos : 0 < η := div_pos (mul_pos hδ hθ) h1δ
  have hsub : θ - η = θ / (1 + δ) := by dsimp [η]; field_simp; ring
  have hηθ : η < θ := by linarith [show 0 < θ - η from hsub ▸ div_pos hθ h1δ]
  obtain ⟨X, _, hX⟩ := mul_rpow_le_rpow_eventually
    (a := (2 : ℝ) / 3 + ε) (b := 1) (C := η⁻¹) (by linarith)
  refine ⟨max 2 ⌈Real.exp X⌉₊, fun n₁ m₁ n₂ m₂ t p hn₁ h₁ h₂ hp hdvd hp_lo => ?_⟩
  have ht2 : 2 ≤ t := by
    have := h₂.2.1; have := h₂.2.2.2
    have hle := le_choose_of_one_le_of_lt (n := n₂) (m := m₂) (by omega) (by omega)
    rw [h₂.1] at hle; omega
  rcases le_or_gt m₁ m₂ with hm₁₂ | hm₂₁
  · have hn₂_le : n₂ ≤ n₁ := (eq_or_lt_of_le hm₁₂).elim
      (fun heq => (choose_eq_imp_left_eq ht2 h₁ (heq ▸ h₂.1)).ge)
      (fun hlt => (lt_of_choose_eq_of_lt h₂.1 h₁ h₂.2.2.2 hlt).le)
    have hn₂_ge1 : 1 ≤ n₂ := by have := h₂.2.1; have := h₂.2.2.2; omega
    have hn₁_pos : (0 : ℝ) < (n₁ : ℝ) := by
      have := (le_max_left 2 ⌈Real.exp X⌉₊).trans hn₁; positivity
    have hX_le : X ≤ Real.log (n₁ : ℝ) := by
      simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos X)
        ((Nat.le_ceil _).trans (by exact_mod_cast (le_max_right 2 _).trans hn₁))
    have hstep := hX (Real.log (n₁ : ℝ)) hX_le; rw [Real.rpow_one] at hstep
    have hrpow_le : Real.log (n₁ : ℝ) ^ ((2 : ℝ) / 3 + ε) ≤ η * Real.log (n₁ : ℝ) := by
      simpa [← mul_assoc, hη_pos.ne'] using mul_le_mul_of_nonneg_left hstep hη_pos.le
    have hrpow_mono : Real.log (n₂ : ℝ) ^ ((2 : ℝ) / 3 + ε) ≤
        Real.log (n₁ : ℝ) ^ ((2 : ℝ) / 3 + ε) :=
      Real.rpow_le_rpow (Real.log_nonneg (by exact_mod_cast hn₂_ge1))
        (Real.log_le_log (by positivity) (by exact_mod_cast hn₂_le)) (by linarith)
    have hm₂_le : (m₂ : ℝ) ≤ (n₁ : ℝ) ^ η :=
      h₂.2.2.1.le.trans ((Real.exp_le_exp.mpr (hrpow_mono.trans hrpow_le)).trans_eq
        (by rw [mul_comm, ← Real.rpow_def_of_pos hn₁_pos]))
    have hratio := large_prime_column_ratio_bound h₁ h₂.1 (by omega) hp hdvd hp_lo hm₂_le hηθ
    rwa [hsub, div_div_eq_mul_div, mul_comm (m₁ : ℝ) (1 + δ)] at hratio
  · have hp_le_n₁ := prime_le_of_dvd_choose hp hdvd (by omega) h₁
    have hn₁_gt1 : (1 : ℝ) < (n₁ : ℝ) := by have := hp.two_le; exact_mod_cast (by omega : 1 < n₁)
    have hθ1 : θ ≤ 1 := (Real.rpow_le_rpow_left_iff hn₁_gt1).mp
      (hp_lo.trans ((Nat.cast_le.mpr hp_le_n₁).trans_eq (Real.rpow_one _).symm))
    exact (Nat.cast_le.mpr hm₂₁.le).trans
      ((by nlinarith [Nat.cast_nonneg (α := ℝ) m₁] : (m₁ : ℝ) ≤ (1 + δ) * m₁).trans
        (le_div_self (by positivity) hθ hθ1))

/-- Exact large-prime certificate: if `p ∣ t` and `t < p.choose (m₁ + 1)`, every left-half
solution `(n₂, m₂)` satisfies `m₂ ≤ m₁`. -/
theorem no_larger_column_of_large_prime {p m₁ t : ℕ} (hp : p.Prime) (hdvd : p ∣ t)
    (hlt : t < p.choose (m₁ + 1)) :
    ∀ n₂ m₂ : ℕ, n₂.choose m₂ = t → 2 * m₂ ≤ n₂ → m₂ ≤ m₁ := by
  intro n₂ m₂ h₂ h2m₂
  refine le_of_not_gt fun hgt => ?_
  have hp_le := prime_le_of_dvd_choose hp hdvd (h₂ ▸ Nat.choose_pos (by omega)) h₂
  have h1 := Nat.choose_le_choose (m₁ + 1) hp_le
  have h2 : n₂.choose (m₁ + 1) ≤ n₂.choose m₂ := (eq_or_lt_of_le (show m₁ + 1 ≤ m₂ by omega)).elim
    (fun heq => by rw [heq]) (fun hlt' => (choose_strictMono_right_half hlt' h2m₂).le)
  omega

theorem choose_13_6_lt_3003 : Nat.choose 13 6 < 3003 := by
  rw [Nat.choose_eq_descFactorial_div_factorial]; decide

/-- Counterexample showing `p > n ^ (m / (m + 1))` does not rule out larger columns (`t = 3003`). -/
theorem large_prime_asymptotic_counterexample_3003 :
    Nat.Prime 13 ∧ 13 ∣ 3003 ∧ (15 : ℝ) ^ ((5 : ℝ) / 6) < (13 : ℝ) ∧
    Nat.choose 15 5 = 3003 ∧ Nat.choose 14 6 = 3003 ∧ 5 < 6 := by
  refine ⟨by decide, ⟨231, by norm_num⟩, ?_, ?_, ?_, by decide⟩
  · rw [← Real.rpow_lt_rpow_iff (by positivity) (by positivity) (by norm_num : (0 : ℝ) < 6),
      ← Real.rpow_mul (by norm_num)]
    norm_num
  · rw [Nat.choose_eq_descFactorial_div_factorial]; decide
  · rw [Nat.choose_eq_descFactorial_div_factorial]; decide

/-- The `B`-rough part of `n`: `∏_{p > B, p ∣ n} p ^ ν_p(n)`. -/
def roughPart (B n : ℕ) : ℕ :=
  ∏ p ∈ n.primeFactors.filter (fun p => B < p), p ^ (n.factorization p)

theorem roughPart_pos (B n : ℕ) : 0 < roughPart B n :=
  Finset.prod_pos fun _ hp => pow_pos (Nat.pos_of_mem_primeFactors (Finset.mem_filter.mp hp).1) _

theorem roughPart_ne_zero (B n : ℕ) : roughPart B n ≠ 0 := (roughPart_pos B n).ne'

@[simp] theorem roughPart_one (B : ℕ) : roughPart B 1 = 1 := by simp [roughPart]

theorem roughPart_dvd (B n : ℕ) : roughPart B n ∣ n := by
  rcases eq_or_ne n 0 with rfl | hn
  · exact dvd_zero _
  · conv_rhs =>
      rw [← Nat.prod_factorization_pow_eq_self hn, Nat.prod_factorization_eq_prod_primeFactors]
    exact Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _)

theorem factorization_roughPart (B n q : ℕ) :
    (roughPart B n).factorization q = if B < q then n.factorization q else 0 := by
  unfold roughPart
  rw [Nat.factorization_prod_apply fun p hp =>
    (pow_pos (Nat.pos_of_mem_primeFactors (Finset.mem_filter.mp hp).1) _).ne']
  have hcongr :
      ∑ p ∈ n.primeFactors.filter (fun p => B < p), (p ^ n.factorization p).factorization q
      = ∑ p ∈ n.primeFactors.filter (fun p => B < p), if p = q then n.factorization p else 0 :=
    Finset.sum_congr rfl fun p hp => by
      rw [(Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).factorization_pow,
        Finsupp.single_apply]
  rw [hcongr, Finset.sum_ite_eq']
  by_cases hBq : B < q
  · rw [if_pos hBq]
    by_cases hq : q ∈ n.primeFactors
    · rw [if_pos (Finset.mem_filter.mpr ⟨hq, hBq⟩)]
    · rw [if_neg fun h => hq (Finset.mem_filter.mp h).1]
      exact (Finsupp.notMem_support_iff.mp hq).symm
  · rw [if_neg hBq, if_neg fun h => hBq (Finset.mem_filter.mp h).2]

theorem prime_gt_of_dvd_roughPart {B n p : ℕ} (hp : p.Prime) (hdvd : p ∣ roughPart B n) :
    B < p := by
  have hpos := hp.factorization_pos_of_dvd (roughPart_ne_zero B n) hdvd
  rw [factorization_roughPart] at hpos; split_ifs at hpos with h <;> [exact h; omega]

theorem smooth_div_roughPart_of_ne_zero {B n : ℕ} (hn : n ≠ 0) :
    (n / roughPart B n) * roughPart B n = n ∧
      ∀ p : ℕ, p.Prime → p ∣ n / roughPart B n → p ≤ B := by
  have hmul := Nat.div_mul_cancel (roughPart_dvd B n)
  refine ⟨hmul, fun p hp hdvd => ?_⟩
  have hs0 : n / roughPart B n ≠ 0 := fun h0 => hn (by rw [← hmul, h0, zero_mul])
  have hfac := congr_arg (· p) (Nat.factorization_mul hs0 (roughPart_ne_zero B n))
  rw [hmul, Finsupp.add_apply, factorization_roughPart] at hfac
  have hpos := hp.factorization_pos_of_dvd hs0 hdvd
  by_contra hgt; rw [if_pos (by omega : B < p)] at hfac; omega

theorem roughPart_mul (B : ℕ) {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    roughPart B (a * b) = roughPart B a * roughPart B b := by
  refine Nat.eq_of_factorization_eq (roughPart_ne_zero B _)
    (mul_ne_zero (roughPart_ne_zero B a) (roughPart_ne_zero B b)) fun q => ?_
  simp only [Nat.factorization_mul (roughPart_ne_zero B a) (roughPart_ne_zero B b),
    Finsupp.add_apply, factorization_roughPart, Nat.factorization_mul ha hb]
  split_ifs <;> rfl

theorem roughPart_prod {ι : Type*} {s : Finset ι} {f : ι → ℕ} (B : ℕ)
    (hf : ∀ i ∈ s, f i ≠ 0) :
    roughPart B (∏ i ∈ s, f i) = ∏ i ∈ s, roughPart B (f i) := by
  refine Nat.eq_of_factorization_eq (roughPart_ne_zero B _)
    (Finset.prod_ne_zero_iff.mpr fun i _ => roughPart_ne_zero B (f i)) fun q => ?_
  rw [factorization_roughPart, Nat.factorization_prod_apply hf,
    Nat.factorization_prod_apply fun i _ => roughPart_ne_zero B (f i)]
  simp_rw [factorization_roughPart]; split_ifs <;> [rfl; exact Finset.sum_const_zero.symm]

theorem roughPart_eq_one_of_le_smooth {B n : ℕ}
    (h : ∀ p : ℕ, p.Prime → p ∣ n → p ≤ B) : roughPart B n = 1 := by
  refine Nat.eq_of_factorization_eq (roughPart_ne_zero B n) one_ne_zero fun q => ?_
  rw [factorization_roughPart, Nat.factorization_one, Finsupp.zero_apply]
  split_ifs with hBq <;> [skip; rfl]
  by_cases hq : q.Prime
  · exact if hdvd : q ∣ n then absurd (h q hq hdvd) (by omega)
      else Nat.factorization_eq_zero_of_not_dvd hdvd
  · exact Nat.factorization_eq_zero_of_not_prime n hq

theorem roughPart_factorial_eq_one {B m : ℕ} (hm : m ≤ B) : roughPart B m.factorial = 1 :=
  roughPart_eq_one_of_le_smooth fun _ hp hdvd => (hp.dvd_factorial.mp hdvd).trans hm

theorem roughPart_eq_self_of_gt_rough {B r : ℕ} (hr0 : r ≠ 0)
    (hr : ∀ p : ℕ, p.Prime → p ∣ r → B < p) : roughPart B r = r := by
  refine Nat.eq_of_factorization_eq (roughPart_ne_zero B r) hr0 fun q => ?_
  rw [factorization_roughPart]; split_ifs with hBq
  · rfl
  · by_cases hq : q.Prime
    · exact if hdvd : q ∣ r then absurd (hr q hq hdvd) hBq
        else (Nat.factorization_eq_zero_of_not_dvd hdvd).symm
    · exact (Nat.factorization_eq_zero_of_not_prime r hq).symm

theorem roughPart_coprime_of_sub_lt {n m B i₁ i₂ : ℕ}
    (hmB : m ≤ B) (hmn : m ≤ n) (hi₁ : i₁ < m) (hi₂ : i₂ < m) (hne : i₁ ≠ i₂) :
    (roughPart B (n - i₁)).Coprime (roughPart B (n - i₂)) := by
  wlog hlt : i₁ < i₂ generalizing i₁ i₂
  · exact (this hi₂ hi₁ hne.symm (by omega)).symm
  by_contra hnc
  set d := Nat.gcd (roughPart B (n - i₁)) (roughPart B (n - i₂))
  have hp : d.minFac.Prime := Nat.minFac_prime hnc
  have hp_r1 := dvd_trans (Nat.minFac_dvd d) (Nat.gcd_dvd_left _ _)
  have hp_r2 := dvd_trans (Nat.minFac_dvd d) (Nat.gcd_dvd_right _ _)
  have hBp := prime_gt_of_dvd_roughPart hp hp_r1
  have hsub : (n - i₁) - (n - i₂) = i₂ - i₁ := by omega
  have hpd : d.minFac ∣ i₂ - i₁ := hsub ▸ Nat.dvd_sub
    (dvd_trans hp_r1 (roughPart_dvd B _)) (dvd_trans hp_r2 (roughPart_dvd B _))
  have := Nat.le_of_dvd (by omega) hpd; omega

private lemma gcd_prod_of_pairwise_coprime {ι : Type*} (s : Finset ι)
    (c : ι → ℕ) (x : ℕ) (hc : ∀ j₁ ∈ s, ∀ j₂ ∈ s, j₁ ≠ j₂ → (c j₁).Coprime (c j₂)) :
    ∏ j ∈ s, Nat.gcd x (c j) = Nat.gcd x (∏ j ∈ s, c j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    have hcop : (c j).Coprime (∏ j' ∈ s, c j') := Nat.Coprime.prod_right fun j' hj' =>
      hc j (Finset.mem_insert_self j s) j' (Finset.mem_insert_of_mem hj')
        (by rintro rfl; exact hj hj')
    rw [Finset.prod_insert hj, Finset.prod_insert hj, hcop.gcd_mul x,
      ih fun j₁ hj₁ j₂ hj₂ =>
        hc j₁ (Finset.mem_insert_of_mem hj₁) j₂ (Finset.mem_insert_of_mem hj₂)]

/-- Abstract coprime-array decomposition of two equal products of pairwise coprime sequences. -/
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
  refine ⟨fun i hi => ?_, fun j hj => ?_, fun i₁ hi₁ j₁ hj₁ i₂ hi₂ j₂ hj₂ hne => ?_⟩
  · rw [gcd_prod_of_pairwise_coprime _ c (r i) hc, ← hprod]
    exact Nat.gcd_eq_left (Finset.dvd_prod_of_mem r hi)
  · simp_rw [Nat.gcd_comm _ (c j)]
    rw [gcd_prod_of_pairwise_coprime _ r (c j) hr, hprod]
    exact Nat.gcd_eq_left (Finset.dvd_prod_of_mem c hj)
  · by_cases hi : i₁ = i₂
    · exact ((hc j₁ hj₁ j₂ hj₂ fun h => hne (Prod.ext hi h)).coprime_dvd_left
        (Nat.gcd_dvd_right _ _)).coprime_dvd_right (Nat.gcd_dvd_right _ _)
    · exact ((hr i₁ hi₁ i₂ hi₂ hi).coprime_dvd_left
        (Nat.gcd_dvd_left _ _)).coprime_dvd_right (Nat.gcd_dvd_left _ _)

theorem roughPart_prod_eq_of_choose_eq {n m n' m' B : ℕ}
    (h : n.choose m = n'.choose m')
    (hmB : m ≤ B) (hm'B : m' ≤ B) (hmn : m ≤ n) (hm'n' : m' ≤ n') :
    ∏ i ∈ Finset.range m, roughPart B (n - i) =
      ∏ j ∈ Finset.range m', roughPart B (n' - j) := by
  have key : ∀ a b, b ≤ B → b ≤ a →
      ∏ i ∈ Finset.range b, roughPart B (a - i) = roughPart B (a.choose b) := fun a b hbB hba => by
    rw [← roughPart_prod B fun i hi => by rw [Finset.mem_range] at hi; omega,
      ← Nat.descFactorial_eq_prod_range, Nat.descFactorial_eq_factorial_mul_choose,
      roughPart_mul B (Nat.factorial_ne_zero b) (Nat.choose_pos hba).ne',
      roughPart_factorial_eq_one hbB, one_mul]
  rw [key n m hmB hmn, key n' m' hm'B hm'n', h]

/-- H3 Coprime-Array Reformulation for `C(n, m) = C(n', m')` (`m ≤ m'`, `m ≤ n`, `m' ≤ n'`). -/
theorem coprime_array_of_choose_eq {n m n' m' : ℕ}
    (h : n.choose m = n'.choose m')
    (hmm' : m ≤ m') (hmn : m ≤ n) (hm'n' : m' ≤ n') :
    let a : ℕ → ℕ → ℕ := fun i j => Nat.gcd (roughPart m' (n - i)) (roughPart m' (n' - j))
    (∀ i ∈ Finset.range m, ∏ j ∈ Finset.range m', a i j = roughPart m' (n - i)) ∧
    (∀ j ∈ Finset.range m', ∏ i ∈ Finset.range m, a i j = roughPart m' (n' - j)) ∧
    (∀ i₁ ∈ Finset.range m, ∀ j₁ ∈ Finset.range m',
      ∀ i₂ ∈ Finset.range m, ∀ j₂ ∈ Finset.range m',
      (i₁, j₁) ≠ (i₂, j₂) → (a i₁ j₁).Coprime (a i₂ j₂)) :=
  coprime_array_of_prod_eq (roughPart_prod_eq_of_choose_eq h hmm' le_rfl hmn hm'n')
    (fun _ hi₁ _ hi₂ => roughPart_coprime_of_sub_lt hmm' hmn
      (Finset.mem_range.mp hi₁) (Finset.mem_range.mp hi₂))
    (fun _ hj₁ _ hj₂ => roughPart_coprime_of_sub_lt le_rfl hm'n'
      (Finset.mem_range.mp hj₁) (Finset.mem_range.mp hj₂))

private lemma roughPart_eq_of_split {B n s r : ℕ} (hn : n = s * r) (hs0 : 0 < s) (hr0 : 0 < r)
    (hs : ∀ p ∈ Finset.range (s + 1), p.Prime → p ∣ s → p ≤ B)
    (hr : ∀ p ∈ Finset.range (B + 1), p.Prime → ¬ p ∣ r) : roughPart B n = r := by
  rw [hn, roughPart_mul B hs0.ne' hr0.ne',
    roughPart_eq_one_of_le_smooth fun p hp hd =>
      hs p (Finset.mem_range.mpr (by have := Nat.le_of_dvd hs0 hd; omega)) hp hd,
    roughPart_eq_self_of_gt_rough hr0.ne' fun p hp hd => by
      by_contra hle; exact hr p (Finset.mem_range.mpr (by omega)) hp hd, one_mul]

theorem coprime_array_example_120 :
    Nat.choose 16 2 = 120 ∧ Nat.choose 10 3 = 120 ∧
    roughPart 3 16 = 1 ∧ roughPart 3 15 = 5 ∧
    roughPart 3 10 = 5 ∧ roughPart 3 9 = 1 ∧ roughPart 3 8 = 1 ∧
    Nat.gcd (roughPart 3 15) (roughPart 3 10) = 5 := by
  have h15 : roughPart 3 15 = 5 :=
    roughPart_eq_of_split (s := 3) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h10 : roughPart 3 10 = 5 :=
    roughPart_eq_of_split (s := 2) (by decide) (by decide) (by decide) (by decide) (by decide)
  refine ⟨by rw [Nat.choose_eq_descFactorial_div_factorial]; decide,
    by rw [Nat.choose_eq_descFactorial_div_factorial]; decide,
    roughPart_eq_of_split (s := 16) (by decide) (by decide) (by decide) (by decide) (by decide),
    h15, h10,
    roughPart_eq_of_split (s := 9) (by decide) (by decide) (by decide) (by decide) (by decide),
    roughPart_eq_of_split (s := 8) (by decide) (by decide) (by decide) (by decide) (by decide),
    by rw [h15, h10]; decide⟩

theorem coprime_array_example_3003 :
    Nat.choose 78 2 = 3003 ∧ Nat.choose 15 5 = 3003 ∧
    roughPart 5 78 = 13 ∧ roughPart 5 77 = 77 ∧
    roughPart 5 14 = 7 ∧ roughPart 5 13 = 13 ∧ roughPart 5 11 = 11 ∧
    Nat.gcd (roughPart 5 78) (roughPart 5 13) = 13 ∧
    Nat.gcd (roughPart 5 77) (roughPart 5 14) = 7 ∧
    Nat.gcd (roughPart 5 77) (roughPart 5 11) = 11 := by
  have h78 : roughPart 5 78 = 13 :=
    roughPart_eq_of_split (s := 6) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h77 : roughPart 5 77 = 77 :=
    roughPart_eq_of_split (s := 1) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h14 : roughPart 5 14 = 7 :=
    roughPart_eq_of_split (s := 2) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h13 : roughPart 5 13 = 13 :=
    roughPart_eq_of_split (s := 1) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h11 : roughPart 5 11 = 11 :=
    roughPart_eq_of_split (s := 1) (by decide) (by decide) (by decide) (by decide) (by decide)
  refine ⟨by rw [Nat.choose_eq_descFactorial_div_factorial]; decide,
    by rw [Nat.choose_eq_descFactorial_div_factorial]; decide,
    h78, h77, h14, h13, h11, by rw [h78, h13]; decide, by rw [h77, h14]; decide,
    by rw [h77, h11]; decide⟩

end SingmastersConjecture
