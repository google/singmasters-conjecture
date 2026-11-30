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

public import SingmastersConjecture.Equidistribution.OscillatoryIntegral
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Kusmin–Landau Lemma, Van der Corput Second-Derivative Test, and Weyl `k = 5` Bound

This module proves Iwaniec–Kowalski Theorem 8.4 for `k = 5` directly from Mathlib:
1. The **Kusmin–Landau lemma** (`k = 1`), via Landau's cotangent summation-by-parts identity.
2. The **van der Corput second-derivative test** (`k = 2`), by splitting into intervals where
   first differences cross integers.
3. The **Weyl–van der Corput A-process** (iterated 3 times) lifting `k = 2` to `k = 5`.
-/

@[expose] public section

open Real Finset Complex
open scoped BigOperators

namespace SingmastersConjecture.Equidistribution

/-! ## Elementary Trigonometric and Telescoping Helpers -/

lemma sin_pi_mul_ge_two_mul {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    2 * x ≤ Real.sin (Real.pi * x) := by
  have h := Real.mul_le_sin (x := Real.pi * x) (by positivity) (by nlinarith [Real.pi_pos])
  calc 2 * x = 2 / Real.pi * (Real.pi * x) := by field_simp [Real.pi_pos.ne']
    _ ≤ Real.sin (Real.pi * x) := h

lemma sin_pi_mul_ge_of_mem_Icc {θ x : ℝ} (hθ0 : 0 < θ) (_hθ1 : θ ≤ 1 / 2)
    (hx1 : θ ≤ x) (hx2 : x ≤ 1 - θ) :
    2 * θ ≤ Real.sin (Real.pi * x) := by
  rcases le_or_gt x (1 / 2) with hhalf | hhalf
  · calc 2 * θ ≤ 2 * x := by linarith
      _ ≤ Real.sin (Real.pi * x) := sin_pi_mul_ge_two_mul (by linarith) hhalf
  · have hsym : Real.sin (Real.pi * x) = Real.sin (Real.pi * (1 - x)) := by
      have : Real.pi * (1 - x) = Real.pi - Real.pi * x := by ring
      rw [this, Real.sin_pi_sub]
    rw [hsym]
    calc 2 * θ ≤ 2 * (1 - x) := by linarith
      _ ≤ Real.sin (Real.pi * (1 - x)) := sin_pi_mul_ge_two_mul (by linarith) (by linarith)

lemma cot_antitoneOn_Ioo {u v : ℝ} (hu0 : 0 < u) (huv : u ≤ v) (hv : v < Real.pi) :
    Real.cos v / Real.sin v ≤ Real.cos u / Real.sin u := by
  have hsu : 0 < Real.sin u := Real.sin_pos_of_pos_of_lt_pi hu0 (lt_of_le_of_lt huv hv)
  have hsv : 0 < Real.sin v := Real.sin_pos_of_pos_of_lt_pi (lt_of_lt_of_le hu0 huv) hv
  rw [div_le_div_iff₀ hsv hsu]
  have hsub : 0 ≤ Real.sin (v - u) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.mpr huv) (by linarith)
  rw [Real.sin_sub] at hsub
  linarith

lemma sum_abs_sub_eq_of_mono {a : ℕ → ℝ} {M N : ℕ} (hMN : M ≤ N)
    (hmono : ∀ n ∈ Finset.Ico M N, a n ≤ a (n + 1)) :
    ∑ n ∈ Finset.Ico M N, |a (n + 1) - a n| = a N - a M := by
  induction N with
  | zero =>
    have hM0 : M = 0 := by omega
    subst hM0; simp
  | succ N ih =>
    rcases eq_or_lt_of_le hMN with rfl | hlt
    · simp
    · have hMN' : M ≤ N := by omega
      rw [Finset.sum_Ico_succ_top hMN', ih hMN' (fun n hn => hmono n (by
        rw [Finset.mem_Ico] at hn ⊢; omega))]
      have hstep : a N ≤ a (N + 1) := hmono N (by rw [Finset.mem_Ico]; omega)
      rw [abs_of_nonneg (sub_nonneg.mpr hstep)]
      ring

lemma sum_abs_sub_eq_of_anti {a : ℕ → ℝ} {M N : ℕ} (hMN : M ≤ N)
    (hanti : ∀ n ∈ Finset.Ico M N, a (n + 1) ≤ a n) :
    ∑ n ∈ Finset.Ico M N, |a (n + 1) - a n| = a M - a N := by
  have h := sum_abs_sub_eq_of_mono (a := fun n => -a n) hMN
    (fun n hn => neg_le_neg (hanti n hn))
  have hcongr : ∑ n ∈ Finset.Ico M N, |-a (n + 1) - -a n| =
      ∑ n ∈ Finset.Ico M N, |a (n + 1) - a n| := by
    refine Finset.sum_congr rfl (fun n _ => ?_)
    rw [show -a (n + 1) - -a n = -(a (n + 1) - a n) by ring, abs_neg]
  rw [hcongr] at h
  linarith

lemma sum_rpow_neg_half_le (H : ℕ) :
    ∑ h ∈ Finset.Ico 1 H, ((h : ℝ) ^ (-(1 : ℝ) / 2)) ≤ 2 * Real.sqrt H := by
  have hstep : ∀ h : ℕ, 1 ≤ h →
      ((h : ℝ) ^ (-(1 : ℝ) / 2)) ≤ 2 * (Real.sqrt h - Real.sqrt (h - 1 : ℕ)) := by
    intro h hh
    have hh_pos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast (by omega : 0 < h)
    have hsqrt_pos : 0 < Real.sqrt (h : ℝ) := Real.sqrt_pos.mpr hh_pos
    have hcast : ((h - 1 : ℕ) : ℝ) = (h : ℝ) - 1 := by rw [Nat.cast_sub hh, Nat.cast_one]
    have hle : Real.sqrt ((h - 1 : ℕ) : ℝ) ≤ Real.sqrt (h : ℝ) :=
      Real.sqrt_le_sqrt (by exact_mod_cast Nat.sub_le h 1)
    have hsum_pos : 0 < Real.sqrt (h : ℝ) + Real.sqrt ((h - 1 : ℕ) : ℝ) := by positivity
    have hdiff : (Real.sqrt (h : ℝ) - Real.sqrt ((h - 1 : ℕ) : ℝ)) *
        (Real.sqrt (h : ℝ) + Real.sqrt ((h - 1 : ℕ) : ℝ)) = 1 := by
      have h1 : Real.sqrt (h : ℝ) ^ 2 = (h : ℝ) := Real.sq_sqrt hh_pos.le
      have h2 : Real.sqrt ((h - 1 : ℕ) : ℝ) ^ 2 = (h : ℝ) - 1 := by
        rw [Real.sq_sqrt (Nat.cast_nonneg _), hcast]
      nlinarith
    have hrpow : (h : ℝ) ^ (-(1 : ℝ) / 2) = (Real.sqrt (h : ℝ))⁻¹ := by
      rw [show (-(1 : ℝ) / 2) = -(1 / 2 : ℝ) by ring, Real.rpow_neg hh_pos.le,
        ← Real.sqrt_eq_rpow]
    rw [hrpow, inv_le_iff_one_le_mul₀' hsqrt_pos]
    have hmul :
        (Real.sqrt (h : ℝ) - Real.sqrt ((h - 1 : ℕ) : ℝ)) * (2 * Real.sqrt (h : ℝ)) ≥ 1 := by
      calc (Real.sqrt (h : ℝ) - Real.sqrt ((h - 1 : ℕ) : ℝ)) * (2 * Real.sqrt (h : ℝ))
          ≥ (Real.sqrt (h : ℝ) - Real.sqrt ((h - 1 : ℕ) : ℝ)) *
              (Real.sqrt (h : ℝ) + Real.sqrt ((h - 1 : ℕ) : ℝ)) := by
            have hnonneg : 0 ≤ Real.sqrt (h : ℝ) - Real.sqrt ((h - 1 : ℕ) : ℝ) := sub_nonneg.mpr hle
            nlinarith
        _ = 1 := hdiff
    linarith
  rcases Nat.eq_zero_or_pos H with rfl | hH
  · simp
  · calc ∑ h ∈ Finset.Ico 1 H, ((h : ℝ) ^ (-(1 : ℝ) / 2))
        ≤ ∑ h ∈ Finset.Ico 1 H, 2 * (Real.sqrt h - Real.sqrt (h - 1 : ℕ)) :=
          Finset.sum_le_sum (fun h hh => hstep h (Finset.mem_Ico.mp hh).1)
      _ = 2 * ∑ h ∈ Finset.Ico 1 H, (Real.sqrt h - Real.sqrt (h - 1 : ℕ)) := by
          rw [← Finset.mul_sum]
      _ = 2 * Real.sqrt (H - 1 : ℕ) := by
          congr 1
          clear hstep
          induction H with
          | zero => omega
          | succ m ih =>
            rcases Nat.eq_zero_or_pos m with rfl | hm
            · simp
            · rw [Finset.sum_Ico_succ_top hm, ih hm]
              simp only [Nat.add_sub_cancel]
              ring
      _ ≤ 2 * Real.sqrt H := by
          gcongr
          exact_mod_cast Nat.sub_le H 1

/-! ## Part 1: Kusmin–Landau Lemma (`k = 1`) -/

private lemma cot_weight_mul_eChar_sub_one {t : ℝ} (hsin : Real.sin (Real.pi * t) ≠ 0) :
    ((-1 / 2 : ℂ) - (Complex.I / 2) *
        ((Real.cos (Real.pi * t) / Real.sin (Real.pi * t) : ℝ) : ℂ)) *
      (eChar t - 1) = 1 := by
  set u : ℝ := Real.pi * t
  set s : ℂ := ((Real.sin u : ℝ) : ℂ)
  set c : ℂ := ((Real.cos u : ℝ) : ℂ)
  have he : eChar t = ((Real.cos (2 * u) : ℝ) : ℂ) + ((Real.sin (2 * u) : ℝ) : ℂ) * Complex.I := by
    unfold eChar
    have harg : (2 * Real.pi * Complex.I * (t : ℂ)) = ((2 * u : ℝ) : ℂ) * Complex.I := by
      simp only [u]; push_cast; ring
    rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have hcos2 : ((Real.cos (2 * u) : ℝ) : ℂ) = 2 * c ^ 2 - 1 := by
    rw [Real.cos_two_mul]; simp only [c]; push_cast; ring
  have hsin2 : ((Real.sin (2 * u) : ℝ) : ℂ) = 2 * s * c := by
    rw [Real.sin_two_mul]; simp only [s, c]; push_cast; ring
  have hcot : ((Real.cos u / Real.sin u : ℝ) : ℂ) = c / s := by
    rw [Complex.ofReal_div]
  have hs_ne : s ≠ 0 := Complex.ofReal_ne_zero.mpr hsin
  have hsc : s ^ 2 + c ^ 2 = 1 := by
    simp only [s, c]
    exact_mod_cast (Real.sin_sq_add_cos_sq u)
  rw [he, hcos2, hsin2, hcot]
  field_simp [hs_ne]
  calc (-s - Complex.I * c) * (2 * c ^ 2 - 1 + 2 * Complex.I * c * s - 1)
      = (-s - Complex.I * c) * (2 * c ^ 2 - 2 * (s ^ 2 + c ^ 2) + 2 * s * c * Complex.I) := by
          rw [hsc]; ring
    _ = 2 * s * (s ^ 2 + c ^ 2) := by ring_nf; simp [Complex.I_sq]
    _ = 2 * s := by rw [hsc, mul_one]

private lemma norm_cot_weight {t : ℝ} (hsin : 0 < Real.sin (Real.pi * t)) :
    ‖(-1 / 2 : ℂ) - (Complex.I / 2) *
        ((Real.cos (Real.pi * t) / Real.sin (Real.pi * t) : ℝ) : ℂ)‖ =
      1 / (2 * Real.sin (Real.pi * t)) := by
  set u : ℝ := Real.pi * t
  set r : ℝ := Real.cos u / Real.sin u
  set z : ℂ := (-1 / 2 : ℂ) - (Complex.I / 2) * (r : ℂ)
  have hre : z.re = -1 / 2 := by
    simp [z]
  have him : z.im = -r / 2 := by
    simp [z]; ring
  have hsq : ‖z‖ ^ 2 = (1 / (2 * Real.sin u)) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, hre, him]
    have hsc : Real.sin u ^ 2 + Real.cos u ^ 2 = 1 := Real.sin_sq_add_cos_sq u
    simp only [r]
    field_simp [hsin.ne']
    nlinarith
  have hpos : 0 ≤ 1 / (2 * Real.sin u) := by positivity
  nlinarith [norm_nonneg z]

private lemma sum_by_parts_diff {M N : ℕ} (hMN : M < N) (d v : ℕ → ℂ) :
    ∑ n ∈ Finset.Ico M N, d n * (v (n + 1) - v n) =
      d (N - 1) * v N - d M * v M -
        ∑ n ∈ Finset.Ico M (N - 1), (d (n + 1) - d n) * v (n + 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, N = M + k + 1 := ⟨N - M - 1, by omega⟩
  induction k with
  | zero =>
    simp only [Nat.add_zero, Nat.add_sub_cancel, Finset.Ico_self, Finset.sum_empty, sub_zero,
      Nat.Ico_succ_singleton, Finset.sum_singleton]
    ring
  | succ k ih =>
    have h1 : M + (k + 1) + 1 = (M + k + 1) + 1 := by omega
    have h2 : M + (k + 1) + 1 - 1 = M + k + 1 := by omega
    have h3 : M + k + 1 - 1 = M + k := by omega
    have hle1 : M ≤ M + k + 1 := by omega
    have hle2 : M ≤ M + k := by omega
    rw [h2, h1, Finset.sum_Ico_succ_top hle1, ih (by omega), h3, Finset.sum_Ico_succ_top hle2]
    ring

/-- **Kusmin–Landau Lemma**: if `x(n+1) - x(n)` is monotone and lies in `[θ, 1 - θ]`
for all `n ∈ [M, N - 1]` with `0 < θ ≤ 1 / 2`, then
`‖∑ n ∈ Finset.Icc M N, eChar (x n)‖ ≤ 2 / θ`. -/
theorem kusmin_landau {M N : ℕ} {θ : ℝ} {x : ℕ → ℝ}
    (hMN : M ≤ N) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1 / 2)
    (hrange : ∀ n ∈ Finset.Ico M N, θ ≤ x (n + 1) - x n ∧ x (n + 1) - x n ≤ 1 - θ)
    (hmono : (∀ n ∈ Finset.Ico M (N - 1), x (n + 1) - x n ≤ x (n + 2) - x (n + 1)) ∨
             (∀ n ∈ Finset.Ico M (N - 1), x (n + 2) - x (n + 1) ≤ x (n + 1) - x n)) :
    ‖∑ n ∈ Finset.Icc M N, eChar (x n)‖ ≤ 2 / θ := by
  rcases eq_or_lt_of_le hMN with rfl | hlt
  · simp only [Finset.Icc_self, Finset.sum_singleton, norm_eChar]
    rw [le_div_iff₀ hθ0]
    linarith
  set Δ : ℕ → ℝ := fun n => x (n + 1) - x n
  set c : ℕ → ℝ := fun n => Real.cos (Real.pi * Δ n) / Real.sin (Real.pi * Δ n)
  set d : ℕ → ℂ := fun n => (-1 / 2 : ℂ) - (Complex.I / 2) * ((c n : ℝ) : ℂ)
  have hsin_ge : ∀ n ∈ Finset.Ico M N, 2 * θ ≤ Real.sin (Real.pi * Δ n) :=
    fun n hn => sin_pi_mul_ge_of_mem_Icc hθ0 hθ1 (hrange n hn).1 (hrange n hn).2
  have hsin_pos : ∀ n ∈ Finset.Ico M N, 0 < Real.sin (Real.pi * Δ n) :=
    fun n hn => lt_of_lt_of_le (by positivity) (hsin_ge n hn)
  have hd_norm : ∀ n ∈ Finset.Ico M N, ‖d n‖ ≤ 1 / (4 * θ) := by
    intro n hn
    rw [norm_cot_weight (hsin_pos n hn)]
    have h2 : 4 * θ ≤ 2 * Real.sin (Real.pi * Δ n) := by linarith [hsin_ge n hn]
    exact one_div_le_one_div_of_le (by positivity) h2
  have hc_abs : ∀ n ∈ Finset.Ico M N, |c n| ≤ 1 / (2 * θ) := by
    intro n hn
    simp only [c, abs_div, abs_of_pos (hsin_pos n hn)]
    calc |Real.cos (Real.pi * Δ n)| / Real.sin (Real.pi * Δ n)
        ≤ 1 / Real.sin (Real.pi * Δ n) :=
          div_le_div_of_nonneg_right (Real.abs_cos_le_one _) (hsin_pos n hn).le
      _ ≤ 1 / (2 * θ) := one_div_le_one_div_of_le (by positivity) (hsin_ge n hn)
  -- Express `∑_{n ∈ Ico M N} eChar (x n)` via `d n * (eChar (x (n+1)) - eChar (x n))`.
  have hterm_eq : ∀ n ∈ Finset.Ico M N,
      eChar (x n) = d n * (eChar (x (n + 1)) - eChar (x n)) := by
    intro n hn
    have hdiff : eChar (x (n + 1)) - eChar (x n) = eChar (x n) * (eChar (Δ n) - 1) := by
      have : x (n + 1) = x n + Δ n := by simp [Δ]
      rw [this, eChar_add]
      ring
    rw [hdiff, ← mul_assoc, mul_comm (d n) (eChar (x n)), mul_assoc,
      cot_weight_mul_eChar_sub_one (hsin_pos n hn).ne', mul_one]
  have hsum_Ico : ∑ n ∈ Finset.Ico M N, eChar (x n) =
      d (N - 1) * eChar (x N) - d M * eChar (x M) -
        ∑ n ∈ Finset.Ico M (N - 1), (d (n + 1) - d n) * eChar (x (n + 1)) := by
    rw [Finset.sum_congr rfl hterm_eq]
    exact sum_by_parts_diff hlt d (fun n => eChar (x n))
  -- Bound the telescoping sum `∑ ‖d (n+1) - d n‖`.
  have hdiff_norm : ∀ n : ℕ, ‖d (n + 1) - d n‖ = |c (n + 1) - c n| / 2 := by
    intro n
    have hsub : d (n + 1) - d n = -(Complex.I / 2) * (((c (n + 1) - c n : ℝ) : ℂ)) := by
      simp only [d]; push_cast; ring
    rw [hsub, norm_mul, norm_neg, norm_div, Complex.norm_I, Complex.norm_ofNat,
      Complex.norm_real, Real.norm_eq_abs]
    ring
  have hM_le : M ≤ N - 1 := by omega
  have htele : ∑ n ∈ Finset.Ico M (N - 1), |c (n + 1) - c n| ≤ 1 / θ := by
    have hmem : ∀ n ∈ Finset.Ico M (N - 1), n ∈ Finset.Ico M N ∧ n + 1 ∈ Finset.Ico M N := by
      intro n hn
      simp only [Finset.mem_Ico] at hn ⊢
      exact ⟨⟨hn.1, by omega⟩, ⟨by omega, by omega⟩⟩
    have hM_in : M ∈ Finset.Ico M N := Finset.mem_Ico.mpr ⟨le_rfl, hlt⟩
    have hN1_in : N - 1 ∈ Finset.Ico M N := Finset.mem_Ico.mpr ⟨hM_le, by omega⟩
    have hhalf_sum : 1 / (2 * θ) + 1 / (2 * θ) = 1 / θ := by ring
    rcases hmono with hinc | hdec
    · have hc_anti : ∀ n ∈ Finset.Ico M (N - 1), c (n + 1) ≤ c n := by
        intro n hn
        have ⟨hn1, hn2⟩ := hmem n hn
        have h1 := hrange n hn1
        have h2 := hrange (n + 1) hn2
        exact cot_antitoneOn_Ioo (by nlinarith [Real.pi_pos])
          (mul_le_mul_of_nonneg_left (hinc n hn) Real.pi_pos.le)
          (by nlinarith [Real.pi_pos])
      rw [sum_abs_sub_eq_of_anti hM_le hc_anti]
      have h1 := abs_le.mp (hc_abs M hM_in)
      have h2 := abs_le.mp (hc_abs (N - 1) hN1_in)
      linarith
    · have hc_mono : ∀ n ∈ Finset.Ico M (N - 1), c n ≤ c (n + 1) := by
        intro n hn
        have ⟨hn1, hn2⟩ := hmem n hn
        have h1 := hrange n hn1
        have h2 := hrange (n + 1) hn2
        exact cot_antitoneOn_Ioo (by nlinarith [Real.pi_pos])
          (mul_le_mul_of_nonneg_left (hdec n hn) Real.pi_pos.le)
          (by nlinarith [Real.pi_pos])
      rw [sum_abs_sub_eq_of_mono hM_le hc_mono]
      have h1 := abs_le.mp (hc_abs M hM_in)
      have h2 := abs_le.mp (hc_abs (N - 1) hN1_in)
      linarith
  -- Combine all bounds.
  have hIcc_split : ∑ n ∈ Finset.Icc M N, eChar (x n) =
      (∑ n ∈ Finset.Ico M N, eChar (x n)) + eChar (x N) := by
    have hIcc : Finset.Icc M N = insert N (Finset.Ico M N) := by
      ext n; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]; omega
    rw [hIcc, Finset.sum_insert (by simp), add_comm]
  have hM_in : M ∈ Finset.Ico M N := Finset.mem_Ico.mpr ⟨le_rfl, hlt⟩
  have hN1_in : N - 1 ∈ Finset.Ico M N := Finset.mem_Ico.mpr ⟨hM_le, by omega⟩
  have hbound_Ico : ‖∑ n ∈ Finset.Ico M N, eChar (x n)‖ ≤ 1 / θ := by
    rw [hsum_Ico]
    have h1 : ‖d (N - 1) * eChar (x N)‖ ≤ 1 / (4 * θ) := by
      rw [norm_mul, norm_eChar, mul_one]; exact hd_norm (N - 1) hN1_in
    have h2 : ‖d M * eChar (x M)‖ ≤ 1 / (4 * θ) := by
      rw [norm_mul, norm_eChar, mul_one]; exact hd_norm M hM_in
    have h3 :
        ‖∑ n ∈ Finset.Ico M (N - 1), (d (n + 1) - d n) * eChar (x (n + 1))‖ ≤ 1 / (2 * θ) := by
      calc ‖∑ n ∈ Finset.Ico M (N - 1), (d (n + 1) - d n) * eChar (x (n + 1))‖
          ≤ ∑ n ∈ Finset.Ico M (N - 1), ‖(d (n + 1) - d n) * eChar (x (n + 1))‖ :=
            norm_sum_le _ _
        _ = ∑ n ∈ Finset.Ico M (N - 1), |c (n + 1) - c n| / 2 := by
            refine Finset.sum_congr rfl (fun n _ => ?_)
            rw [norm_mul, norm_eChar, mul_one, hdiff_norm]
        _ = (∑ n ∈ Finset.Ico M (N - 1), |c (n + 1) - c n|) / 2 := by
            rw [Finset.sum_div]
        _ ≤ (1 / θ) / 2 := by gcongr
        _ = 1 / (2 * θ) := by ring
    calc ‖d (N - 1) * eChar (x N) - d M * eChar (x M) -
            ∑ n ∈ Finset.Ico M (N - 1), (d (n + 1) - d n) * eChar (x (n + 1))‖
        ≤ ‖d (N - 1) * eChar (x N) - d M * eChar (x M)‖ +
            ‖∑ n ∈ Finset.Ico M (N - 1), (d (n + 1) - d n) * eChar (x (n + 1))‖ :=
          norm_sub_le _ _
      _ ≤ ‖d (N - 1) * eChar (x N)‖ + ‖d M * eChar (x M)‖ +
            ‖∑ n ∈ Finset.Ico M (N - 1), (d (n + 1) - d n) * eChar (x (n + 1))‖ := by
          gcongr; exact norm_sub_le _ _
      _ ≤ 1 / (4 * θ) + 1 / (4 * θ) + 1 / (2 * θ) := by linarith
      _ = 1 / θ := by ring
  rw [hIcc_split]
  have h1_le : (1 : ℝ) ≤ 1 / θ := by
    rw [le_div_iff₀ hθ0]; linarith
  calc ‖(∑ n ∈ Finset.Ico M N, eChar (x n)) + eChar (x N)‖
      ≤ ‖∑ n ∈ Finset.Ico M N, eChar (x n)‖ + ‖eChar (x N)‖ := norm_add_le _ _
    _ ≤ 1 / θ + 1 := by rw [norm_eChar]; linarith
    _ ≤ 1 / θ + 1 / θ := by linarith
    _ = 2 / θ := by ring

/-- Kusmin–Landau lemma shifted by an integer `k : ℤ`. -/
theorem kusmin_landau_int_shift {M N : ℕ} {θ : ℝ} {k : ℤ} {x : ℕ → ℝ}
    (hMN : M ≤ N) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1 / 2)
    (hrange : ∀ n ∈ Finset.Ico M N,
      (k : ℝ) + θ ≤ x (n + 1) - x n ∧ x (n + 1) - x n ≤ (k : ℝ) + 1 - θ)
    (hmono : (∀ n ∈ Finset.Ico M (N - 1), x (n + 1) - x n ≤ x (n + 2) - x (n + 1)) ∨
             (∀ n ∈ Finset.Ico M (N - 1), x (n + 2) - x (n + 1) ≤ x (n + 1) - x n)) :
    ‖∑ n ∈ Finset.Icc M N, eChar (x n)‖ ≤ 2 / θ := by
  let y : ℕ → ℝ := fun n => x n - (k : ℝ) * (n : ℝ)
  have he : ∀ n : ℕ, eChar (x n) = eChar (y n) := by
    intro n
    have : x n = y n + ((k * (n : ℤ) : ℤ) : ℝ) := by
      simp only [y]; push_cast; ring
    rw [this, eChar_add_int]
  have hcongr : ∑ n ∈ Finset.Icc M N, eChar (x n) = ∑ n ∈ Finset.Icc M N, eChar (y n) :=
    Finset.sum_congr rfl (fun n _ => he n)
  rw [hcongr]
  refine kusmin_landau hMN hθ0 hθ1 ?_ ?_
  · intro n hn
    have hdiff : y (n + 1) - y n = x (n + 1) - x n - (k : ℝ) := by
      simp only [y]; push_cast; ring
    rw [hdiff]
    have h := hrange n hn
    constructor <;> linarith
  · rcases hmono with hinc | hdec
    · left; intro n hn
      have h1 : y (n + 1) - y n = x (n + 1) - x n - (k : ℝ) := by
        simp only [y]; push_cast; ring
      have h2 : y (n + 2) - y (n + 1) = x (n + 2) - x (n + 1) - (k : ℝ) := by
        simp only [y]; push_cast; ring
      linarith [hinc n hn]
    · right; intro n hn
      have h1 : y (n + 1) - y n = x (n + 1) - x n - (k : ℝ) := by
        simp only [y]; push_cast; ring
      have h2 : y (n + 2) - y (n + 1) = x (n + 2) - x (n + 1) - (k : ℝ) := by
        simp only [y]; push_cast; ring
      linarith [hdec n hn]

/-! ## Part 2: Van der Corput Second-Derivative Test (`k = 2`) -/

private lemma second_diff_bounds {M N : ℕ} {lam eta : ℝ} {f f' f'' : ℝ → ℝ}
    (_hMN : M ≤ N)
    (hf : ∀ t ∈ Set.Icc (M : ℝ) (N : ℝ), HasDerivAt f (f' t) t)
    (hf' : ∀ t ∈ Set.Icc (M : ℝ) (N : ℝ), HasDerivAt f' (f'' t) t)
    (hf''_bounds : ∀ t ∈ Set.Icc (M : ℝ) (N : ℝ), lam ≤ f'' t ∧ f'' t ≤ eta * lam)
    {n : ℕ} (hnM : M ≤ n) (hn2 : n + 2 ≤ N) :
    lam ≤ (f (n + 2 : ℕ) - f (n + 1 : ℕ)) - (f (n + 1 : ℕ) - f (n : ℕ)) ∧
    (f (n + 2 : ℕ) - f (n + 1 : ℕ)) - (f (n + 1 : ℕ) - f (n : ℕ)) ≤ eta * lam := by
  let g : ℝ → ℝ := fun t => f (t + 1) - f t
  let g' : ℝ → ℝ := fun t => f' (t + 1) - f' t
  have hsub : ∀ t ∈ Set.Icc (n : ℝ) ((n : ℝ) + 1),
      t ∈ Set.Icc (M : ℝ) (N : ℝ) ∧ t + 1 ∈ Set.Icc (M : ℝ) (N : ℝ) := by
    intro t ht
    have hM : (M : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnM
    have hN : (n : ℝ) + 2 ≤ (N : ℝ) := by exact_mod_cast hn2
    exact ⟨⟨by linarith [ht.1], by linarith [ht.2]⟩, ⟨by linarith [ht.1], by linarith [ht.2]⟩⟩
  have hg_deriv : ∀ t ∈ Set.Icc (n : ℝ) ((n : ℝ) + 1), HasDerivAt g (g' t) t := by
    intro t ht
    have ⟨h1, h2⟩ := hsub t ht
    have hshift : HasDerivAt (fun s => f (s + 1)) (f' (t + 1)) t :=
      ((hf (t + 1) h2).comp t ((hasDerivAt_id t).add_const 1)).congr_deriv (mul_one _)
    exact hshift.sub (hf t h1)
  have hg_cont : ContinuousOn g (Set.Icc (n : ℝ) ((n : ℝ) + 1)) :=
    fun t ht => (hg_deriv t ht).continuousAt.continuousWithinAt
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope g g' (by linarith : (n : ℝ) < (n : ℝ) + 1)
    hg_cont (fun t ht => hg_deriv t (Set.Ioo_subset_Icc_self ht))
  have hslope_eq : g' ξ = (f (n + 2 : ℕ) - f (n + 1 : ℕ)) - (f (n + 1 : ℕ) - f (n : ℕ)) := by
    have hden : ((n : ℝ) + 1) - (n : ℝ) = 1 := by ring
    rw [hden, div_one] at hslope
    simp only [g] at hslope
    rw [show (n : ℝ) + 1 + 1 = (n : ℝ) + 2 by ring] at hslope
    push_cast
    linarith
  -- Now apply MVT to `f'` on `[ξ, ξ + 1]`.
  have hξ_sub : Set.Icc ξ (ξ + 1) ⊆ Set.Icc (M : ℝ) (N : ℝ) := by
    intro t ht
    have ⟨h1, h2⟩ := hsub ξ (Set.Ioo_subset_Icc_self hξ)
    exact ⟨by linarith [h1.1, ht.1], by linarith [h2.2, ht.2]⟩
  have hf'_cont : ContinuousOn f' (Set.Icc ξ (ξ + 1)) :=
    fun t ht => (hf' t (hξ_sub ht)).continuousAt.continuousWithinAt
  obtain ⟨ζ, hζ, hslope2⟩ := exists_hasDerivAt_eq_slope f' f'' (by linarith : ξ < ξ + 1)
    hf'_cont (fun t ht => hf' t (hξ_sub (Set.Ioo_subset_Icc_self ht)))
  have hden2 : ξ + 1 - ξ = 1 := by ring
  rw [hden2, div_one] at hslope2
  have hζ_in : ζ ∈ Set.Icc (M : ℝ) (N : ℝ) := hξ_sub (Set.Ioo_subset_Icc_self hζ)
  have hfinal : f'' ζ = (f (n + 2 : ℕ) - f (n + 1 : ℕ)) - (f (n + 1 : ℕ) - f (n : ℕ)) := by
    simp only [g'] at hslope_eq
    rw [← hslope_eq, ← hslope2]
  rw [← hfinal]
  exact hf''_bounds ζ hζ_in

private lemma vdc_second_deriv_pos {M N : ℕ} {lam eta : ℝ} {f f' f'' : ℝ → ℝ}
    (hMN : M ≤ N) (hlam : 0 < lam) (hlam_le : lam ≤ 1 / 16) (heta : 1 ≤ eta)
    (hf : ∀ t ∈ Set.Icc (M : ℝ) (N : ℝ), HasDerivAt f (f' t) t)
    (hf' : ∀ t ∈ Set.Icc (M : ℝ) (N : ℝ), HasDerivAt f' (f'' t) t)
    (hf''_bounds : ∀ t ∈ Set.Icc (M : ℝ) (N : ℝ), lam ≤ f'' t ∧ f'' t ≤ eta * lam) :
    ‖∑ n ∈ Finset.Icc M N, eChar (f n)‖ ≤
      13 * (eta * ((N - M + 1 : ℕ) : ℝ) * Real.sqrt lam + 1 / Real.sqrt lam) := by
  set L : ℝ := ((N - M + 1 : ℕ) : ℝ)
  set δ : ℝ := Real.sqrt lam
  have hδ_pos : 0 < δ := Real.sqrt_pos.mpr hlam
  have hδ_le : δ ≤ 1 / 4 := by
    rw [Real.sqrt_le_left (by norm_num)]
    linarith
  have hδ_sq : δ * δ = lam := Real.mul_self_sqrt hlam.le
  rcases eq_or_lt_of_le hMN with rfl | hlt
  · simp only [Finset.Icc_self, Finset.sum_singleton, norm_eChar]
    have h1 : (4 : ℝ) ≤ 1 / δ := by
      rw [le_div_iff₀ hδ_pos]; linarith
    have h2 : 0 ≤ eta * L * δ := by positivity
    linarith
  -- Write `∑_{n ∈ Icc M N} = (∑_{n ∈ Ico M N} eChar (f n)) + eChar (f N)`.
  set Δ : ℕ → ℝ := fun n => f (n + 1 : ℕ) - f (n : ℕ)
  have hΔ_step : ∀ n ∈ Finset.Ico M (N - 1),
      lam ≤ Δ (n + 1) - Δ n ∧ Δ (n + 1) - Δ n ≤ eta * lam := by
    intro n hn
    rw [Finset.mem_Ico] at hn
    exact second_diff_bounds hMN hf hf' hf''_bounds hn.1 (by omega)
  have hΔ_growth : ∀ n₁ n₂ : ℕ, M ≤ n₁ → n₁ ≤ n₂ → n₂ < N →
      lam * ((n₂ - n₁ : ℕ) : ℝ) ≤ Δ n₂ - Δ n₁ ∧
      Δ n₂ - Δ n₁ ≤ eta * lam * ((n₂ - n₁ : ℕ) : ℝ) := by
    intro n₁ n₂ hn1 h12 hn2
    obtain ⟨d, rfl⟩ : ∃ d, n₂ = n₁ + d := ⟨n₂ - n₁, by omega⟩
    induction d with
    | zero => simp
    | succ d ih =>
      have ⟨hlo, hhi⟩ := ih (by omega) (by omega)
      have ⟨hslo, hshi⟩ := hΔ_step (n₁ + d) (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
      have hcast1 : ((n₁ + (d + 1) - n₁ : ℕ) : ℝ) = ((n₁ + d - n₁ : ℕ) : ℝ) + 1 := by
        have : n₁ + (d + 1) - n₁ = (n₁ + d - n₁) + 1 := by omega
        rw [this]; push_cast; ring
      rw [hcast1, ← add_assoc]
      constructor <;> nlinarith
  have hΔ_mono : ∀ n₁ n₂ : ℕ, M ≤ n₁ → n₁ ≤ n₂ → n₂ < N → Δ n₁ ≤ Δ n₂ := by
    intro n₁ n₂ hn1 h12 hn2
    have h := (hΔ_growth n₁ n₂ hn1 h12 hn2).1
    have hnn : 0 ≤ lam * ((n₂ - n₁ : ℕ) : ℝ) := by positivity
    linarith
  -- Partition `Ico M N` by `k = ⌊Δ n⌋ : ℤ`.
  set k₀ : ℤ := ⌊Δ M⌋
  set k₁ : ℤ := ⌊Δ (N - 1)⌋
  have hk_maps : ∀ n ∈ Finset.Ico M N, ⌊Δ n⌋ ∈ Finset.Icc k₀ k₁ := by
    intro n hn
    rw [Finset.mem_Ico] at hn
    rw [Finset.mem_Icc]
    exact ⟨Int.floor_mono (hΔ_mono M n le_rfl hn.1 hn.2),
      Int.floor_mono (hΔ_mono n (N - 1) hn.1 (by omega) (by omega))⟩
  have hfiber : ∑ n ∈ Finset.Ico M N, eChar (f n) =
      ∑ k ∈ Finset.Icc k₀ k₁, ∑ n ∈ (Finset.Ico M N).filter (fun n => ⌊Δ n⌋ = k), eChar (f n) :=
    (Finset.sum_fiberwise_of_maps_to hk_maps _).symm
  -- Bound each fiber `S_k` by `5 / δ`.
  have hfiber_bound : ∀ k ∈ Finset.Icc k₀ k₁,
      ‖∑ n ∈ (Finset.Ico M N).filter (fun n => ⌊Δ n⌋ = k), eChar (f n)‖ ≤ 5 / δ := by
    intro k _
    set S := (Finset.Ico M N).filter (fun n => ⌊Δ n⌋ = k)
    set A := S.filter (fun n => Δ n < (k : ℝ) + δ)
    set B := S.filter (fun n => (k : ℝ) + δ ≤ Δ n ∧ Δ n ≤ (k : ℝ) + 1 - δ)
    set C := S.filter (fun n => (k : ℝ) + 1 - δ < Δ n)
    have hS_eq : ∑ n ∈ S, eChar (f n) =
        (∑ n ∈ A, eChar (f n)) + (∑ n ∈ B, eChar (f n)) + (∑ n ∈ C, eChar (f n)) := by
      have hdisjAB : Disjoint A B := by
        rw [Finset.disjoint_left]
        intro n hnA hnB
        simp only [A, B, Finset.mem_filter] at hnA hnB
        linarith
      have hdisjABC : Disjoint (A ∪ B) C := by
        rw [Finset.disjoint_left]
        intro n hnAB hnC
        simp only [A, B, C, Finset.mem_union, Finset.mem_filter] at hnAB hnC
        rcases hnAB with h | h <;> linarith
      have hunion : S = (A ∪ B) ∪ C := by
        ext n
        simp only [A, B, C, Finset.mem_union, Finset.mem_filter]
        constructor
        · intro hn
          by_cases h1 : Δ n < (k : ℝ) + δ
          · exact Or.inl (Or.inl ⟨hn, h1⟩)
          · push Not at h1
            by_cases h2 : Δ n ≤ (k : ℝ) + 1 - δ
            · exact Or.inl (Or.inr ⟨hn, h1, h2⟩)
            · push Not at h2
              exact Or.inr ⟨hn, h2⟩
        · rintro ((⟨hn, _⟩ | ⟨hn, _⟩) | ⟨hn, _⟩) <;> exact hn
      rw [hunion, Finset.sum_union hdisjABC, Finset.sum_union hdisjAB]
    -- Bound `#A ≤ δ / lam + 1`.
    have hA_bound : ‖∑ n ∈ A, eChar (f n)‖ ≤ δ / lam + 1 := by
      have htriv : ‖∑ n ∈ A, eChar (f n)‖ ≤ (A.card : ℝ) := by
        calc ‖∑ n ∈ A, eChar (f n)‖ ≤ ∑ n ∈ A, ‖eChar (f n)‖ := norm_sum_le _ _
          _ = (A.card : ℝ) := by simp [norm_eChar]
      refine htriv.trans ?_
      by_cases hne : A.Nonempty
      · set u := A.min' hne
        set v := A.max' hne
        have hu : u ∈ A := Finset.min'_mem A hne
        have hv : v ∈ A := Finset.max'_mem A hne
        have huv : u ≤ v := Finset.min'_le A v hv
        have huS : u ∈ S := (Finset.mem_filter.mp hu).1
        have hvS : v ∈ S := (Finset.mem_filter.mp hv).1
        have hu_Ico := Finset.mem_Ico.mp (Finset.mem_filter.mp huS).1
        have hv_Ico := Finset.mem_Ico.mp (Finset.mem_filter.mp hvS).1
        have hu_fl : (k : ℝ) ≤ Δ u := by
          have := (Finset.mem_filter.mp huS).2
          rw [← this]; exact Int.floor_le (Δ u)
        have hv_lt : Δ v < (k : ℝ) + δ := (Finset.mem_filter.mp hv).2
        have hgr := (hΔ_growth u v hu_Ico.1 huv hv_Ico.2).1
        have hsub : A ⊆ Finset.Icc u v := by
          intro n hn
          exact Finset.mem_Icc.mpr ⟨Finset.min'_le A n hn, Finset.le_max' A n hn⟩
        have hcard : A.card ≤ v - u + 1 := by
          calc A.card ≤ (Finset.Icc u v).card := Finset.card_le_card hsub
            _ = v - u + 1 := by simp [Nat.card_Icc]; omega
        have hcard_r : (A.card : ℝ) ≤ ((v - u : ℕ) : ℝ) + 1 := by exact_mod_cast hcard
        have hdiff_le : ((v - u : ℕ) : ℝ) ≤ δ / lam := by
          rw [le_div_iff₀ hlam]
          linarith
        linarith
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
        simp only [Finset.card_empty, CharP.cast_eq_zero]; positivity
    -- Bound `#C ≤ δ / lam + 1`.
    have hC_bound : ‖∑ n ∈ C, eChar (f n)‖ ≤ δ / lam + 1 := by
      have htriv : ‖∑ n ∈ C, eChar (f n)‖ ≤ (C.card : ℝ) := by
        calc ‖∑ n ∈ C, eChar (f n)‖ ≤ ∑ n ∈ C, ‖eChar (f n)‖ := norm_sum_le _ _
          _ = (C.card : ℝ) := by simp [norm_eChar]
      refine htriv.trans ?_
      by_cases hne : C.Nonempty
      · set u := C.min' hne
        set v := C.max' hne
        have hu : u ∈ C := Finset.min'_mem C hne
        have hv : v ∈ C := Finset.max'_mem C hne
        have huv : u ≤ v := Finset.min'_le C v hv
        have huS : u ∈ S := (Finset.mem_filter.mp hu).1
        have hvS : v ∈ S := (Finset.mem_filter.mp hv).1
        have hu_Ico := Finset.mem_Ico.mp (Finset.mem_filter.mp huS).1
        have hv_Ico := Finset.mem_Ico.mp (Finset.mem_filter.mp hvS).1
        have hu_gt : (k : ℝ) + 1 - δ < Δ u := (Finset.mem_filter.mp hu).2
        have hv_lt : Δ v < (k : ℝ) + 1 := by
          have := (Finset.mem_filter.mp hvS).2
          rw [← this]; exact Int.lt_floor_add_one (Δ v)
        have hgr := (hΔ_growth u v hu_Ico.1 huv hv_Ico.2).1
        have hsub : C ⊆ Finset.Icc u v := by
          intro n hn
          exact Finset.mem_Icc.mpr ⟨Finset.min'_le C n hn, Finset.le_max' C n hn⟩
        have hcard : C.card ≤ v - u + 1 := by
          calc C.card ≤ (Finset.Icc u v).card := Finset.card_le_card hsub
            _ = v - u + 1 := by simp [Nat.card_Icc]; omega
        have hcard_r : (C.card : ℝ) ≤ ((v - u : ℕ) : ℝ) + 1 := by exact_mod_cast hcard
        have hdiff_le : ((v - u : ℕ) : ℝ) ≤ δ / lam := by
          rw [le_div_iff₀ hlam]
          linarith
        linarith
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
        simp only [Finset.card_empty, CharP.cast_eq_zero]; positivity
    -- Bound `B` via Kusmin–Landau.
    have hB_bound : ‖∑ n ∈ B, eChar (f n)‖ ≤ 2 / δ := by
      by_cases hne : B.Nonempty
      · set u := B.min' hne
        set v := B.max' hne
        have hu : u ∈ B := Finset.min'_mem B hne
        have hv : v ∈ B := Finset.max'_mem B hne
        have huv : u ≤ v := Finset.min'_le B v hv
        have hu_Ico := Finset.mem_Ico.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hu).1).1
        have hv_Ico := Finset.mem_Ico.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hv).1).1
        have hu_rng := (Finset.mem_filter.mp hu).2
        have hv_rng := (Finset.mem_filter.mp hv).2
        have hB_eq : B = Finset.Icc u v := by
          ext n
          constructor
          · intro hn
            exact Finset.mem_Icc.mpr ⟨Finset.min'_le B n hn, Finset.le_max' B n hn⟩
          · intro hn
            rw [Finset.mem_Icc] at hn
            have hn_Ico : n ∈ Finset.Ico M N :=
              Finset.mem_Ico.mpr ⟨hu_Ico.1.trans hn.1, lt_of_le_of_lt hn.2 hv_Ico.2⟩
            have h1 : (k : ℝ) + δ ≤ Δ n :=
              hu_rng.1.trans (hΔ_mono u n hu_Ico.1 hn.1 (lt_of_le_of_lt hn.2 hv_Ico.2))
            have h2 : Δ n ≤ (k : ℝ) + 1 - δ :=
              (hΔ_mono n v (hu_Ico.1.trans hn.1) hn.2 hv_Ico.2).trans hv_rng.2
            have hfl : ⌊Δ n⌋ = k := Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩
            simp only [B, S, Finset.mem_filter]
            exact ⟨⟨hn_Ico, hfl⟩, h1, h2⟩
        rw [hB_eq]
        refine kusmin_landau_int_shift (k := k) huv hδ_pos (by linarith) ?_ ?_
        · intro n hn
          have hn_Icc : n ∈ Finset.Icc u v := Finset.mem_Icc.mpr
            ⟨(Finset.mem_Ico.mp hn).1, (Finset.mem_Ico.mp hn).2.le⟩
          rw [← hB_eq] at hn_Icc
          exact (Finset.mem_filter.mp hn_Icc).2
        · left
          intro n hn
          rw [Finset.mem_Ico] at hn
          exact hΔ_mono n (n + 1) (hu_Ico.1.trans hn.1) (Nat.le_succ n) (by omega)
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
        simp only [Finset.sum_empty, norm_zero]; positivity
    -- Combine `A`, `B`, `C`.
    rw [hS_eq]
    have hδ_div : δ / lam = 1 / δ := by
      field_simp [hlam.ne', hδ_pos.ne']
      linarith
    have h2_le : (2 : ℝ) ≤ 1 / δ := by
      rw [le_div_iff₀ hδ_pos]; linarith
    calc ‖(∑ n ∈ A, eChar (f n)) + (∑ n ∈ B, eChar (f n)) + (∑ n ∈ C, eChar (f n))‖
        ≤ ‖(∑ n ∈ A, eChar (f n)) + (∑ n ∈ B, eChar (f n))‖ + ‖∑ n ∈ C, eChar (f n)‖ :=
          norm_add_le _ _
      _ ≤ ‖∑ n ∈ A, eChar (f n)‖ + ‖∑ n ∈ B, eChar (f n)‖ + ‖∑ n ∈ C, eChar (f n)‖ := by
          gcongr; exact norm_add_le _ _
      _ ≤ (δ / lam + 1) + (2 / δ) + (δ / lam + 1) := by linarith
      _ = 4 / δ + 2 := by rw [hδ_div]; ring
      _ ≤ 5 / δ := by
          have : 4 / δ + 1 / δ = 5 / δ := by ring
          linarith
  -- Bound the number of fibers `k ∈ Icc k₀ k₁`.
  have hcard_k : ((Finset.Icc k₀ k₁).card : ℝ) ≤ eta * lam * L + 2 := by
    have hk01 : k₀ ≤ k₁ := Int.floor_mono (hΔ_mono M (N - 1) le_rfl (by omega) (by omega))
    have hcard_eq : ((Finset.Icc k₀ k₁).card : ℝ) = (k₁ : ℝ) - (k₀ : ℝ) + 1 := by
      have hc : ((Finset.Icc k₀ k₁).card : ℤ) = k₁ + 1 - k₀ := by
        rw [Int.card_Icc]
        exact Int.toNat_of_nonneg (by omega)
      have hc_r : ((Finset.Icc k₀ k₁).card : ℝ) = ((k₁ + 1 - k₀ : ℤ) : ℝ) := by
        exact_mod_cast hc
      rw [hc_r]; push_cast; ring
    rw [hcard_eq]
    have hk1_le : (k₁ : ℝ) ≤ Δ (N - 1) := Int.floor_le (Δ (N - 1))
    have hk0_ge : Δ M - 1 < (k₀ : ℝ) := by linarith [Int.lt_floor_add_one (Δ M)]
    have hgr := (hΔ_growth M (N - 1) le_rfl (by omega) (by omega)).2
    have hNM_le : ((N - 1 - M : ℕ) : ℝ) ≤ L := by
      have : N - 1 - M ≤ N - M + 1 := by omega
      dsimp only [L]
      exact_mod_cast this
    have hmul_le : eta * lam * ((N - 1 - M : ℕ) : ℝ) ≤ eta * lam * L := by gcongr
    linarith
  -- Combine all fibers plus the final endpoint `eChar (f N)`.
  have hIcc_split : ∑ n ∈ Finset.Icc M N, eChar (f n) =
      (∑ n ∈ Finset.Ico M N, eChar (f n)) + eChar (f N) := by
    have hIcc : Finset.Icc M N = insert N (Finset.Ico M N) := by
      ext n; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]; omega
    rw [hIcc, Finset.sum_insert (by simp), add_comm]
  have hsum_Ico_bound : ‖∑ n ∈ Finset.Ico M N, eChar (f n)‖ ≤
      (eta * lam * L + 2) * (5 / δ) := by
    rw [hfiber]
    calc ‖∑ k ∈ Finset.Icc k₀ k₁,
            ∑ n ∈ (Finset.Ico M N).filter (fun n => ⌊Δ n⌋ = k), eChar (f n)‖
        ≤ ∑ k ∈ Finset.Icc k₀ k₁,
            ‖∑ n ∈ (Finset.Ico M N).filter (fun n => ⌊Δ n⌋ = k), eChar (f n)‖ := norm_sum_le _ _
      _ ≤ ∑ _k ∈ Finset.Icc k₀ k₁, (5 / δ) := Finset.sum_le_sum hfiber_bound
      _ = ((Finset.Icc k₀ k₁).card : ℝ) * (5 / δ) := by simp
      _ ≤ (eta * lam * L + 2) * (5 / δ) := by gcongr
  have hlam_div : lam / δ = δ := by
    field_simp [hδ_pos.ne']
    linarith
  have h1_le : (1 : ℝ) ≤ 1 / δ := by
    rw [le_div_iff₀ hδ_pos]; linarith
  rw [hIcc_split]
  calc ‖(∑ n ∈ Finset.Ico M N, eChar (f n)) + eChar (f N)‖
      ≤ ‖∑ n ∈ Finset.Ico M N, eChar (f n)‖ + ‖eChar (f N)‖ := norm_add_le _ _
    _ ≤ (eta * lam * L + 2) * (5 / δ) + 1 := by rw [norm_eChar]; linarith
    _ = 5 * eta * L * (lam / δ) + 10 / δ + 1 := by ring
    _ = 5 * eta * L * δ + 10 / δ + 1 := by rw [hlam_div]
    _ ≤ 13 * (eta * L * δ + 1 / δ) := by
        have hnn : 0 ≤ eta * L * δ := by positivity
        have h10 : 10 / δ = 10 * (1 / δ) := by ring
        linarith

/-- **Van der Corput Second-Derivative Test (`k = 2`)**:
if `lam ≤ |f''(t)| ≤ eta * lam` on `[M, N]` (`0 < lam`, `1 ≤ eta`, `M ≤ N`), then
`‖∑ n ∈ Finset.Icc M N, eChar (f n)‖ ≤ 13 * (eta * (N - M + 1) * √lam + 1 / √lam)`. -/
theorem vdc_second_deriv {M N : ℕ} {lam eta : ℝ} {f f' f'' : ℝ → ℝ}
    (hMN : M ≤ N) (hlam : 0 < lam) (heta : 1 ≤ eta)
    (hf : ∀ t ∈ Set.Icc (M : ℝ) (N : ℝ), HasDerivAt f (f' t) t)
    (hf' : ∀ t ∈ Set.Icc (M : ℝ) (N : ℝ), HasDerivAt f' (f'' t) t)
    (hf''_cont : ContinuousOn f'' (Set.Icc (M : ℝ) (N : ℝ)))
    (hf''_bounds : ∀ t ∈ Set.Icc (M : ℝ) (N : ℝ), lam ≤ |f'' t| ∧ |f'' t| ≤ eta * lam) :
    ‖∑ n ∈ Finset.Icc M N, eChar (f n)‖ ≤
      13 * (eta * ((N - M + 1 : ℕ) : ℝ) * Real.sqrt lam + 1 / Real.sqrt lam) := by
  by_cases hsmall : lam ≤ 1 / 16
  · have hMN_r : (M : ℝ) ≤ (N : ℝ) := by exact_mod_cast hMN
    rcases constant_sign_of_abs_ge hMN_r hlam hf''_cont (fun t ht => (hf''_bounds t ht).1) with
      hpos | hneg
    · refine vdc_second_deriv_pos hMN hlam hsmall heta hf hf' (fun t ht => ?_)
      have hhi := (hf''_bounds t ht).2
      rw [abs_of_nonneg (hlam.le.trans (hpos t ht))] at hhi
      exact ⟨hpos t ht, hhi⟩
    · -- Negate `f` and conjugate the sum.
      have hconj : ‖∑ n ∈ Finset.Icc M N, eChar (f n)‖ =
          ‖∑ n ∈ Finset.Icc M N, eChar (-f n)‖ := by
        have hstar : star (∑ n ∈ Finset.Icc M N, eChar (f n)) =
            ∑ n ∈ Finset.Icc M N, eChar (-f n) := by
          rw [star_sum]
          exact Finset.sum_congr rfl (fun n _ => star_eChar (f n))
        rw [← norm_star, hstar]
      rw [hconj]
      refine vdc_second_deriv_pos hMN hlam hsmall heta
        (fun t ht => (hf t ht).neg) (fun t ht => (hf' t ht).neg) (fun t ht => ?_)
      have hhi := (hf''_bounds t ht).2
      have hle0 : f'' t ≤ 0 := by linarith [hneg t ht]
      rw [abs_of_nonpos hle0] at hhi
      exact ⟨by linarith [hneg t ht], hhi⟩
  · -- Trivial bound when `lam > 1 / 16`, since `√lam > 1 / 4`.
    push Not at hsmall
    have hsqrt : (1 : ℝ) / 4 ≤ Real.sqrt lam := by
      rw [Real.le_sqrt (by norm_num) hlam.le]
      linarith
    have hcard : ((Finset.Icc M N).card : ℝ) = ((N - M + 1 : ℕ) : ℝ) := by
      rw [Nat.card_Icc]; congr 1; omega
    calc ‖∑ n ∈ Finset.Icc M N, eChar (f n)‖
        ≤ ∑ n ∈ Finset.Icc M N, ‖eChar (f n)‖ := norm_sum_le _ _
      _ = ((N - M + 1 : ℕ) : ℝ) := by
          simp only [norm_eChar, Finset.sum_const, nsmul_eq_mul, mul_one, hcard]
      _ ≤ 13 * (eta * ((N - M + 1 : ℕ) : ℝ) * Real.sqrt lam + 1 / Real.sqrt lam) := by
          have hL_nn : (0 : ℝ) ≤ ((N - M + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
          have hinv_nn : (0 : ℝ) ≤ 1 / Real.sqrt lam := by positivity
          have hprod :
              ((N - M + 1 : ℕ) : ℝ) ≤ 4 * (eta * ((N - M + 1 : ℕ) : ℝ) * Real.sqrt lam) := by
            have h1 : (1 : ℝ) ≤ 4 * Real.sqrt lam := by linarith
            have h2 : (1 : ℝ) ≤ 4 * eta * Real.sqrt lam := by nlinarith
            nlinarith
          linarith

/-! ## Part 3: Weyl–van der Corput A-Process -/

/-- Single step of the Weyl–van der Corput inequality (A-process):
for any `M, N, H : ℕ` with `1 ≤ H` and `f : ℝ → ℝ`, setting `L = #(Icc M N)`:
`‖∑_{n ∈ Icc M N} e(f n)‖ ^ 2 ≤ ((L + H) / H) * (L + 2 * ∑_{h=1}^{H-1} ‖S_h‖)`. -/
theorem weyl_van_der_corput_step {M N H : ℕ} (hH : 1 ≤ H) (f : ℝ → ℝ) :
    let L : ℝ := ((Finset.Icc M N).card : ℝ)
    ‖∑ n ∈ Finset.Icc M N, eChar (f n)‖ ^ 2 ≤
      ((L + H) / H) *
        (L + 2 * ∑ h ∈ Finset.Ico 1 H,
          if M + h ≤ N then
            ‖∑ n ∈ Finset.Icc M (N - h), eChar (f (n + h : ℕ) - f (n : ℕ))‖
          else 0) := by
  intro L
  by_cases hMN : M ≤ N
  · set S : ℂ := ∑ n ∈ Finset.Icc M N, eChar (f n)
    let z : ℤ → ℂ := fun k =>
      if (M : ℤ) ≤ k ∧ k ≤ (N : ℤ) then eChar (f (k.toNat : ℝ)) else 0
    have hz_nat : ∀ n : ℕ, M ≤ n → n ≤ N → z (n : ℤ) = eChar (f n) := by
      intro n h1 h2
      simp only [z, Nat.cast_le, h1, h2, and_self, ↓reduceIte, Int.toNat_natCast]
    have hH_pos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast (by omega : 0 < H)
    -- `H * S = ∑_{k ∈ Icc (M - H + 1) N} ∑_{h ∈ Ico 0 H} z (k + h)`.
    set K : Finset ℤ := Finset.Icc ((M : ℤ) - (H : ℤ) + 1) (N : ℤ)
    have hK_card : (K.card : ℝ) ≤ L + H := by
      have h1 : (K.card : ℤ) = (N : ℤ) + 1 - ((M : ℤ) - (H : ℤ) + 1) := by
        simp only [K, Int.card_Icc]
        exact Int.toNat_of_nonneg (by omega)
      have h2 : (L : ℝ) = ((N - M + 1 : ℕ) : ℝ) := by
        simp only [L, Nat.card_Icc]; congr 1; omega
      have h1_r : (K.card : ℝ) = (N : ℝ) + 1 - ((M : ℝ) - (H : ℝ) + 1) := by
        have := congr_arg (Int.cast (R := ℝ)) h1
        push_cast at this
        exact this
      have h2_r : ((N - M + 1 : ℕ) : ℝ) = (N : ℝ) - (M : ℝ) + 1 := by
        rw [Nat.cast_add, Nat.cast_sub hMN, Nat.cast_one]
      linarith
    have hHS : (H : ℂ) * S = ∑ k ∈ K, ∑ h ∈ Finset.range H, z (k + (h : ℤ)) := by
      rw [Finset.sum_comm]
      have hinner : ∀ h ∈ Finset.range H, ∑ k ∈ K, z (k + (h : ℤ)) = S := by
        intro h hh
        rw [Finset.mem_range] at hh
        have hsub : (Finset.Icc (M : ℤ) (N : ℤ)) ⊆ K.image (fun k => k + (h : ℤ)) := by
          intro m hm
          rw [Finset.mem_Icc] at hm
          rw [Finset.mem_image]
          exact ⟨m - (h : ℤ), Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
        rw [← Finset.sum_image (f := z) (g := fun k : ℤ => k + (h : ℤ))
          (fun a _ b _ hab => by dsimp only at hab; omega)]
        rw [← Finset.sum_subset hsub]
        · -- Convert `∑_{m ∈ Icc (M:ℤ) (N:ℤ)} z m` to `S`.
          symm
          refine Finset.sum_nbij (fun n : ℕ => (n : ℤ)) ?_ ?_ ?_ ?_
          · intro n hn
            rw [Finset.mem_Icc] at hn ⊢
            exact ⟨by omega, by omega⟩
          · intro a _ b _ hab; exact Nat.cast_inj.mp hab
          · intro m hm
            rw [Finset.mem_coe, Finset.mem_Icc] at hm
            exact ⟨m.toNat, Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by omega, by omega⟩),
              by dsimp only; omega⟩
          · intro n hn
            rw [Finset.mem_Icc] at hn
            exact (hz_nat n hn.1 hn.2).symm
        · intro m _ hm_not
          simp only [z, Finset.mem_Icc] at hm_not ⊢
          rw [if_neg hm_not]
      rw [Finset.sum_congr rfl hinner, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    -- Apply Cauchy–Schwarz to `H * S`.
    have hCS : (H : ℝ) ^ 2 * ‖S‖ ^ 2 ≤
        (K.card : ℝ) * ∑ k ∈ K, ‖∑ h ∈ Finset.range H, z (k + (h : ℤ))‖ ^ 2 := by
      have h1 : ‖(H : ℂ) * S‖ ^ 2 ≤
          ((∑ k ∈ K, ‖∑ h ∈ Finset.range H, z (k + (h : ℤ))‖) ^ 2) := by
        rw [hHS]
        have htri := norm_sum_le K (fun k => ∑ h ∈ Finset.range H, z (k + (h : ℤ)))
        exact pow_le_pow_left₀ (norm_nonneg _) htri 2
      have h2 := sq_sum_le_card_mul_sum_sq (s := K)
        (f := fun k => ‖∑ h ∈ Finset.range H, z (k + (h : ℤ))‖)
      have hnorm : ‖(H : ℂ) * S‖ ^ 2 = (H : ℝ) ^ 2 * ‖S‖ ^ 2 := by
        rw [norm_mul, Complex.norm_natCast, mul_pow]
      linarith
    -- Expand `∑_{k ∈ K} ‖∑_{h < H} z(k+h)‖^2`.
    have hexpand : ∑ k ∈ K, ‖∑ h ∈ Finset.range H, z (k + (h : ℤ))‖ ^ 2 =
        (∑ h₁ ∈ Finset.range H, ∑ h₂ ∈ Finset.range H,
          ∑ k ∈ K, z (k + (h₁ : ℤ)) * star (z (k + (h₂ : ℤ)))).re := by
      have hpt : ∀ k ∈ K,
          ‖∑ h ∈ Finset.range H, z (k + (h : ℤ))‖ ^ 2 =
            (∑ h₁ ∈ Finset.range H, ∑ h₂ ∈ Finset.range H,
              z (k + (h₁ : ℤ)) * star (z (k + (h₂ : ℤ)))).re := by
        intro k _
        set w := ∑ h ∈ Finset.range H, z (k + (h : ℤ))
        have hsq : (‖w‖ ^ 2 : ℝ) = (w * star w).re := by
          rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
        rw [hsq]
        congr 1
        simp only [w, star_sum, Finset.sum_mul, Finset.mul_sum]
        exact Finset.sum_comm
      rw [Finset.sum_congr rfl hpt, ← Complex.re_sum]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun h₁ _ => ?_)
      rw [Finset.sum_comm]
    -- Evaluate each correlation `C(h₁, h₂) = ∑_{k ∈ K} z(k+h₁) * star(z(k+h₂))`.
    have hcorr_diag : ∀ h ∈ Finset.range H,
        ‖∑ k ∈ K, z (k + (h : ℤ)) * star (z (k + (h : ℤ)))‖ ≤ L := by
      intro h hh
      rw [Finset.mem_range] at hh
      have hsub : (Finset.Icc (M : ℤ) (N : ℤ)) ⊆ K.image (fun k => k + (h : ℤ)) := by
        intro m hm
        rw [Finset.mem_Icc] at hm
        rw [Finset.mem_image]
        exact ⟨m - (h : ℤ), Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      have hrew : ∑ k ∈ K, z (k + (h : ℤ)) * star (z (k + (h : ℤ))) =
          ∑ m ∈ Finset.Icc (M : ℤ) (N : ℤ), z m * star (z m) := by
        rw [← Finset.sum_image (f := fun m => z m * star (z m))
          (g := fun k : ℤ => k + (h : ℤ)) (fun a _ b _ hab => by dsimp only at hab; omega)]
        symm
        refine Finset.sum_subset hsub (fun m _ hm_not => ?_)
        simp only [z, Finset.mem_Icc] at hm_not ⊢
        rw [if_neg hm_not, zero_mul]
      rw [hrew]
      calc ‖∑ m ∈ Finset.Icc (M : ℤ) (N : ℤ), z m * star (z m)‖
          ≤ ∑ m ∈ Finset.Icc (M : ℤ) (N : ℤ), ‖z m * star (z m)‖ := norm_sum_le _ _
        _ ≤ ∑ _m ∈ Finset.Icc (M : ℤ) (N : ℤ), (1 : ℝ) := by
            refine Finset.sum_le_sum (fun m hm => ?_)
            rw [Finset.mem_Icc] at hm
            simp only [z, hm, and_self, ↓reduceIte, norm_mul, norm_star, norm_eChar, mul_one,
              le_rfl]
        _ = L := by
            simp only [Finset.sum_const, nsmul_eq_mul, mul_one, L]
            have hc1 : (Finset.Icc (M : ℤ) (N : ℤ)).card = N - M + 1 := by
              rw [Int.card_Icc]; omega
            have hc2 : (Finset.Icc M N).card = N - M + 1 := by
              rw [Nat.card_Icc]; omega
            rw [hc1, hc2]
    have hcorr_off : ∀ h₁ h₂ : ℕ, h₁ ∈ Finset.range H → h₂ ∈ Finset.range H → h₂ < h₁ →
        ‖∑ k ∈ K, z (k + (h₁ : ℤ)) * star (z (k + (h₂ : ℤ)))‖ =
          if M + (h₁ - h₂) ≤ N then
            ‖∑ n ∈ Finset.Icc M (N - (h₁ - h₂)), eChar (f (n + (h₁ - h₂) : ℕ) - f (n : ℕ))‖
          else 0 := by
      intro h₁ h₂ hh₁ hh₂ hlt
      rw [Finset.mem_range] at hh₁ hh₂
      set d := h₁ - h₂
      have hterm_eq : ∑ k ∈ K, z (k + (h₁ : ℤ)) * star (z (k + (h₂ : ℤ))) =
          if M + d ≤ N then
            ∑ n ∈ Finset.Icc M (N - d), eChar (f (n + d : ℕ) - f (n : ℕ))
          else 0 := by
        split_ifs with hMd
        · -- Non-empty overlap: biject `n ∈ Icc M (N - d)` with `k = n - h₂ ∈ K`.
          have hsub : (Finset.Icc (M : ℤ) ((N - d : ℕ) : ℤ)) ⊆
              K.image (fun k => k + (h₂ : ℤ)) := by
            intro m hm
            rw [Finset.mem_Icc] at hm
            rw [Finset.mem_image]
            exact ⟨m - (h₂ : ℤ), Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
          have hrew : ∑ k ∈ K, z (k + (h₁ : ℤ)) * star (z (k + (h₂ : ℤ))) =
              ∑ m ∈ Finset.Icc (M : ℤ) ((N - d : ℕ) : ℤ), z (m + (d : ℤ)) * star (z m) := by
            have h1 : ∑ k ∈ K, z (k + (h₁ : ℤ)) * star (z (k + (h₂ : ℤ))) =
                ∑ k ∈ K, z ((k + (h₂ : ℤ)) + (d : ℤ)) * star (z (k + (h₂ : ℤ))) := by
              refine Finset.sum_congr rfl (fun k _ => ?_)
              have : k + (h₁ : ℤ) = (k + (h₂ : ℤ)) + (d : ℤ) := by omega
              rw [this]
            rw [h1, ← Finset.sum_image (f := fun m => z (m + (d : ℤ)) * star (z m))
              (g := fun k : ℤ => k + (h₂ : ℤ)) (fun a _ b _ hab => by dsimp only at hab; omega)]
            symm
            refine Finset.sum_subset hsub (fun m _ hm_not => ?_)
            rw [Finset.mem_Icc] at hm_not
            by_cases h1m : (M : ℤ) ≤ m ∧ m ≤ (N : ℤ)
            · have h2m : ¬((M : ℤ) ≤ m + (d : ℤ) ∧ m + (d : ℤ) ≤ (N : ℤ)) := by omega
              simp only [z, h2m, ↓reduceIte, zero_mul]
            · simp only [z, h1m, ↓reduceIte, star_zero, mul_zero]
          rw [hrew]
          symm
          refine Finset.sum_nbij (fun n : ℕ => (n : ℤ)) ?_ ?_ ?_ ?_
          · intro n hn; rw [Finset.mem_Icc] at hn ⊢; exact ⟨by omega, by omega⟩
          · intro a _ b _ hab; exact Nat.cast_inj.mp hab
          · intro m hm
            rw [Finset.mem_coe, Finset.mem_Icc] at hm
            exact ⟨m.toNat, Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by omega, by omega⟩),
              by dsimp only; omega⟩
          · intro n hn
            rw [Finset.mem_Icc] at hn
            have h1 := hz_nat (n + d) (by omega) (by omega)
            have h2 := hz_nat n hn.1 (by omega)
            have hcast : (n : ℤ) + (d : ℤ) = ((n + d : ℕ) : ℤ) := by omega
            rw [hcast, h1, h2, star_eChar, ← eChar_add, sub_eq_add_neg]
        · -- Empty overlap: every term is 0.
          refine Finset.sum_eq_zero (fun k _ => ?_)
          by_cases h1 : (M : ℤ) ≤ k + (h₂ : ℤ) ∧ k + (h₂ : ℤ) ≤ (N : ℤ)
          · have h2 : ¬((M : ℤ) ≤ k + (h₁ : ℤ) ∧ k + (h₁ : ℤ) ≤ (N : ℤ)) := by omega
            simp only [z, h2, ↓reduceIte, zero_mul]
          · simp only [z, h1, ↓reduceIte, star_zero, mul_zero]
      rw [hterm_eq]
      split_ifs <;> simp
    -- Bound the double sum over `(h₁, h₂) ∈ range H × range H`.
    set g : ℕ → ℝ := fun d =>
      if M + d ≤ N then
        ‖∑ n ∈ Finset.Icc M (N - d), eChar (f (n + d : ℕ) - f (n : ℕ))‖
      else 0
    have hdouble_bound :
        (∑ h₁ ∈ Finset.range H, ∑ h₂ ∈ Finset.range H,
          ∑ k ∈ K, z (k + (h₁ : ℤ)) * star (z (k + (h₂ : ℤ)))).re ≤
          (H : ℝ) * L + 2 * (H : ℝ) * ∑ d ∈ Finset.Ico 1 H, g d := by
      calc (∑ h₁ ∈ Finset.range H, ∑ h₂ ∈ Finset.range H,
              ∑ k ∈ K, z (k + (h₁ : ℤ)) * star (z (k + (h₂ : ℤ)))).re
          ≤ ‖∑ h₁ ∈ Finset.range H, ∑ h₂ ∈ Finset.range H,
              ∑ k ∈ K, z (k + (h₁ : ℤ)) * star (z (k + (h₂ : ℤ)))‖ := Complex.re_le_norm _
        _ ≤ ∑ h₁ ∈ Finset.range H, ∑ h₂ ∈ Finset.range H,
              ‖∑ k ∈ K, z (k + (h₁ : ℤ)) * star (z (k + (h₂ : ℤ)))‖ :=
            (norm_sum_le _ _).trans (Finset.sum_le_sum (fun h₁ _ => norm_sum_le _ _))
        _ ≤ ∑ h₁ ∈ Finset.range H, ∑ h₂ ∈ Finset.range H,
              (if h₁ = h₂ then L else if h₂ < h₁ then g (h₁ - h₂) else g (h₂ - h₁)) := by
            refine Finset.sum_le_sum (fun h₁ hh₁ => Finset.sum_le_sum (fun h₂ hh₂ => ?_))
            split_ifs with heq hlt
            · subst heq; exact hcorr_diag h₁ hh₁
            · exact (hcorr_off h₁ h₂ hh₁ hh₂ hlt).le
            · have hlt' : h₁ < h₂ := by omega
              have hstar : star (∑ k ∈ K, z (k + (h₂ : ℤ)) * star (z (k + (h₁ : ℤ)))) =
                  ∑ k ∈ K, z (k + (h₁ : ℤ)) * star (z (k + (h₂ : ℤ))) := by
                rw [star_sum]
                refine Finset.sum_congr rfl (fun k _ => ?_)
                rw [star_mul, star_star, mul_comm]
              rw [← hstar, norm_star]
              exact (hcorr_off h₂ h₁ hh₂ hh₁ hlt').le
        _ ≤ (H : ℝ) * L + 2 * (H : ℝ) * ∑ d ∈ Finset.Ico 1 H, g d := by
            -- Split the inner sum into `h₁ = h₂`, `h₂ < h₁`, `h₁ < h₂`.
            have hpt_le : ∀ h₁ ∈ Finset.range H,
                ∑ h₂ ∈ Finset.range H,
                  (if h₁ = h₂ then L else if h₂ < h₁ then g (h₁ - h₂) else g (h₂ - h₁)) ≤
                L + 2 * ∑ d ∈ Finset.Ico 1 H, g d := by
              intro h₁ hh₁
              rw [Finset.mem_range] at hh₁
              have hsplit : ∑ h₂ ∈ Finset.range H,
                  (if h₁ = h₂ then L else if h₂ < h₁ then g (h₁ - h₂) else g (h₂ - h₁)) =
                  L + (∑ h₂ ∈ Finset.range h₁, g (h₁ - h₂)) +
                    (∑ h₂ ∈ Finset.Ico (h₁ + 1) H, g (h₂ - h₁)) := by
                have hpart1 : Finset.range H =
                    insert h₁ (Finset.range h₁ ∪ Finset.Ico (h₁ + 1) H) := by
                  ext x
                  simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_union, Finset.mem_Ico]
                  omega
                have hnotmem : h₁ ∉ Finset.range h₁ ∪ Finset.Ico (h₁ + 1) H := by
                  simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
                have hdisj : Disjoint (Finset.range h₁) (Finset.Ico (h₁ + 1) H) := by
                  rw [Finset.disjoint_left]
                  intro x hx1 hx2
                  simp only [Finset.mem_range, Finset.mem_Ico] at hx1 hx2; omega
                rw [hpart1, Finset.sum_insert hnotmem, Finset.sum_union hdisj, if_pos rfl]
                have hs1 : ∑ h₂ ∈ Finset.range h₁,
                    (if h₁ = h₂ then L else if h₂ < h₁ then g (h₁ - h₂) else g (h₂ - h₁)) =
                    ∑ h₂ ∈ Finset.range h₁, g (h₁ - h₂) := by
                  refine Finset.sum_congr rfl (fun h₂ hh₂ => ?_)
                  rw [Finset.mem_range] at hh₂
                  rw [if_neg (by omega), if_pos hh₂]
                have hs2 : ∑ h₂ ∈ Finset.Ico (h₁ + 1) H,
                    (if h₁ = h₂ then L else if h₂ < h₁ then g (h₁ - h₂) else g (h₂ - h₁)) =
                    ∑ h₂ ∈ Finset.Ico (h₁ + 1) H, g (h₂ - h₁) := by
                  refine Finset.sum_congr rfl (fun h₂ hh₂ => ?_)
                  rw [Finset.mem_Ico] at hh₂
                  rw [if_neg (by omega), if_neg (by omega)]
                rw [hs1, hs2, add_assoc]
              rw [hsplit]
              have hg_nn : ∀ d, 0 ≤ g d := by
                intro d; simp only [g]; split_ifs <;> positivity
              have hb1 : ∑ h₂ ∈ Finset.range h₁, g (h₁ - h₂) ≤ ∑ d ∈ Finset.Ico 1 H, g d := by
                rw [← Finset.sum_image (f := g) (g := fun h₂ => h₁ - h₂)
                  (fun a ha b hb hab => by
                    dsimp only at hab; rw [Finset.mem_coe, Finset.mem_range] at ha hb; omega)]
                refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun d _ _ => hg_nn d)
                intro d hd
                rw [Finset.mem_image] at hd
                obtain ⟨h₂, hh₂, rfl⟩ := hd
                rw [Finset.mem_range] at hh₂
                exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
              have hb2 : ∑ h₂ ∈ Finset.Ico (h₁ + 1) H, g (h₂ - h₁) ≤
                  ∑ d ∈ Finset.Ico 1 H, g d := by
                rw [← Finset.sum_image (f := g) (g := fun h₂ => h₂ - h₁)
                  (fun a ha b hb hab => by
                    dsimp only at hab; rw [Finset.mem_coe, Finset.mem_Ico] at ha hb; omega)]
                refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun d _ _ => hg_nn d)
                intro d hd
                rw [Finset.mem_image] at hd
                obtain ⟨h₂, hh₂, rfl⟩ := hd
                rw [Finset.mem_Ico] at hh₂
                exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
              linarith
            calc ∑ h₁ ∈ Finset.range H, ∑ h₂ ∈ Finset.range H,
                    (if h₁ = h₂ then L else if h₂ < h₁ then g (h₁ - h₂) else g (h₂ - h₁))
                ≤ ∑ _h₁ ∈ Finset.range H, (L + 2 * ∑ d ∈ Finset.Ico 1 H, g d) :=
                  Finset.sum_le_sum hpt_le
              _ = (H : ℝ) * L + 2 * (H : ℝ) * ∑ d ∈ Finset.Ico 1 H, g d := by
                  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
    -- Divide by `H ^ 2`.
    have hstep : (H : ℝ) ^ 2 * ‖S‖ ^ 2 ≤
        (L + H) * ((H : ℝ) * L + 2 * (H : ℝ) * ∑ d ∈ Finset.Ico 1 H, g d) := by
      have hsum_nn : 0 ≤ (H : ℝ) * L + 2 * (H : ℝ) * ∑ d ∈ Finset.Ico 1 H, g d := by
        have hg_nn : ∀ d ∈ Finset.Ico 1 H, 0 ≤ g d := fun d _ => by
          simp only [g]; split_ifs <;> positivity
        have := Finset.sum_nonneg hg_nn
        positivity
      calc (H : ℝ) ^ 2 * ‖S‖ ^ 2
          ≤ (K.card : ℝ) * ∑ k ∈ K, ‖∑ h ∈ Finset.range H, z (k + (h : ℤ))‖ ^ 2 := hCS
        _ = (K.card : ℝ) * (∑ h₁ ∈ Finset.range H, ∑ h₂ ∈ Finset.range H,
              ∑ k ∈ K, z (k + (h₁ : ℤ)) * star (z (k + (h₂ : ℤ)))).re := by rw [hexpand]
        _ ≤ (K.card : ℝ) * ((H : ℝ) * L + 2 * (H : ℝ) * ∑ d ∈ Finset.Ico 1 H, g d) :=
            mul_le_mul_of_nonneg_left hdouble_bound (Nat.cast_nonneg _)
        _ ≤ (L + H) * ((H : ℝ) * L + 2 * (H : ℝ) * ∑ d ∈ Finset.Ico 1 H, g d) :=
            mul_le_mul_of_nonneg_right hK_card hsum_nn
    have hH2_pos : (0 : ℝ) < (H : ℝ) ^ 2 := pow_pos hH_pos 2
    refine le_of_mul_le_mul_left ?_ hH2_pos
    calc (H : ℝ) ^ 2 * ‖S‖ ^ 2
        ≤ (L + H) * ((H : ℝ) * L + 2 * (H : ℝ) * ∑ d ∈ Finset.Ico 1 H, g d) := hstep
      _ = (H : ℝ) ^ 2 * (((L + H) / H) * (L + 2 * ∑ d ∈ Finset.Ico 1 H, g d)) := by
          field_simp [hH_pos.ne']
  · -- Empty interval `N < M`: LHS is `0`, RHS is nonneg.
    have hempty : Finset.Icc M N = ∅ := Finset.Icc_eq_empty hMN
    simp only [hempty, Finset.sum_empty, norm_zero, zero_pow (by norm_num : 2 ≠ 0)]
    have hnn : 0 ≤ ∑ h ∈ Finset.Ico 1 H,
        if M + h ≤ N then
          ‖∑ n ∈ Finset.Icc M (N - h), eChar (f (n + h : ℕ) - f (n : ℕ))‖
        else 0 := Finset.sum_nonneg (fun h _ => by split_ifs <;> positivity)
    have hH_pos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast (by omega : 0 < H)
    have hL_nn : 0 ≤ L := Nat.cast_nonneg _
    positivity

/-- Forward difference operator `Δ_h f(t) = f(t + h) - f(t)`. -/
def fwdDiff (h : ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  f (t + h) - f t

private lemma weyl_A_step_uniform {M N N' H : ℕ} (hH1 : 1 ≤ H) (hN' : N' ≤ N)
    (hHL : (H : ℝ) ≤ ((Finset.Icc M N).card : ℝ)) (g : ℝ → ℝ) :
    let L : ℝ := ((Finset.Icc M N).card : ℝ)
    ‖∑ n ∈ Finset.Icc M N', eChar (g n)‖ ^ 2 ≤
      2 * L ^ 2 / (H : ℝ) +
        4 * L / (H : ℝ) * ∑ h ∈ Finset.Ico 1 H,
          if M + h ≤ N' then
            ‖∑ n ∈ Finset.Icc M (N' - h), eChar (fwdDiff h g n)‖
          else 0 := by
  intro L
  have hH_pos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast (by omega : 0 < H)
  have hL_nn : 0 ≤ L := Nat.cast_nonneg _
  have hL' : ((Finset.Icc M N').card : ℝ) ≤ L := by
    dsimp only [L]
    exact_mod_cast Finset.card_le_card (Finset.Icc_subset_Icc_right hN')
  have hbase := weyl_van_der_corput_step (M := M) (N := N') hH1 g
  have hcongr : (∑ h ∈ Finset.Ico 1 H,
      if M + h ≤ N' then
        ‖∑ n ∈ Finset.Icc M (N' - h), eChar (g (n + h : ℕ) - g (n : ℕ))‖
      else 0) =
      ∑ h ∈ Finset.Ico 1 H,
        if M + h ≤ N' then
          ‖∑ n ∈ Finset.Icc M (N' - h), eChar (fwdDiff h g n)‖
        else 0 := by
    refine Finset.sum_congr rfl (fun h _ => ?_)
    split_ifs
    · congr 1; refine Finset.sum_congr rfl (fun n _ => ?_)
      simp only [fwdDiff, Nat.cast_add]
    · rfl
  rw [hcongr] at hbase
  have hsum_nn : 0 ≤ ∑ h ∈ Finset.Ico 1 H,
      if M + h ≤ N' then
        ‖∑ n ∈ Finset.Icc M (N' - h), eChar (fwdDiff h g n)‖
      else 0 := Finset.sum_nonneg (fun h _ => by split_ifs <;> positivity)
  have hfac : (((Finset.Icc M N').card : ℝ) + (H : ℝ)) / (H : ℝ) ≤ 2 * L / (H : ℝ) := by
    gcongr; linarith
  calc ‖∑ n ∈ Finset.Icc M N', eChar (g n)‖ ^ 2
      ≤ ((((Finset.Icc M N').card : ℝ) + H) / H) *
          (((Finset.Icc M N').card : ℝ) + 2 * ∑ h ∈ Finset.Ico 1 H,
            if M + h ≤ N' then
              ‖∑ n ∈ Finset.Icc M (N' - h), eChar (fwdDiff h g n)‖
            else 0) := hbase
    _ ≤ (2 * L / H) * (L + 2 * ∑ h ∈ Finset.Ico 1 H,
          if M + h ≤ N' then
            ‖∑ n ∈ Finset.Icc M (N' - h), eChar (fwdDiff h g n)‖
          else 0) := by gcongr
    _ = 2 * L ^ 2 / H + 4 * L / H * ∑ h ∈ Finset.Ico 1 H,
          if M + h ≤ N' then
            ‖∑ n ∈ Finset.Icc M (N' - h), eChar (fwdDiff h g n)‖
          else 0 := by ring

private lemma weyl_van_der_corput_two_steps {M N H : ℕ} (hH1 : 1 ≤ H)
    (hHL : (H : ℝ) ≤ ((Finset.Icc M N).card : ℝ)) (f : ℝ → ℝ) :
    let L : ℝ := ((Finset.Icc M N).card : ℝ)
    ‖∑ n ∈ Finset.Icc M N, eChar (f n)‖ ^ 4 ≤
      72 * L ^ 4 / (H : ℝ) +
        128 * L ^ 3 / (H : ℝ) ^ 2 *
          ∑ h₁ ∈ Finset.Ico 1 H, ∑ h₂ ∈ Finset.Ico 1 H,
            if M + h₁ + h₂ ≤ N then
              ‖∑ n ∈ Finset.Icc M (N - (h₁ + h₂)), eChar (fwdDiff h₂ (fwdDiff h₁ f) n)‖
            else 0 := by
  intro L
  have hH_pos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast (by omega : 0 < H)
  have hL_nn : 0 ≤ L := Nat.cast_nonneg _
  have hH_ge1 : (1 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH1
  have hcard_Ico : ((Finset.Ico 1 H).card : ℝ) ≤ (H : ℝ) := by
    rw [Nat.card_Ico]; exact_mod_cast Nat.sub_le H 1
  set S1 : ℕ → ℝ := fun h₁ =>
    if M + h₁ ≤ N then ‖∑ n ∈ Finset.Icc M (N - h₁), eChar (fwdDiff h₁ f n)‖ else 0
  set S2 : ℕ → ℕ → ℝ := fun h₁ h₂ =>
    if M + h₁ + h₂ ≤ N then
      ‖∑ n ∈ Finset.Icc M (N - (h₁ + h₂)), eChar (fwdDiff h₂ (fwdDiff h₁ f) n)‖
    else 0
  have h1 : ‖∑ n ∈ Finset.Icc M N, eChar (f n)‖ ^ 2 ≤
      2 * L ^ 2 / H + 4 * L / H * ∑ h₁ ∈ Finset.Ico 1 H, S1 h₁ :=
    weyl_A_step_uniform hH1 le_rfl hHL f
  have hS1_sq : ∀ h₁ ∈ Finset.Ico 1 H,
      S1 h₁ ^ 2 ≤ 2 * L ^ 2 / H + 4 * L / H * ∑ h₂ ∈ Finset.Ico 1 H, S2 h₁ h₂ := by
    intro h₁ _
    simp only [S1]
    split_ifs with hM1
    · have hsub := weyl_A_step_uniform hH1 (Nat.sub_le N h₁) hHL (fwdDiff h₁ f)
      refine hsub.trans_eq ?_
      congr 2
      refine Finset.sum_congr rfl (fun h₂ _ => ?_)
      simp only [S2]
      have hiff : M + h₂ ≤ N - h₁ ↔ M + h₁ + h₂ ≤ N := by omega
      have hsub_eq : N - h₁ - h₂ = N - (h₁ + h₂) := by omega
      by_cases hcond : M + h₁ + h₂ ≤ N
      · rw [if_pos (hiff.mpr hcond), if_pos hcond, hsub_eq]
      · rw [if_neg (fun h => hcond (hiff.mp h)), if_neg hcond]
    · rw [zero_pow (by norm_num : 2 ≠ 0)]
      have hnn : 0 ≤ ∑ h₂ ∈ Finset.Ico 1 H, S2 h₁ h₂ :=
        Finset.sum_nonneg (fun h₂ _ => by simp only [S2]; split_ifs <;> positivity)
      positivity
  set A1 : ℝ := ∑ h₁ ∈ Finset.Ico 1 H, S1 h₁
  set B1 : ℝ := ∑ h₁ ∈ Finset.Ico 1 H, S1 h₁ ^ 2
  set A2 : ℝ := ∑ h₁ ∈ Finset.Ico 1 H, ∑ h₂ ∈ Finset.Ico 1 H, S2 h₁ h₂
  have hsq : ‖∑ n ∈ Finset.Icc M N, eChar (f n)‖ ^ 4 ≤
      2 * (2 * L ^ 2 / H) ^ 2 + 2 * (4 * L / H * A1) ^ 2 := by
    have hpow : ‖∑ n ∈ Finset.Icc M N, eChar (f n)‖ ^ 4 =
        (‖∑ n ∈ Finset.Icc M N, eChar (f n)‖ ^ 2) ^ 2 := by ring
    rw [hpow]
    have hle2 := pow_le_pow_left₀ (sq_nonneg _) h1 2
    nlinarith [sq_nonneg (2 * L ^ 2 / (H : ℝ) - 4 * L / (H : ℝ) * A1)]
  have hcs1 : A1 ^ 2 ≤ (H : ℝ) * B1 :=
    (sq_sum_le_card_mul_sum_sq (s := Finset.Ico 1 H) (f := S1)).trans
      (mul_le_mul_of_nonneg_right hcard_Ico (Finset.sum_nonneg (fun h₁ _ => sq_nonneg _)))
  have hsum_S1 : B1 ≤ 2 * L ^ 2 + 4 * L / H * A2 := by
    calc B1 ≤ ∑ h₁ ∈ Finset.Ico 1 H,
            (2 * L ^ 2 / H + 4 * L / H * ∑ h₂ ∈ Finset.Ico 1 H, S2 h₁ h₂) :=
          Finset.sum_le_sum hS1_sq
      _ = ((Finset.Ico 1 H).card : ℝ) * (2 * L ^ 2 / H) + 4 * L / H * A2 := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
      _ ≤ (H : ℝ) * (2 * L ^ 2 / H) + 4 * L / H * A2 := by gcongr
      _ = 2 * L ^ 2 + 4 * L / H * A2 := by field_simp [hH_pos.ne']
  have hH2_le : 8 * L ^ 4 / (H : ℝ) ^ 2 ≤ 8 * L ^ 4 / (H : ℝ) := by
    rw [div_le_div_iff₀ (pow_pos hH_pos 2) hH_pos]
    have : 0 ≤ 8 * L ^ 4 * (H : ℝ) := by positivity
    nlinarith
  have hmid : 2 * (4 * L / H * A1) ^ 2 ≤ 32 * L ^ 2 / H * B1 := by
    calc 2 * (4 * L / H * A1) ^ 2 = (32 * L ^ 2 / H ^ 2) * A1 ^ 2 := by ring
      _ ≤ (32 * L ^ 2 / H ^ 2) * ((H : ℝ) * B1) := by gcongr
      _ = 32 * L ^ 2 / H * B1 := by field_simp [hH_pos.ne']
  have hterm2 : 32 * L ^ 2 / H * B1 ≤ 64 * L ^ 4 / H + 128 * L ^ 3 / H ^ 2 * A2 := by
    calc 32 * L ^ 2 / H * B1
        ≤ 32 * L ^ 2 / H * (2 * L ^ 2 + 4 * L / H * A2) :=
          mul_le_mul_of_nonneg_left hsum_S1 (by positivity)
      _ = 64 * L ^ 4 / H + 128 * L ^ 3 / H ^ 2 * A2 := by ring
  have hterm1 : 2 * (2 * L ^ 2 / (H : ℝ)) ^ 2 = 8 * L ^ 4 / (H : ℝ) ^ 2 := by ring
  have hsum72 : 8 * L ^ 4 / (H : ℝ) + 64 * L ^ 4 / (H : ℝ) = 72 * L ^ 4 / (H : ℝ) := by ring
  linarith

/-- Three iterations of the Weyl–van der Corput A-process with uniform parameter `1 ≤ H ≤ L`. -/
theorem weyl_van_der_corput_three_steps {M N H : ℕ} (hH1 : 1 ≤ H)
    (hHL : (H : ℝ) ≤ ((Finset.Icc M N).card : ℝ)) (f : ℝ → ℝ) :
    let L : ℝ := ((Finset.Icc M N).card : ℝ)
    ‖∑ n ∈ Finset.Icc M N, eChar (f n)‖ ^ 8 ≤
      75904 * L ^ 8 / (H : ℝ) +
        131072 * L ^ 7 / (H : ℝ) ^ 3 *
          ∑ h₁ ∈ Finset.Ico 1 H, ∑ h₂ ∈ Finset.Ico 1 H, ∑ h₃ ∈ Finset.Ico 1 H,
            if M + h₁ + h₂ + h₃ ≤ N then
              ‖∑ n ∈ Finset.Icc M (N - (h₁ + h₂ + h₃)),
                eChar (fwdDiff h₃ (fwdDiff h₂ (fwdDiff h₁ f)) n)‖
            else 0 := by
  intro L
  have hH_pos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast (by omega : 0 < H)
  have hL_nn : 0 ≤ L := Nat.cast_nonneg _
  have hH_ge1 : (1 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH1
  have hcard_Ico : ((Finset.Ico 1 H).card : ℝ) ≤ (H : ℝ) := by
    rw [Nat.card_Ico]; exact_mod_cast Nat.sub_le H 1
  set S2 : ℕ → ℕ → ℝ := fun h₁ h₂ =>
    if M + h₁ + h₂ ≤ N then
      ‖∑ n ∈ Finset.Icc M (N - (h₁ + h₂)), eChar (fwdDiff h₂ (fwdDiff h₁ f) n)‖
    else 0
  set S3 : ℕ → ℕ → ℕ → ℝ := fun h₁ h₂ h₃ =>
    if M + h₁ + h₂ + h₃ ≤ N then
      ‖∑ n ∈ Finset.Icc M (N - (h₁ + h₂ + h₃)),
        eChar (fwdDiff h₃ (fwdDiff h₂ (fwdDiff h₁ f)) n)‖
    else 0
  have h4 : ‖∑ n ∈ Finset.Icc M N, eChar (f n)‖ ^ 4 ≤
      72 * L ^ 4 / H + 128 * L ^ 3 / H ^ 2 *
        ∑ h₁ ∈ Finset.Ico 1 H, ∑ h₂ ∈ Finset.Ico 1 H, S2 h₁ h₂ :=
    weyl_van_der_corput_two_steps hH1 hHL f
  have hS2_sq : ∀ h₁ ∈ Finset.Ico 1 H, ∀ h₂ ∈ Finset.Ico 1 H,
      S2 h₁ h₂ ^ 2 ≤ 2 * L ^ 2 / H + 4 * L / H * ∑ h₃ ∈ Finset.Ico 1 H, S3 h₁ h₂ h₃ := by
    intro h₁ _ h₂ _
    simp only [S2]
    split_ifs with hM12
    · have hsub :=
        weyl_A_step_uniform hH1 (Nat.sub_le N (h₁ + h₂)) hHL (fwdDiff h₂ (fwdDiff h₁ f))
      refine hsub.trans_eq ?_
      congr 2
      refine Finset.sum_congr rfl (fun h₃ _ => ?_)
      simp only [S3]
      have hiff : M + h₃ ≤ N - (h₁ + h₂) ↔ M + h₁ + h₂ + h₃ ≤ N := by omega
      have hsub_eq : N - (h₁ + h₂) - h₃ = N - (h₁ + h₂ + h₃) := by omega
      by_cases hcond : M + h₁ + h₂ + h₃ ≤ N
      · rw [if_pos (hiff.mpr hcond), if_pos hcond, hsub_eq]
      · rw [if_neg (fun h => hcond (hiff.mp h)), if_neg hcond]
    · rw [zero_pow (by norm_num : 2 ≠ 0)]
      have hnn : 0 ≤ ∑ h₃ ∈ Finset.Ico 1 H, S3 h₁ h₂ h₃ :=
        Finset.sum_nonneg (fun h₃ _ => by simp only [S3]; split_ifs <;> positivity)
      positivity
  set A2 : ℝ := ∑ h₁ ∈ Finset.Ico 1 H, ∑ h₂ ∈ Finset.Ico 1 H, S2 h₁ h₂
  set B2 : ℝ := ∑ h₁ ∈ Finset.Ico 1 H, ∑ h₂ ∈ Finset.Ico 1 H, S2 h₁ h₂ ^ 2
  set A3 : ℝ := ∑ h₁ ∈ Finset.Ico 1 H, ∑ h₂ ∈ Finset.Ico 1 H, ∑ h₃ ∈ Finset.Ico 1 H, S3 h₁ h₂ h₃
  have hsq8 : ‖∑ n ∈ Finset.Icc M N, eChar (f n)‖ ^ 8 ≤
      2 * (72 * L ^ 4 / H) ^ 2 + 2 * (128 * L ^ 3 / H ^ 2 * A2) ^ 2 := by
    have hpow : ‖∑ n ∈ Finset.Icc M N, eChar (f n)‖ ^ 8 =
        (‖∑ n ∈ Finset.Icc M N, eChar (f n)‖ ^ 4) ^ 2 := by ring
    rw [hpow]
    have hle := pow_le_pow_left₀ (by positivity) h4 2
    nlinarith [sq_nonneg (72 * L ^ 4 / (H : ℝ) - 128 * L ^ 3 / (H : ℝ) ^ 2 * A2)]
  have hcs2 : A2 ^ 2 ≤ (H : ℝ) ^ 2 * B2 := by
    have hprod : A2 = ∑ p ∈ Finset.Ico 1 H ×ˢ Finset.Ico 1 H, S2 p.1 p.2 :=
      (Finset.sum_product (s := Finset.Ico 1 H) (t := Finset.Ico 1 H)
        (f := fun p : ℕ × ℕ => S2 p.1 p.2)).symm
    have hprod_sq : B2 = ∑ p ∈ Finset.Ico 1 H ×ˢ Finset.Ico 1 H, S2 p.1 p.2 ^ 2 :=
      (Finset.sum_product (s := Finset.Ico 1 H) (t := Finset.Ico 1 H)
        (f := fun p : ℕ × ℕ => S2 p.1 p.2 ^ 2)).symm
    rw [hprod, hprod_sq]
    refine (sq_sum_le_card_mul_sum_sq (s := Finset.Ico 1 H ×ˢ Finset.Ico 1 H)
      (f := fun p => S2 p.1 p.2)).trans ?_
    have hcard_prod : ((Finset.Ico 1 H ×ˢ Finset.Ico 1 H).card : ℝ) ≤ (H : ℝ) ^ 2 := by
      rw [Finset.card_product, Nat.cast_mul, sq]
      exact mul_le_mul hcard_Ico hcard_Ico (Nat.cast_nonneg _) hH_pos.le
    exact mul_le_mul_of_nonneg_right hcard_prod (Finset.sum_nonneg (fun p _ => sq_nonneg _))
  have hsum_S2 : B2 ≤ 2 * (H : ℝ) * L ^ 2 + 4 * L / H * A3 := by
    calc B2 ≤ ∑ h₁ ∈ Finset.Ico 1 H, ∑ h₂ ∈ Finset.Ico 1 H,
            (2 * L ^ 2 / H + 4 * L / H * ∑ h₃ ∈ Finset.Ico 1 H, S3 h₁ h₂ h₃) :=
          Finset.sum_le_sum (fun h₁ hh₁ => Finset.sum_le_sum (fun h₂ hh₂ => hS2_sq h₁ hh₁ h₂ hh₂))
      _ = ((Finset.Ico 1 H).card : ℝ) * (((Finset.Ico 1 H).card : ℝ) * (2 * L ^ 2 / H)) +
            4 * L / H * A3 := by
          simp_rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]; rfl
      _ ≤ (H : ℝ) * ((H : ℝ) * (2 * L ^ 2 / H)) + 4 * L / H * A3 := by gcongr
      _ = 2 * (H : ℝ) * L ^ 2 + 4 * L / H * A3 := by field_simp [hH_pos.ne']
  have hmid2 : 2 * (128 * L ^ 3 / H ^ 2 * A2) ^ 2 ≤ 32768 * L ^ 6 / H ^ 2 * B2 := by
    calc 2 * (128 * L ^ 3 / H ^ 2 * A2) ^ 2 = (32768 * L ^ 6 / H ^ 4) * A2 ^ 2 := by ring
      _ ≤ (32768 * L ^ 6 / H ^ 4) * ((H : ℝ) ^ 2 * B2) := by gcongr
      _ = 32768 * L ^ 6 / H ^ 2 * B2 := by field_simp [hH_pos.ne']
  have hterm2_8 : 32768 * L ^ 6 / H ^ 2 * B2 ≤
      65536 * L ^ 8 / H + 131072 * L ^ 7 / H ^ 3 * A3 := by
    calc 32768 * L ^ 6 / H ^ 2 * B2
        ≤ 32768 * L ^ 6 / H ^ 2 * (2 * (H : ℝ) * L ^ 2 + 4 * L / H * A3) :=
          mul_le_mul_of_nonneg_left hsum_S2 (by positivity)
      _ = 65536 * L ^ 8 / H + 131072 * L ^ 7 / H ^ 3 * A3 := by field_simp [hH_pos.ne']; ring
  have hterm1_8 : 2 * (72 * L ^ 4 / (H : ℝ)) ^ 2 ≤ 10368 * L ^ 8 / (H : ℝ) := by
    have heq : 2 * (72 * L ^ 4 / (H : ℝ)) ^ 2 = 10368 * L ^ 8 / (H : ℝ) ^ 2 := by ring
    rw [heq, div_le_div_iff₀ (pow_pos hH_pos 2) hH_pos]
    have : 0 ≤ 10368 * L ^ 8 * (H : ℝ) := by positivity
    nlinarith
  have hsum75904 : 10368 * L ^ 8 / (H : ℝ) + 65536 * L ^ 8 / (H : ℝ) = 75904 * L ^ 8 / (H : ℝ) := by
    ring
  linarith

/-! ## Part 4: Forward-Difference Derivative Bounds and Weyl `k = 5` Inequality -/

lemma contDiffAt_iteratedDeriv {m i : ℕ} {n : WithTop ℕ∞} {f : ℝ → ℝ} {t : ℝ}
    (hf : ContDiffAt ℝ n f t) (hmn : (m : WithTop ℕ∞) + i ≤ n) :
    ContDiffAt ℝ m (iteratedDeriv i f) t := by
  have h : iteratedDeriv i f =
      (ContinuousMultilinearMap.piFieldEquiv ℝ (Fin i) ℝ).symm ∘ iteratedFDeriv ℝ i f := by
    ext x; rfl
  rw [h]
  exact ((ContinuousMultilinearMap.piFieldEquiv ℝ (Fin i) ℝ).symm.contDiff.contDiffAt).comp t
    (hf.iteratedFDeriv_right hmn)

lemma hasDerivAt_iteratedDeriv {i : ℕ} {n : WithTop ℕ∞} {f : ℝ → ℝ} {t : ℝ}
    (hf : ContDiffAt ℝ n f t) (hmn : (1 : WithTop ℕ∞) + i ≤ n) :
    HasDerivAt (iteratedDeriv i f) (iteratedDeriv (i + 1) f t) t := by
  rw [iteratedDeriv_succ]
  have hcd : ContDiffAt ℝ (1 : ℕ) (iteratedDeriv i f) t :=
    contDiffAt_iteratedDeriv (m := 1) hf (by simpa using hmn)
  exact (hcd.differentiableAt (by norm_num)).hasDerivAt

lemma iteratedDeriv_fwdDiff {m : ℕ} {h t : ℝ} {f : ℝ → ℝ}
    (hf1 : ContDiffAt ℝ m f (t + h)) (hf2 : ContDiffAt ℝ m f t) :
    iteratedDeriv m (fwdDiff h f) t = iteratedDeriv m f (t + h) - iteratedDeriv m f t := by
  have heq : fwdDiff h f = (fun s => f (s + h)) - f := rfl
  rw [heq]
  have hshift : ContDiffAt ℝ m (fun s => f (s + h)) t :=
    hf1.comp t (contDiffAt_id.add contDiffAt_const)
  rw [iteratedDeriv_sub hshift hf2]
  congr 1
  exact congr_fun (iteratedDeriv_comp_add_const m f h) t

lemma fwdDiff_contDiffAt {m : ℕ} {h t : ℝ} {f : ℝ → ℝ}
    (hf1 : ContDiffAt ℝ m f (t + h)) (hf2 : ContDiffAt ℝ m f t) :
    ContDiffAt ℝ m (fwdDiff h f) t :=
  (hf1.comp t (contDiffAt_id.add contDiffAt_const)).sub hf2

lemma fwdDiff_iteratedDeriv_bounds {m : ℕ} {a b d lo hi : ℝ} {f : ℝ → ℝ}
    (hd : 0 < d) (_hab : a ≤ b - d)
    (hf : ∀ t ∈ Set.Icc a b, ContDiffAt ℝ (m + 1) f t)
    (hbounds : ∀ t ∈ Set.Icc a b,
      lo ≤ |iteratedDeriv (m + 1) f t| ∧ |iteratedDeriv (m + 1) f t| ≤ hi) :
    (∀ t ∈ Set.Icc a (b - d), ContDiffAt ℝ m (fwdDiff d f) t) ∧
    (∀ t ∈ Set.Icc a (b - d),
      d * lo ≤ |iteratedDeriv m (fwdDiff d f) t| ∧
      |iteratedDeriv m (fwdDiff d f) t| ≤ d * hi) := by
  refine ⟨fun t ht => ?_, fun t ht => ?_⟩
  · have h1 : ContDiffAt ℝ (m + 1) f (t + d) :=
      hf (t + d) ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have h2 : ContDiffAt ℝ (m + 1) f t := hf t ⟨ht.1, by linarith [ht.2]⟩
    exact fwdDiff_contDiffAt (h1.of_le (by norm_cast; omega)) (h2.of_le (by norm_cast; omega))
  · have hsub : Set.Icc t (t + d) ⊆ Set.Icc a b :=
      fun s hs => ⟨by linarith [ht.1, hs.1], by linarith [ht.2, hs.2]⟩
    have h1 : ContDiffAt ℝ m f (t + d) :=
      (hf (t + d) (hsub ⟨by linarith, le_rfl⟩)).of_le (by norm_cast; omega)
    have h2 : ContDiffAt ℝ m f t :=
      (hf t (hsub ⟨le_rfl, by linarith⟩)).of_le (by norm_cast; omega)
    rw [iteratedDeriv_fwdDiff h1 h2]
    have hderiv : ∀ s ∈ Set.Icc t (t + d),
        HasDerivAt (iteratedDeriv m f) (iteratedDeriv (m + 1) f s) s := by
      intro s hs
      exact hasDerivAt_iteratedDeriv (hf s (hsub hs)) (by norm_cast; omega)
    have hcont : ContinuousOn (iteratedDeriv m f) (Set.Icc t (t + d)) :=
      fun s hs => (hderiv s hs).continuousAt.continuousWithinAt
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (iteratedDeriv m f)
      (iteratedDeriv (m + 1) f) (by linarith : t < t + d) hcont
      (fun s hs => hderiv s (Set.Ioo_subset_Icc_self hs))
    have heq :
        iteratedDeriv m f (t + d) - iteratedDeriv m f t = d * iteratedDeriv (m + 1) f ξ := by
      have hden : t + d - t = d := by ring
      rw [hden] at hslope
      have := (eq_div_iff hd.ne').mp hslope
      linarith
    rw [heq, abs_mul, abs_of_pos hd]
    have ⟨hlo, hhi⟩ := hbounds ξ (hsub (Set.Ioo_subset_Icc_self hξ))
    exact ⟨mul_le_mul_of_nonneg_left hlo hd.le, mul_le_mul_of_nonneg_left hhi hd.le⟩

private lemma weyl_triple_sum_part1 {H : ℕ} {lam : ℝ} (hH1 : 1 ≤ H) (hlam : 0 < lam) :
    ∑ h₁ ∈ Finset.Ico 1 H, ∑ h₂ ∈ Finset.Ico 1 H, ∑ h₃ ∈ Finset.Ico 1 H,
      Real.sqrt ((h₁ : ℝ) * (h₂ : ℝ) * (h₃ : ℝ) * lam) ≤
    (H : ℝ) ^ (9 / 2 : ℝ) * Real.sqrt lam := by
  have hH_pos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast (by omega : 0 < H)
  have hpt : ∀ h₁ ∈ Finset.Ico 1 H, ∀ h₂ ∈ Finset.Ico 1 H, ∀ h₃ ∈ Finset.Ico 1 H,
      Real.sqrt ((h₁ : ℝ) * (h₂ : ℝ) * (h₃ : ℝ) * lam) ≤
        (H : ℝ) ^ (3 / 2 : ℝ) * Real.sqrt lam := by
    intro h₁ hh₁ h₂ hh₂ h₃ hh₃
    have h1 : (h₁ : ℝ) ≤ (H : ℝ) := by exact_mod_cast (Finset.mem_Ico.mp hh₁).2.le
    have h2 : (h₂ : ℝ) ≤ (H : ℝ) := by exact_mod_cast (Finset.mem_Ico.mp hh₂).2.le
    have h3 : (h₃ : ℝ) ≤ (H : ℝ) := by exact_mod_cast (Finset.mem_Ico.mp hh₃).2.le
    rw [Real.sqrt_mul (by positivity)]
    gcongr
    calc Real.sqrt ((h₁ : ℝ) * (h₂ : ℝ) * (h₃ : ℝ))
        ≤ Real.sqrt ((H : ℝ) * (H : ℝ) * (H : ℝ)) := by gcongr
      _ = (H : ℝ) ^ (3 / 2 : ℝ) := by
          rw [Real.sqrt_eq_rpow, show (H : ℝ) * (H : ℝ) * (H : ℝ) = (H : ℝ) ^ (3 : ℕ) by ring,
            ← Real.rpow_natCast, ← Real.rpow_mul hH_pos.le]
          norm_num
  have hcard_Ico : ((Finset.Ico 1 H).card : ℝ) ≤ (H : ℝ) := by
    rw [Nat.card_Ico]; exact_mod_cast Nat.sub_le H 1
  have hHpow : (H : ℝ) * ((H : ℝ) * ((H : ℝ) * (H : ℝ) ^ (3 / 2 : ℝ))) = (H : ℝ) ^ (9 / 2 : ℝ) := by
    have h3 : (H : ℝ) * ((H : ℝ) * (H : ℝ)) = (H : ℝ) ^ (3 : ℝ) := by
      rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
    calc (H : ℝ) * ((H : ℝ) * ((H : ℝ) * (H : ℝ) ^ (3 / 2 : ℝ)))
        = ((H : ℝ) * ((H : ℝ) * (H : ℝ))) * (H : ℝ) ^ (3 / 2 : ℝ) := by ring
      _ = (H : ℝ) ^ (3 : ℝ) * (H : ℝ) ^ (3 / 2 : ℝ) := by rw [h3]
      _ = (H : ℝ) ^ ((3 : ℝ) + 3 / 2) := (Real.rpow_add hH_pos _ _).symm
      _ = (H : ℝ) ^ (9 / 2 : ℝ) := by norm_num
  calc ∑ h₁ ∈ Finset.Ico 1 H, ∑ h₂ ∈ Finset.Ico 1 H, ∑ h₃ ∈ Finset.Ico 1 H,
          Real.sqrt ((h₁ : ℝ) * (h₂ : ℝ) * (h₃ : ℝ) * lam)
      ≤ ∑ _h₁ ∈ Finset.Ico 1 H, ∑ _h₂ ∈ Finset.Ico 1 H, ∑ _h₃ ∈ Finset.Ico 1 H,
          ((H : ℝ) ^ (3 / 2 : ℝ) * Real.sqrt lam) :=
        Finset.sum_le_sum (fun h₁ hh₁ => Finset.sum_le_sum (fun h₂ hh₂ =>
          Finset.sum_le_sum (fun h₃ hh₃ => hpt h₁ hh₁ h₂ hh₂ h₃ hh₃)))
    _ = ((Finset.Ico 1 H).card : ℝ) * (((Finset.Ico 1 H).card : ℝ) *
          (((Finset.Ico 1 H).card : ℝ) * ((H : ℝ) ^ (3 / 2 : ℝ) * Real.sqrt lam))) := by
        simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (H : ℝ) * ((H : ℝ) * ((H : ℝ) * ((H : ℝ) ^ (3 / 2 : ℝ) * Real.sqrt lam))) := by gcongr
    _ = ((H : ℝ) * ((H : ℝ) * ((H : ℝ) * (H : ℝ) ^ (3 / 2 : ℝ)))) * Real.sqrt lam := by ring
    _ = (H : ℝ) ^ (9 / 2 : ℝ) * Real.sqrt lam := by rw [hHpow]

private lemma weyl_triple_sum_part2 {H : ℕ} {lam : ℝ} (hH1 : 1 ≤ H) (hlam : 0 < lam) :
    ∑ h₁ ∈ Finset.Ico 1 H, ∑ h₂ ∈ Finset.Ico 1 H, ∑ h₃ ∈ Finset.Ico 1 H,
      1 / Real.sqrt ((h₁ : ℝ) * (h₂ : ℝ) * (h₃ : ℝ) * lam) ≤
    8 * (H : ℝ) ^ (3 / 2 : ℝ) / Real.sqrt lam := by
  have hH_pos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast (by omega : 0 < H)
  let a : ℕ → ℝ := fun h => (h : ℝ) ^ (-(1 : ℝ) / 2)
  let S : ℝ := ∑ h ∈ Finset.Ico 1 H, a h
  have hfactor : ∀ h₁ h₂ h₃ : ℕ,
      1 / Real.sqrt ((h₁ : ℝ) * (h₂ : ℝ) * (h₃ : ℝ) * lam) =
        a h₁ * (a h₂ * (a h₃ * (1 / Real.sqrt lam))) := by
    intro h₁ h₂ h₃
    rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
      Real.sqrt_mul (by positivity)]
    simp only [a, show (-(1 : ℝ) / 2) = -((1 : ℝ) / 2) by ring, Real.rpow_neg (Nat.cast_nonneg _),
      ← Real.sqrt_eq_rpow]
    ring
  have hrew : ∑ h₁ ∈ Finset.Ico 1 H, ∑ h₂ ∈ Finset.Ico 1 H, ∑ h₃ ∈ Finset.Ico 1 H,
        1 / Real.sqrt ((h₁ : ℝ) * (h₂ : ℝ) * (h₃ : ℝ) * lam) =
      S * (S * (S * (1 / Real.sqrt lam))) := by
    calc ∑ h₁ ∈ Finset.Ico 1 H, ∑ h₂ ∈ Finset.Ico 1 H, ∑ h₃ ∈ Finset.Ico 1 H,
            1 / Real.sqrt ((h₁ : ℝ) * (h₂ : ℝ) * (h₃ : ℝ) * lam)
        = ∑ h₁ ∈ Finset.Ico 1 H, ∑ h₂ ∈ Finset.Ico 1 H, ∑ h₃ ∈ Finset.Ico 1 H,
            a h₁ * (a h₂ * (a h₃ * (1 / Real.sqrt lam))) := by
          simp_rw [hfactor]
      _ = ∑ h₁ ∈ Finset.Ico 1 H, a h₁ *
            (∑ h₂ ∈ Finset.Ico 1 H, a h₂ *
              (∑ h₃ ∈ Finset.Ico 1 H, a h₃ * (1 / Real.sqrt lam))) := by
          simp_rw [← Finset.mul_sum]
      _ = S * (S * (S * (1 / Real.sqrt lam))) := by
          simp_rw [← Finset.sum_mul]; rfl
  rw [hrew]
  have h1d : S ≤ 2 * Real.sqrt H := sum_rpow_neg_half_le H
  have h1d_nn : 0 ≤ S := Finset.sum_nonneg (fun h _ => by positivity)
  have hcube : S * (S * S) ≤ (2 * Real.sqrt H) * ((2 * Real.sqrt H) * (2 * Real.sqrt H)) := by
    gcongr
  have h8 : (2 * Real.sqrt H) * ((2 * Real.sqrt H) * (2 * Real.sqrt H)) =
      8 * (H : ℝ) ^ (3 / 2 : ℝ) := by
    rw [Real.sqrt_eq_rpow]
    have : (H : ℝ) ^ (1 / 2 : ℝ) * ((H : ℝ) ^ (1 / 2 : ℝ) * (H : ℝ) ^ (1 / 2 : ℝ)) =
        (H : ℝ) ^ (3 / 2 : ℝ) := by
      rw [← Real.rpow_add hH_pos, ← Real.rpow_add hH_pos]; norm_num
    linarith
  calc S * (S * (S * (1 / Real.sqrt lam)))
      = (S * (S * S)) * (1 / Real.sqrt lam) := by ring
    _ ≤ (8 * (H : ℝ) ^ (3 / 2 : ℝ)) * (1 / Real.sqrt lam) := by
        rw [← h8]; exact mul_le_mul_of_nonneg_right hcube (by positivity)
    _ = 8 * (H : ℝ) ^ (3 / 2 : ℝ) / Real.sqrt lam := by ring

private lemma add_pow8_le_pow8_add {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a ^ 8 + b ^ 8 ≤ (a + b) ^ 8 := by
  have h1 : a ^ 2 + b ^ 2 ≤ (a + b) ^ 2 := by nlinarith
  have h2 : a ^ 4 + b ^ 4 ≤ (a ^ 2 + b ^ 2) ^ 2 := by nlinarith [sq_nonneg a, sq_nonneg b]
  have h3 : a ^ 8 + b ^ 8 ≤ (a ^ 4 + b ^ 4) ^ 2 := by
    have : 0 ≤ a ^ 4 := by positivity
    have : 0 ≤ b ^ 4 := by positivity
    nlinarith
  have h4 : (a ^ 4 + b ^ 4) ^ 2 ≤ ((a ^ 2 + b ^ 2) ^ 2) ^ 2 :=
    pow_le_pow_left₀ (by positivity) h2 2
  have h5 : ((a ^ 2 + b ^ 2) ^ 2) ^ 2 ≤ (((a + b) ^ 2) ^ 2) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ (by positivity) h1 2) 2
  have h6 : (((a + b) ^ 2) ^ 2) ^ 2 = (a + b) ^ 8 := by ring
  linarith

private lemma weyl_fifth_deriv_algebra {S L lam eta : ℝ} {H : ℕ}
    (_hS : 0 ≤ S) (hL : 0 < L) (hlam : 0 < lam) (heta : 1 ≤ eta) (hH1 : 1 ≤ H)
    (hH_le : (H : ℝ) ≤ lam ^ (-(1 : ℝ) / 5)) (hX_le : lam ^ (-(1 : ℝ) / 5) ≤ 2 * (H : ℝ))
    (hbound : S ^ 8 ≤ 75904 * L ^ 8 / (H : ℝ) +
      131072 * L ^ 7 / (H : ℝ) ^ 3 *
        (13 * eta * L * ((H : ℝ) ^ (9 / 2 : ℝ) * Real.sqrt lam) +
          13 * (8 * (H : ℝ) ^ (3 / 2 : ℝ) / Real.sqrt lam))) :
    S ≤ 10 * eta ^ ((1 : ℝ) / 8) * L *
      (lam ^ ((1 : ℝ) / 40) + (lam * L ^ (5 : ℕ)) ^ (-(1 : ℝ) / 40)) := by
  set X : ℝ := lam ^ (-(1 : ℝ) / 5)
  have hH_pos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast (by omega : 0 < H)
  have hX_pos : 0 < X := by positivity
  have ht1 : 75904 * L ^ 8 / (H : ℝ) ≤ 151808 * eta * L ^ 8 * lam ^ ((1 : ℝ) / 5) := by
    have hinv : 1 / (H : ℝ) ≤ 2 * lam ^ ((1 : ℝ) / 5) := by
      have h1 : 1 / (H : ℝ) ≤ 2 / X := by
        rw [div_le_div_iff₀ hH_pos hX_pos]; linarith
      have h2 : 2 / X = 2 * lam ^ ((1 : ℝ) / 5) := by
        simp only [X, show (-(1 : ℝ) / 5) = -((1 : ℝ) / 5) by ring, Real.rpow_neg hlam.le,
          div_inv_eq_mul]
      linarith
    calc 75904 * L ^ 8 / (H : ℝ) = 75904 * L ^ 8 * (1 / (H : ℝ)) := by ring
      _ ≤ 75904 * L ^ 8 * (2 * lam ^ ((1 : ℝ) / 5)) := by gcongr
      _ = 151808 * L ^ 8 * lam ^ ((1 : ℝ) / 5) := by ring
      _ ≤ 151808 * eta * L ^ 8 * lam ^ ((1 : ℝ) / 5) := by
          have : 0 ≤ 151808 * L ^ 8 * lam ^ ((1 : ℝ) / 5) := by positivity
          nlinarith
  have ht2 :
      131072 * L ^ 7 / (H : ℝ) ^ 3 * (13 * eta * L * ((H : ℝ) ^ (9 / 2 : ℝ) * Real.sqrt lam)) ≤
      1703936 * eta * L ^ 8 * lam ^ ((1 : ℝ) / 5) := by
    have hHpow : (H : ℝ) ^ (9 / 2 : ℝ) / (H : ℝ) ^ 3 = (H : ℝ) ^ (3 / 2 : ℝ) := by
      rw [← Real.rpow_natCast (H : ℝ) 3, ← Real.rpow_sub hH_pos]; norm_num
    have hH_bd : (H : ℝ) ^ (3 / 2 : ℝ) * Real.sqrt lam ≤ lam ^ ((1 : ℝ) / 5) := by
      calc (H : ℝ) ^ (3 / 2 : ℝ) * Real.sqrt lam
          ≤ X ^ (3 / 2 : ℝ) * Real.sqrt lam := by gcongr
        _ = lam ^ ((1 : ℝ) / 5) := by
            simp only [X, Real.sqrt_eq_rpow]
            rw [← Real.rpow_mul hlam.le, ← Real.rpow_add hlam]; norm_num
    calc 131072 * L ^ 7 / (H : ℝ) ^ 3 * (13 * eta * L * ((H : ℝ) ^ (9 / 2 : ℝ) * Real.sqrt lam))
        = 1703936 * eta * L ^ 8 * (((H : ℝ) ^ (9 / 2 : ℝ) / (H : ℝ) ^ 3) * Real.sqrt lam) := by
          ring
      _ = 1703936 * eta * L ^ 8 * ((H : ℝ) ^ (3 / 2 : ℝ) * Real.sqrt lam) := by rw [hHpow]
      _ ≤ 1703936 * eta * L ^ 8 * lam ^ ((1 : ℝ) / 5) := by gcongr
  have ht3 : 131072 * L ^ 7 / (H : ℝ) ^ 3 * (13 * (8 * (H : ℝ) ^ (3 / 2 : ℝ) / Real.sqrt lam)) ≤
      50000000 * eta * L ^ 8 * (lam * L ^ (5 : ℕ)) ^ (-(1 : ℝ) / 5) := by
    have hHpow : (H : ℝ) ^ (3 / 2 : ℝ) / (H : ℝ) ^ 3 = (H : ℝ) ^ (-(3 : ℝ) / 2) := by
      rw [← Real.rpow_natCast (H : ℝ) 3, ← Real.rpow_sub hH_pos]; norm_num
    have hH_bd : (H : ℝ) ^ (-(3 : ℝ) / 2) / Real.sqrt lam ≤ 3 * lam ^ (-(1 : ℝ) / 5) := by
      have hhalf : X / 2 ≤ (H : ℝ) := by linarith
      have hpow_le : (H : ℝ) ^ (-(3 : ℝ) / 2) ≤ (X / 2) ^ (-(3 : ℝ) / 2) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hhalf (by norm_num)
      have h2pow : (2 : ℝ) ^ (3 / 2 : ℝ) ≤ 3 := by
        have hsq : ((2 : ℝ) ^ (3 / 2 : ℝ)) ^ 2 ≤ 3 ^ 2 := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
        nlinarith [Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (3 / 2 : ℝ)]
      have hrew : (X / 2) ^ (-(3 : ℝ) / 2) / Real.sqrt lam =
          (2 : ℝ) ^ (3 / 2 : ℝ) * lam ^ (-(1 : ℝ) / 5) := by
        have h2pow_eq : (2 : ℝ) ^ (-(3 : ℝ) / 2) = ((2 : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by
          rw [show (-(3 : ℝ) / 2) = -(3 / 2 : ℝ) by ring, Real.rpow_neg (by norm_num)]
        have hXpow_eq : X ^ (-(3 : ℝ) / 2) / Real.sqrt lam = lam ^ (-(1 : ℝ) / 5) := by
          simp only [X, Real.sqrt_eq_rpow]
          rw [← Real.rpow_mul hlam.le, ← Real.rpow_sub hlam]
          norm_num
        rw [Real.div_rpow hX_pos.le (by norm_num : (0 : ℝ) ≤ 2), h2pow_eq, div_inv_eq_mul,
          mul_div_right_comm, hXpow_eq, mul_comm]
      calc (H : ℝ) ^ (-(3 : ℝ) / 2) / Real.sqrt lam
          ≤ (X / 2) ^ (-(3 : ℝ) / 2) / Real.sqrt lam := by gcongr
        _ = (2 : ℝ) ^ (3 / 2 : ℝ) * lam ^ (-(1 : ℝ) / 5) := hrew
        _ ≤ 3 * lam ^ (-(1 : ℝ) / 5) := by gcongr
    have hLrew : L ^ 7 * lam ^ (-(1 : ℝ) / 5) = L ^ 8 * (lam * L ^ (5 : ℕ)) ^ (-(1 : ℝ) / 5) := by
      rw [Real.mul_rpow hlam.le (pow_nonneg hL.le 5), ← Real.rpow_natCast L 5,
        ← Real.rpow_mul hL.le]
      norm_num
      rw [Real.rpow_neg_one]
      field_simp [hL.ne']
    calc 131072 * L ^ 7 / (H : ℝ) ^ 3 * (13 * (8 * (H : ℝ) ^ (3 / 2 : ℝ) / Real.sqrt lam))
        = 13631488 * L ^ 7 * (((H : ℝ) ^ (3 / 2 : ℝ) / (H : ℝ) ^ 3) / Real.sqrt lam) := by ring
      _ = 13631488 * L ^ 7 * ((H : ℝ) ^ (-(3 : ℝ) / 2) / Real.sqrt lam) := by rw [hHpow]
      _ ≤ 13631488 * L ^ 7 * (3 * lam ^ (-(1 : ℝ) / 5)) := by gcongr
      _ = 40894464 * (L ^ 7 * lam ^ (-(1 : ℝ) / 5)) := by ring
      _ = 40894464 * L ^ 8 * (lam * L ^ (5 : ℕ)) ^ (-(1 : ℝ) / 5) := by rw [hLrew]; ring
      _ ≤ 50000000 * eta * L ^ 8 * (lam * L ^ (5 : ℕ)) ^ (-(1 : ℝ) / 5) := by
          have : 0 ≤ L ^ 8 * (lam * L ^ (5 : ℕ)) ^ (-(1 : ℝ) / 5) := by positivity
          nlinarith
  have hsum8 : S ^ 8 ≤
      10 ^ 8 * eta * L ^ 8 * (lam ^ ((1 : ℝ) / 5) + (lam * L ^ (5 : ℕ)) ^ (-(1 : ℝ) / 5)) := by
    have hnn1 : 0 ≤ eta * L ^ 8 * lam ^ ((1 : ℝ) / 5) := by positivity
    have hnn2 : 0 ≤ eta * L ^ 8 * (lam * L ^ (5 : ℕ)) ^ (-(1 : ℝ) / 5) := by positivity
    have hexp : 131072 * L ^ 7 / (H : ℝ) ^ 3 *
        (13 * eta * L * ((H : ℝ) ^ (9 / 2 : ℝ) * Real.sqrt lam) +
          13 * (8 * (H : ℝ) ^ (3 / 2 : ℝ) / Real.sqrt lam)) =
      131072 * L ^ 7 / (H : ℝ) ^ 3 * (13 * eta * L * ((H : ℝ) ^ (9 / 2 : ℝ) * Real.sqrt lam)) +
      131072 * L ^ 7 / (H : ℝ) ^ 3 * (13 * (8 * (H : ℝ) ^ (3 / 2 : ℝ) / Real.sqrt lam)) := by ring
    nlinarith
  have h8 : S ^ 8 ≤ (10 * eta ^ ((1 : ℝ) / 8) * L *
      (lam ^ ((1 : ℝ) / 40) + (lam * L ^ (5 : ℕ)) ^ (-(1 : ℝ) / 40))) ^ 8 := by
    refine hsum8.trans ?_
    have heta8 : (eta ^ ((1 : ℝ) / 8)) ^ (8 : ℕ) = eta := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
    have hp1 : (lam ^ ((1 : ℝ) / 40)) ^ (8 : ℕ) = lam ^ ((1 : ℝ) / 5) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hlam.le]; norm_num
    have hp2 : ((lam * L ^ (5 : ℕ)) ^ (-(1 : ℝ) / 40)) ^ (8 : ℕ) =
        (lam * L ^ (5 : ℕ)) ^ (-(1 : ℝ) / 5) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
    have hpow_add : lam ^ ((1 : ℝ) / 5) + (lam * L ^ (5 : ℕ)) ^ (-(1 : ℝ) / 5) ≤
        (lam ^ ((1 : ℝ) / 40) + (lam * L ^ (5 : ℕ)) ^ (-(1 : ℝ) / 40)) ^ (8 : ℕ) := by
      rw [← hp1, ← hp2]
      exact add_pow8_le_pow8_add (by positivity) (by positivity)
    calc 10 ^ 8 * eta * L ^ 8 * (lam ^ ((1 : ℝ) / 5) + (lam * L ^ (5 : ℕ)) ^ (-(1 : ℝ) / 5))
        ≤ 10 ^ 8 * eta * L ^ 8 *
            (lam ^ ((1 : ℝ) / 40) + (lam * L ^ (5 : ℕ)) ^ (-(1 : ℝ) / 40)) ^ (8 : ℕ) := by gcongr
      _ = (10 * eta ^ ((1 : ℝ) / 8) * L *
            (lam ^ ((1 : ℝ) / 40) + (lam * L ^ (5 : ℕ)) ^ (-(1 : ℝ) / 40))) ^ 8 := by
          rw [mul_pow, mul_pow, mul_pow, heta8]
  exact le_of_pow_le_pow_left₀ (by norm_num : 8 ≠ 0) (by positivity) h8

private lemma weyl_fifth_deriv_inner {M N h₁ h₂ h₃ : ℕ} {L lam eta : ℝ} {f : ℝ → ℝ}
    (hL_eq : L = ((Finset.Icc M N).card : ℝ)) (hlam : 0 < lam) (heta : 1 ≤ eta)
    (hh1 : 1 ≤ h₁) (hh2 : 1 ≤ h₂) (hh3 : 1 ≤ h₃)
    (hf : ∀ t ∈ Set.Icc (M : ℝ) (N : ℝ), ContDiffAt ℝ 5 f t)
    (hf5 : ∀ t ∈ Set.Icc (M : ℝ) (N : ℝ),
      lam ≤ |iteratedDeriv 5 f t| ∧ |iteratedDeriv 5 f t| ≤ eta * lam) :
    (if M + h₁ + h₂ + h₃ ≤ N then
      ‖∑ n ∈ Finset.Icc M (N - (h₁ + h₂ + h₃)),
        eChar (fwdDiff h₃ (fwdDiff h₂ (fwdDiff h₁ f)) n)‖
    else 0) ≤
    13 * (eta * L * Real.sqrt ((h₁ : ℝ) * (h₂ : ℝ) * (h₃ : ℝ) * lam) +
      1 / Real.sqrt ((h₁ : ℝ) * (h₂ : ℝ) * (h₃ : ℝ) * lam)) := by
  have hh1_pos : (0 : ℝ) < (h₁ : ℝ) := by exact_mod_cast (by omega : 0 < h₁)
  have hh2_pos : (0 : ℝ) < (h₂ : ℝ) := by exact_mod_cast (by omega : 0 < h₂)
  have hh3_pos : (0 : ℝ) < (h₃ : ℝ) := by exact_mod_cast (by omega : 0 < h₃)
  split_ifs with hM123
  · set N₁ : ℝ := (N : ℝ) - (h₁ : ℝ)
    set N₂ : ℝ := N₁ - (h₂ : ℝ)
    set N₃ : ℝ := N₂ - (h₃ : ℝ)
    have hN3_eq : ((N - (h₁ + h₂ + h₃) : ℕ) : ℝ) = N₃ := by
      simp only [N₃, N₂, N₁]
      rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_add]; ring
    have hMN3 : M ≤ N - (h₁ + h₂ + h₃) := by omega
    have hd1 := fwdDiff_iteratedDeriv_bounds (m := 4) hh1_pos (by
      have : (M : ℝ) + (h₁ : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : M + h₁ ≤ N)
      linarith) hf hf5
    have hd2 := fwdDiff_iteratedDeriv_bounds (m := 3) hh2_pos (by
      have : (M : ℝ) + (h₁ : ℝ) + (h₂ : ℝ) ≤ (N : ℝ) := by
        exact_mod_cast (by omega : M + h₁ + h₂ ≤ N)
      linarith) hd1.1 hd1.2
    have hd3 := fwdDiff_iteratedDeriv_bounds (m := 2) hh3_pos (by
      have : (M : ℝ) + (h₁ : ℝ) + (h₂ : ℝ) + (h₃ : ℝ) ≤ (N : ℝ) := by exact_mod_cast hM123
      linarith) hd2.1 hd2.2
    set g := fwdDiff h₃ (fwdDiff h₂ (fwdDiff h₁ f))
    have hg_cd : ∀ t ∈ Set.Icc (M : ℝ) ((N - (h₁ + h₂ + h₃) : ℕ) : ℝ), ContDiffAt ℝ 2 g t := by
      rw [hN3_eq]; exact hd3.1
    have hg_deriv : ∀ t ∈ Set.Icc (M : ℝ) ((N - (h₁ + h₂ + h₃) : ℕ) : ℝ),
        HasDerivAt g (deriv g t) t := fun t ht =>
      ((hg_cd t ht).differentiableAt (by norm_num)).hasDerivAt
    have hg'_deriv : ∀ t ∈ Set.Icc (M : ℝ) ((N - (h₁ + h₂ + h₃) : ℕ) : ℝ),
        HasDerivAt (deriv g) (iteratedDeriv 2 g t) t := by
      intro t ht
      have h := hasDerivAt_iteratedDeriv (i := 1) (hg_cd t ht) (by norm_num)
      simpa [iteratedDeriv_one] using h
    have hg''_cont : ContinuousOn (iteratedDeriv 2 g)
        (Set.Icc (M : ℝ) ((N - (h₁ + h₂ + h₃) : ℕ) : ℝ)) := fun t ht =>
      (contDiffAt_iteratedDeriv (m := 0) (i := 2) (hg_cd t ht) (by norm_num))
        |>.continuousAt.continuousWithinAt
    set lam₂ : ℝ := (h₁ : ℝ) * (h₂ : ℝ) * (h₃ : ℝ) * lam
    have hlam2_pos : 0 < lam₂ := by positivity
    have hg''_bounds : ∀ t ∈ Set.Icc (M : ℝ) ((N - (h₁ + h₂ + h₃) : ℕ) : ℝ),
        lam₂ ≤ |iteratedDeriv 2 g t| ∧ |iteratedDeriv 2 g t| ≤ eta * lam₂ := by
      intro t ht
      rw [hN3_eq] at ht
      have ⟨hlo, hhi⟩ := hd3.2 t ht
      constructor <;> linarith
    have hvdc := vdc_second_deriv hMN3 hlam2_pos heta hg_deriv hg'_deriv hg''_cont hg''_bounds
    have hL_sub : ((N - (h₁ + h₂ + h₃) - M + 1 : ℕ) : ℝ) ≤ L := by
      have hcard1 : (Finset.Icc M (N - (h₁ + h₂ + h₃))).card = N - (h₁ + h₂ + h₃) - M + 1 := by
        rw [Nat.card_Icc]; omega
      rw [← hcard1, hL_eq]
      exact_mod_cast Finset.card_le_card (Finset.Icc_subset_Icc_right (Nat.sub_le N _))
    refine hvdc.trans ?_
    gcongr
  · have hL_nn : 0 ≤ L := by rw [hL_eq]; exact Nat.cast_nonneg _
    positivity

/-- **Weyl / van der Corput `k = 5` Exponential Sum Bound** (Iwaniec–Kowalski Theorem 8.4):
if `0 < lam`, `1 ≤ eta`, `1 ≤ L_max`, `#(Icc M N) ≤ L_max`, and `f` is `C⁵` on `[M, N]` with
`lam ≤ |f^{(5)}(t)| ≤ eta * lam` everywhere on `[M, N]`, then
`‖∑ n ∈ Icc M N, e(f n)‖ ≤ 10 * eta^(1/8) * L_max * (lam^(1/40) + (lam * L_max^5)^(-1/40))`. -/
theorem weyl_fifth_deriv {M N : ℕ} {L_max lam eta : ℝ} {f : ℝ → ℝ}
    (hlam : 0 < lam) (heta : 1 ≤ eta) (hL_max : 1 ≤ L_max)
    (hcard : ((Finset.Icc M N).card : ℝ) ≤ L_max)
    (hf : ∀ t ∈ Set.Icc (M : ℝ) (N : ℝ), ContDiffAt ℝ 5 f t)
    (hf5 : ∀ t ∈ Set.Icc (M : ℝ) (N : ℝ),
      lam ≤ |iteratedDeriv 5 f t| ∧ |iteratedDeriv 5 f t| ≤ eta * lam) :
    ‖∑ n ∈ Finset.Icc M N, eChar (f n)‖ ≤
      10 * eta ^ ((1 : ℝ) / 8) * L_max *
        (lam ^ ((1 : ℝ) / 40) + (lam * L_max ^ (5 : ℕ)) ^ (-(1 : ℝ) / 40)) := by
  set L : ℝ := ((Finset.Icc M N).card : ℝ)
  have hL_nn : 0 ≤ L := Nat.cast_nonneg _
  have htriv : ‖∑ n ∈ Finset.Icc M N, eChar (f n)‖ ≤ L := by
    calc ‖∑ n ∈ Finset.Icc M N, eChar (f n)‖ ≤ ∑ n ∈ Finset.Icc M N, ‖eChar (f n)‖ :=
          norm_sum_le _ _
      _ = L := by simp [norm_eChar, L]
  have heta_pow : 1 ≤ eta ^ ((1 : ℝ) / 8) := Real.one_le_rpow heta (by norm_num)
  suffices hL_bound : ‖∑ n ∈ Finset.Icc M N, eChar (f n)‖ ≤
      10 * eta ^ ((1 : ℝ) / 8) * L *
        (lam ^ ((1 : ℝ) / 40) + (lam * L ^ (5 : ℕ)) ^ (-(1 : ℝ) / 40)) by
    by_cases hL0 : L = 0
    · rw [hL0, mul_zero, zero_mul] at hL_bound
      exact hL_bound.trans (by positivity)
    · have hL_pos : 0 < L := lt_of_le_of_ne hL_nn (Ne.symm hL0)
      have hterm1 : L * lam ^ ((1 : ℝ) / 40) ≤ L_max * lam ^ ((1 : ℝ) / 40) := by gcongr
      have hterm2 : L * (lam * L ^ (5 : ℕ)) ^ (-(1 : ℝ) / 40) ≤
          L_max * (lam * L_max ^ (5 : ℕ)) ^ (-(1 : ℝ) / 40) := by
        have hrew : ∀ x : ℝ, 0 < x →
            x * (lam * x ^ (5 : ℕ)) ^ (-(1 : ℝ) / 40) =
              x ^ ((7 : ℝ) / 8) * lam ^ (-(1 : ℝ) / 40) := by
          intro x hx
          rw [Real.mul_rpow hlam.le (pow_nonneg hx.le 5), ← Real.rpow_natCast x 5,
            ← Real.rpow_mul hx.le, Nat.cast_ofNat]
          have : x * (lam ^ (-(1 : ℝ) / 40) * x ^ ((5 : ℝ) * (-(1 : ℝ) / 40))) =
              (x ^ (1 : ℝ) * x ^ ((5 : ℝ) * (-(1 : ℝ) / 40))) * lam ^ (-(1 : ℝ) / 40) := by
            rw [Real.rpow_one]; ring
          rw [this, ← Real.rpow_add hx]; norm_num
        rw [hrew L hL_pos, hrew L_max (by linarith)]
        gcongr
      calc ‖∑ n ∈ Finset.Icc M N, eChar (f n)‖
          ≤ 10 * eta ^ ((1 : ℝ) / 8) * (L * lam ^ ((1 : ℝ) / 40) +
              L * (lam * L ^ (5 : ℕ)) ^ (-(1 : ℝ) / 40)) := by linarith
        _ ≤ 10 * eta ^ ((1 : ℝ) / 8) * (L_max * lam ^ ((1 : ℝ) / 40) +
              L_max * (lam * L_max ^ (5 : ℕ)) ^ (-(1 : ℝ) / 40)) := by gcongr
        _ = 10 * eta ^ ((1 : ℝ) / 8) * L_max *
              (lam ^ ((1 : ℝ) / 40) + (lam * L_max ^ (5 : ℕ)) ^ (-(1 : ℝ) / 40)) := by ring
  by_cases hL0 : L = 0
  · rw [hL0] at htriv ⊢; simpa using htriv
  have hL_pos : 0 < L := lt_of_le_of_ne hL_nn (Ne.symm hL0)
  by_cases hlam1 : 1 < lam
  · have hpow : 1 ≤ lam ^ ((1 : ℝ) / 40) := Real.one_le_rpow hlam1.le (by norm_num)
    have hnn : 0 ≤ (lam * L ^ (5 : ℕ)) ^ (-(1 : ℝ) / 40) := by positivity
    have hfac : 1 ≤ 10 * eta ^ ((1 : ℝ) / 8) *
        (lam ^ ((1 : ℝ) / 40) + (lam * L ^ (5 : ℕ)) ^ (-(1 : ℝ) / 40)) := by nlinarith
    nlinarith
  push Not at hlam1
  by_cases hF1 : lam * L ^ (5 : ℕ) < 1
  · have hpow : 1 ≤ (lam * L ^ (5 : ℕ)) ^ (-(1 : ℝ) / 40) := by
      rw [show (-(1 : ℝ) / 40) = -((1 : ℝ) / 40) by ring, Real.rpow_neg (by positivity)]
      exact (one_le_inv₀ (by positivity)).mpr
        (Real.rpow_le_one (by positivity) hF1.le (by norm_num))
    have hnn : 0 ≤ lam ^ ((1 : ℝ) / 40) := by positivity
    have hfac : 1 ≤ 10 * eta ^ ((1 : ℝ) / 8) *
        (lam ^ ((1 : ℝ) / 40) + (lam * L ^ (5 : ℕ)) ^ (-(1 : ℝ) / 40)) := by nlinarith
    nlinarith
  push Not at hF1
  set X : ℝ := lam ^ (-(1 : ℝ) / 5)
  have hX_ge1 : 1 ≤ X := by
    simp only [X, show (-(1 : ℝ) / 5) = -((1 : ℝ) / 5) by ring, Real.rpow_neg hlam.le]
    exact (one_le_inv₀ (by positivity)).mpr (Real.rpow_le_one hlam.le hlam1 (by norm_num))
  have hX_leL : X ≤ L := by
    have h5 : X ^ (5 : ℕ) ≤ L ^ (5 : ℕ) := by
      simp only [X]
      rw [← Real.rpow_natCast, ← Real.rpow_mul hlam.le]; norm_num
      rw [Real.rpow_neg_one]
      exact (inv_le_iff_one_le_mul₀' hlam).mpr hF1
    exact le_of_pow_le_pow_left₀ (by norm_num : 5 ≠ 0) hL_nn h5
  set H : ℕ := ⌊X⌋₊
  have hH1 : 1 ≤ H := Nat.le_floor (by norm_cast : ((1 : ℕ) : ℝ) ≤ X)
  have hH_leX : (H : ℝ) ≤ X := Nat.floor_le (by linarith)
  have hH_leL : (H : ℝ) ≤ L := hH_leX.trans hX_leL
  have hX_le2H : X ≤ 2 * (H : ℝ) := by
    have h1 : X < (H : ℝ) + 1 := Nat.lt_floor_add_one X
    have h2 : (1 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH1
    linarith
  have hA3 := weyl_van_der_corput_three_steps (M := M) (N := N) hH1 hH_leL f
  have htriple_sum :
      ∑ h₁ ∈ Finset.Ico 1 H, ∑ h₂ ∈ Finset.Ico 1 H, ∑ h₃ ∈ Finset.Ico 1 H,
        (if M + h₁ + h₂ + h₃ ≤ N then
          ‖∑ n ∈ Finset.Icc M (N - (h₁ + h₂ + h₃)),
            eChar (fwdDiff h₃ (fwdDiff h₂ (fwdDiff h₁ f)) n)‖
        else 0) ≤
      13 * eta * L * ((H : ℝ) ^ (9 / 2 : ℝ) * Real.sqrt lam) +
        13 * (8 * (H : ℝ) ^ (3 / 2 : ℝ) / Real.sqrt lam) := by
    have h1 := weyl_triple_sum_part1 hH1 hlam
    have h2 := weyl_triple_sum_part2 hH1 hlam
    calc _ ≤ ∑ h₁ ∈ Finset.Ico 1 H, ∑ h₂ ∈ Finset.Ico 1 H, ∑ h₃ ∈ Finset.Ico 1 H,
            (13 * eta * L * Real.sqrt ((h₁ : ℝ) * (h₂ : ℝ) * (h₃ : ℝ) * lam) +
              13 * (1 / Real.sqrt ((h₁ : ℝ) * (h₂ : ℝ) * (h₃ : ℝ) * lam))) := by
          refine Finset.sum_le_sum (fun h₁ hh₁ => Finset.sum_le_sum (fun h₂ hh₂ =>
            Finset.sum_le_sum (fun h₃ hh₃ => by
              have h := weyl_fifth_deriv_inner (L := L) rfl hlam heta
                (Finset.mem_Ico.mp hh₁).1 (Finset.mem_Ico.mp hh₂).1 (Finset.mem_Ico.mp hh₃).1
                hf hf5
              linarith)))
      _ = 13 * eta * L * (∑ h₁ ∈ Finset.Ico 1 H, ∑ h₂ ∈ Finset.Ico 1 H, ∑ h₃ ∈ Finset.Ico 1 H,
            Real.sqrt ((h₁ : ℝ) * (h₂ : ℝ) * (h₃ : ℝ) * lam)) +
          13 * (∑ h₁ ∈ Finset.Ico 1 H, ∑ h₂ ∈ Finset.Ico 1 H, ∑ h₃ ∈ Finset.Ico 1 H,
            1 / Real.sqrt ((h₁ : ℝ) * (h₂ : ℝ) * (h₃ : ℝ) * lam)) := by
          simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      _ ≤ 13 * eta * L * ((H : ℝ) ^ (9 / 2 : ℝ) * Real.sqrt lam) +
            13 * (8 * (H : ℝ) ^ (3 / 2 : ℝ) / Real.sqrt lam) := by gcongr
  have hS8 : ‖∑ n ∈ Finset.Icc M N, eChar (f n)‖ ^ 8 ≤
      75904 * L ^ 8 / (H : ℝ) +
      131072 * L ^ 7 / (H : ℝ) ^ 3 *
        (13 * eta * L * ((H : ℝ) ^ (9 / 2 : ℝ) * Real.sqrt lam) +
          13 * (8 * (H : ℝ) ^ (3 / 2 : ℝ) / Real.sqrt lam)) := by
    have hmul := mul_le_mul_of_nonneg_left htriple_sum
      (by positivity : 0 ≤ 131072 * L ^ 7 / (H : ℝ) ^ 3)
    linarith
  exact weyl_fifth_deriv_algebra (norm_nonneg _) hL_pos hlam heta hH1 hH_leX hX_le2H hS8

end SingmastersConjecture.Equidistribution
