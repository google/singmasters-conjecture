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
public import SingmastersConjecture.Outer.StrongGlobalBound
public import SingmastersConjecture.Outer.BulkSmoothness
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Data.Set.Card.Arithmetic
public import Mathlib.Algebra.Order.Field.GeomSum

/-!
# Global dyadic summation for `N(t) = O(√(log t))` (Wave-2 Module 2B)

This module performs the complete global dyadic summation of the `√(log t)` campaign,
conditionally on the single-subinterval bound `SubintervalBoundProp` (Steps A–D, proved in
`SqrtLogBound.lean`) and with zero dependency on `StepAB` or `HermitePade`.

Notation: `L = log t`, `L₂ = log L`, `M₀ = 32 L / L₂^{4/3}`, `ε = 190 / 2701`,
`γ = 63 / 10^7`, `C_* = 3550`, `Δ_M = γ M^{1/3} L^{1/3}`.

1. `SubintervalBoundProp`: every subinterval `[m0, m0 + Δ_M]` with
   `C_* √L ≤ M ≤ m0 ≤ min (2M) M₀` holds at most `3 ⌊ε L / m0⌋ + 2` left-half solutions.
2. `leftHalf_tail_bound_of_subinterval`: for every `C ≥ 3550` and `δ > 0`, eventually the
   number of left-half solutions with `C √L ≤ m ≤ M₀` is at most `(tailCoeff C + δ) √L`, where
   `tailCoeff C = (3ε/γ) / (1 - 2^{-1/3}) · C^{-1/3} + 6ε / C`. The proof covers `[C √L, M₀]`
   by dyadic blocks `[M_j, min (2 M_j) M₀]` (`M_j = C √L 2^j`), tiles each block by
   subintervals of width `Δ_{M_j}` whose left endpoints stay in `[M_j, min (2 M_j) M₀]`, sums the
   main term geometrically (ratio `2^{-1/3}`), and shows the remaining error terms are
   `O(√L / L₂^{1/3} + L₂) = o(√L)`.
3. `multiplicity_le_28400_sqrt_log_of_subinterval` (and `..._30000_...`): `tailCoeff 3550 ≤ 10644`
   gives `N(t) ≤ 6 + 2 (3550 + 10645) √L ≤ 28400 √L`.
4. `multiplicity_isBigO_sqrt_log_of_subinterval`: `N(t) = O(√(log t))`.
5. `multiplicity_isLittleO_sqrt_log_of_BS_of_subinterval`: under `BulkSmoothnessHypothesis`,
   `N(t) = o(√(log t))` (since `tailCoeff C → 0` as `C → ∞`).
-/

@[expose] public section

open Real Filter Topology Asymptotics

namespace SingmastersConjecture.Outer.SqrtLogBound

/-- **Subinterval bound hypothesis** (Steps A–D on one subinterval): for all sufficiently large
`t`, every subinterval `[m0, m0 + Δ_M]` (`Δ_M = (63 / 10^7) M^{1/3} L^{1/3}`) of a dyadic block
`[M, 2M]` with `3550 √L ≤ M ≤ m0 ≤ min (2M) M₀` contains at most `3 ⌊ε L / m0⌋ + 2` left-half
solutions, where `ε = 190 / 2701`, `L = log t` and `M₀ = 32 L / (log L)^{4/3}`. -/
def SubintervalBoundProp : Prop :=
  ∃ L3_min : ℝ, ∀ {t : ℕ}, 16 ≤ t →
    L3_min ≤ Real.log (Real.log (Real.log (t : ℝ))) →
    ∀ {M m0 : ℝ},
      3550 * Real.sqrt (Real.log (t : ℝ)) ≤ M →
      M ≤ m0 → m0 ≤ 2 * M →
      m0 ≤ 32 * Real.log (t : ℝ) / (Real.log (Real.log (t : ℝ))) ^ ((4 : ℝ) / 3) →
      ({p ∈ leftHalfSet t | m0 ≤ (p.2 : ℝ) ∧
        (p.2 : ℝ) ≤ m0 + (63 / 10000000 : ℝ) * M ^ ((1 : ℝ) / 3) *
          (Real.log (t : ℝ)) ^ ((1 : ℝ) / 3)}.ncard : ℝ) ≤
        3 * (Nat.floor ((190 / 2701 : ℝ) * Real.log (t : ℝ) / m0) : ℝ) + 2

/-- The tail coefficient `K(C) = (3ε/γ) / (1 - 2^{-1/3}) · C^{-1/3} + 6ε / C`
(`ε = 190 / 2701`, `γ = 63 / 10^7`): the left-half count in `[C √L, M₀]` is at most
`(K(C) + o(1)) √L`. -/
noncomputable def tailCoeff (C : ℝ) : ℝ :=
  3 * (190 / 2701 : ℝ) / (63 / 10000000 : ℝ) / (1 - (2 : ℝ) ^ (-(1 : ℝ) / 3)) *
      C ^ (-(1 : ℝ) / 3) +
    6 * (190 / 2701 : ℝ) / C

/-! ## Logarithmic facts, the `M₀` cutoff, and the tail coefficient -/

private lemma dyf_pow_le_exp {x : ℝ} (hx : 10 ^ 8 ≤ x) : x ^ 10 ≤ Real.exp x := by
  have h1 : x ^ 11 / ((11 : ℕ).factorial : ℝ) ≤ Real.exp x :=
    Real.pow_div_factorial_le_exp x (by linarith) 11
  have hfac : ((11 : ℕ).factorial : ℝ) ≤ x := by
    have h11 : ((11 : ℕ).factorial : ℝ) = 39916800 := by norm_num [Nat.factorial]
    linarith
  have hxpos : 0 < x := by linarith
  have hfac_pos : (0 : ℝ) < ((11 : ℕ).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos 11)
  have h2 : x ^ 10 ≤ x ^ 11 / ((11 : ℕ).factorial : ℝ) := by
    rw [le_div_iff₀ hfac_pos, pow_succ]
    exact mul_le_mul_of_nonneg_left hfac (pow_nonneg hxpos.le 10)
  exact h2.trans h1

private lemma dyf_large_t_log_facts {t : ℕ} (ht16 : 16 ≤ t)
    (hL3 : (10 ^ 8 : ℝ) ≤ Real.log (Real.log (Real.log (t : ℝ)))) :
    let L := Real.log (t : ℝ)
    let L₂ := Real.log L
    let L₃ := Real.log L₂
    0 < L ∧ 0 < L₂ ∧ 0 < L₃ ∧ L₃ ^ 10 ≤ L₂ ∧ (10 ^ 8 : ℝ) ≤ L₂ ∧ L₂ ^ 10 ≤ L ∧
      L₃ ^ 2 ≤ L₂ := by
  intro L L₂ L₃
  have hL_pos : 0 < L := Real.log_pos (by exact_mod_cast (show 1 < t by omega))
  have hL2_pos : 0 < L₂ := by
    have ht4 : Real.exp 2 < (t : ℝ) := by
      have h2 : Real.exp 2 < 9 := by
        have h := Real.exp_one_lt_three
        have heq : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
        nlinarith [Real.exp_pos 1]
      have htR : (16 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht16
      linarith
    have hL_gt2 : 2 < L := by
      dsimp only [L]; rw [Real.lt_log_iff_exp_lt (by positivity)]; exact ht4
    exact Real.log_pos (by linarith)
  have hL3_pos : 0 < L₃ := by linarith
  have hL2_ge : L₃ ^ 10 ≤ L₂ := by
    have h := dyf_pow_le_exp hL3; rwa [Real.exp_log hL2_pos] at h
  have hL2_large : (10 ^ 8 : ℝ) ≤ L₂ := by
    calc (10 ^ 8 : ℝ) ≤ L₃ := hL3
      _ = L₃ ^ 1 := (pow_one _).symm
      _ ≤ L₃ ^ 10 := pow_le_pow_right₀ (by linarith) (by norm_num)
      _ ≤ L₂ := hL2_ge
  have hL_ge : L₂ ^ 10 ≤ L := by
    have h := dyf_pow_le_exp hL2_large; rwa [Real.exp_log hL_pos] at h
  have hL3_sq : L₃ ^ 2 ≤ L₂ :=
    (pow_le_pow_right₀ (by linarith) (by norm_num : 2 ≤ 10)).trans hL2_ge
  exact ⟨hL_pos, hL2_pos, hL3_pos, hL2_ge, hL2_large, hL_ge, hL3_sq⟩

/-- Positivity and size facts for `L = log t` and `L₂ = log L` once `log L₂ ≥ 10^8`. -/
theorem dyadic_log_facts {t : ℕ} (ht16 : 16 ≤ t)
    (hL3 : (10 ^ 8 : ℝ) ≤ Real.log (Real.log (Real.log (t : ℝ)))) :
    0 < Real.log (t : ℝ) ∧ 0 < Real.log (Real.log (t : ℝ)) ∧
      (10 ^ 8 : ℝ) ≤ Real.log (Real.log (t : ℝ)) ∧
      Real.log (Real.log (t : ℝ)) ^ 10 ≤ Real.log (t : ℝ) := by
  obtain ⟨hL_pos, hL2_pos, -, -, hL2_large, hL_ge, -⟩ := dyf_large_t_log_facts ht16 hL3
  exact ⟨hL_pos, hL2_pos, hL2_large, hL_ge⟩

/-- Upper bound `m ≤ 32 * L / L₂^(4/3)` for every `(n, m) ∈ outerLeftSet (1/12) t` at large `t`. -/
theorem snd_le_M0_of_mem_outerLeftSet {t n m : ℕ} (ht16 : 16 ≤ t)
    (hL3 : (10 ^ 8 : ℝ) ≤ Real.log (Real.log (Real.log (t : ℝ))))
    (hp : (n, m) ∈ outerLeftSet (1 / 12) t) :
    (m : ℝ) ≤ 32 * Real.log (t : ℝ) / (Real.log (Real.log (t : ℝ))) ^ ((4 : ℝ) / 3) := by
  let L : ℝ := Real.log (t : ℝ)
  let L₂ : ℝ := Real.log L
  let L₃ : ℝ := Real.log L₂
  obtain ⟨hL_pos, hL2_pos, -, -, hL2_large, -, hL3_sq⟩ := dyf_large_t_log_facts ht16 hL3
  change (10 ^ 8 : ℝ) ≤ L₃ at hL3
  change (m : ℝ) ≤ 32 * L / L₂ ^ ((4 : ℝ) / 3)
  obtain ⟨hch, hm2, hm_lt, h2m⟩ := hp
  have ht2 : 2 ≤ t := by omega
  have hmn : m ≤ n := by omega
  have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  by_contra hgt
  push Not at hgt
  have hM0_pos : 0 < 32 * L / L₂ ^ ((4 : ℝ) / 3) := by positivity
  -- Lower bound `log m ≥ (1 / 2) * L₂`
  have hlogm_ge : (1 / 2 : ℝ) * L₂ ≤ Real.log (m : ℝ) := by
    have h1 := Real.log_le_log hM0_pos hgt.le
    rw [Real.log_div (by positivity) (by positivity), Real.log_mul (by norm_num) hL_pos.ne',
      Real.log_rpow hL2_pos] at h1
    have h32 : 0 ≤ Real.log 32 := Real.log_nonneg (by norm_num)
    have hL3_small : (4 / 3 : ℝ) * L₃ ≤ (1 / 2 : ℝ) * L₂ := by nlinarith
    linarith
  -- Upper bound `log (n / m) ≤ L / m ≤ L₂^(4/3) / 32`
  have hlog_div : Real.log ((n : ℝ) / (m : ℝ)) ≤ L₂ ^ ((4 : ℝ) / 3) / 32 := by
    have hpow : ((n : ℝ) / (m : ℝ)) ^ m ≤ (t : ℝ) := by
      simpa [hch] using div_pow_le_choose hmn
    have hlog := Real.log_le_log (by positivity) hpow
    rw [Real.log_pow] at hlog
    have hle1 : Real.log ((n : ℝ) / (m : ℝ)) ≤ L / (m : ℝ) :=
      (le_div_iff₀ hmpos).mpr (by linarith)
    have hle2 : L / (m : ℝ) ≤ L₂ ^ ((4 : ℝ) / 3) / 32 := by
      rw [div_le_div_iff₀ hmpos (by norm_num)]
      have hmul := (div_lt_iff₀ (by positivity : 0 < L₂ ^ ((4 : ℝ) / 3))).mp hgt
      linarith
    exact hle1.trans hle2
  -- Upper bound `log m ≤ L₂ + 1`
  have hlogm_le : Real.log (m : ℝ) ≤ L₂ + 1 := by
    have hm_hi : (m : ℝ) ≤ L / Real.log 2 := le_log_div_log_two_of_choose_eq ht2 hch h2m
    have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
      have h2 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
        have h1 : Real.exp 1 < 3 := Real.exp_one_lt_three
        have hsq : (Real.exp (1 / 2 : ℝ)) ^ 2 = Real.exp 1 := by
          rw [← Real.exp_nat_mul]; norm_num
        nlinarith [Real.exp_pos (1 / 2 : ℝ)]
      have := Real.log_le_log (Real.exp_pos _) h2
      rwa [Real.log_exp] at this
    have hm_le2L : (m : ℝ) ≤ 2 * L := by
      refine hm_hi.trans ?_
      rw [div_le_iff₀ (by linarith)]
      nlinarith
    have hlog := Real.log_le_log hmpos hm_le2L
    rw [Real.log_mul (by norm_num) hL_pos.ne'] at hlog
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  -- Combine to get `log n ≤ L₂^(4/3) / 16`
  have hlogn_le : Real.log (n : ℝ) ≤ L₂ ^ ((4 : ℝ) / 3) / 16 := by
    have hsplit : Real.log (n : ℝ) = Real.log (m : ℝ) + Real.log ((n : ℝ) / (m : ℝ)) := by
      rw [Real.log_div hnpos.ne' hmpos.ne']; ring
    have hL2_sub : L₂ + 1 ≤ L₂ ^ ((4 : ℝ) / 3) / 32 := by
      have hcube : (32 * (L₂ + 1)) ^ 3 ≤ (L₂ ^ ((4 : ℝ) / 3)) ^ 3 := by
        have h3 : (L₂ ^ ((4 : ℝ) / 3)) ^ 3 = L₂ ^ 4 := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hL2_pos.le]
          have h4 : ((4 : ℝ) / 3) * (3 : ℕ) = ((4 : ℕ) : ℝ) := by push_cast; norm_num
          rw [h4, Real.rpow_natCast]
        rw [h3]
        have hstep1 : (L₂ + 1) ^ 3 ≤ 2 * L₂ ^ 3 := by nlinarith [sq_nonneg L₂]
        have hstep2 : (32 * (L₂ + 1)) ^ 3 = 32768 * (L₂ + 1) ^ 3 := by ring
        have hstep3 : 32768 * (2 * L₂ ^ 3) ≤ L₂ ^ 4 := by
          have : L₂ ^ 4 = L₂ * L₂ ^ 3 := by ring
          rw [this]; nlinarith [pow_pos hL2_pos 3]
        linarith
      have hpow_le : 32 * (L₂ + 1) ≤ L₂ ^ ((4 : ℝ) / 3) := by
        by_contra hlt; push Not at hlt
        have := pow_lt_pow_left₀ hlt (by positivity) (by norm_num : 3 ≠ 0)
        linarith
      linarith
    linarith
  -- Contradict `log m < (log n)^(3/4)`
  have hlogm_lt : Real.log (m : ℝ) < Real.log (n : ℝ) ^ ((3 : ℝ) / 4) := by
    have h := Real.log_lt_log hmpos hm_lt
    rw [Real.log_exp] at h
    have hexp : (2 : ℝ) / 3 + 1 / 12 = 3 / 4 := by norm_num
    rwa [hexp] at h
  have hlogn_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  have hrpow_le : Real.log (n : ℝ) ^ ((3 : ℝ) / 4) ≤ L₂ / 8 := by
    calc Real.log (n : ℝ) ^ ((3 : ℝ) / 4)
        ≤ (L₂ ^ ((4 : ℝ) / 3) / 16) ^ ((3 : ℝ) / 4) :=
          Real.rpow_le_rpow hlogn_nn hlogn_le (by norm_num)
      _ = (L₂ ^ ((4 : ℝ) / 3)) ^ ((3 : ℝ) / 4) / (16 : ℝ) ^ ((3 : ℝ) / 4) :=
          Real.div_rpow (by positivity) (by norm_num) _
      _ = L₂ / 8 := by
          rw [← Real.rpow_mul hL2_pos.le]
          have h1 : ((4 : ℝ) / 3) * (3 / 4) = 1 := by norm_num
          have h16 : (16 : ℝ) ^ ((3 : ℝ) / 4) = 8 := by
            have h24 : (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) := by norm_num
            rw [h24, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
            norm_num
          rw [h1, Real.rpow_one, h16]
  linarith

private lemma dyf_two_rpow_lt : (2 : ℝ) ^ (-(1 : ℝ) / 3) < 793701 / 1000000 := by
  have hcube : ((2 : ℝ) ^ (-(1 : ℝ) / 3)) ^ 3 = 1 / 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    have he : -(1 : ℝ) / 3 * ((3 : ℕ) : ℝ) = -1 := by norm_num
    rw [he, Real.rpow_neg_one]
    norm_num
  refine lt_of_pow_lt_pow_left₀ 3 (by norm_num) ?_
  rw [hcube]
  norm_num

private lemma dyf_lt_rpow_3550 : (152549 / 10000 : ℝ) < (3550 : ℝ) ^ ((1 : ℝ) / 3) := by
  have hcube : ((3550 : ℝ) ^ ((1 : ℝ) / 3)) ^ 3 = 3550 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    have he : (1 : ℝ) / 3 * ((3 : ℕ) : ℝ) = 1 := by norm_num
    rw [he, Real.rpow_one]
  refine lt_of_pow_lt_pow_left₀ 3 (Real.rpow_pos_of_pos (by norm_num) _).le ?_
  rw [hcube]
  norm_num

/-- The tail coefficient is positive for positive `C`. -/
theorem tailCoeff_pos {C : ℝ} (hC : 0 < C) : 0 < tailCoeff C := by
  have hs : 0 < 1 - (2 : ℝ) ^ (-(1 : ℝ) / 3) :=
    sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num))
  have hCp : 0 < C ^ (-(1 : ℝ) / 3) := Real.rpow_pos_of_pos hC _
  unfold tailCoeff
  exact add_pos (mul_pos (div_pos (by norm_num) hs) hCp) (div_pos (by norm_num) hC)

/-- Numerical bound `K(3550) ≤ 10644` (true value `≈ 10643.93`). -/
theorem tailCoeff_3550_le : tailCoeff 3550 ≤ 10644 := by
  have hx := dyf_two_rpow_lt
  have hy := dyf_lt_rpow_3550
  have hy0 : 0 ≤ (3550 : ℝ) ^ ((1 : ℝ) / 3) := (Real.rpow_pos_of_pos (by norm_num) _).le
  have hs0 : (0 : ℝ) < 1 - 793701 / 1000000 := by norm_num
  have hs : (1 : ℝ) - 793701 / 1000000 ≤ 1 - (2 : ℝ) ^ (-(1 : ℝ) / 3) := by linarith
  have hneg : (3550 : ℝ) ^ (-(1 : ℝ) / 3) = ((3550 : ℝ) ^ ((1 : ℝ) / 3))⁻¹ := by
    rw [neg_div, Real.rpow_neg (by norm_num)]
  have hinv : ((3550 : ℝ) ^ ((1 : ℝ) / 3))⁻¹ ≤ (152549 / 10000 : ℝ)⁻¹ :=
    inv_anti₀ (by norm_num) hy.le
  have hA : 3 * (190 / 2701 : ℝ) / (63 / 10000000 : ℝ) / (1 - (2 : ℝ) ^ (-(1 : ℝ) / 3)) ≤
      3 * (190 / 2701 : ℝ) / (63 / 10000000 : ℝ) / (1 - 793701 / 1000000) :=
    div_le_div_of_nonneg_left (by norm_num) hs0 hs
  have hprod : 3 * (190 / 2701 : ℝ) / (63 / 10000000 : ℝ) / (1 - (2 : ℝ) ^ (-(1 : ℝ) / 3)) *
        (3550 : ℝ) ^ (-(1 : ℝ) / 3) ≤
      3 * (190 / 2701 : ℝ) / (63 / 10000000 : ℝ) / (1 - 793701 / 1000000) *
        (152549 / 10000 : ℝ)⁻¹ := by
    rw [hneg]
    exact mul_le_mul hA hinv (inv_nonneg.mpr hy0) (by norm_num)
  have hnum : 3 * (190 / 2701 : ℝ) / (63 / 10000000 : ℝ) / (1 - 793701 / 1000000) *
        (152549 / 10000 : ℝ)⁻¹ + 6 * (190 / 2701 : ℝ) / 3550 ≤ 10644 := by
    norm_num
  unfold tailCoeff
  linarith

/-- `K(C) → 0` as `C → ∞`. -/
theorem tendsto_tailCoeff_atTop : Filter.Tendsto tailCoeff Filter.atTop (nhds 0) := by
  have h1 : Filter.Tendsto (fun C : ℝ => C ^ (-(1 : ℝ) / 3)) Filter.atTop (nhds 0) := by
    simpa only [neg_div] using tendsto_rpow_neg_atTop (y := (1 : ℝ) / 3) (by norm_num)
  have h2 : Filter.Tendsto (fun C : ℝ => 6 * (190 / 2701 : ℝ) / C) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop Filter.tendsto_id
  have h3 := (h1.const_mul (3 * (190 / 2701 : ℝ) / (63 / 10000000 : ℝ) /
    (1 - (2 : ℝ) ^ (-(1 : ℝ) / 3)))).add h2
  rw [mul_zero, add_zero] at h3
  exact h3

/-! ## Section 2: Tiling a capped dyadic block and the dyadic decomposition -/

section Tiling

/-- Tiling `[a, top]` by the consecutive closed subintervals `[a + iΔ, a + iΔ + Δ]`,
`i ≤ ⌊(top - a) / Δ⌋`: if each subinterval with left endpoint in `[a, top]` holds at most `K`
left-half solutions, then `[a, top]` holds at most `((top - a) / Δ + 1) K`. -/
private lemma dy_tiling {t : ℕ} (ht : 2 ≤ t) {a top Δ K : ℝ} (hΔ : 0 < Δ) (hK : 0 ≤ K)
    (hat : a ≤ top)
    (hpiece : ∀ m0 : ℝ, a ≤ m0 → m0 ≤ top →
      ({p ∈ leftHalfSet t | m0 ≤ (p.2 : ℝ) ∧ (p.2 : ℝ) ≤ m0 + Δ}.ncard : ℝ) ≤ K) :
    ({p ∈ leftHalfSet t | a ≤ (p.2 : ℝ) ∧ (p.2 : ℝ) ≤ top}.ncard : ℝ) ≤
      ((top - a) / Δ + 1) * K := by
  have hnn : 0 ≤ (top - a) / Δ := div_nonneg (sub_nonneg.mpr hat) hΔ.le
  set q : ℕ := Nat.floor ((top - a) / Δ) + 1 with hq
  have hq_le : (q : ℝ) ≤ (top - a) / Δ + 1 := by
    rw [hq]
    push_cast
    linarith [Nat.floor_le hnn]
  let piece : ℕ → Set (ℕ × ℕ) := fun i =>
    {p ∈ leftHalfSet t | a + (i : ℝ) * Δ ≤ (p.2 : ℝ) ∧ (p.2 : ℝ) ≤ a + (i : ℝ) * Δ + Δ}
  have hcover : {p ∈ leftHalfSet t | a ≤ (p.2 : ℝ) ∧ (p.2 : ℝ) ≤ top} ⊆
      ⋃ i ∈ Finset.range q, piece i := by
    rintro p ⟨hp, hpa, hpt⟩
    have hpnn : 0 ≤ ((p.2 : ℝ) - a) / Δ := div_nonneg (by linarith) hΔ.le
    have hi_lt : Nat.floor (((p.2 : ℝ) - a) / Δ) < q := by
      have h1 : Nat.floor (((p.2 : ℝ) - a) / Δ) ≤ Nat.floor ((top - a) / Δ) :=
        Nat.floor_mono (div_le_div_of_nonneg_right (by linarith) hΔ.le)
      omega
    refine Set.mem_iUnion₂.mpr ⟨_, Finset.mem_range.mpr hi_lt, hp, ?_, ?_⟩
    · have h1 : (Nat.floor (((p.2 : ℝ) - a) / Δ) : ℝ) ≤ ((p.2 : ℝ) - a) / Δ :=
        Nat.floor_le hpnn
      have h2 := (le_div_iff₀ hΔ).mp h1
      linarith
    · have h1 : ((p.2 : ℝ) - a) / Δ < (Nat.floor (((p.2 : ℝ) - a) / Δ) : ℝ) + 1 :=
        Nat.lt_floor_add_one _
      have h2 := (div_lt_iff₀ hΔ).mp h1
      linarith
  have hpiece_le : ∀ i ∈ Finset.range q, ((piece i).ncard : ℝ) ≤ K := by
    intro i hi
    have hi' : i ≤ Nat.floor ((top - a) / Δ) := by
      have := Finset.mem_range.mp hi
      omega
    apply hpiece
    · have : 0 ≤ (i : ℝ) * Δ := mul_nonneg (Nat.cast_nonneg i) hΔ.le
      linarith
    · have h1 : (i : ℝ) ≤ (top - a) / Δ := (Nat.cast_le.mpr hi').trans (Nat.floor_le hnn)
      have h2 := (le_div_iff₀ hΔ).mp h1
      linarith
  have hfinU : (⋃ i ∈ Finset.range q, piece i).Finite :=
    (leftHalfSet_finite ht).subset (Set.iUnion₂_subset fun i _ _ hp => hp.1)
  have h1 := Set.ncard_le_ncard hcover hfinU
  have h2 := Finset.set_ncard_biUnion_le (Finset.range q) piece
  have h3 : ({p ∈ leftHalfSet t | a ≤ (p.2 : ℝ) ∧ (p.2 : ℝ) ≤ top}.ncard : ℝ) ≤
      ∑ i ∈ Finset.range q, ((piece i).ncard : ℝ) := by
    exact_mod_cast h1.trans h2
  have h4 : ∑ i ∈ Finset.range q, ((piece i).ncard : ℝ) ≤ ∑ _i ∈ Finset.range q, K :=
    Finset.sum_le_sum hpiece_le
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h4
  exact h3.trans (h4.trans (mul_le_mul_of_nonneg_right hq_le hK))

/-- The dyadic block points `A 2^j`, `j < Nat.log 2 ⌊B / A⌋₊ + 1`, stay below `B`. -/
private lemma dy_two_pow_pred_le {A B : ℝ} (hA : 0 < A) (hAB : A ≤ B) :
    (2 : ℝ) ^ (Nat.log 2 (Nat.floor (B / A))) ≤ B / A := by
  have hq_ge1 : 1 ≤ Nat.floor (B / A) :=
    Nat.le_floor (by rw [Nat.cast_one, one_le_div hA]; exact hAB)
  have h1R : (2 : ℝ) ^ (Nat.log 2 (Nat.floor (B / A))) ≤ (Nat.floor (B / A) : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 (by omega)
  exact h1R.trans (Nat.floor_le (div_nonneg (by linarith) hA.le))

private lemma dy_pow_le {A B : ℝ} (hA : 0 < A) (hAB : A ≤ B) {j : ℕ}
    (hj : j < Nat.log 2 (Nat.floor (B / A)) + 1) : A * 2 ^ j ≤ B := by
  have h1 : (2 : ℝ) ^ j ≤ (2 : ℝ) ^ (Nat.log 2 (Nat.floor (B / A))) :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  have h3 := (le_div_iff₀ hA).mp (h1.trans (dy_two_pow_pred_le hA hAB))
  linarith

/-- Dyadic decomposition of `[A, B]` (`0 < A ≤ B`) into the capped blocks
`[A 2^j, min (2 A 2^j) B]`, `j < J = Nat.log 2 ⌊B / A⌋₊ + 1`. -/
private lemma dy_dyadic {t : ℕ} (ht : 2 ≤ t) {A B : ℝ} (hA : 0 < A) (hAB : A ≤ B)
    (F : ℝ → ℝ)
    (hblock : ∀ M : ℝ, A ≤ M → M ≤ B →
      ({p ∈ leftHalfSet t | M ≤ (p.2 : ℝ) ∧ (p.2 : ℝ) ≤ min (2 * M) B}.ncard : ℝ) ≤ F M) :
    ({p ∈ leftHalfSet t | A ≤ (p.2 : ℝ) ∧ (p.2 : ℝ) ≤ B}.ncard : ℝ) ≤
      ∑ j ∈ Finset.range (Nat.log 2 (Nat.floor (B / A)) + 1), F (A * 2 ^ j) := by
  set J : ℕ := Nat.log 2 (Nat.floor (B / A)) + 1 with hJ
  have hq_ge1 : 1 ≤ Nat.floor (B / A) :=
    Nat.le_floor (by rw [Nat.cast_one, one_le_div hA]; exact hAB)
  have h2Jm1_le : (2 : ℝ) ^ (J - 1) ≤ B / A := by
    have h1 : 2 ^ (J - 1) ≤ Nat.floor (B / A) := by
      have : J - 1 = Nat.log 2 (Nat.floor (B / A)) := by omega
      rw [this]
      exact Nat.pow_log_le_self 2 (by omega)
    have h1R : (2 : ℝ) ^ (J - 1) ≤ (Nat.floor (B / A) : ℝ) := by exact_mod_cast h1
    exact h1R.trans (Nat.floor_le (div_nonneg (by linarith) hA.le))
  let blk : ℕ → Set (ℕ × ℕ) := fun j =>
    {p ∈ leftHalfSet t | A * 2 ^ j ≤ (p.2 : ℝ) ∧ (p.2 : ℝ) ≤ min (2 * (A * 2 ^ j)) B}
  have hcover : {p ∈ leftHalfSet t | A ≤ (p.2 : ℝ) ∧ (p.2 : ℝ) ≤ B} ⊆
      ⋃ j ∈ Finset.range J, blk j := by
    rintro p ⟨hp, hpA, hpB⟩
    have hr1 : 1 ≤ Nat.floor ((p.2 : ℝ) / A) :=
      Nat.le_floor (by rw [Nat.cast_one, one_le_div hA]; exact hpA)
    have hj_lt : Nat.log 2 (Nat.floor ((p.2 : ℝ) / A)) < J := by
      have hr_le : Nat.floor ((p.2 : ℝ) / A) ≤ Nat.floor (B / A) :=
        Nat.floor_mono (div_le_div_of_nonneg_right hpB hA.le)
      have := Nat.log_mono_right (b := 2) hr_le
      omega
    refine Set.mem_iUnion₂.mpr ⟨_, Finset.mem_range.mpr hj_lt, hp, ?_, ?_⟩
    · have h1 : (2 : ℝ) ^ Nat.log 2 (Nat.floor ((p.2 : ℝ) / A)) ≤
          (Nat.floor ((p.2 : ℝ) / A) : ℝ) := by
        exact_mod_cast Nat.pow_log_le_self 2 (by omega)
      have h2 : (Nat.floor ((p.2 : ℝ) / A) : ℝ) ≤ (p.2 : ℝ) / A := Nat.floor_le (by positivity)
      have h3 := (le_div_iff₀ hA).mp (h1.trans h2)
      linarith
    · refine le_min ?_ hpB
      have h1 : (p.2 : ℝ) / A < ((Nat.floor ((p.2 : ℝ) / A) + 1 : ℕ) : ℝ) := by
        push_cast
        exact Nat.lt_floor_add_one _
      have h2 : Nat.floor ((p.2 : ℝ) / A) + 1 ≤
          2 ^ (Nat.log 2 (Nat.floor ((p.2 : ℝ) / A)) + 1) :=
        Nat.succ_le_of_lt (Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) _)
      have h2R : ((Nat.floor ((p.2 : ℝ) / A) + 1 : ℕ) : ℝ) ≤
          (2 : ℝ) ^ (Nat.log 2 (Nat.floor ((p.2 : ℝ) / A)) + 1) := by
        exact_mod_cast h2
      have h3 : (p.2 : ℝ) / A ≤ 2 * (2 : ℝ) ^ Nat.log 2 (Nat.floor ((p.2 : ℝ) / A)) := by
        have := h1.le.trans h2R
        rwa [pow_succ'] at this
      have h4 := (div_le_iff₀ hA).mp h3
      linarith
  have hfinU : (⋃ j ∈ Finset.range J, blk j).Finite :=
    (leftHalfSet_finite ht).subset (Set.iUnion₂_subset fun j _ _ hp => hp.1)
  have hcard1 := Set.ncard_le_ncard hcover hfinU
  have hcard2 := Finset.set_ncard_biUnion_le (Finset.range J) blk
  have hcardR : ({p ∈ leftHalfSet t | A ≤ (p.2 : ℝ) ∧ (p.2 : ℝ) ≤ B}.ncard : ℝ) ≤
      ∑ j ∈ Finset.range J, ((blk j).ncard : ℝ) := by
    exact_mod_cast hcard1.trans hcard2
  refine hcardR.trans (Finset.sum_le_sum fun j hj => ?_)
  have hj_le : j ≤ J - 1 := by
    have := Finset.mem_range.mp hj
    omega
  have hMj_ge : A ≤ A * 2 ^ j := by
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
    nlinarith
  have hMj_le : A * 2 ^ j ≤ B := by
    have h1 : (2 : ℝ) ^ j ≤ (2 : ℝ) ^ (J - 1) := pow_le_pow_right₀ (by norm_num) hj_le
    have h3 := (le_div_iff₀ hA).mp (h1.trans h2Jm1_le)
    linarith
  exact hblock (A * 2 ^ j) hMj_ge hMj_le

end Tiling

/-! ## Section 3: Real-power bookkeeping for the subinterval widths -/

section Widths

private lemma dy_rpow_third_mul_sqrt {C L : ℝ} (hC : 0 ≤ C) (hL : 0 ≤ L) :
    (C * Real.sqrt L) ^ ((1 : ℝ) / 3) * L ^ ((1 : ℝ) / 3) =
      C ^ ((1 : ℝ) / 3) * Real.sqrt L := by
  rw [Real.mul_rpow hC (Real.sqrt_nonneg L), mul_assoc,
    ← Real.mul_rpow (Real.sqrt_nonneg L) hL]
  congr 1
  have h : Real.sqrt L * L = Real.sqrt L ^ (3 : ℕ) := by
    rw [pow_succ, Real.sq_sqrt hL]
    ring
  rw [h, ← Real.rpow_natCast, ← Real.rpow_mul (Real.sqrt_nonneg L)]
  norm_num

private lemma dy_two_pow_rpow_third (j : ℕ) :
    ((2 : ℝ) ^ j) ^ ((1 : ℝ) / 3) = ((2 : ℝ) ^ ((1 : ℝ) / 3)) ^ j := by
  rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
    ← Real.rpow_mul (by norm_num), mul_comm]

/-- Exact width of the `j`-th dyadic block: `Δ(C √L 2^j) = γ C^{1/3} √L 2^{j/3}`. -/
private lemma dy_width_eq {C L : ℝ} (hC : 0 ≤ C) (hL : 0 ≤ L) (j : ℕ) :
    (63 / 10000000 : ℝ) * (C * Real.sqrt L * 2 ^ j) ^ ((1 : ℝ) / 3) * L ^ ((1 : ℝ) / 3) =
      (63 / 10000000 : ℝ) * C ^ ((1 : ℝ) / 3) * Real.sqrt L *
        ((2 : ℝ) ^ ((1 : ℝ) / 3)) ^ j := by
  rw [Real.mul_rpow (by positivity) (by positivity), dy_two_pow_rpow_third]
  have h := dy_rpow_third_mul_sqrt hC hL
  calc (63 / 10000000 : ℝ) * ((C * Real.sqrt L) ^ ((1 : ℝ) / 3) *
        ((2 : ℝ) ^ ((1 : ℝ) / 3)) ^ j) * L ^ ((1 : ℝ) / 3)
      = (63 / 10000000 : ℝ) * ((C * Real.sqrt L) ^ ((1 : ℝ) / 3) * L ^ ((1 : ℝ) / 3)) *
          ((2 : ℝ) ^ ((1 : ℝ) / 3)) ^ j := by ring
    _ = _ := by rw [h]; ring

private lemma dy_two_rpow_neg_third :
    (2 : ℝ) ^ (-(1 : ℝ) / 3) = ((2 : ℝ) ^ ((1 : ℝ) / 3))⁻¹ := by
  rw [neg_div, Real.rpow_neg (by norm_num)]

/-- Per-block bound: the `j`-th block contributes at most
`(3ε/γ) C^{-1/3} √L (2^{-1/3})^j + (3ε√L/C) 2^{-j} + (2B/(γ√L) + 2)`. -/
private lemma dy_term_bound {C L B : ℝ} (hC : 1 ≤ C) (hL : 0 < L) (j : ℕ)
    (hMB : C * Real.sqrt L * 2 ^ j ≤ B) :
    (C * Real.sqrt L * 2 ^ j / ((63 / 10000000 : ℝ) * (C * Real.sqrt L * 2 ^ j) ^ ((1 : ℝ) / 3) *
        L ^ ((1 : ℝ) / 3)) + 1) * (3 * (190 / 2701 : ℝ) * L / (C * Real.sqrt L * 2 ^ j) + 2) ≤
      3 * (190 / 2701 : ℝ) / (63 / 10000000 : ℝ) * C ^ (-(1 : ℝ) / 3) * Real.sqrt L *
          ((2 : ℝ) ^ (-(1 : ℝ) / 3)) ^ j +
        3 * (190 / 2701 : ℝ) * Real.sqrt L / C * (1 / 2 : ℝ) ^ j +
        (2 * B / ((63 / 10000000 : ℝ) * Real.sqrt L) + 2) := by
  rw [dy_width_eq (by linarith) hL.le j, dy_two_rpow_neg_third, neg_div,
    Real.rpow_neg (by linarith)]
  set s := Real.sqrt L with hs
  set c := C ^ ((1 : ℝ) / 3) with hc
  set ρ := (2 : ℝ) ^ ((1 : ℝ) / 3) with hρ
  have hs0 : 0 < s := Real.sqrt_pos.mpr hL
  have hLs : L = s * s := (Real.mul_self_sqrt hL.le).symm
  have hc1 : 1 ≤ c := Real.one_le_rpow hC (by norm_num)
  have hρ1 : 1 ≤ ρ := Real.one_le_rpow (by norm_num) (by norm_num)
  have hρj : 1 ≤ ρ ^ j := one_le_pow₀ hρ1
  have h2j : (0 : ℝ) < 2 ^ j := by positivity
  have hM0 : 0 < C * s * 2 ^ j := by positivity
  have hW0 : 0 < (63 / 10000000 : ℝ) * c * s * ρ ^ j := by positivity
  have hWs : (63 / 10000000 : ℝ) * s ≤ (63 / 10000000 : ℝ) * c * s * ρ ^ j := by
    have : 1 ≤ c * ρ ^ j := one_le_mul_of_one_le_of_one_le hc1 hρj
    nlinarith
  -- expand the product
  have e1 : C * s * 2 ^ j / ((63 / 10000000 : ℝ) * c * s * ρ ^ j) *
      (3 * (190 / 2701 : ℝ) * L / (C * s * 2 ^ j)) =
      3 * (190 / 2701 : ℝ) * L / ((63 / 10000000 : ℝ) * c * s * ρ ^ j) := by
    field_simp
  have ea : 3 * (190 / 2701 : ℝ) * L / ((63 / 10000000 : ℝ) * c * s * ρ ^ j) =
      3 * (190 / 2701 : ℝ) / (63 / 10000000 : ℝ) * c⁻¹ * s * (ρ⁻¹) ^ j := by
    rw [hLs, inv_pow]
    field_simp
  have eb : C * s * 2 ^ j / ((63 / 10000000 : ℝ) * c * s * ρ ^ j) ≤
      B / ((63 / 10000000 : ℝ) * s) :=
    div_le_div₀ (hM0.le.trans hMB) hMB (by positivity) hWs
  have ec : 3 * (190 / 2701 : ℝ) * L / (C * s * 2 ^ j) =
      3 * (190 / 2701 : ℝ) * s / C * (1 / 2 : ℝ) ^ j := by
    rw [hLs, one_div_pow]
    field_simp
  calc (C * s * 2 ^ j / ((63 / 10000000 : ℝ) * c * s * ρ ^ j) + 1) *
        (3 * (190 / 2701 : ℝ) * L / (C * s * 2 ^ j) + 2)
      = C * s * 2 ^ j / ((63 / 10000000 : ℝ) * c * s * ρ ^ j) *
          (3 * (190 / 2701 : ℝ) * L / (C * s * 2 ^ j)) +
        2 * (C * s * 2 ^ j / ((63 / 10000000 : ℝ) * c * s * ρ ^ j)) +
        3 * (190 / 2701 : ℝ) * L / (C * s * 2 ^ j) + 2 := by ring
    _ ≤ 3 * (190 / 2701 : ℝ) / (63 / 10000000 : ℝ) * c⁻¹ * s * (ρ⁻¹) ^ j +
        2 * (B / ((63 / 10000000 : ℝ) * s)) +
        3 * (190 / 2701 : ℝ) * s / C * (1 / 2 : ℝ) ^ j + 2 := by
      rw [e1, ea, ec]
      linarith
    _ = _ := by ring

end Widths

/-! ## Section 4: The tail bound above `C √L` for every `C ≥ 3550` -/

section Tail

private lemma dy_rpow_third_cube {x : ℝ} (hx : 0 ≤ x) : (x ^ (3 : ℕ)) ^ ((1 : ℝ) / 3) = x := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
  norm_num

/-- **Tail bound above `C √(log t)`** (for every `C ≥ 3550`, conditional on
`SubintervalBoundProp`): for every `δ > 0` and all large `t`, the number of left-half solutions
with `C √L ≤ m ≤ M₀ = 32 L / L₂^{4/3}` is at most `(K(C) + δ) √L`, where
`K(C) = tailCoeff C = (3ε/γ) / (1 - 2^{-1/3}) · C^{-1/3} + 6ε / C`. -/
theorem leftHalf_tail_bound_of_subinterval (h_sub : SubintervalBoundProp) {C : ℝ}
    (hC : 3550 ≤ C) {δ : ℝ} (hδ : 0 < δ) :
    ∃ T : ℕ, ∀ t ≥ T,
      ({p ∈ leftHalfSet t | C * Real.sqrt (Real.log (t : ℝ)) ≤ (p.2 : ℝ) ∧
          (p.2 : ℝ) ≤ 32 * Real.log (t : ℝ) / (Real.log (Real.log (t : ℝ))) ^ ((4 : ℝ) / 3)}.ncard
        : ℝ) ≤ (tailCoeff C + δ) * Real.sqrt (Real.log (t : ℝ)) := by
  obtain ⟨L3min, hsub⟩ := h_sub
  have htend2 : Tendsto (fun t : ℕ => Real.log (Real.log (t : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have htend3 : Tendsto (fun t : ℕ => Real.log (Real.log (Real.log (t : ℝ)))) atTop atTop :=
    Real.tendsto_log_atTop.comp htend2
  obtain ⟨T1, hT1⟩ := eventually_atTop.mp (htend3.eventually_ge_atTop (max L3min (10 ^ 8)))
  obtain ⟨T2, hT2⟩ := eventually_atTop.mp (htend2.eventually_ge_atTop
    (max ((384 / ((63 / 10000000 : ℝ) * δ)) ^ 3) (max (12 / δ) 1)))
  refine ⟨max 16 (max T1 T2), fun t ht => ?_⟩
  have ht16 : 16 ≤ t := le_trans (le_max_left _ _) ht
  have ht2 : 2 ≤ t := by omega
  have hL3 := hT1 t (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) ht)
  have hL2X := hT2 t (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) ht)
  have hL3min : L3min ≤ Real.log (Real.log (Real.log (t : ℝ))) :=
    le_trans (le_max_left _ _) hL3
  have hL3' : (10 ^ 8 : ℝ) ≤ Real.log (Real.log (Real.log (t : ℝ))) :=
    le_trans (le_max_right _ _) hL3
  have hsub' := @hsub t ht16 hL3min
  obtain ⟨hL_pos, hL2_pos, hL2_large, hL_ge⟩ := dyadic_log_facts ht16 hL3'
  set L := Real.log (t : ℝ) with hLdef
  set L2 := Real.log L with hL2def
  set s := Real.sqrt L with hsdef
  set B := 32 * L / L2 ^ ((4 : ℝ) / 3) with hBdef
  have hX1 : (384 / ((63 / 10000000 : ℝ) * δ)) ^ 3 ≤ L2 := le_trans (le_max_left _ _) hL2X
  have hX2 : 12 / δ ≤ L2 := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hL2X
  have hX3 : 1 ≤ L2 := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hL2X
  have hs0 : 0 < s := Real.sqrt_pos.mpr hL_pos
  have hLs : L = s * s := (Real.mul_self_sqrt hL_pos.le).symm
  have hL1 : 1 ≤ L := (one_le_pow₀ hX3).trans hL_ge
  have hs1 : 1 ≤ s := by
    have h := Real.sqrt_le_sqrt hL1
    rwa [Real.sqrt_one] at h
  have hC0 : 0 < C := by linarith
  have hA0 : 0 < C * s := mul_pos hC0 hs0
  have hRHS : 0 ≤ (tailCoeff C + δ) * s := by
    have := tailCoeff_pos hC0
    positivity
  rcases lt_or_ge B (C * s) with hBA | hAB
  · have hempty : {p ∈ leftHalfSet t | C * s ≤ (p.2 : ℝ) ∧ (p.2 : ℝ) ≤ B} = ∅ := by
      ext p
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨-, h1, h2⟩
      linarith
    rw [hempty, Set.ncard_empty, Nat.cast_zero]
    exact hRHS
  -- block bound
  have hblock : ∀ M : ℝ, C * s ≤ M → M ≤ B →
      ({p ∈ leftHalfSet t | M ≤ (p.2 : ℝ) ∧ (p.2 : ℝ) ≤ min (2 * M) B}.ncard : ℝ) ≤
        (M / ((63 / 10000000 : ℝ) * M ^ ((1 : ℝ) / 3) * L ^ ((1 : ℝ) / 3)) + 1) *
          (3 * (190 / 2701 : ℝ) * L / M + 2) := by
    intro M hAM hMB
    have hM0 : 0 < M := lt_of_lt_of_le hA0 hAM
    have hW0 : 0 < (63 / 10000000 : ℝ) * M ^ ((1 : ℝ) / 3) * L ^ ((1 : ℝ) / 3) := by positivity
    have hK0 : 0 ≤ 3 * (190 / 2701 : ℝ) * L / M + 2 := by positivity
    have htop : M ≤ min (2 * M) B := le_min (by linarith) hMB
    have hpiece : ∀ m0 : ℝ, M ≤ m0 → m0 ≤ min (2 * M) B →
        ({p ∈ leftHalfSet t | m0 ≤ (p.2 : ℝ) ∧ (p.2 : ℝ) ≤
          m0 + (63 / 10000000 : ℝ) * M ^ ((1 : ℝ) / 3) * L ^ ((1 : ℝ) / 3)}.ncard : ℝ) ≤
          3 * (190 / 2701 : ℝ) * L / M + 2 := by
      intro m0 hm0 hm0t
      have h3550 : 3550 * s ≤ M := by nlinarith
      have hp := hsub' h3550 hm0 (hm0t.trans (min_le_left _ _)) (hm0t.trans (min_le_right _ _))
      have hm0pos : 0 < m0 := lt_of_lt_of_le hM0 hm0
      have hfl : (Nat.floor ((190 / 2701 : ℝ) * L / m0) : ℝ) ≤ (190 / 2701 : ℝ) * L / m0 :=
        Nat.floor_le (by positivity)
      have hdiv : (190 / 2701 : ℝ) * L / m0 ≤ (190 / 2701 : ℝ) * L / M :=
        div_le_div_of_nonneg_left (by positivity) hM0 hm0
      calc _ ≤ 3 * (Nat.floor ((190 / 2701 : ℝ) * L / m0) : ℝ) + 2 := hp
        _ ≤ 3 * ((190 / 2701 : ℝ) * L / M) + 2 := by linarith
        _ = 3 * (190 / 2701 : ℝ) * L / M + 2 := by ring
    have h := dy_tiling ht2 hW0 hK0 htop hpiece
    refine h.trans (mul_le_mul_of_nonneg_right ?_ hK0)
    have h1 : min (2 * M) B - M ≤ M := by linarith [min_le_left (2 * M) B]
    linarith [div_le_div_of_nonneg_right h1 hW0.le]
  have hdy := dy_dyadic ht2 hA0 hAB _ hblock
  -- bound on the number of blocks
  set J := Nat.log 2 (Nat.floor (B / (C * s))) + 1 with hJdef
  have hL2_43 : 1 ≤ L2 ^ ((4 : ℝ) / 3) := Real.one_le_rpow hX3 (by norm_num)
  have hBA_le : B / (C * s) ≤ L := by
    rw [div_le_iff₀ hA0, hBdef, div_le_iff₀ (by positivity)]
    have h1 : 32 ≤ C * s := by nlinarith
    have h2 := mul_le_mul (mul_le_mul_of_nonneg_left h1 hL_pos.le) hL2_43 (by norm_num)
      (by positivity)
    linarith
  have hJ_le : (J : ℝ) ≤ 2 * L2 + 1 := by
    have h1 : (2 : ℝ) ^ (Nat.log 2 (Nat.floor (B / (C * s)))) ≤ L :=
      (dy_two_pow_pred_le hA0 hAB).trans hBA_le
    have h2 : ((Nat.log 2 (Nat.floor (B / (C * s))) : ℕ) : ℝ) * Real.log 2 ≤ L2 := by
      have := Real.log_le_log (by positivity) h1
      rwa [Real.log_pow] at this
    have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    have h3 : ((Nat.log 2 (Nat.floor (B / (C * s))) : ℕ) : ℝ) ≤ 2 * L2 := by
      nlinarith [Nat.cast_nonneg (α := ℝ) (Nat.log 2 (Nat.floor (B / (C * s))))]
    rw [hJdef]
    push_cast
    linarith
  -- per-term bound and summation
  have hterm : ∀ j ∈ Finset.range J,
      (C * s * 2 ^ j / ((63 / 10000000 : ℝ) * (C * s * 2 ^ j) ^ ((1 : ℝ) / 3) *
        L ^ ((1 : ℝ) / 3)) + 1) * (3 * (190 / 2701 : ℝ) * L / (C * s * 2 ^ j) + 2) ≤
      3 * (190 / 2701 : ℝ) / (63 / 10000000 : ℝ) * C ^ (-(1 : ℝ) / 3) * s *
          ((2 : ℝ) ^ (-(1 : ℝ) / 3)) ^ j +
        3 * (190 / 2701 : ℝ) * s / C * (1 / 2 : ℝ) ^ j +
        (2 * B / ((63 / 10000000 : ℝ) * s) + 2) := fun j hj =>
    dy_term_bound (by linarith) hL_pos j (dy_pow_le hA0 hAB (Finset.mem_range.mp hj))
  have hsum := Finset.sum_le_sum hterm
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, ← Finset.mul_sum, ← Finset.mul_sum] at hsum
  have hr0 : (0 : ℝ) < (2 : ℝ) ^ (-(1 : ℝ) / 3) := by positivity
  have hr1 : (2 : ℝ) ^ (-(1 : ℝ) / 3) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  have hg1 : ∑ j ∈ Finset.range J, ((2 : ℝ) ^ (-(1 : ℝ) / 3)) ^ j ≤
      (1 - (2 : ℝ) ^ (-(1 : ℝ) / 3))⁻¹ := by
    rw [Finset.range_eq_Ico]
    simpa using geom_sum_Ico_le_of_lt_one (m := 0) (n := J) hr0.le hr1
  have hg2 : ∑ j ∈ Finset.range J, (1 / 2 : ℝ) ^ j ≤ (1 - 1 / 2 : ℝ)⁻¹ := by
    rw [Finset.range_eq_Ico]
    simpa using geom_sum_Ico_le_of_lt_one (m := 0) (n := J) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)
  have hc0 : 0 < C ^ (-(1 : ℝ) / 3) := by positivity
  have hmain : 3 * (190 / 2701 : ℝ) / (63 / 10000000 : ℝ) * C ^ (-(1 : ℝ) / 3) * s *
        ∑ j ∈ Finset.range J, ((2 : ℝ) ^ (-(1 : ℝ) / 3)) ^ j +
      3 * (190 / 2701 : ℝ) * s / C * ∑ j ∈ Finset.range J, (1 / 2 : ℝ) ^ j ≤
      tailCoeff C * s := by
    have e1 : tailCoeff C * s =
        3 * (190 / 2701 : ℝ) / (63 / 10000000 : ℝ) * C ^ (-(1 : ℝ) / 3) * s *
          (1 - (2 : ℝ) ^ (-(1 : ℝ) / 3))⁻¹ +
        3 * (190 / 2701 : ℝ) * s / C * (1 - 1 / 2 : ℝ)⁻¹ := by
      rw [tailCoeff]
      field_simp
      ring
    rw [e1]
    have hk1 : 0 ≤ 3 * (190 / 2701 : ℝ) / (63 / 10000000 : ℝ) * C ^ (-(1 : ℝ) / 3) * s := by
      positivity
    have hk2 : 0 ≤ 3 * (190 / 2701 : ℝ) * s / C := by positivity
    have := mul_le_mul_of_nonneg_left hg1 hk1
    have := mul_le_mul_of_nonneg_left hg2 hk2
    linarith
  -- the error term `J (2B/(γ s) + 2) ≤ δ s`
  have herr : (J : ℝ) * (2 * B / ((63 / 10000000 : ℝ) * s) + 2) ≤ δ * s := by
    set c3 := L2 ^ ((1 : ℝ) / 3) with hc3
    have hL2c : 0 < c3 := by positivity
    have hsplit : L2 ^ ((4 : ℝ) / 3) = L2 * c3 := by
      rw [hc3, show (4 : ℝ) / 3 = 1 + 1 / 3 by norm_num, Real.rpow_add hL2_pos, Real.rpow_one]
    have hB2 : 2 * B / ((63 / 10000000 : ℝ) * s) =
        64 * s / ((63 / 10000000 : ℝ) * (L2 * c3)) := by
      rw [hBdef, hsplit, hLs]
      field_simp
      ring
    have hcube : 384 / ((63 / 10000000 : ℝ) * δ) ≤ c3 := by
      have h1 := Real.rpow_le_rpow (by positivity) hX1 (by norm_num : (0 : ℝ) ≤ 1 / 3)
      rwa [dy_rpow_third_cube (by positivity)] at h1
    have hJ3 : (J : ℝ) ≤ 3 * L2 := by linarith
    have hT1' : (J : ℝ) * (2 * B / ((63 / 10000000 : ℝ) * s)) ≤ δ / 2 * s := by
      rw [hB2]
      have hk : 0 ≤ 64 * s / ((63 / 10000000 : ℝ) * (L2 * c3)) := by positivity
      have e : 3 * L2 * (64 * s / ((63 / 10000000 : ℝ) * (L2 * c3))) =
          192 * s / ((63 / 10000000 : ℝ) * c3) := by
        field_simp
        ring
      have h1 : 384 ≤ (63 / 10000000 : ℝ) * δ * c3 := by
        have := (div_le_iff₀ (by positivity : (0 : ℝ) < (63 / 10000000 : ℝ) * δ)).mp hcube
        linarith
      have h2 : 192 * s / ((63 / 10000000 : ℝ) * c3) ≤ δ / 2 * s := by
        rw [div_le_iff₀ (by positivity)]
        have e2 : δ / 2 * s * ((63 / 10000000 : ℝ) * c3) =
            s / 2 * ((63 / 10000000 : ℝ) * δ * c3) := by ring
        rw [e2]
        have := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ s / 2)
        linarith
      calc (J : ℝ) * (64 * s / ((63 / 10000000 : ℝ) * (L2 * c3)))
          ≤ 3 * L2 * (64 * s / ((63 / 10000000 : ℝ) * (L2 * c3))) :=
            mul_le_mul_of_nonneg_right hJ3 hk
        _ = 192 * s / ((63 / 10000000 : ℝ) * c3) := e
        _ ≤ δ / 2 * s := h2
    have hT2' : 2 * (J : ℝ) ≤ δ / 2 * s := by
      have hsL2 : L2 ^ 5 ≤ s := by
        have h1 := Real.sqrt_le_sqrt hL_ge
        have h2 : Real.sqrt (L2 ^ 10) = L2 ^ 5 := by
          rw [show L2 ^ 10 = (L2 ^ 5) ^ 2 by ring, Real.sqrt_sq (by positivity)]
        rwa [h2] at h1
      have hL24 : 12 / δ ≤ L2 ^ 4 := hX2.trans (le_self_pow₀ hX3 (by norm_num))
      have h12 : 12 ≤ δ * L2 ^ 4 := by
        have := (div_le_iff₀ hδ).mp hL24
        linarith
      have h6 : 6 * L2 ≤ δ / 2 * L2 ^ 5 := by
        have e : δ / 2 * L2 ^ 5 = L2 / 2 * (δ * L2 ^ 4) := by ring
        rw [e]
        have := mul_le_mul_of_nonneg_left h12 (by positivity : (0 : ℝ) ≤ L2 / 2)
        linarith
      have h7 : δ / 2 * L2 ^ 5 ≤ δ / 2 * s := mul_le_mul_of_nonneg_left hsL2 (by positivity)
      linarith
    calc (J : ℝ) * (2 * B / ((63 / 10000000 : ℝ) * s) + 2)
        = (J : ℝ) * (2 * B / ((63 / 10000000 : ℝ) * s)) + 2 * (J : ℝ) := by ring
      _ ≤ δ / 2 * s + δ / 2 * s := add_le_add hT1' hT2'
      _ = δ * s := by ring
  calc ({p ∈ leftHalfSet t | C * s ≤ (p.2 : ℝ) ∧ (p.2 : ℝ) ≤ B}.ncard : ℝ)
      ≤ _ := hdy
    _ ≤ _ := hsum
    _ ≤ tailCoeff C * s + (J : ℝ) * (2 * B / ((63 / 10000000 : ℝ) * s) + 2) := by
        linarith [hmain]
    _ ≤ tailCoeff C * s + δ * s := by linarith [herr]
    _ = (tailCoeff C + δ) * s := by ring

end Tail

/-! ## Section 5: Global assembly — `N(t) ≤ 28400 √(log t)`, Big-O and little-o under `BS` -/

section Global

/-- Outer solutions (`ε = 1/12`) split into the small window `2 ≤ m ≤ C √L` and the tail
`[C √L, M₀]`. -/
theorem outerLeftCount_le_smallWindow_add_tail {t : ℕ} (ht16 : 16 ≤ t)
    (hL3 : (10 ^ 8 : ℝ) ≤ Real.log (Real.log (Real.log (t : ℝ)))) (C : ℝ) :
    (outerLeftCount (1 / 12) t : ℝ) ≤ ((smallWindowSet C t).ncard : ℝ) +
      ({p ∈ leftHalfSet t | C * Real.sqrt (Real.log (t : ℝ)) ≤ (p.2 : ℝ) ∧
          (p.2 : ℝ) ≤ 32 * Real.log (t : ℝ) / (Real.log (Real.log (t : ℝ))) ^ ((4 : ℝ) / 3)}.ncard
        : ℝ) := by
  have ht2 : 2 ≤ t := by omega
  set S2 := {p ∈ leftHalfSet t | C * Real.sqrt (Real.log (t : ℝ)) ≤ (p.2 : ℝ) ∧
    (p.2 : ℝ) ≤ 32 * Real.log (t : ℝ) / (Real.log (Real.log (t : ℝ))) ^ ((4 : ℝ) / 3)} with hS2
  have hsub : outerLeftSet (1 / 12) t ⊆ smallWindowSet C t ∪ S2 := by
    rintro ⟨n, m⟩ hp
    have hlh := outerLeftSet_subset_leftHalfSet (1 / 12) t hp
    have hm2 : 2 ≤ m := hp.2.1
    have hM0 := snd_le_M0_of_mem_outerLeftSet ht16 hL3 hp
    rcases le_total (m : ℝ) (C * Real.sqrt (Real.log (t : ℝ))) with h | h
    · exact Or.inl ⟨hlh, hm2, h⟩
    · exact Or.inr ⟨hlh, h, hM0⟩
  have hfin1 : (smallWindowSet C t).Finite :=
    (leftHalfSet_finite ht2).subset (fun _ hp => hp.1)
  have hfin2 : S2.Finite := (leftHalfSet_finite ht2).subset (fun _ hp => hp.1)
  have h1 := Set.ncard_le_ncard hsub (hfin1.union hfin2)
  have h2 := Set.ncard_union_le (smallWindowSet C t) S2
  have h3 : outerLeftCount (1 / 12) t ≤ (smallWindowSet C t).ncard + S2.ncard := by
    unfold outerLeftCount
    omega
  exact_mod_cast h3

/-- The small-window count is at most `C √L` (column injectivity). -/
theorem smallWindowSet_ncard_le {t : ℕ} (ht : 2 ≤ t) {C : ℝ} (hC : 0 ≤ C) :
    ((smallWindowSet C t).ncard : ℝ) ≤ C * Real.sqrt (Real.log (t : ℝ)) := by
  have hnat : (smallWindowSet C t).ncard ≤ Nat.floor (C * Real.sqrt (Real.log (t : ℝ))) :=
    ncard_le_of_subset_leftHalfSet_of_snd_le ht (fun _ hp => hp.1)
      (fun p hp => Nat.le_floor hp.2.2)
  exact (by exact_mod_cast hnat : ((smallWindowSet C t).ncard : ℝ) ≤
    (Nat.floor (C * Real.sqrt (Real.log (t : ℝ))) : ℝ)).trans (Nat.floor_le (by positivity))

private lemma dy_tendsto_log3 :
    Tendsto (fun t : ℕ => Real.log (Real.log (Real.log (t : ℝ)))) atTop atTop :=
  Real.tendsto_log_atTop.comp
    (Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))

/-- **`N(t) ≤ 28400 √(log t)`** for all large `t`, conditional on `SubintervalBoundProp`
(`2 (C_* + K(C_*)) ≤ 2 (3550 + 10644) = 28388` plus slack). -/
theorem multiplicity_le_28400_sqrt_log_of_subinterval (h_sub : SubintervalBoundProp) :
    ∃ T : ℕ, ∀ t ≥ T, (N t : ℝ) ≤ 28400 * Real.sqrt (Real.log (t : ℝ)) := by
  obtain ⟨T1, hT1⟩ := multiplicity_le_six_add_two_mul_outer (1 / 12) (by norm_num) (by norm_num)
  obtain ⟨T2, hT2⟩ := leftHalf_tail_bound_of_subinterval h_sub (le_refl (3550 : ℝ)) one_pos
  obtain ⟨T3, hT3⟩ := eventually_atTop.mp (dy_tendsto_log3.eventually_ge_atTop (10 ^ 8 : ℝ))
  refine ⟨max 16 (max T1 (max T2 T3)), fun t ht => ?_⟩
  have ht16 : 16 ≤ t := le_trans (le_max_left _ _) ht
  have htT1 : T1 ≤ t := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) ht
  have htT2 : T2 ≤ t :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) ht
  have htT3 : T3 ≤ t :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) ht
  have hL3 := hT3 t htT3
  obtain ⟨hL_pos, _, hL2_large, hL_ge⟩ := dyadic_log_facts ht16 hL3
  have hL1 : 1 ≤ Real.log (t : ℝ) :=
    (one_le_pow₀ (by linarith : (1 : ℝ) ≤ Real.log (Real.log (t : ℝ)))).trans hL_ge
  have hs1 : 1 ≤ Real.sqrt (Real.log (t : ℝ)) := by
    have h := Real.sqrt_le_sqrt hL1
    rwa [Real.sqrt_one] at h
  have hmaster : (N t : ℝ) ≤ 6 + 2 * (outerLeftCount (1 / 12) t : ℝ) := by
    exact_mod_cast hT1 t htT1
  have hsplit := outerLeftCount_le_smallWindow_add_tail ht16 hL3 3550
  have hsmall := smallWindowSet_ncard_le (by omega : 2 ≤ t) (by norm_num : (0 : ℝ) ≤ 3550)
  have htail := hT2 t htT2
  have hK := tailCoeff_3550_le
  have hK' : (tailCoeff 3550 + 1) * Real.sqrt (Real.log (t : ℝ)) ≤
      10645 * Real.sqrt (Real.log (t : ℝ)) := by nlinarith
  nlinarith

/-- **`N(t) ≤ 30000 √(log t)`** for all large `t`, conditional on `SubintervalBoundProp`. -/
theorem multiplicity_le_30000_sqrt_log_of_subinterval (h_sub : SubintervalBoundProp) :
    ∃ T : ℕ, ∀ t ≥ T, (N t : ℝ) ≤ 30000 * Real.sqrt (Real.log (t : ℝ)) := by
  obtain ⟨T, hT⟩ := multiplicity_le_28400_sqrt_log_of_subinterval h_sub
  refine ⟨T, fun t ht => (hT t ht).trans ?_⟩
  have := Real.sqrt_nonneg (Real.log (t : ℝ))
  nlinarith

/-- **`N(t) = O(√(log t))`**, conditional on `SubintervalBoundProp`. -/
theorem multiplicity_isBigO_sqrt_log_of_subinterval (h_sub : SubintervalBoundProp) :
    (fun t : ℕ => (N t : ℝ)) =O[atTop] (fun t : ℕ => Real.sqrt (Real.log (t : ℝ))) := by
  obtain ⟨T, hT⟩ := multiplicity_le_28400_sqrt_log_of_subinterval h_sub
  refine IsBigO.of_bound 28400 (eventually_atTop.mpr ⟨T, fun t ht => ?_⟩)
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  exact hT t ht

/-- **`N(t) = o(√(log t))` under `BS(A)`**, conditional on `SubintervalBoundProp`: the tail
`[C √L, M₀]` costs `2 K(C) √L` with `K(C) → 0` as `C → ∞`, while `BS` makes the window
`[2, C √L]` cost `o(√L)` for every fixed `C`. -/
theorem multiplicity_isLittleO_sqrt_log_of_BS_of_subinterval (h_sub : SubintervalBoundProp)
    (hBS : BulkSmoothnessHypothesis) :
    (fun t : ℕ => (N t : ℝ)) =o[atTop] (fun t : ℕ => Real.sqrt (Real.log (t : ℝ))) := by
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨C, hCε, hC3550⟩ := ((tendsto_tailCoeff_atTop.eventually
    (gt_mem_nhds (by positivity : (0 : ℝ) < ε / 8))).and (eventually_ge_atTop (3550 : ℝ))).exists
  have hsmallO := Asymptotics.isLittleO_iff.mp
    (smallWindowCount_isLittleO_sqrt_log_of_BS hBS (C := C) (by linarith))
    (by positivity : (0 : ℝ) < ε / 8)
  obtain ⟨T1, hT1⟩ := multiplicity_le_six_add_two_mul_outer (1 / 12) (by norm_num) (by norm_num)
  obtain ⟨T2, hT2⟩ := leftHalf_tail_bound_of_subinterval h_sub hC3550
    (by positivity : (0 : ℝ) < ε / 16)
  have hsqrt : Tendsto (fun t : ℕ => Real.sqrt (Real.log (t : ℝ))) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [hsmallO, dy_tendsto_log3.eventually_ge_atTop (10 ^ 8 : ℝ),
    hsqrt.eventually_ge_atTop (48 / ε), eventually_ge_atTop T1, eventually_ge_atTop T2,
    eventually_ge_atTop 16] with t hsmall hL3 hs htT1 htT2 ht16
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Real.sqrt_nonneg _)] at hsmall
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  have hmaster : (N t : ℝ) ≤ 6 + 2 * (outerLeftCount (1 / 12) t : ℝ) := by
    exact_mod_cast hT1 t htT1
  have hsplit := outerLeftCount_le_smallWindow_add_tail ht16 hL3 C
  have htail := hT2 t htT2
  have h6 : 6 ≤ ε / 8 * Real.sqrt (Real.log (t : ℝ)) := by
    have := (div_le_iff₀ hε).mp hs
    linarith
  have htailC : (tailCoeff C + ε / 16) * Real.sqrt (Real.log (t : ℝ)) ≤
      (ε / 8 + ε / 16) * Real.sqrt (Real.log (t : ℝ)) :=
    mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)
  nlinarith

end Global

end SingmastersConjecture.Outer.SqrtLogBound
