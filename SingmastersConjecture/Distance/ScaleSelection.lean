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

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Int.Interval

/-!
# Section 3.1: Scale Selection (Lemma 3.1)

This module proves **Lemma 3.1** of Matomäki–Radziwiłł–Shao–Tao–Teräväinen (arXiv:2106.03335):
given `0 < ε < 1`, `P₀ : ℝ`, and integers `m' < m ≤ n < n'` with `n'` sufficiently large
depending on `ε` and `P₀`, if either `m - m' ≥ exp((log n')^(2/3 + ε))` or
`m, m', n' - n ≥ exp((log n')^(2/3 + ε))`, then there exists a power-of-two scale `P ≥ P₀`
satisfying the upper bound (i), linear-combination dichotomy (ii), and separation (iii).
-/

@[expose] public section

open Real

namespace SingmastersConjecture.Distance

/-- A scale `P > 1` satisfying conditions (i), (ii), and (iii) of Lemma 3.1 for `(n, m, n', m')`
at parameter `ε`. -/
structure GoodScale (ε : ℝ) (n m n' m' : ℕ) (P : ℝ) : Prop where
  one_lt_P : 1 < P
  /-- (i) `n' ≤ exp((log P)^(3/2 - ε/10))` (hence also `m, m', n ≤ exp((log P)^(3/2 - ε/10))`). -/
  upper : (n' : ℝ) ≤ exp (log P ^ ((3 : ℝ) / 2 - ε / 10))
  /-- (ii) Dichotomy for integer linear combinations with coefficients `≤ (log P)^(1/100)`. -/
  dichotomy : ∀ (a a' b b' : ℤ) (j : ℕ),
    |(a : ℝ)| ≤ log P ^ ((1 : ℝ) / 100) →
    |(a' : ℝ)| ≤ log P ^ ((1 : ℝ) / 100) →
    |(b : ℝ)| ≤ log P ^ ((1 : ℝ) / 100) →
    |(b' : ℝ)| ≤ log P ^ ((1 : ℝ) / 100) →
    1 ≤ j →
    |(a : ℝ) * m + (a' : ℝ) * m' + (b : ℝ) * n + (b' : ℝ) * n'| ≤ P ^ j / log P ^ (1000 : ℕ) ∨
    P ^ j * log P ^ (1000 : ℕ) ≤ |(a : ℝ) * m + (a' : ℝ) * m' + (b : ℝ) * n + (b' : ℝ) * n'|
  /-- (iii) Separation at scale `P * (log P)^100`. -/
  separation :
    P * log P ^ (100 : ℕ) ≤ (m : ℝ) - m' ∨
    (P * log P ^ (100 : ℕ) ≤ (m : ℝ) ∧
     P * log P ^ (100 : ℕ) ≤ (m' : ℝ) ∧
     P * log P ^ (100 : ℕ) ≤ (n' : ℝ) - n)

/-! ## Elementary Real-Analytic Helpers -/

/-- For any `a < b` and `C`, `C * x^a ≤ x^b` for all sufficiently large `x ≥ 1`. -/
lemma mul_rpow_le_rpow_eventually {a b C : ℝ} (hab : a < b) :
    ∃ X : ℝ, 1 ≤ X ∧ ∀ x : ℝ, X ≤ x → C * x ^ a ≤ x ^ b := by
  have hd : 0 < b - a := sub_pos.mpr hab
  refine ⟨max 1 (max C 1 ^ (b - a)⁻¹), le_max_left _ _, fun x hx => ?_⟩
  have hx1 : 1 ≤ x := le_trans (le_max_left _ _) hx
  have hxpos : 0 < x := by linarith
  have h1 : max C 1 ^ (b - a)⁻¹ ≤ x := le_trans (le_max_right _ _) hx
  have h2 : max C 1 ≤ x ^ (b - a) := by
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg (by positivity) _) h1 hd.le
    rwa [← Real.rpow_mul (by positivity), inv_mul_cancel₀ hd.ne', Real.rpow_one] at hpow
  have hC : C ≤ x ^ (b - a) := le_trans (le_max_left _ _) h2
  calc C * x ^ a ≤ x ^ (b - a) * x ^ a := by gcongr
    _ = x ^ ((b - a) + a) := (Real.rpow_add hxpos _ _).symm
    _ = x ^ b := by congr 1; ring

/-- For any `α > 0` and `C`, `C * log x + D ≤ x^α` for all sufficiently large `x ≥ 1`. -/
lemma mul_log_add_le_rpow_eventually {α C D : ℝ} (hα : 0 < α) :
    ∃ X : ℝ, 1 ≤ X ∧ ∀ x : ℝ, X ≤ x → C * log x + D ≤ x ^ α := by
  set K : ℝ := max C 0 * (2 / α) + max D 0
  obtain ⟨X, hX1, hX⟩ := mul_rpow_le_rpow_eventually (a := α / 2) (b := α) (C := K) (by linarith)
  refine ⟨X, hX1, fun x hx => ?_⟩
  have hx1 : 1 ≤ x := le_trans hX1 hx
  have hxpos : 0 < x := by linarith
  have hlog : log x ≤ (2 / α) * x ^ (α / 2) := by
    have h1 : log (x ^ (α / 2)) ≤ x ^ (α / 2) := by
      have hsub := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hxpos (α / 2))
      linarith
    rw [Real.log_rpow hxpos] at h1
    have hα2 : 0 < α / 2 := by linarith
    have hmul := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ 2 / α by positivity)
    have hcancel : (2 / α) * ((α / 2) * log x) = log x := by field_simp
    linarith
  have hlog_nn : 0 ≤ log x := Real.log_nonneg hx1
  have hpow1 : (1 : ℝ) ≤ x ^ (α / 2) := Real.one_le_rpow hx1 (by linarith)
  have hC : C * log x ≤ max C 0 * ((2 / α) * x ^ (α / 2)) := by
    calc C * log x ≤ max C 0 * log x := mul_le_mul_of_nonneg_right (le_max_left _ _) hlog_nn
      _ ≤ max C 0 * ((2 / α) * x ^ (α / 2)) :=
        mul_le_mul_of_nonneg_left hlog (le_max_right _ _)
  have hD : D ≤ max D 0 * x ^ (α / 2) := by
    calc D ≤ max D 0 := le_max_left _ _
      _ = max D 0 * 1 := (mul_one _).symm
      _ ≤ max D 0 * x ^ (α / 2) := mul_le_mul_of_nonneg_left hpow1 (le_max_right _ _)
  have hsum : C * log x + D ≤ K * x ^ (α / 2) := by
    dsimp only [K]; linarith
  exact le_trans hsum (hX x hx)

/-- `1 / 2 < log 2`. -/
lemma half_lt_log_two : (1 : ℝ) / 2 < log 2 := by
  have hexp1 : exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hexp_half : exp ((1 : ℝ) / 2) < 2 := by
    have hsq : (exp ((1 : ℝ) / 2)) ^ 2 < (2 : ℝ) ^ 2 := by
      have h : (exp ((1 : ℝ) / 2)) ^ 2 = exp 1 := by
        rw [sq, ← Real.exp_add]
        norm_num
      rw [h]
      linarith
    nlinarith [Real.exp_pos ((1 : ℝ) / 2)]
  have := Real.log_lt_log (Real.exp_pos _) hexp_half
  rwa [Real.log_exp] at this

/-- `log 2 ≤ 1`. -/
lemma log_two_le_one : log 2 ≤ 1 := by
  have h : (2 : ℝ) ≤ exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  simpa [Real.log_exp] using Real.log_le_log (by norm_num) h

/-- A finite set of natural numbers of diameter at most `d` has cardinality at most `d + 1`. -/
lemma card_le_of_diam_le {s : Finset ℕ} {d : ℕ}
    (hd : ∀ r₁ ∈ s, ∀ r₂ ∈ s, r₁ ≤ r₂ → r₂ - r₁ ≤ d) :
    s.card ≤ d + 1 := by
  rcases s.eq_empty_or_nonempty with rfl | hne
  · simp
  · set m := s.min' hne
    have hm : m ∈ s := Finset.min'_mem s hne
    have hsub : s ⊆ Finset.Icc m (m + d) := by
      intro r hr
      rw [Finset.mem_Icc]
      have hle : m ≤ r := Finset.min'_le s r hr
      have hdiff : r - m ≤ d := hd m hm r hr hle
      exact ⟨hle, by omega⟩
    calc s.card ≤ (Finset.Icc m (m + d)).card := Finset.card_le_card hsub
      _ = d + 1 := by simp [Nat.card_Icc]; omega

/-! ## Proof of Lemma 3.1 -/

/-- **Lemma 3.1** (Selection of scale): given `0 < ε < 1` and any lower bound `P₀`, for `n'`
sufficiently large (depending on `ε` and `P₀`) and `m' < m ≤ n < n'` satisfying the separation
hypothesis, there exists `P ≥ P₀` satisfying `GoodScale ε n m n' m' P`. -/
theorem exists_good_scale {ε P₀ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ N₀ : ℕ, ∀ (n m n' m' : ℕ),
      N₀ ≤ n' → m' < m → m ≤ n → n < n' →
      (exp (log n' ^ ((2 : ℝ) / 3 + ε)) ≤ (m : ℝ) - m' ∨
        (exp (log n' ^ ((2 : ℝ) / 3 + ε)) ≤ (m : ℝ) ∧
         exp (log n' ^ ((2 : ℝ) / 3 + ε)) ≤ (m' : ℝ) ∧
         exp (log n' ^ ((2 : ℝ) / 3 + ε)) ≤ (n' : ℝ) - n)) →
      ∃ P : ℝ, P₀ ≤ P ∧ GoodScale ε n m n' m' P := by
  -- Collect asymptotic thresholds on `L = log n'`.
  obtain ⟨L₁, hL₁_ge, hL₁⟩ := mul_rpow_le_rpow_eventually
    (a := (2 : ℝ) / 3 + ε / 2) (b := (2 : ℝ) / 3 + ε) (C := 202) (by linarith)
  obtain ⟨L₂, hL₂_ge, hL₂⟩ := mul_log_add_le_rpow_eventually
    (α := (1 : ℝ) / 100) (C := 4000) (D := 1) (by norm_num)
  obtain ⟨L₃, hL₃_ge, hL₃⟩ := mul_rpow_le_rpow_eventually
    (a := (1 : ℝ) / 3) (b := (19 : ℝ) / 30) (C := 1000) (by norm_num)
  obtain ⟨L₄, hL₄_ge, hL₄⟩ := mul_log_add_le_rpow_eventually
    (α := (1 : ℝ)) (C := 2000) (D := 1000) (by norm_num)
  set A₀ : ℝ := max (max 10 (log (max P₀ 2))) (L₂ / 2)
  set L₅ : ℝ := max A₀ 1 ^ ((2 / 3 + ε / 2)⁻¹ : ℝ)
  set Lmin : ℝ := max (max (max L₁ L₃) (max L₄ L₅)) 50
  have hLmin_ge50 : 50 ≤ Lmin := le_max_right _ _
  refine ⟨⌈exp Lmin⌉₊ + 2, fun n m n' m' hn' hmm' hmn hnn' hsep => ?_⟩
  have hn'_pos : (0 : ℝ) < (n' : ℝ) := by
    have : 2 ≤ n' := by omega
    exact_mod_cast (show 0 < n' by omega)
  have hL_ge_Lmin : Lmin ≤ log (n' : ℝ) := by
    have hexp_le : exp Lmin ≤ (n' : ℝ) := by
      have h1 : (⌈exp Lmin⌉₊ : ℝ) ≤ (n' : ℝ) := by exact_mod_cast (show ⌈exp Lmin⌉₊ ≤ n' by omega)
      exact le_trans (Nat.le_ceil _) h1
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hexp_le
  set L : ℝ := log (n' : ℝ)
  have hL50 : 50 ≤ L := le_trans hLmin_ge50 hL_ge_Lmin
  have hL1 : 1 ≤ L := by linarith
  have hLpos : 0 < L := by linarith
  have hα_pos : (0 : ℝ) < 2 / 3 + ε / 2 := by linarith
  set A : ℝ := L ^ ((2 : ℝ) / 3 + ε / 2)
  have hA_ge_A₀ : A₀ ≤ A := by
    have hL5 : L₅ ≤ L := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
      (le_max_left _ _))) hL_ge_Lmin
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg (by positivity) _) hL5 hα_pos.le
    rw [← Real.rpow_mul (by positivity), inv_mul_cancel₀ hα_pos.ne', Real.rpow_one] at hpow
    exact le_trans (le_max_left _ _) hpow
  have hA10 : 10 ≤ A := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hA_ge_A₀
  have hA_pos : 0 < A := by linarith
  have h2A_ge_L2 : L₂ ≤ 2 * A := by
    have : L₂ / 2 ≤ A := le_trans (le_max_right _ _) hA_ge_A₀
    linarith
  have hlog2_pos : 0 < log 2 := lt_trans (by norm_num) half_lt_log_two
  -- Candidate powers of two `P = 2^r` with `exp A ≤ 2^r ≤ exp (2 * A)`.
  set rLo : ℕ := ⌈A / log 2⌉₊
  set rHi : ℕ := ⌊2 * A / log 2⌋₊
  set R_cand : Finset ℕ := Finset.Icc rLo rHi
  have hR_props : ∀ r ∈ R_cand, A ≤ log ((2 : ℝ) ^ r) ∧ log ((2 : ℝ) ^ r) ≤ 2 * A := by
    intro r hr
    rw [Finset.mem_Icc] at hr
    rw [Real.log_pow]
    constructor
    · have h1 : A / log 2 ≤ (r : ℝ) :=
        le_trans (Nat.le_ceil _) (by exact_mod_cast hr.1)
      exact (div_le_iff₀ hlog2_pos).mp h1
    · have h2 : (r : ℝ) ≤ 2 * A / log 2 :=
        le_trans (by exact_mod_cast hr.2) (Nat.floor_le (by positivity))
      exact (le_div_iff₀ hlog2_pos).mp h2
  -- Cardinality lower bound on `R_cand`.
  have hR_card : A / 2 ≤ (R_cand.card : ℝ) := by
    have hlo_lt : (rLo : ℝ) < A / log 2 + 1 := Nat.ceil_lt_add_one (by positivity)
    have hhi_gt : 2 * A / log 2 - 1 < (rHi : ℝ) := Nat.sub_one_lt_floor _
    have hle_lo_hi : rLo ≤ rHi := by
      have hA_div : A ≤ A / log 2 := by
        rw [le_div_iff₀ hlog2_pos]
        nlinarith [log_two_le_one]
      have hdiff : 2 * A / log 2 - A / log 2 = A / log 2 := by ring
      have hlt_real : (rLo : ℝ) < (rHi : ℝ) + 1 := by linarith
      have hlt_nat : rLo < rHi + 1 := by exact_mod_cast hlt_real
      omega
    have hcard_eq : R_cand.card = rHi + 1 - rLo := by
      simp [R_cand, Nat.card_Icc]
    have hcard_real' : (R_cand.card : ℝ) = ((rHi + 1 : ℕ) : ℝ) - (rLo : ℝ) := by
      rw [hcard_eq, Nat.cast_sub (by omega)]
    have hA_div : A ≤ A / log 2 := by
      rw [le_div_iff₀ hlog2_pos]
      nlinarith [log_two_le_one]
    have hdiff : 2 * A / log 2 - (A / log 2) = A / log 2 := by ring
    push_cast at hcard_real'
    linarith
  -- Parameters for bounding bad scales.
  set Kmax : ℕ := ⌊(2 * A) ^ ((1 : ℝ) / 100)⌋₊
  set Jmax : ℕ := ⌊3 * L ^ ((1 : ℝ) / 3)⌋₊
  set Dmax : ℕ := ⌊4000 * log (2 * A)⌋₊
  set coeffSet : Finset ℤ := Finset.Icc (-(Kmax : ℤ)) (Kmax : ℤ)
  set jSet : Finset ℕ := Finset.Icc 1 Jmax
  set tuples := (((coeffSet ×ˢ coeffSet) ×ˢ (coeffSet ×ˢ coeffSet)) ×ˢ jSet)
  let badFor : ((ℤ × ℤ) × (ℤ × ℤ)) × ℕ → Finset ℕ := fun t =>
    let X : ℝ := (t.1.1.1 : ℝ) * m + (t.1.1.2 : ℝ) * m' + (t.1.2.1 : ℝ) * n + (t.1.2.2 : ℝ) * n'
    let j := t.2
    R_cand.filter fun r =>
      ((2 : ℝ) ^ r) ^ j / (2 * A) ^ (1000 : ℕ) < |X| ∧
      |X| < ((2 : ℝ) ^ r) ^ j * (2 * A) ^ (1000 : ℕ)
  set badAll : Finset ℕ := tuples.biUnion badFor
  -- Bound `badFor t` for each tuple `t ∈ tuples`.
  have hbadFor_card : ∀ t ∈ tuples, (badFor t).card ≤ Dmax + 1 := by
    intro t ht
    apply card_le_of_diam_le
    intro r₁ hr₁ r₂ hr₂ hle
    simp only [badFor, Finset.mem_filter] at hr₁ hr₂
    have hj1 : 1 ≤ t.2 := by
      simp only [tuples, jSet, Finset.mem_product, Finset.mem_Icc] at ht
      exact ht.2.1
    have h2A_pos : 0 < 2 * A := by positivity
    have hpow_lt : ((2 : ℝ) ^ r₂) ^ t.2 / (2 * A) ^ (1000 : ℕ) <
        ((2 : ℝ) ^ r₁) ^ t.2 * (2 * A) ^ (1000 : ℕ) :=
      lt_trans hr₂.2.1 hr₁.2.2
    have hpow_mul : ((2 : ℝ) ^ r₂) ^ t.2 < ((2 : ℝ) ^ r₁) ^ t.2 * (2 * A) ^ (2000 : ℕ) := by
      have h1 := (div_lt_iff₀ (pow_pos h2A_pos 1000)).mp hpow_lt
      calc ((2 : ℝ) ^ r₂) ^ t.2
          < ((2 : ℝ) ^ r₁) ^ t.2 * (2 * A) ^ (1000 : ℕ) * (2 * A) ^ (1000 : ℕ) := h1
        _ = ((2 : ℝ) ^ r₁) ^ t.2 * (2 * A) ^ (2000 : ℕ) := by rw [mul_assoc, ← pow_add]
    have hratio : (2 : ℝ) ^ (t.2 * (r₂ - r₁)) < (2 * A) ^ (2000 : ℕ) := by
      have hr2_eq : r₂ = r₁ + (r₂ - r₁) := by omega
      have hsplit : ((2 : ℝ) ^ r₂) ^ t.2 =
          ((2 : ℝ) ^ r₁) ^ t.2 * (2 : ℝ) ^ (t.2 * (r₂ - r₁)) := by
        calc ((2 : ℝ) ^ r₂) ^ t.2
            = ((2 : ℝ) ^ (r₁ + (r₂ - r₁))) ^ t.2 := by rw [← hr2_eq]
          _ = ((2 : ℝ) ^ r₁) ^ t.2 * ((2 : ℝ) ^ (r₂ - r₁)) ^ t.2 := by rw [pow_add, mul_pow]
          _ = ((2 : ℝ) ^ r₁) ^ t.2 * (2 : ℝ) ^ (t.2 * (r₂ - r₁)) := by
              rw [← pow_mul (2 : ℝ) (r₂ - r₁) t.2, mul_comm (r₂ - r₁) t.2]
      rw [hsplit] at hpow_mul
      exact lt_of_mul_lt_mul_left hpow_mul (by positivity)
    have hlog_lt := Real.log_lt_log (by positivity) hratio
    rw [Real.log_pow, Real.log_pow] at hlog_lt
    have hj_ge1 : (1 : ℝ) ≤ (t.2 : ℝ) := by exact_mod_cast hj1
    have hdiff_lt : ((r₂ - r₁ : ℕ) : ℝ) < 4000 * log (2 * A) := by
      have hprod : ((t.2 * (r₂ - r₁) : ℕ) : ℝ) * log 2 < 2000 * log (2 * A) := by
        simpa using hlog_lt
      have hhalf : (1 : ℝ) / 2 < log 2 := half_lt_log_two
      have hr_nn : (0 : ℝ) ≤ ((r₂ - r₁ : ℕ) : ℝ) := Nat.cast_nonneg _
      have hmul_ge : ((r₂ - r₁ : ℕ) : ℝ) * (1 / 2) ≤ ((t.2 * (r₂ - r₁) : ℕ) : ℝ) * log 2 := by
        calc ((r₂ - r₁ : ℕ) : ℝ) * (1 / 2)
            ≤ ((r₂ - r₁ : ℕ) : ℝ) * log 2 := mul_le_mul_of_nonneg_left hhalf.le hr_nn
          _ = 1 * ((r₂ - r₁ : ℕ) : ℝ) * log 2 := by ring
          _ ≤ (t.2 : ℝ) * ((r₂ - r₁ : ℕ) : ℝ) * log 2 := by gcongr
          _ = ((t.2 * (r₂ - r₁) : ℕ) : ℝ) * log 2 := by push_cast; ring
      linarith only [hprod, hmul_ge]
    exact Nat.le_floor hdiff_lt.le
  -- Bound `badAll.card < R_cand.card`.
  have hbad_lt_cand : badAll.card < R_cand.card := by
    suffices hreal : (badAll.card : ℝ) < (R_cand.card : ℝ) by exact_mod_cast hreal
    have hbi : badAll.card ≤ tuples.card * (Dmax + 1) := by
      calc badAll.card ≤ ∑ t ∈ tuples, (badFor t).card := Finset.card_biUnion_le
        _ ≤ ∑ _t ∈ tuples, (Dmax + 1) := Finset.sum_le_sum hbadFor_card
        _ = tuples.card * (Dmax + 1) := by simp
    have hcoeff_card : coeffSet.card = 2 * Kmax + 1 := by
      simp [coeffSet, Int.card_Icc]
      omega
    have hj_card : jSet.card = Jmax := by
      simp [jSet, Nat.card_Icc]
    have htuples_card : tuples.card = (2 * Kmax + 1) ^ 4 * Jmax := by
      simp only [tuples, Finset.card_product, hcoeff_card, hj_card]
      ring
    have h2A_ge1 : 1 ≤ (2 * A) ^ ((1 : ℝ) / 100) := Real.one_le_rpow (by linarith) (by norm_num)
    have hK_bound : (2 * Kmax + 1 : ℝ) ≤ 3 * (2 * A) ^ ((1 : ℝ) / 100) := by
      have hK_le : (Kmax : ℝ) ≤ (2 * A) ^ ((1 : ℝ) / 100) := Nat.floor_le (by positivity)
      linarith
    have hJ_bound : (Jmax : ℝ) ≤ 3 * L ^ ((1 : ℝ) / 3) := Nat.floor_le (by positivity)
    have hD_bound : (Dmax + 1 : ℝ) ≤ (2 * A) ^ ((1 : ℝ) / 100) := by
      have hD_le : (Dmax : ℝ) ≤ 4000 * log (2 * A) :=
        Nat.floor_le (mul_nonneg (by norm_num) (Real.log_nonneg (by linarith only [hA10])))
      have hlog_le := hL₂ (2 * A) h2A_ge_L2
      linarith only [hD_le, hlog_le]
    have hbad_le : (badAll.card : ℝ) ≤ 243 * (2 * A) ^ ((1 : ℝ) / 20) * L ^ ((1 : ℝ) / 3) := by
      have h1 : (badAll.card : ℝ) ≤ ((2 * Kmax + 1 : ℝ) ^ 4 * (Jmax : ℝ)) * (Dmax + 1 : ℝ) := by
        have hbi' : (badAll.card : ℝ) ≤ (tuples.card : ℝ) * ((Dmax + 1 : ℕ) : ℝ) := by
          exact_mod_cast hbi
        rw [htuples_card] at hbi'
        push_cast at hbi' ⊢
        exact hbi'
      have h2 : (2 * Kmax + 1 : ℝ) ^ 4 ≤ 81 * ((2 * A) ^ ((1 : ℝ) / 100)) ^ 4 := by
        have hpow := pow_le_pow_left₀ (by positivity) hK_bound 4
        calc (2 * Kmax + 1 : ℝ) ^ 4 ≤ (3 * (2 * A) ^ ((1 : ℝ) / 100)) ^ 4 := hpow
          _ = 81 * ((2 * A) ^ ((1 : ℝ) / 100)) ^ 4 := by ring
      have h3 : ((2 * A) ^ ((1 : ℝ) / 100)) ^ 4 * (2 * A) ^ ((1 : ℝ) / 100) =
          (2 * A) ^ ((1 : ℝ) / 20) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
            ← Real.rpow_add (by positivity)]
        norm_num
      calc (badAll.card : ℝ)
          ≤ ((2 * Kmax + 1 : ℝ) ^ 4 * (Jmax : ℝ)) * (Dmax + 1 : ℝ) := h1
        _ ≤ (81 * ((2 * A) ^ ((1 : ℝ) / 100)) ^ 4 * (3 * L ^ ((1 : ℝ) / 3))) *
            (2 * A) ^ ((1 : ℝ) / 100) := by gcongr
        _ = 243 * (((2 * A) ^ ((1 : ℝ) / 100)) ^ 4 * (2 * A) ^ ((1 : ℝ) / 100)) *
            L ^ ((1 : ℝ) / 3) := by ring
        _ = 243 * (2 * A) ^ ((1 : ℝ) / 20) * L ^ ((1 : ℝ) / 3) := by rw [h3]
    -- Compare `243 * (2 * A)^(1/20) * L^(1/3)` with `A / 2`.
    have hL_ge_L3 : L₃ ≤ L :=
      le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _)))
        hL_ge_Lmin
    have h1000 : 1000 * L ^ ((1 : ℝ) / 3) ≤ L ^ ((19 : ℝ) / 30) := hL₃ L hL_ge_L3
    have hL19 : L ^ ((19 : ℝ) / 30) ≤ A ^ ((19 : ℝ) / 20) := by
      have hexp_le : (19 : ℝ) / 30 ≤ ((2 : ℝ) / 3 + ε / 2) * ((19 : ℝ) / 20) := by linarith
      calc L ^ ((19 : ℝ) / 30)
          ≤ L ^ (((2 : ℝ) / 3 + ε / 2) * ((19 : ℝ) / 20)) :=
            Real.rpow_le_rpow_of_exponent_le hL1 hexp_le
        _ = A ^ ((19 : ℝ) / 20) := Real.rpow_mul hLpos.le _ _
    have h2pow : (2 : ℝ) ^ ((1 : ℝ) / 20) ≤ 2 := by
      calc (2 : ℝ) ^ ((1 : ℝ) / 20) ≤ (2 : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 2 := Real.rpow_one 2
    have hsplitA : A ^ ((1 : ℝ) / 20) * A ^ ((19 : ℝ) / 20) = A := by
      rw [← Real.rpow_add hA_pos]
      norm_num
    have hstrict : 243 * (2 * A) ^ ((1 : ℝ) / 20) * L ^ ((1 : ℝ) / 3) < A / 2 := by
      rw [Real.mul_rpow (by norm_num) hA_pos.le]
      have hA120_pos : 0 < A ^ ((1 : ℝ) / 20) := Real.rpow_pos_of_pos hA_pos _
      have hL13_pos : 0 < L ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos hLpos _
      have h243 : 243 * (2 : ℝ) ^ ((1 : ℝ) / 20) * L ^ ((1 : ℝ) / 3) < 500 * L ^ ((1 : ℝ) / 3) := by
        nlinarith
      have h500 : 500 * L ^ ((1 : ℝ) / 3) ≤ A ^ ((19 : ℝ) / 20) / 2 := by linarith
      calc 243 * ((2 : ℝ) ^ ((1 : ℝ) / 20) * A ^ ((1 : ℝ) / 20)) * L ^ ((1 : ℝ) / 3)
          = (243 * (2 : ℝ) ^ ((1 : ℝ) / 20) * L ^ ((1 : ℝ) / 3)) * A ^ ((1 : ℝ) / 20) := by ring
        _ < (500 * L ^ ((1 : ℝ) / 3)) * A ^ ((1 : ℝ) / 20) :=
            mul_lt_mul_of_pos_right h243 hA120_pos
        _ ≤ (A ^ ((19 : ℝ) / 20) / 2) * A ^ ((1 : ℝ) / 20) :=
            mul_le_mul_of_nonneg_right h500 hA120_pos.le
        _ = (A ^ ((1 : ℝ) / 20) * A ^ ((19 : ℝ) / 20)) / 2 := by ring
        _ = A / 2 := by rw [hsplitA]
    linarith
  -- Pick a good scale `r ∈ R_cand \ badAll`.
  have hnonempty : (R_cand \ badAll).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hsub : R_cand ⊆ badAll := Finset.sdiff_eq_empty_iff_subset.mp hemp
    have := Finset.card_le_card hsub
    omega
  obtain ⟨r, hr⟩ := hnonempty
  rw [Finset.mem_sdiff] at hr
  obtain ⟨hr_cand, hr_not_bad⟩ := hr
  set P : ℝ := (2 : ℝ) ^ r
  have hlogP_bounds := hR_props r hr_cand
  have hlogP_lo : A ≤ log P := hlogP_bounds.1
  have hlogP_hi : log P ≤ 2 * A := hlogP_bounds.2
  have hP_pos : 0 < P := by positivity
  have hP_ge_expA : exp A ≤ P := by
    have := Real.exp_le_exp.mpr hlogP_lo
    rwa [Real.exp_log hP_pos] at this
  have hP_le_exp2A : P ≤ exp (2 * A) := by
    have := Real.exp_le_exp.mpr hlogP_hi
    rwa [Real.exp_log hP_pos] at this
  have hP_ge_P0 : P₀ ≤ P := by
    have h1 : log (max P₀ 2) ≤ A :=
      le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hA_ge_A₀
    have h2 : max P₀ 2 ≤ exp A := by
      have := Real.exp_le_exp.mpr h1
      rwa [Real.exp_log (by positivity)] at this
    exact le_trans (le_max_left _ _) (le_trans h2 hP_ge_expA)
  have hone_lt_P : 1 < P := by
    have h1 : log (max P₀ 2) ≤ A :=
      le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hA_ge_A₀
    have h2 : max P₀ 2 ≤ exp A := by
      have := Real.exp_le_exp.mpr h1
      rwa [Real.exp_log (by positivity)] at this
    have h3 : (2 : ℝ) ≤ P := le_trans (le_max_right _ _) (le_trans h2 hP_ge_expA)
    linarith
  refine ⟨P, hP_ge_P0, ⟨hone_lt_P, ?_, ?_, ?_⟩⟩
  · -- (i) Upper bound: `n' ≤ exp((log P)^(3/2 - ε/10))`.
    have hexp_ge : 1 ≤ ((2 : ℝ) / 3 + ε / 2) * ((3 : ℝ) / 2 - ε / 10) := by
      have : ((2 : ℝ) / 3 + ε / 2) * ((3 : ℝ) / 2 - ε / 10) - 1 = ε * (41 / 60 - ε / 20) := by ring
      nlinarith
    have hlog_n'_le : L ≤ log P ^ ((3 : ℝ) / 2 - ε / 10) := by
      calc L = L ^ (1 : ℝ) := (Real.rpow_one L).symm
        _ ≤ L ^ (((2 : ℝ) / 3 + ε / 2) * ((3 : ℝ) / 2 - ε / 10)) :=
            Real.rpow_le_rpow_of_exponent_le hL1 hexp_ge
        _ = A ^ ((3 : ℝ) / 2 - ε / 10) := Real.rpow_mul hLpos.le _ _
        _ ≤ log P ^ ((3 : ℝ) / 2 - ε / 10) :=
            Real.rpow_le_rpow hA_pos.le hlogP_lo (by linarith)
    have := Real.exp_le_exp.mpr hlog_n'_le
    rwa [Real.exp_log hn'_pos] at this
  · -- (ii) Dichotomy.
    intro a a' b b' j ha ha' hb hb' hj1
    by_contra hnot
    push Not at hnot
    obtain ⟨hlo, hhi⟩ := hnot
    set X : ℝ := (a : ℝ) * m + (a' : ℝ) * m' + (b : ℝ) * n + (b' : ℝ) * n'
    have hlogP_pos : 0 < log P := lt_of_lt_of_le hA_pos hlogP_lo
    -- Bound the coefficients by `Kmax`.
    have hle_2A : log P ^ ((1 : ℝ) / 100) ≤ (2 * A) ^ ((1 : ℝ) / 100) :=
      Real.rpow_le_rpow hlogP_pos.le hlogP_hi (by norm_num)
    have hmem_coeff : ∀ z : ℤ, |(z : ℝ)| ≤ log P ^ ((1 : ℝ) / 100) → z ∈ coeffSet := by
      intro z hz
      have hz' : |(z : ℝ)| ≤ (2 * A) ^ ((1 : ℝ) / 100) := le_trans hz hle_2A
      have hnat : z.natAbs ≤ Kmax := by
        apply Nat.le_floor
        simpa [← Int.cast_abs] using hz'
      rw [Finset.mem_Icc]
      omega
    have ha_mem := hmem_coeff a ha
    have ha'_mem := hmem_coeff a' ha'
    have hb_mem := hmem_coeff b hb
    have hb'_mem := hmem_coeff b' hb'
    -- Bound `|X| ≤ (n')^2` and hence `j ≤ Jmax`.
    have hX_le : |X| ≤ (n' : ℝ) ^ 2 := by
      have hm_le : (m : ℝ) ≤ n' := by exact_mod_cast (show m ≤ n' by omega)
      have hm'_le : (m' : ℝ) ≤ n' := by exact_mod_cast (show m' ≤ n' by omega)
      have hn_le : (n : ℝ) ≤ n' := by exact_mod_cast (show n ≤ n' by omega)
      have hX1 : |X| ≤ (|(a : ℝ)| + |(a' : ℝ)| + |(b : ℝ)| + |(b' : ℝ)|) * (n' : ℝ) := by
        have htri : |X| ≤ |(a : ℝ) * m| + |(a' : ℝ) * m'| + |(b : ℝ) * n| + |(b' : ℝ) * n'| := by
          dsimp only [X]
          linarith only [
            abs_add_le ((a : ℝ) * m + (a' : ℝ) * m' + (b : ℝ) * n) ((b' : ℝ) * n'),
            abs_add_le ((a : ℝ) * m + (a' : ℝ) * m') ((b : ℝ) * n),
            abs_add_le ((a : ℝ) * m) ((a' : ℝ) * m')]
        calc |X|
            ≤ |(a : ℝ) * m| + |(a' : ℝ) * m'| + |(b : ℝ) * n| + |(b' : ℝ) * n'| := htri
          _ = |(a : ℝ)| * m + |(a' : ℝ)| * m' + |(b : ℝ)| * n + |(b' : ℝ)| * n' := by
              simp only [abs_mul, Nat.abs_cast]
          _ ≤ |(a : ℝ)| * n' + |(a' : ℝ)| * n' + |(b : ℝ)| * n' + |(b' : ℝ)| * n' := by gcongr
          _ = (|(a : ℝ)| + |(a' : ℝ)| + |(b : ℝ)| + |(b' : ℝ)|) * n' := by ring
      have h2A_le : 2 * A ≤ 2 * L ^ (2 : ℝ) := by
        gcongr
        exact Real.rpow_le_rpow_of_exponent_le hL1 (by linarith only [hε1])
      have h4_le : 4 * (2 * A) ^ ((1 : ℝ) / 100) ≤ (n' : ℝ) := by
        have hpow1 : (2 * A) ^ ((1 : ℝ) / 100) ≤ 2 * A := by
          calc (2 * A) ^ ((1 : ℝ) / 100) ≤ (2 * A) ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by linarith only [hA10]) (by norm_num)
            _ = 2 * A := Real.rpow_one _
        have hL2_eq : L ^ (2 : ℝ) = L ^ (2 : ℕ) := Real.rpow_two L
        have hexp_ge : L ^ 3 / (Nat.factorial 3 : ℝ) ≤ exp L :=
          Real.pow_div_factorial_le_exp L hLpos.le 3
        have hn'_eq : exp L = (n' : ℝ) := Real.exp_log hn'_pos
        rw [hn'_eq] at hexp_ge
        have hfact : (Nat.factorial 3 : ℝ) = 6 := by norm_num
        rw [hfact] at hexp_ge
        have hL2_nn : 0 ≤ L ^ (2 : ℕ) := sq_nonneg L
        have hcube : 8 * L ^ (2 : ℕ) ≤ L ^ 3 / 6 := by
          have : L ^ 3 = L * L ^ (2 : ℕ) := by ring
          rw [this]
          nlinarith only [hL50, hL2_nn]
        rw [hL2_eq] at h2A_le
        linarith only [hpow1, h2A_le, hexp_ge, hcube]
      have hsum_le : |(a : ℝ)| + |(a' : ℝ)| + |(b : ℝ)| + |(b' : ℝ)| ≤
          4 * (2 * A) ^ ((1 : ℝ) / 100) := by
        linarith only [le_trans ha hle_2A, le_trans ha' hle_2A,
          le_trans hb hle_2A, le_trans hb' hle_2A]
      calc |X| ≤ (|(a : ℝ)| + |(a' : ℝ)| + |(b : ℝ)| + |(b' : ℝ)|) * n' := hX1
        _ ≤ (4 * (2 * A) ^ ((1 : ℝ) / 100)) * n' := by gcongr
        _ ≤ (n' : ℝ) * n' := by gcongr
        _ = (n' : ℝ) ^ 2 := by ring
    have hj_mem : j ∈ jSet := by
      rw [Finset.mem_Icc]
      refine ⟨hj1, Nat.le_floor ?_⟩
      have hPj_pos : 0 < P ^ j := pow_pos hP_pos j
      have hlogP1000_pos : 0 < log P ^ (1000 : ℕ) := pow_pos hlogP_pos 1000
      have hX_pos : 0 < |X| := lt_trans (div_pos hPj_pos hlogP1000_pos) hlo
      have hlog_lo := Real.log_lt_log (div_pos hPj_pos hlogP1000_pos) hlo
      rw [Real.log_div hPj_pos.ne' hlogP1000_pos.ne', Real.log_pow P j,
        Real.log_pow (log P) 1000] at hlog_lo
      have hlog_X : log |X| ≤ 2 * L := by
        calc log |X| ≤ log ((n' : ℝ) ^ 2) := Real.log_le_log hX_pos hX_le
          _ = 2 * L := by rw [Real.log_pow]; ring
      have hL_ge_L4 : L₄ ≤ L :=
        le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _)))
          hL_ge_Lmin
      have h1000log : 1000 * log (log P) ≤ L := by
        have h2A_le : 2 * A ≤ 2 * L ^ (2 : ℕ) := by
          have hA_le : A ≤ L ^ (2 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hL1 (by linarith only [hε1])
          rw [Real.rpow_two] at hA_le
          linarith only [hA_le]
        have hlog2A : log (log P) ≤ log (2 * L ^ (2 : ℕ)) :=
          Real.log_le_log hlogP_pos (le_trans hlogP_hi h2A_le)
        rw [Real.log_mul (by norm_num) (pow_pos hLpos 2).ne', Real.log_pow L 2] at hlog2A
        have h4 := hL₄ L hL_ge_L4
        rw [Real.rpow_one] at h4
        push_cast at hlog2A
        linarith only [hlog2A, h4, log_two_le_one]
      have hjA : (j : ℝ) * A < 3 * L := by
        have h1 : (j : ℝ) * A ≤ (j : ℝ) * log P :=
          mul_le_mul_of_nonneg_left hlogP_lo (Nat.cast_nonneg j)
        have hlog_lo' : (j : ℝ) * log P - 1000 * log (log P) < log |X| := by
          simpa using hlog_lo
        linarith only [h1, hlog_lo', hlog_X, h1000log]
      have hL23_le_A : L ^ ((2 : ℝ) / 3) ≤ A :=
        Real.rpow_le_rpow_of_exponent_le hL1 (by linarith only [hε0])
      have hjL23 : (j : ℝ) * L ^ ((2 : ℝ) / 3) < 3 * L := by
        have h1 : (j : ℝ) * L ^ ((2 : ℝ) / 3) ≤ (j : ℝ) * A :=
          mul_le_mul_of_nonneg_left hL23_le_A (Nat.cast_nonneg j)
        linarith only [h1, hjA]
      have hLsplit : L = L ^ ((1 : ℝ) / 3) * L ^ ((2 : ℝ) / 3) := by
        rw [← Real.rpow_add hLpos]; norm_num
      have hL23_pos : 0 < L ^ ((2 : ℝ) / 3) := Real.rpow_pos_of_pos hLpos _
      have hjL23' : (j : ℝ) * L ^ ((2 : ℝ) / 3) < (3 * L ^ ((1 : ℝ) / 3)) * L ^ ((2 : ℝ) / 3) := by
        calc (j : ℝ) * L ^ ((2 : ℝ) / 3) < 3 * L := hjL23
          _ = 3 * (L ^ ((1 : ℝ) / 3) * L ^ ((2 : ℝ) / 3)) := by rw [← hLsplit]
          _ = (3 * L ^ ((1 : ℝ) / 3)) * L ^ ((2 : ℝ) / 3) := by ring
      exact (lt_of_mul_lt_mul_right hjL23' hL23_pos.le).le
    -- Now show `r ∈ badAll`, contradicting `hr_not_bad`.
    apply hr_not_bad
    rw [Finset.mem_biUnion]
    refine ⟨(((a, a'), (b, b')), j), ?_, ?_⟩
    · simp only [tuples, Finset.mem_product]
      exact ⟨⟨⟨ha_mem, ha'_mem⟩, ⟨hb_mem, hb'_mem⟩⟩, hj_mem⟩
    · simp only [badFor, Finset.mem_filter]
      have hpow_le : log P ^ (1000 : ℕ) ≤ (2 * A) ^ (1000 : ℕ) :=
        pow_le_pow_left₀ hlogP_pos.le hlogP_hi 1000
      have hPj_nn : 0 ≤ P ^ j := pow_nonneg hP_pos.le j
      refine ⟨hr_cand, ?_, ?_⟩
      · calc P ^ j / (2 * A) ^ (1000 : ℕ)
            ≤ P ^ j / log P ^ (1000 : ℕ) :=
              div_le_div_of_nonneg_left hPj_nn (pow_pos hlogP_pos 1000) hpow_le
          _ < |X| := hlo
      · calc |X| < P ^ j * log P ^ (1000 : ℕ) := hhi
          _ ≤ P ^ j * (2 * A) ^ (1000 : ℕ) := mul_le_mul_of_nonneg_left hpow_le hPj_nn
  · -- (iii) Separation: `P * (log P)^100 ≤ exp(L^(2/3 + ε))`.
    have hL_ge_L1 : L₁ ≤ L :=
      le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _)))
        hL_ge_Lmin
    have h202 : 202 * A ≤ L ^ ((2 : ℝ) / 3 + ε) := hL₁ L hL_ge_L1
    have hlogP_pos : 0 < log P := lt_of_lt_of_le hA_pos hlogP_lo
    have hlog_bound : log (P * log P ^ (100 : ℕ)) ≤ L ^ ((2 : ℝ) / 3 + ε) := by
      rw [Real.log_mul hP_pos.ne' (pow_pos hlogP_pos 100).ne', Real.log_pow (log P) 100]
      have hloglog : log (log P) ≤ log P := by
        linarith only [Real.log_le_sub_one_of_pos hlogP_pos]
      push_cast
      linarith only [hlogP_hi, hloglog, h202]
    have hP100 : P * log P ^ (100 : ℕ) ≤ exp (L ^ ((2 : ℝ) / 3 + ε)) := by
      have := Real.exp_le_exp.mpr hlog_bound
      rwa [Real.exp_log (mul_pos hP_pos (pow_pos hlogP_pos 100))] at this
    rcases hsep with h1 | ⟨h1, h2, h3⟩
    · exact Or.inl (le_trans hP100 h1)
    · exact Or.inr ⟨le_trans hP100 h1, le_trans hP100 h2, le_trans hP100 h3⟩

end SingmastersConjecture.Distance
