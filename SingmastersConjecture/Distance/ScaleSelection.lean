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

@[expose] public section
open Real
namespace SingmastersConjecture.Distance

structure GoodScale (ε : ℝ) (n m n' m' : ℕ) (P : ℝ) : Prop where
  one_lt_P : 1 < P
  upper : (n' : ℝ) ≤ exp (log P ^ ((3 : ℝ) / 2 - ε / 10))
  dichotomy : ∀ (a a' b b' : ℤ) (j : ℕ),
    |(a : ℝ)| ≤ log P ^ ((1 : ℝ) / 100) → |(a' : ℝ)| ≤ log P ^ ((1 : ℝ) / 100) →
    |(b : ℝ)| ≤ log P ^ ((1 : ℝ) / 100) → |(b' : ℝ)| ≤ log P ^ ((1 : ℝ) / 100) → 1 ≤ j →
    |(a : ℝ) * m + (a' : ℝ) * m' + (b : ℝ) * n + (b' : ℝ) * n'| ≤ P ^ j / log P ^ (1000 : ℕ) ∨
    P ^ j * log P ^ (1000 : ℕ) ≤ |(a : ℝ) * m + (a' : ℝ) * m' + (b : ℝ) * n + (b' : ℝ) * n'|
  separation :
    P * log P ^ (100 : ℕ) ≤ (m : ℝ) - m' ∨
    (P * log P ^ (100 : ℕ) ≤ (m : ℝ) ∧ P * log P ^ (100 : ℕ) ≤ (m' : ℝ) ∧
     P * log P ^ (100 : ℕ) ≤ (n' : ℝ) - n)
lemma mul_rpow_le_rpow_eventually {a b C : ℝ} (hab : a < b) :
    ∃ X : ℝ, 1 ≤ X ∧ ∀ x : ℝ, X ≤ x → C * x ^ a ≤ x ^ b := by
  have hd : 0 < b - a := sub_pos.mpr hab
  refine ⟨max 1 (max C 1 ^ (b - a)⁻¹), le_max_left _ _, fun x hx => ?_⟩
  have hxpos : 0 < x := by linarith [le_max_left 1 (max C 1 ^ (b - a)⁻¹)]
  have hpow := Real.rpow_le_rpow (by positivity) ((le_max_right _ _).trans hx) hd.le
  rw [← Real.rpow_mul (by positivity), inv_mul_cancel₀ hd.ne', Real.rpow_one] at hpow
  exact (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans hpow) (by positivity)).trans_eq
    ((Real.rpow_add hxpos _ _).symm.trans (congrArg (x ^ ·) (sub_add_cancel b a)))
lemma mul_log_add_le_rpow_eventually {α C D : ℝ} (hα : 0 < α) :
    ∃ X : ℝ, 1 ≤ X ∧ ∀ x : ℝ, X ≤ x → C * log x + D ≤ x ^ α := by
  obtain ⟨X, hX1, hX⟩ := mul_rpow_le_rpow_eventually
    (a := α / 2) (b := α) (C := max C 0 * (2 / α) + max D 0) (by linarith)
  refine ⟨X, hX1, fun x hx => ?_⟩
  have hx1 : 1 ≤ x := hX1.trans hx; have hxpos : 0 < x := by linarith
  have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hxpos (α / 2))
  rw [Real.log_rpow hxpos] at h1
  have hlog : log x ≤ (2 / α) * x ^ (α / 2) := by
    have hm := mul_le_mul_of_nonneg_left (show α / 2 * log x ≤ x ^ (α / 2) by linarith)
      (by positivity : (0 : ℝ) ≤ 2 / α)
    rwa [show 2 / α * (α / 2 * log x) = log x by field_simp] at hm
  have hC := (mul_le_mul_of_nonneg_right (le_max_left C 0) (Real.log_nonneg hx1)).trans
    (mul_le_mul_of_nonneg_left hlog (le_max_right C 0))
  have hD : D ≤ max D 0 * x ^ (α / 2) := (le_max_left D 0).trans <|
    le_mul_of_one_le_right (le_max_right D 0) (Real.one_le_rpow hx1 (by linarith : 0 ≤ α / 2))
  exact (by linarith : C * log x + D ≤ (max C 0 * (2 / α) + max D 0) * x ^ (α / 2)).trans (hX x hx)
lemma half_lt_log_two : (1 : ℝ) / 2 < log 2 := by
  have hsq : exp ((1 : ℝ) / 2) ^ 2 < (2 : ℝ) ^ 2 := by
    rw [sq, ← Real.exp_add, add_halves]; linarith [Real.exp_one_lt_d9]
  simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos _)
    (by nlinarith [Real.exp_pos ((1 : ℝ) / 2)] : exp ((1 : ℝ) / 2) < 2)
lemma log_two_le_one : log 2 ≤ 1 := by
  simpa [Real.log_exp] using Real.log_le_log (by norm_num)
    (by linarith [Real.add_one_le_exp (1 : ℝ)] : (2 : ℝ) ≤ exp 1)
lemma card_le_of_diam_le {s : Finset ℕ} {d : ℕ}
    (hd : ∀ r₁ ∈ s, ∀ r₂ ∈ s, r₁ ≤ r₂ → r₂ - r₁ ≤ d) : s.card ≤ d + 1 := by
  rcases s.eq_empty_or_nonempty with rfl | hne
  · simp
  · refine (Finset.card_le_card (t := Finset.Icc (s.min' hne) (s.min' hne + d)) fun r hr =>
      Finset.mem_Icc.mpr ⟨s.min'_le r hr, ?_⟩).trans (by simp only [Nat.card_Icc]; omega)
    have := hd _ (s.min'_mem hne) r hr (s.min'_le r hr); omega
theorem exists_good_scale {ε P₀ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ N₀ : ℕ, ∀ (n m n' m' : ℕ), N₀ ≤ n' → m' < m → m ≤ n → n < n' →
      (exp (log n' ^ ((2 : ℝ) / 3 + ε)) ≤ (m : ℝ) - m' ∨
        (exp (log n' ^ ((2 : ℝ) / 3 + ε)) ≤ (m : ℝ) ∧
         exp (log n' ^ ((2 : ℝ) / 3 + ε)) ≤ (m' : ℝ) ∧
         exp (log n' ^ ((2 : ℝ) / 3 + ε)) ≤ (n' : ℝ) - n)) →
      ∃ P : ℝ, P₀ ≤ P ∧ GoodScale ε n m n' m' P := by
  obtain ⟨L₁, _, hL₁⟩ := mul_rpow_le_rpow_eventually
    (a := (2 : ℝ) / 3 + ε / 2) (b := (2 : ℝ) / 3 + ε) (C := 202) (by linarith only [hε0])
  obtain ⟨L₂, _, hL₂⟩ := mul_log_add_le_rpow_eventually
    (α := (1 : ℝ) / 100) (C := 4000) (D := 1) (by norm_num)
  obtain ⟨L₃, _, hL₃⟩ := mul_rpow_le_rpow_eventually
    (C := 1000) (by norm_num : (1 : ℝ) / 3 < (19 : ℝ) / 30)
  obtain ⟨L₄, _, hL₄⟩ := mul_log_add_le_rpow_eventually
    (C := 2000) (D := 1000) (by norm_num : 0 < (1 : ℝ))
  let A₀ : ℝ := max 10 (max (log (max P₀ 2)) (L₂ / 2))
  let L₅ : ℝ := max A₀ 1 ^ ((2 / 3 + ε / 2)⁻¹ : ℝ)
  let Lmin : ℝ := max L₁ (max L₃ (max L₄ (max L₅ 50)))
  refine ⟨⌈exp Lmin⌉₊ + 2, fun n m n' m' hn' hmm' hmn hnn' hsep => ?_⟩
  have hn'_pos : (0 : ℝ) < (n' : ℝ) := (by exact_mod_cast (show 0 < n' by omega)); set L := log n'
  have hL_ge : Lmin ≤ L := by
    simpa [L, Real.log_exp] using Real.log_le_log (Real.exp_pos _)
      ((Nat.le_ceil _).trans (by exact_mod_cast (show ⌈exp Lmin⌉₊ ≤ n' by omega)))
  simp only [Lmin, max_le_iff] at hL_ge; obtain ⟨hL_ge_L1, hL_ge_L3, hL_ge_L4, hL5, hL50⟩ := hL_ge
  have hL1 : 1 ≤ L := (by linarith only [hL50]); have hLpos : 0 < L := by linarith only [hL50]
  have hα_pos : (0 : ℝ) < 2 / 3 + ε / 2 := (by linarith only [hε0]); set A := L ^ (2 / 3 + ε / 2)
  have hA_ge : A₀ ≤ A := by
    have hp := Real.rpow_le_rpow (by positivity) hL5 hα_pos.le
    rw [← Real.rpow_mul (by positivity), inv_mul_cancel₀ hα_pos.ne', Real.rpow_one] at hp
    exact (le_max_left _ _).trans hp
  simp only [A₀, max_le_iff] at hA_ge; obtain ⟨hA10, hlogP02, hL2_half⟩ := hA_ge
  have hA_pos : 0 < A := (by linarith only [hA10])
  have hlog2_pos : 0 < log 2 := lt_trans (by norm_num) half_lt_log_two
  set rLo : ℕ := ⌈A / log 2⌉₊; set rHi : ℕ := ⌊2 * A / log 2⌋₊
  set R_cand : Finset ℕ := Finset.Icc rLo rHi
  have hR_props : ∀ r ∈ R_cand, A ≤ log ((2 : ℝ) ^ r) ∧ log ((2 : ℝ) ^ r) ≤ 2 * A := fun r hr => by
    rw [Finset.mem_Icc] at hr; rw [Real.log_pow]
    exact ⟨(div_le_iff₀ hlog2_pos).mp ((Nat.le_ceil _).trans (by exact_mod_cast hr.1)),
      (le_div_iff₀ hlog2_pos).mp ((by exact_mod_cast hr.2 : (r : ℝ) ≤ rHi).trans
        (Nat.floor_le (by positivity)))⟩
  have hR_card : A / 2 ≤ (R_cand.card : ℝ) := by
    have hlo_lt : (rLo : ℝ) < A / log 2 + 1 := Nat.ceil_lt_add_one (by positivity)
    have hhi_gt : 2 * A / log 2 - 1 < (rHi : ℝ) := Nat.sub_one_lt_floor _
    have hA_div : A ≤ A / log 2 :=
      (le_div_iff₀ hlog2_pos).mpr (by nlinarith only [hA_pos, log_two_le_one])
    have hdiff : 2 * A / log 2 - A / log 2 = A / log 2 := by ring
    have hlt_nat : rLo < rHi + 1 := by
      exact_mod_cast (by linarith only [hlo_lt, hhi_gt, hA_div, hdiff, hA10] : (rLo : ℝ) < rHi + 1)
    have hcard : (R_cand.card : ℝ) = ((rHi + 1 : ℕ) : ℝ) - (rLo : ℝ) := by
      rw [show R_cand.card = rHi + 1 - rLo by simp [R_cand, Nat.card_Icc], Nat.cast_sub (by omega)]
    push_cast at hcard; linarith only [hlo_lt, hhi_gt, hA_div, hdiff, hcard, hA10]
  set Kmax : ℕ := ⌊(2 * A) ^ ((1 : ℝ) / 100)⌋₊; set Jmax : ℕ := ⌊3 * L ^ ((1 : ℝ) / 3)⌋₊
  set Dmax : ℕ := ⌊4000 * log (2 * A)⌋₊; set jSet : Finset ℕ := Finset.Icc 1 Jmax
  set coeffSet : Finset ℤ := Finset.Icc (-(Kmax : ℤ)) (Kmax : ℤ)
  set tuples := (((coeffSet ×ˢ coeffSet) ×ˢ (coeffSet ×ˢ coeffSet)) ×ˢ jSet)
  let badFor : ((ℤ × ℤ) × (ℤ × ℤ)) × ℕ → Finset ℕ := fun t =>
    let X : ℝ := (t.1.1.1 : ℝ) * m + (t.1.1.2 : ℝ) * m' + (t.1.2.1 : ℝ) * n + (t.1.2.2 : ℝ) * n'
    R_cand.filter fun r => ((2 : ℝ) ^ r) ^ t.2 / (2 * A) ^ (1000 : ℕ) < |X| ∧
      |X| < ((2 : ℝ) ^ r) ^ t.2 * (2 * A) ^ (1000 : ℕ)
  set badAll : Finset ℕ := tuples.biUnion badFor
  have hbadFor_card : ∀ t ∈ tuples, (badFor t).card ≤ Dmax + 1 := fun t ht => by
    refine card_le_of_diam_le fun r₁ hr₁ r₂ hr₂ hle => Nat.le_floor ?_
    simp only [badFor, Finset.mem_filter] at hr₁ hr₂
    have hj1 : 1 ≤ t.2 := by
      simp only [tuples, jSet, Finset.mem_product, Finset.mem_Icc] at ht; exact ht.2.1
    have h1 := (div_lt_iff₀ (pow_pos (by positivity : 0 < 2 * A) 1000)).mp (hr₂.2.1.trans hr₁.2.2)
    rw [mul_assoc, ← pow_add, show r₂ = r₁ + (r₂ - r₁) by omega, pow_add, mul_pow,
      ← pow_mul (2 : ℝ) (r₂ - r₁) t.2, mul_comm (r₂ - r₁) t.2] at h1
    have hlog_lt := Real.log_lt_log (by positivity) (lt_of_mul_lt_mul_left h1 (by positivity))
    rw [Real.log_pow, Real.log_pow] at hlog_lt; push_cast at hlog_lt
    have hm : ((r₂ - r₁ : ℕ) : ℝ) ≤ (t.2 : ℝ) * ((r₂ - r₁ : ℕ) : ℝ) :=
      le_mul_of_one_le_left (Nat.cast_nonneg _) (by exact_mod_cast hj1)
    nlinarith only [hlog_lt, hm, half_lt_log_two, Nat.cast_nonneg (α := ℝ) (r₂ - r₁)]
  have hbad_lt_cand : badAll.card < R_cand.card := by
    suffices hreal : (badAll.card : ℝ) < (R_cand.card : ℝ) by exact_mod_cast hreal
    have hbi : badAll.card ≤ (2 * Kmax + 1) ^ 4 * Jmax * (Dmax + 1) := by
      have hc : coeffSet.card = 2 * Kmax + 1 := by simp only [coeffSet, Int.card_Icc]; omega
      have hcard_t : tuples.card = (2 * Kmax + 1) ^ 4 * Jmax := by
        simp only [tuples, jSet, Finset.card_product, hc, Nat.card_Icc, Nat.add_sub_cancel]; ring
      exact Finset.card_biUnion_le.trans <| (Finset.sum_le_sum hbadFor_card).trans_eq
        (by simp [hcard_t])
    have hK : (2 * Kmax + 1 : ℝ) ≤ 3 * (2 * A) ^ ((1 : ℝ) / 100) := by
      linarith only [Real.one_le_rpow (x := 2 * A) (z := (1 : ℝ) / 100) (by linarith only [hA10])
        (by norm_num), Nat.floor_le (by positivity : 0 ≤ (2 * A) ^ ((1 : ℝ) / 100))]
    have hJ : (Jmax : ℝ) ≤ 3 * L ^ ((1 : ℝ) / 3) := Nat.floor_le (by positivity)
    have hD : (Dmax + 1 : ℝ) ≤ (2 * A) ^ ((1 : ℝ) / 100) := by
      have hDl : (Dmax : ℝ) ≤ 4000 * log (2 * A) :=
        Nat.floor_le (mul_nonneg (by norm_num) (Real.log_nonneg (by linarith only [hA10])))
      linarith only [hDl, hL₂ (2 * A) (by linarith only [hL2_half])]
    have hbad_le : (badAll.card : ℝ) ≤ 243 * (2 * A) ^ ((1 : ℝ) / 20) * L ^ ((1 : ℝ) / 3) := by
      refine (by exact_mod_cast hbi : (badAll.card : ℝ) ≤
        ((2 * Kmax + 1 : ℝ) ^ 4 * Jmax) * (Dmax + 1 : ℝ)).trans <|
        (mul_le_mul (mul_le_mul (pow_le_pow_left₀ (by positivity) hK 4) hJ (by positivity)
          (by positivity)) hD (by positivity) (by positivity)).trans_eq ?_
      have h3 : ((2 * A) ^ ((1 : ℝ) / 100)) ^ 4 * (2 * A) ^ ((1 : ℝ) / 100) =
          (2 * A) ^ ((1 : ℝ) / 20) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), ← Real.rpow_add (by positivity)]
        norm_num
      linear_combination 243 * L ^ ((1 : ℝ) / 3) * h3
    have hL19 : 1000 * L ^ ((1 : ℝ) / 3) ≤ A ^ ((19 : ℝ) / 20) := (hL₃ L hL_ge_L3).trans <|
      (Real.rpow_le_rpow_of_exponent_le hL1 (by linarith only [hε0] :
        (19 : ℝ) / 30 ≤ ((2 : ℝ) / 3 + ε / 2) * ((19 : ℝ) / 20))).trans_eq
        (Real.rpow_mul hLpos.le _ _)
    have h2pow : (2 : ℝ) ^ ((1 : ℝ) / 20) ≤ 2 :=
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num : (1 : ℝ) / 20 ≤ 1)).trans_eq
        (Real.rpow_one 2)
    have hsplitA : A ^ ((1 : ℝ) / 20) * A ^ ((19 : ℝ) / 20) = A := by
      rw [← Real.rpow_add hA_pos]; norm_num
    have hw : 243 * (2 : ℝ) ^ ((1 : ℝ) / 20) * L ^ ((1 : ℝ) / 3) < A ^ ((19 : ℝ) / 20) / 2 := by
      nlinarith only [h2pow, hL19, Real.rpow_pos_of_pos hLpos ((1 : ℝ) / 3)]
    rw [Real.mul_rpow (by norm_num) hA_pos.le] at hbad_le
    nlinarith only [hbad_le, hR_card, hw, hsplitA, Real.rpow_pos_of_pos hA_pos ((1 : ℝ) / 20)]
  obtain ⟨r, hr⟩ := Finset.nonempty_iff_ne_empty.mpr fun hemp => Nat.lt_irrefl _
    (hbad_lt_cand.trans_le (Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp hemp)))
  obtain ⟨hr_cand, hr_not_bad⟩ := Finset.mem_sdiff.mp hr; set P : ℝ := (2 : ℝ) ^ r
  obtain ⟨hlogP_lo, hlogP_hi⟩ := hR_props r hr_cand
  have hP_pos : 0 < P := (by positivity); have hlogP_pos : 0 < log P := hA_pos.trans_le hlogP_lo
  have hmaxP : max P₀ 2 ≤ P := by
    have h := Real.exp_le_exp.mpr (hlogP02.trans hlogP_lo)
    rwa [Real.exp_log (by positivity), Real.exp_log hP_pos] at h
  refine ⟨P, (le_max_left _ _).trans hmaxP,
    ⟨by linarith only [(le_max_right P₀ 2).trans hmaxP], ?_, ?_, ?_⟩⟩
  · have h1 := Real.rpow_le_rpow_of_exponent_le hL1
      (by nlinarith only [hε0, hε1] : 1 ≤ ((2 : ℝ) / 3 + ε / 2) * ((3 : ℝ) / 2 - ε / 10))
    rw [Real.rpow_one, Real.rpow_mul hLpos.le] at h1
    have hle : L ≤ log P ^ ((3 : ℝ) / 2 - ε / 10) :=
      h1.trans (Real.rpow_le_rpow hA_pos.le hlogP_lo (by linarith only [hε1]))
    simpa [L, Real.exp_log hn'_pos] using Real.exp_le_exp.mpr hle
  · intro a a' b b' j ha ha' hb hb' hj1
    by_contra hnot; push Not at hnot; obtain ⟨hlo, hhi⟩ := hnot
    set X : ℝ := (a : ℝ) * m + (a' : ℝ) * m' + (b : ℝ) * n + (b' : ℝ) * n'
    have hle_2A : log P ^ ((1 : ℝ) / 100) ≤ (2 * A) ^ ((1 : ℝ) / 100) :=
      Real.rpow_le_rpow hlogP_pos.le hlogP_hi (by norm_num)
    have hmem_c : ∀ z : ℤ, |(z : ℝ)| ≤ log P ^ ((1 : ℝ) / 100) → z ∈ coeffSet := fun z hz => by
      have hnat : z.natAbs ≤ Kmax := Nat.le_floor (by simpa [← Int.cast_abs] using hz.trans hle_2A)
      rw [Finset.mem_Icc]; omega
    have h2A_le : 2 * A ≤ 2 * L ^ (2 : ℕ) := by
      have h := Real.rpow_le_rpow_of_exponent_le hL1
        (by linarith only [hε1] : (2 : ℝ) / 3 + ε / 2 ≤ 2)
      rw [Real.rpow_two] at h; linarith only [h]
    have hX_le : |X| ≤ (n' : ℝ) ^ 2 := by
      have hm_le : (m : ℝ) ≤ n' := (by exact_mod_cast (show m ≤ n' by omega))
      have hm'_le : (m' : ℝ) ≤ n' := (by exact_mod_cast (show m' ≤ n' by omega))
      have hn_le : (n : ℝ) ≤ n' := (by exact_mod_cast (show n ≤ n' by omega))
      have h1 : |X| ≤ |(a : ℝ) * m| + |(a' : ℝ) * m'| + |(b : ℝ) * n| + |(b' : ℝ) * n'| := by
        dsimp only [X]
        linarith only [abs_add_le ((a : ℝ) * m + (a' : ℝ) * m' + (b : ℝ) * n) ((b' : ℝ) * n'),
          abs_add_le ((a : ℝ) * m + (a' : ℝ) * m') ((b : ℝ) * n),
          abs_add_le ((a : ℝ) * m) ((a' : ℝ) * m')]
      simp only [abs_mul, Nat.abs_cast] at h1
      have htri : |X| ≤ (|(a : ℝ)| + |(a' : ℝ)| + |(b : ℝ)| + |(b' : ℝ)|) * n' :=
        h1.trans <| (by gcongr : |(a : ℝ)| * m + |(a' : ℝ)| * m' + |(b : ℝ)| * n +
          |(b' : ℝ)| * n' ≤ |(a : ℝ)| * n' + |(a' : ℝ)| * n' + |(b : ℝ)| * n' +
          |(b' : ℝ)| * n').trans_eq (by ring)
      have hpow1 : (2 * A) ^ ((1 : ℝ) / 100) ≤ 2 * A :=
        (Real.rpow_le_rpow_of_exponent_le (by linarith only [hA10])
          (by norm_num : (1 : ℝ) / 100 ≤ 1)).trans_eq (Real.rpow_one _)
      have hexp_ge := Real.pow_div_factorial_le_exp L hLpos.le 3
      rw [Real.exp_log hn'_pos, show (Nat.factorial 3 : ℝ) = 6 by norm_num] at hexp_ge
      have h4_le : 4 * (2 * A) ^ ((1 : ℝ) / 100) ≤ (n' : ℝ) := by
        have hc : 8 * L ^ (2 : ℕ) ≤ L ^ 3 / 6 := by
          rw [show L ^ 3 = L * L ^ (2 : ℕ) by ring]; nlinarith only [hL50, sq_nonneg L]
        linarith only [hpow1, h2A_le, hexp_ge, hc]
      exact htri.trans <| (mul_le_mul_of_nonneg_right
        (by linarith only [ha.trans hle_2A, ha'.trans hle_2A, hb.trans hle_2A, hb'.trans hle_2A])
        hn'_pos.le).trans <| (mul_le_mul_of_nonneg_right h4_le hn'_pos.le).trans_eq (sq _).symm
    have hj_mem : j ∈ jSet := Finset.mem_Icc.mpr ⟨hj1, Nat.le_floor <| by
      have hPj_pos := pow_pos hP_pos j; have hlp_pos := pow_pos hlogP_pos 1000
      have hlog_lo := Real.log_lt_log (div_pos hPj_pos hlp_pos) hlo
      rw [Real.log_div hPj_pos.ne' hlp_pos.ne', Real.log_pow P j, Real.log_pow (log P) 1000]
        at hlog_lo
      have hlog_X : log |X| ≤ 2 * L :=
        (Real.log_le_log ((div_pos hPj_pos hlp_pos).trans hlo) hX_le).trans_eq
          (by rw [Real.log_pow]; ring)
      have hlog2A := Real.log_le_log hlogP_pos (hlogP_hi.trans h2A_le)
      rw [Real.log_mul (by norm_num) (pow_pos hLpos 2).ne', Real.log_pow L 2] at hlog2A
      have h4 := hL₄ L hL_ge_L4; rw [Real.rpow_one] at h4; push_cast at hlog2A hlog_lo
      have h1 : (j : ℝ) * L ^ ((2 : ℝ) / 3) ≤ (j : ℝ) * log P :=
        mul_le_mul_of_nonneg_left
          ((Real.rpow_le_rpow_of_exponent_le hL1 (by linarith only [hε0])).trans hlogP_lo)
          (Nat.cast_nonneg j)
      have hsp : 3 * L = (3 * L ^ ((1 : ℝ) / 3)) * L ^ ((2 : ℝ) / 3) := by
        rw [mul_assoc, ← Real.rpow_add hLpos]; norm_num
      have hjL : (j : ℝ) * L ^ ((2 : ℝ) / 3) < (3 * L ^ ((1 : ℝ) / 3)) * L ^ ((2 : ℝ) / 3) := by
        linarith only [h1, hlog_lo, hlog_X, hlog2A, h4, log_two_le_one, hsp]
      exact (lt_of_mul_lt_mul_right hjL (Real.rpow_pos_of_pos hLpos _).le).le⟩
    refine hr_not_bad (Finset.mem_biUnion.mpr ⟨(((a, a'), (b, b')), j), ?_, ?_⟩)
    · simp only [tuples, Finset.mem_product]
      exact ⟨⟨⟨hmem_c a ha, hmem_c a' ha'⟩, ⟨hmem_c b hb, hmem_c b' hb'⟩⟩, hj_mem⟩
    · have hp : log P ^ (1000 : ℕ) ≤ (2 * A) ^ (1000 : ℕ) :=
        pow_le_pow_left₀ hlogP_pos.le hlogP_hi 1000
      exact Finset.mem_filter.mpr ⟨hr_cand,
        (div_le_div_of_nonneg_left (pow_nonneg hP_pos.le j) (pow_pos hlogP_pos 1000) hp).trans_lt
          hlo,
        hhi.trans_le (mul_le_mul_of_nonneg_left hp (pow_nonneg hP_pos.le j))⟩
  · have hlog_bd : log (P * log P ^ (100 : ℕ)) ≤ L ^ ((2 : ℝ) / 3 + ε) := by
      rw [Real.log_mul hP_pos.ne' (pow_pos hlogP_pos 100).ne', Real.log_pow (log P) 100]; push_cast
      linarith only [hlogP_hi, Real.log_le_sub_one_of_pos hlogP_pos, hL₁ L hL_ge_L1]
    have hP100 : P * log P ^ (100 : ℕ) ≤ exp (L ^ ((2 : ℝ) / 3 + ε)) := by
      simpa [Real.exp_log (mul_pos hP_pos (pow_pos hlogP_pos 100))] using
        Real.exp_le_exp.mpr hlog_bd
    exact hsep.imp (hP100.trans ·) fun ⟨h1, h2, h3⟩ =>
      ⟨hP100.trans h1, hP100.trans h2, hP100.trans h3⟩
end SingmastersConjecture.Distance
