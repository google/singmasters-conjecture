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

public import SingmastersConjecture.Outer.Irreducibility
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Dist
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-!
# Shifted-Factor Multiplicative Incidence Kernel, Smooth-Factor Cap, and Leading-Form Rigidity

This module formalizes three core algebraic and arithmetic ingredients from Campaign 4 of the
Singmaster outer-multiplicity program (`c4_incidence_report.md` §2 Theorem 1, §3 Theorem 2;
`c4_padepoly_report.md` §2.1 Theorem 2.1):

1. **Intra-Block Balanced Shifted-Factor Multiplicative Kernel** (`c4-incidence` Theorem 1(1)):
   - `shifted_factor_zpow_eq_one_iff`: exact equivalence between vanishing of all prime-exponent
     linear forms `∑ i, ∑ j, c i j * v_p(n_i - j) = 0` and the rational multiplicative identity
     `∏ i, ∏ j, (n_i - j) ^ (c i j) = 1`.
   - `shifted_factor_one_sub_div_zpow_eq_one_iff`: for block-balanced weights
     (`∀ i, ∑ j, c i j = 0`), equivalence with the normalized real product identity
     `∏ i, ∏ j, (1 - j / n_i) ^ (c i j) = 1`.
   - `balanced_disjoint_from_block_constant`: the block-balanced subspace intersects the span of
     block-constant vectors solely at `0`.
   - `witness_24310_balanced_kernel`: explicit `{-1, 0, +1}` block-balanced kernel witness for the
     real disjoint-block collision `C(221, 2) = C(17, 8) = 24310`, certifying
     `(221 / 220) * ((16 * 15 * 11) / (17 * 13 * 12)) = 1`.
2. **Erdős Single-Block Smooth-Factor Cap** (`c4-incidence` Theorem 2(1)):
   - `isSmoothNat M x`: `M`-smoothness predicate (`∀ p, p.Prime → p ∣ x → p ≤ M`).
   - `erdos_smooth_factors_subset_dvd_factorial`: in any block `n - j` (`0 ≤ j < m`, `1 ≤ m < n`),
     deleting at most `π(M)` prime-valuation maximizers from the `M`-smooth indices `S` leaves a
     subset `U ⊆ S` with `(∏ j ∈ U, (n - j)) ∣ (m - 1)!` and `(n - m + 1) ^ U.card ≤ (m - 1)!`.
   - `erdos_smooth_factors_in_block_le`: real-logarithm upper bound
     `S.card ≤ π(M) + m * log m / log (n - m)` for `2 ≤ m` and `2 * m ≤ n`.
3. **Universal Coprime Weighted-Homogeneous Leading-Form Irreducibility**
   (`c4-padepoly` Theorem 2.1 Case 1):
   - `coprime_leading_form_irreducible`: over any field `K`, for `1 ≤ m`, `1 ≤ k` with
     `Nat.Coprime m k` and `A ≠ 0`, `C (C A * X ^ m) - X ^ k ∈ K[X][Y]` is `Irreducible`.
   - `adjacent_column_leading_form_irreducible_rat` and
     `coprime_shift_leading_form_irreducible_rat`: irreducibility over `ℚ` of
     `(m + 1) x ^ m - y ^ (m + 1)` and `(m + δ)_δ x ^ m - y ^ (m + δ)` whenever `Nat.Coprime m δ`,
     ruling out classical Runge elimination on adjacent Pascal columns.
-/

@[expose] public section

namespace SingmastersConjecture.Outer

open scoped BigOperators
open Polynomial

/-! ## Section 1: Intra-Block Balanced Shifted-Factor Multiplicative Kernel -/

section MultiplicativeKernel

private lemma padicValNat_prod {α : Type*} (s : Finset α) (f : α → ℕ)
    (p : ℕ) [Fact p.Prime] (hf : ∀ a ∈ s, f a ≠ 0) :
    padicValNat p (∏ a ∈ s, f a) = ∑ a ∈ s, padicValNat p (f a) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s _ ih =>
    rw [Finset.prod_cons, Finset.sum_cons,
      padicValNat.mul (hf a (Finset.mem_cons_self a s))
        (Finset.prod_ne_zero_iff.mpr fun b hb => hf b (Finset.mem_cons_of_mem hb)),
      ih fun b hb => hf b (Finset.mem_cons_of_mem hb)]

private lemma prod_const_zpow {α F : Type*} [Field F] (s : Finset α) (x : F) (hx : x ≠ 0)
    (w : α → ℤ) : (∏ a ∈ s, x ^ w a) = x ^ (∑ a ∈ s, w a) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s _ ih =>
    rw [Finset.prod_cons, Finset.sum_cons, zpow_add₀ hx, ih]

private lemma nat_eq_iff_forall_prime_padicValNat {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    a = b ↔ ∀ p : ℕ, p.Prime → padicValNat p a = padicValNat p b := by
  constructor
  · rintro rfl _ _
    rfl
  · intro h
    apply Nat.factorization_inj ha hb
    ext p
    by_cases hp : p.Prime
    · rw [Nat.factorization_def a hp, Nat.factorization_def b hp]
      exact h p hp
    · rw [Nat.factorization_eq_zero_of_not_prime a hp,
        Nat.factorization_eq_zero_of_not_prime b hp]

private lemma fintype_zpow_eq_one_iff {ι : Type*} [Fintype ι] (x : ι → ℕ)
    (hx : ∀ k, 1 ≤ x k) (w : ι → ℤ) :
    (∀ p : ℕ, p.Prime → ∑ k : ι, w k * (padicValNat p (x k) : ℤ) = 0) ↔
      ∏ k : ι, ((x k : ℕ) : ℚ) ^ w k = 1 := by
  set A : ℕ := ∏ k : ι, x k ^ (w k).toNat
  set B : ℕ := ∏ k : ι, x k ^ (-w k).toNat
  have hx_ne : ∀ k, x k ≠ 0 := fun k => by have := hx k; omega
  have hA_ne : A ≠ 0 := Finset.prod_ne_zero_iff.mpr fun k _ => pow_ne_zero _ (hx_ne k)
  have hB_ne : B ≠ 0 := Finset.prod_ne_zero_iff.mpr fun k _ => pow_ne_zero _ (hx_ne k)
  have hprod_eq : (∏ k : ι, ((x k : ℕ) : ℚ) ^ w k) = (A : ℚ) / (B : ℚ) := by
    have hterm : ∀ k : ι, ((x k : ℕ) : ℚ) ^ w k =
        (((x k ^ (w k).toNat : ℕ) : ℚ)) / (((x k ^ (-w k).toNat : ℕ) : ℚ)) := by
      intro k
      have hq : ((x k : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (hx_ne k)
      have hz : w k = ((w k).toNat : ℤ) - ((-w k).toNat : ℤ) := by omega
      conv_lhs => rw [hz]
      rw [zpow_sub₀ hq, zpow_natCast, zpow_natCast, Nat.cast_pow, Nat.cast_pow]
    simp_rw [hterm]
    rw [Finset.prod_div_distrib]
    simp only [A, B, Nat.cast_prod]
  have hBq : (B : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hB_ne
  rw [hprod_eq, div_eq_one_iff_eq hBq, Nat.cast_inj,
    nat_eq_iff_forall_prime_padicValNat hA_ne hB_ne]
  refine forall_congr' fun p => imp_congr_right fun hp => ?_
  have : Fact p.Prime := ⟨hp⟩
  have hvalA : padicValNat p A = ∑ k : ι, (w k).toNat * padicValNat p (x k) := by
    rw [padicValNat_prod Finset.univ _ p fun k _ => pow_ne_zero _ (hx_ne k)]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [padicValNat.pow]
  have hvalB : padicValNat p B = ∑ k : ι, (-w k).toNat * padicValNat p (x k) := by
    rw [padicValNat_prod Finset.univ _ p fun k _ => pow_ne_zero _ (hx_ne k)]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [padicValNat.pow]
  rw [hvalA, hvalB]
  have hdiff : ∑ k : ι, w k * (padicValNat p (x k) : ℤ) =
      ((∑ k : ι, (w k).toNat * padicValNat p (x k) : ℕ) : ℤ) -
        ((∑ k : ι, (-w k).toNat * padicValNat p (x k) : ℕ) : ℤ) := by
    push_cast
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hz : ((w k).toNat : ℤ) - ((-w k).toNat : ℤ) = w k := by omega
    rw [← sub_mul, hz]
  rw [hdiff, sub_eq_zero, Nat.cast_inj]

/-- **Shifted-Factor Multiplicative Kernel Equivalence (`c4-incidence` Theorem 1(1), `ℚ` form)**:
Given `r` blocks `(ns i, ms i)` with `ms i < ns i`, an integer weight family
`c : (i : Fin r) → Fin (ms i) → ℤ` annihilates every prime valuation vector
`(v_p(ns i - j))` if and only if `∏ i, ∏ j, (ns i - j : ℚ) ^ (c i j) = 1`. -/
theorem shifted_factor_zpow_eq_one_iff {r : ℕ} (ns ms : Fin r → ℕ)
    (hmn : ∀ i, ms i < ns i) (c : (i : Fin r) → Fin (ms i) → ℤ) :
    (∀ p : ℕ, p.Prime →
      ∑ i : Fin r, ∑ j : Fin (ms i), c i j * (padicValNat p (ns i - j.1) : ℤ) = 0) ↔
      ∏ i : Fin r, ∏ j : Fin (ms i), ((ns i - j.1 : ℕ) : ℚ) ^ c i j = 1 := by
  have h := fintype_zpow_eq_one_iff (ι := Σ i : Fin r, Fin (ms i))
    (fun s => ns s.1 - s.2.1)
    (fun s => by have := s.2.isLt; have := hmn s.1; omega)
    (fun s => c s.1 s.2)
  simpa only [Fintype.sum_sigma, Fintype.prod_sigma] using h

/-- For a block-balanced weight family (`∀ i, ∑ j, c i j = 0`) with `ms i < ns i`, the raw
shifted-factor real product equals the normalized `(1 - j / ns i)` product block-by-block. -/
theorem prod_shifted_factor_real_eq_prod_one_sub_div {r : ℕ} (ns ms : Fin r → ℕ)
    (hmn : ∀ i, ms i < ns i) (c : (i : Fin r) → Fin (ms i) → ℤ)
    (hbal : ∀ i, ∑ j : Fin (ms i), c i j = 0) :
    (∏ i : Fin r, ∏ j : Fin (ms i), ((ns i - j.1 : ℕ) : ℝ) ^ c i j) =
      ∏ i : Fin r, ∏ j : Fin (ms i), (1 - (j.1 : ℝ) / (ns i : ℝ)) ^ c i j := by
  refine Finset.prod_congr rfl fun i _ => ?_
  have hni_pos : 0 < ns i := lt_of_le_of_lt (Nat.zero_le _) (hmn i)
  have hni_ne : (ns i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hni_pos.ne'
  have hfac : ∀ j : Fin (ms i), ((ns i - j.1 : ℕ) : ℝ) ^ c i j =
      (ns i : ℝ) ^ c i j * (1 - (j.1 : ℝ) / (ns i : ℝ)) ^ c i j := by
    intro j
    have hj_le : j.1 ≤ ns i := (lt_trans j.isLt (hmn i)).le
    have hsplit : ((ns i - j.1 : ℕ) : ℝ) = (ns i : ℝ) * (1 - (j.1 : ℝ) / (ns i : ℝ)) := by
      rw [Nat.cast_sub hj_le]
      field_simp [hni_ne]
    rw [hsplit, mul_zpow]
  simp_rw [hfac]
  rw [Finset.prod_mul_distrib, prod_const_zpow Finset.univ (ns i : ℝ) hni_ne (c i), hbal i,
    zpow_zero, one_mul]

/-- **Block-Balanced Normalized Product Equivalence (`c4-incidence` Theorem 1(1), `ℝ` form)**:
When `c` is block-balanced (`∀ i, ∑ j, c i j = 0`) and `∀ i, ms i < ns i`, vanishing of all
prime-exponent linear forms is equivalent to `∏ i, ∏ j, (1 - j / ns i) ^ (c i j) = 1` over `ℝ`. -/
theorem shifted_factor_one_sub_div_zpow_eq_one_iff {r : ℕ} (ns ms : Fin r → ℕ)
    (hmn : ∀ i, ms i < ns i) (c : (i : Fin r) → Fin (ms i) → ℤ)
    (hbal : ∀ i, ∑ j : Fin (ms i), c i j = 0) :
    (∀ p : ℕ, p.Prime →
      ∑ i : Fin r, ∑ j : Fin (ms i), c i j * (padicValNat p (ns i - j.1) : ℤ) = 0) ↔
      ∏ i : Fin r, ∏ j : Fin (ms i), (1 - (j.1 : ℝ) / (ns i : ℝ)) ^ c i j = 1 := by
  rw [shifted_factor_zpow_eq_one_iff ns ms hmn c,
    ← prod_shifted_factor_real_eq_prod_one_sub_div ns ms hmn c hbal]
  set Pq : ℚ := ∏ i : Fin r, ∏ j : Fin (ms i), ((ns i - j.1 : ℕ) : ℚ) ^ c i j
  have hcast : (Pq : ℝ) =
      ∏ i : Fin r, ∏ j : Fin (ms i), ((ns i - j.1 : ℕ) : ℝ) ^ c i j := by
    simp [Pq]
  rw [← hcast]
  exact ⟨fun h => by rw [h, Rat.cast_one],
    fun h => Rat.cast_injective (α := ℝ) (h.trans (Rat.cast_one (α := ℝ)).symm)⟩

/-- **Disjointness from Trivial Block-Constant Vectors (`c4-incidence` Theorem 1(1))**:
If `c i j = d i` is constant on every block `i`, `c` is block-balanced (`∀ i, ∑ j, c i j = 0`),
and `∀ i, 1 ≤ ms i`, then `d = 0` and `c = 0`. -/
theorem balanced_disjoint_from_block_constant {r : ℕ} (ms : Fin r → ℕ)
    (hm1 : ∀ i, 1 ≤ ms i) (c : (i : Fin r) → Fin (ms i) → ℤ) (d : Fin r → ℤ)
    (hconst : ∀ i j, c i j = d i) (hbal : ∀ i, ∑ j : Fin (ms i), c i j = 0) :
    (∀ i, d i = 0) ∧ (∀ i j, c i j = 0) := by
  have hd : ∀ i, d i = 0 := by
    intro i
    have hsum := hbal i
    simp_rw [hconst i] at hsum
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_eq_zero] at hsum
    rcases hsum with hm0 | hd0
    · exfalso
      have := hm1 i
      omega
    · exact hd0
  exact ⟨hd, fun i j => by rw [hconst i j, hd i]⟩

/-! ### Concrete Real-World Collision Witness (`t = 24310 = C(221, 2) = C(17, 8)`) -/

/-- Row parameters `ns = ![221, 17]` for the disjoint-block Pascal collision `t = 24310`. -/
def witness24310Ns : Fin 2 → ℕ := ![221, 17]

/-- Column parameters `ms = ![2, 8]` for the disjoint-block Pascal collision `t = 24310`. -/
def witness24310Ms : Fin 2 → ℕ := ![2, 8]

/-- Explicit `{-1, 0, +1}` block-balanced kernel vector on `ns = ![221, 17], ms = ![2, 8]`:
block `0` (`221, 220`) has weights `![1, -1]`, and block `1` (`17, 16, 15, 14, 13, 12, 11, 10`)
has weights `![-1, 1, 1, 0, -1, -1, 1, 0]`. -/
def witness24310Weights : (i : Fin 2) → Fin (witness24310Ms i) → ℤ
  | ⟨0, _⟩ => ![1, -1]
  | ⟨1, _⟩ => ![-1, 1, 1, 0, -1, -1, 1, 0]

/-- **Concrete Disjoint-Block Kernel Witness (`c4-incidence` Table 1, `t = 24310`)**:
`C(221, 2) = C(17, 8) = 24310`, and `witness24310Weights` is a nonzero `{-1, 0, +1}`-valued
block-balanced vector realizing `(221 / 220) * ((16 * 15 * 11) / (17 * 13 * 12)) = 1` and
annihilating every prime valuation vector across the two disjoint blocks. -/
theorem witness_24310_balanced_kernel :
    Nat.choose 221 2 = 24310 ∧
    Nat.choose 17 8 = 24310 ∧
    (∀ i, 1 ≤ witness24310Ms i ∧ witness24310Ms i < witness24310Ns i) ∧
    (∀ i j, witness24310Weights i j ∈ ({-1, 0, 1} : Set ℤ)) ∧
    witness24310Weights 0 ⟨0, by decide⟩ = 1 ∧
    (∀ i, ∑ j : Fin (witness24310Ms i), witness24310Weights i j = 0) ∧
    ((221 / 220 : ℚ) * ((16 * 15 * 11) / (17 * 13 * 12) : ℚ) = 1) ∧
    (∏ i : Fin 2, ∏ j : Fin (witness24310Ms i),
      ((witness24310Ns i - j.1 : ℕ) : ℚ) ^ witness24310Weights i j = 1) ∧
    (∀ p : ℕ, p.Prime →
      ∑ i : Fin 2, ∑ j : Fin (witness24310Ms i),
        witness24310Weights i j * (padicValNat p (witness24310Ns i - j.1) : ℤ) = 0) := by
  have hmn : ∀ i, witness24310Ms i < witness24310Ns i := by
    intro i
    fin_cases i <;> decide
  have hprod : ∏ i : Fin 2, ∏ j : Fin (witness24310Ms i),
      ((witness24310Ns i - j.1 : ℕ) : ℚ) ^ witness24310Weights i j = 1 := by
    rw [Fin.prod_univ_two]
    change (∏ j : Fin 2, ((221 - j.1 : ℕ) : ℚ) ^ (![1, -1] j)) *
        (∏ j : Fin 8, ((17 - j.1 : ℕ) : ℚ) ^ (![-1, 1, 1, 0, -1, -1, 1, 0] j)) = 1
    rw [Fin.prod_univ_two, Fin.prod_univ_eight]
    simp only [Fin.isValue, Matrix.cons_val]
    norm_num
  refine ⟨by norm_num [Nat.choose_two_right], by decide, ?_, ?_, rfl, ?_, by norm_num, hprod,
    (shifted_factor_zpow_eq_one_iff witness24310Ns witness24310Ms hmn witness24310Weights).mpr
      hprod⟩
  · intro i
    fin_cases i <;> decide
  · intro i j
    fin_cases i <;> fin_cases j <;> decide
  · intro i
    fin_cases i
    · change ∑ j : Fin 2, (![1, -1] : Fin 2 → ℤ) j = 0
      rw [Fin.sum_univ_two]
      simp only [Fin.isValue, Matrix.cons_val]
      norm_num
    · change ∑ j : Fin 8, (![-1, 1, 1, 0, -1, -1, 1, 0] : Fin 8 → ℤ) j = 0
      rw [Fin.sum_univ_eight]
      simp only [Fin.isValue, Matrix.cons_val]
      norm_num

end MultiplicativeKernel

/-! ## Section 2: Erdős Single-Block Smooth-Factor Cap -/

/-- A natural number `x` is `M`-smooth if every prime divisor `p` of `x` satisfies `p ≤ M`. -/
def isSmoothNat (M x : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → p ∣ x → p ≤ M

/-- Characterization of `isSmoothNat M x` via `Nat.primeFactors`: `0` is never `M`-smooth, and a
nonzero `x` is `M`-smooth iff all elements of `x.primeFactors` are `≤ M`. -/
theorem isSmoothNat_iff (M x : ℕ) :
    isSmoothNat M x ↔ x ≠ 0 ∧ ∀ p ∈ x.primeFactors, p ≤ M := by
  constructor
  · intro h
    have hx : x ≠ 0 := by
      rintro rfl
      obtain ⟨p, hMp, hp⟩ := Nat.exists_infinite_primes (M + 1)
      have := h p hp (dvd_zero p)
      omega
    refine ⟨hx, fun p hp => ?_⟩
    obtain ⟨hprime, hdvd, _⟩ := Nat.mem_primeFactors.mp hp
    exact h p hprime hdvd
  · rintro ⟨hx, h⟩ p hp hdvd
    exact h p (Nat.mem_primeFactors.mpr ⟨hp, hdvd, hx⟩)

instance instDecidableIsSmoothNat (M x : ℕ) : Decidable (isSmoothNat M x) :=
  decidable_of_iff' (x ≠ 0 ∧ ∀ p ∈ x.primeFactors, p ≤ M) (isSmoothNat_iff M x)

section SmoothFactorCap

private lemma prod_range_sub_eq_factorial (k : ℕ) :
    (∏ j ∈ Finset.range k, (k - j)) = k.factorial := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ']
    simp only [Nat.succ_sub_succ_eq_sub, Nat.sub_zero]
    rw [ih, Nat.factorial_succ, mul_comm]

private lemma prod_erase_dist_eq_mul_factorial {m j₀ : ℕ} (hj₀ : j₀ < m) :
    (∏ j ∈ (Finset.range m).erase j₀, Nat.dist j j₀) =
      j₀.factorial * (m - 1 - j₀).factorial := by
  induction m with
  | zero => omega
  | succ m ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj₀ with hlt | heq
    · have herase : (Finset.range (m + 1)).erase j₀ = insert m ((Finset.range m).erase j₀) := by
        ext x
        simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_insert]
        omega
      have hm_not_mem : m ∉ (Finset.range m).erase j₀ := by
        simp [Finset.mem_erase]
      rw [herase, Finset.prod_insert hm_not_mem, ih hlt, Nat.dist_comm,
        Nat.dist_eq_sub_of_le hlt.le]
      have hsub : m + 1 - 1 - j₀ = (m - 1 - j₀) + 1 := by omega
      have hdiff : m - j₀ = (m - 1 - j₀) + 1 := by omega
      rw [hsub, hdiff, Nat.factorial_succ]
      ring
    · rw [heq]
      have herase : (Finset.range (m + 1)).erase m = Finset.range m := by
        ext x
        simp only [Finset.mem_erase, Finset.mem_range]
        omega
      rw [herase]
      have hcongr : (∏ j ∈ Finset.range m, Nat.dist j m) = ∏ j ∈ Finset.range m, (m - j) := by
        refine Finset.prod_congr rfl fun j hj => ?_
        exact Nat.dist_eq_sub_of_le (Finset.mem_range.mp hj).le
      rw [hcongr, prod_range_sub_eq_factorial, Nat.add_sub_cancel, Nat.sub_self,
        Nat.factorial_zero, mul_one]

private lemma mul_factorial_dvd_factorial {m j₀ : ℕ} (hj₀ : j₀ < m) :
    j₀.factorial * (m - 1 - j₀).factorial ∣ (m - 1).factorial := by
  refine ⟨(m - 1).choose j₀, ?_⟩
  have h := Nat.choose_mul_factorial_mul_factorial (k := j₀) (n := m - 1) (by omega)
  linear_combination -h

private lemma padicValNat_sub_le_dist {n m p j j₀ : ℕ} (hp : p.Prime) (hmn : m < n)
    (hj : j < m) (hj₀ : j₀ < m) (hne : j ≠ j₀)
    (hmax : padicValNat p (n - j) ≤ padicValNat p (n - j₀)) :
    padicValNat p (n - j) ≤ padicValNat p (Nat.dist j j₀) := by
  have : Fact p.Prime := ⟨hp⟩
  set k := padicValNat p (n - j)
  have hdvd1 : p ^ k ∣ n - j := pow_padicValNat_dvd
  have hdvd2 : p ^ k ∣ n - j₀ :=
    dvd_trans (pow_dvd_pow p hmax) pow_padicValNat_dvd
  have hdvd_dist : p ^ k ∣ Nat.dist j j₀ := by
    rcases le_total j j₀ with hle | hle
    · rw [Nat.dist_eq_sub_of_le hle]
      have hdiff : j₀ - j = (n - j) - (n - j₀) := by omega
      rw [hdiff]
      exact Nat.dvd_sub hdvd1 hdvd2
    · rw [Nat.dist_comm, Nat.dist_eq_sub_of_le hle]
      have hdiff : j - j₀ = (n - j₀) - (n - j) := by omega
      rw [hdiff]
      exact Nat.dvd_sub hdvd2 hdvd1
  have hdist_ne : Nat.dist j j₀ ≠ 0 := (Nat.dist_pos_of_ne hne).ne'
  exact (padicValNat_dvd_iff_le hdist_ne).mp hdvd_dist

/-- **Erdős Single-Block Smooth-Factor Divisibility (`c4-incidence` Theorem 2(1), combinatorial)**:
For `m < n`, let `S` be the set of indices `j ∈ range m` such that `n - j` is `M`-smooth.
Deleting at most `π(M)` prime-valuation maximizers yields `U ⊆ S` satisfying
`S.card ≤ π(M) + U.card`, `(∏ j ∈ U, (n - j)) ∣ (m - 1)!`, and `(n - m + 1) ^ U.card ≤ (m - 1)!`. -/
theorem erdos_smooth_factors_subset_dvd_factorial (M n m : ℕ) (hmn : m < n) :
    let S := (Finset.range m).filter (fun j => isSmoothNat M (n - j))
    ∃ U ⊆ S,
      S.card ≤ ((Finset.Iic M).filter Nat.Prime).card + U.card ∧
      (∏ j ∈ U, (n - j)) ∣ (m - 1).factorial ∧
      (n - m + 1) ^ U.card ≤ (m - 1).factorial := by
  classical
  dsimp only
  set S := (Finset.range m).filter (fun j => isSmoothNat M (n - j))
  rcases S.eq_empty_or_nonempty with hS0 | hSne
  · refine ⟨∅, Finset.empty_subset S, ?_, ?_, ?_⟩
    · simp [hS0]
    · simp
    · simp [Nat.one_le_iff_ne_zero, Nat.factorial_ne_zero]
  set P := (Finset.Iic M).filter Nat.Prime
  have hex : ∀ p : ℕ, ∃ j₀ ∈ S, ∀ j ∈ S, padicValNat p (n - j) ≤ padicValNat p (n - j₀) :=
    fun p => Finset.exists_max_image S (fun j => padicValNat p (n - j)) hSne
  let jMax : ℕ → ℕ := fun p => Classical.choose (hex p)
  have hjMax_mem : ∀ p, jMax p ∈ S := fun p => (Classical.choose_spec (hex p)).1
  have hjMax_le : ∀ p, ∀ j ∈ S, padicValNat p (n - j) ≤ padicValNat p (n - jMax p) :=
    fun p => (Classical.choose_spec (hex p)).2
  set R := P.image jMax
  set U := S \ R
  have hUS : U ⊆ S := Finset.sdiff_subset
  have hcard : S.card ≤ P.card + U.card := by
    have hsub : S ⊆ R ∪ U := by
      intro j hj
      by_cases hjR : j ∈ R
      · exact Finset.mem_union_left U hjR
      · exact Finset.mem_union_right R (Finset.mem_sdiff.mpr ⟨hj, hjR⟩)
    calc S.card ≤ (R ∪ U).card := Finset.card_le_card hsub
      _ ≤ R.card + U.card := Finset.card_union_le R U
      _ ≤ P.card + U.card := Nat.add_le_add_right Finset.card_image_le U.card
  have hfac_ne : ∀ j ∈ U, n - j ≠ 0 := by
    intro j hj
    have hjm : j < m := Finset.mem_range.mp (Finset.mem_filter.mp (hUS hj)).1
    omega
  have hprod_ne : (∏ j ∈ U, (n - j)) ≠ 0 := Finset.prod_ne_zero_iff.mpr hfac_ne
  have hdvd : (∏ j ∈ U, (n - j)) ∣ (m - 1).factorial := by
    rw [← Nat.factorization_le_iff_dvd hprod_ne (Nat.factorial_ne_zero _)]
    intro p
    by_cases hp : p.Prime
    · have : Fact p.Prime := ⟨hp⟩
      rw [Nat.factorization_def _ hp, Nat.factorization_def _ hp,
        padicValNat_prod U (fun j => n - j) p hfac_ne]
      by_cases hpM : p ≤ M
      · have hpP : p ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_Iic.mpr hpM, hp⟩
        have hj₀S : jMax p ∈ S := hjMax_mem p
        have hj₀_lt : jMax p < m := Finset.mem_range.mp (Finset.mem_filter.mp hj₀S).1
        have hj₀_not_U : jMax p ∉ U := by
          intro hmem
          exact (Finset.mem_sdiff.mp hmem).2 (Finset.mem_image.mpr ⟨p, hpP, rfl⟩)
        have hU_erase : U ⊆ (Finset.range m).erase (jMax p) := by
          intro j hj
          refine Finset.mem_erase.mpr ⟨fun heq => hj₀_not_U (heq ▸ hj), ?_⟩
          exact (Finset.mem_filter.mp (hUS hj)).1
        have hle1 : (∑ j ∈ U, padicValNat p (n - j)) ≤
            ∑ j ∈ U, padicValNat p (Nat.dist j (jMax p)) := by
          refine Finset.sum_le_sum fun j hj => ?_
          have hjm : j < m := Finset.mem_range.mp (Finset.mem_filter.mp (hUS hj)).1
          have hne : j ≠ jMax p := (Finset.mem_erase.mp (hU_erase hj)).1
          exact padicValNat_sub_le_dist hp hmn hjm hj₀_lt hne (hjMax_le p j (hUS hj))
        have hle2 : (∑ j ∈ U, padicValNat p (Nat.dist j (jMax p))) ≤
            ∑ j ∈ (Finset.range m).erase (jMax p), padicValNat p (Nat.dist j (jMax p)) :=
          Finset.sum_le_sum_of_subset hU_erase
        have hdist_ne : ∀ j ∈ (Finset.range m).erase (jMax p), Nat.dist j (jMax p) ≠ 0 :=
          fun j hj => (Nat.dist_pos_of_ne (Finset.mem_erase.mp hj).1).ne'
        have hsum_eq : (∑ j ∈ (Finset.range m).erase (jMax p),
            padicValNat p (Nat.dist j (jMax p))) =
              padicValNat p (jMax p).factorial + padicValNat p (m - 1 - jMax p).factorial := by
          rw [← padicValNat_prod _ _ p hdist_ne, prod_erase_dist_eq_mul_factorial hj₀_lt,
            padicValNat.mul (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _)]
        have hfac_dvd := mul_factorial_dvd_factorial hj₀_lt
        have hle3 : padicValNat p ((jMax p).factorial * (m - 1 - jMax p).factorial) ≤
            padicValNat p (m - 1).factorial := by
          rw [← Nat.factorization_def _ hp, ← Nat.factorization_def _ hp]
          exact (Nat.factorization_le_iff_dvd
            (mul_ne_zero (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _))
            (Nat.factorial_ne_zero _)).mpr hfac_dvd p
        rw [padicValNat.mul (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _)] at hle3
        exact (hle1.trans hle2).trans (hsum_eq.le.trans hle3)
      · have hzero : ∀ j ∈ U, padicValNat p (n - j) = 0 := by
          intro j hj
          have hsm : isSmoothNat M (n - j) := (Finset.mem_filter.mp (hUS hj)).2
          exact padicValNat.eq_zero_of_not_dvd fun hd => hpM (hsm p hp hd)
        rw [Finset.sum_eq_zero hzero]
        exact Nat.zero_le _
    · rw [Nat.factorization_eq_zero_of_not_prime _ hp]
      exact Nat.zero_le _
  have hpow : (n - m + 1) ^ U.card ≤ (m - 1).factorial := by
    calc (n - m + 1) ^ U.card = ∏ _j ∈ U, (n - m + 1) := by rw [Finset.prod_const]
      _ ≤ ∏ j ∈ U, (n - j) := by
          refine Finset.prod_le_prod' fun j hj => ?_
          have hjm : j < m := Finset.mem_range.mp (Finset.mem_filter.mp (hUS hj)).1
          omega
      _ ≤ (m - 1).factorial := Nat.le_of_dvd (Nat.factorial_pos _) hdvd
  exact ⟨U, hUS, hcard, hdvd, hpow⟩

/-- **Erdős Single-Block Smooth-Factor Cap (`c4-incidence` Theorem 2(1), logarithmic form)**:
For `2 ≤ m` and `2 * m ≤ n`, the number of `M`-smooth integers in `[n - m + 1, n]` satisfies
`S.card ≤ π(M) + m * log m / log (n - m)`. -/
theorem erdos_smooth_factors_in_block_le (M n m : ℕ) (hm : 2 ≤ m) (h2m : 2 * m ≤ n) :
    let S := (Finset.range m).filter (fun j => isSmoothNat M (n - j))
    (S.card : ℝ) ≤ (((Finset.Iic M).filter Nat.Prime).card : ℝ) +
      (m : ℝ) * Real.log (m : ℝ) / Real.log ((n - m : ℕ) : ℝ) := by
  dsimp only
  set S := (Finset.range m).filter (fun j => isSmoothNat M (n - j))
  obtain ⟨U, _, hcard, _, hpow⟩ :=
    erdos_smooth_factors_subset_dvd_factorial M n m (by omega)
  have hpow_nm : (n - m) ^ U.card ≤ m ^ m := by
    calc (n - m) ^ U.card ≤ (n - m + 1) ^ U.card := Nat.pow_le_pow_left (by omega) U.card
      _ ≤ (m - 1).factorial := hpow
      _ ≤ (m - 1) ^ (m - 1) := Nat.factorial_le_pow (m - 1)
      _ ≤ m ^ (m - 1) := Nat.pow_le_pow_left (by omega) (m - 1)
      _ ≤ m ^ m := Nat.pow_le_pow_right (by omega) (by omega)
  have hnm_gt : (1 : ℝ) < ((n - m : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 < n - m)
  have hlog_pos : 0 < Real.log ((n - m : ℕ) : ℝ) := Real.log_pos hnm_gt
  have hpow_real : (((n - m : ℕ) : ℝ) ^ U.card) ≤ (m : ℝ) ^ m := by exact_mod_cast hpow_nm
  have hnm_pos : (0 : ℝ) < ((n - m : ℕ) : ℝ) ^ U.card :=
    pow_pos (by linarith) U.card
  have hlog_le := Real.log_le_log hnm_pos hpow_real
  rw [Real.log_pow, Real.log_pow] at hlog_le
  have hU_le : (U.card : ℝ) ≤ (m : ℝ) * Real.log (m : ℝ) / Real.log ((n - m : ℕ) : ℝ) :=
    (le_div_iff₀ hlog_pos).mpr hlog_le
  have hcard_real : (S.card : ℝ) ≤
      (((Finset.Iic M).filter Nat.Prime).card : ℝ) + (U.card : ℝ) := by
    exact_mod_cast hcard
  linarith

end SmoothFactorCap

/-! ## Section 3: Universal Coprime Weighted-Homogeneous Leading-Form Irreducibility -/

section LeadingFormIrreducibility

/-- **Universal Coprime Leading-Form Irreducibility (`c4-padepoly` Theorem 2.1)**:
Over any field `K`, for positive coprime exponents `m, k ≥ 1` and any nonzero `A : K`, the
weighted-homogeneous leading form `A * X ^ m - Y ^ k ∈ K[X][Y]` (represented as
`C (C A * X ^ m) - X ^ k : Polynomial (Polynomial K)`) is `Irreducible`. -/
theorem coprime_leading_form_irreducible {K : Type*} [Field K] {m k : ℕ}
    (hm : 1 ≤ m) (hk : 1 ≤ k) (hmk : Nat.Coprime m k) {A : K} (hA : A ≠ 0) :
    Irreducible (Polynomial.C (Polynomial.C A * Polynomial.X ^ m) - Polynomial.X ^ k :
      Polynomial (Polynomial K)) := by
  have hdegY : 1 ≤ ((Polynomial.X : K[X]) ^ k).natDegree := by
    rwa [Polynomial.natDegree_X_pow]
  have hdegX : 1 ≤ (Polynomial.C A * (Polynomial.X : K[X]) ^ m).natDegree := by
    rwa [Polynomial.natDegree_C_mul_X_pow m A hA]
  have hcop : Nat.Coprime ((Polynomial.X : K[X]) ^ k).natDegree
      (Polynomial.C A * (Polynomial.X : K[X]) ^ m).natDegree := by
    rw [Polynomial.natDegree_X_pow, Polynomial.natDegree_C_mul_X_pow m A hA]
    exact hmk.symm
  have hirr := sepDiff_irreducible_of_coprime hdegY hdegX hcop
  simp only [Polynomial.map_pow, Polynomial.map_X] at hirr
  have hassoc : Associated
      (Polynomial.X ^ k - Polynomial.C (Polynomial.C A * Polynomial.X ^ m) :
        Polynomial (Polynomial K))
      (Polynomial.C (Polynomial.C A * Polynomial.X ^ m) - Polynomial.X ^ k) :=
    ⟨-1, by simp [sub_eq_add_neg, add_comm]⟩
  exact hassoc.irreducible hirr

/-- Multivariate companion of `coprime_leading_form_irreducible` in `MvPolynomial (Fin 2) K`:
`A * X₀ ^ m - X₁ ^ k` is `Irreducible` over any field `K` whenever `1 ≤ m`, `1 ≤ k`,
`Nat.Coprime m k`, and `A ≠ 0`. -/
theorem coprime_leading_form_mv_irreducible {K : Type*} [Field K] {m k : ℕ}
    (hm : 1 ≤ m) (hk : 1 ≤ k) (hmk : Nat.Coprime m k) {A : K} (hA : A ≠ 0) :
    Irreducible (MvPolynomial.C A * MvPolynomial.X 0 ^ m - MvPolynomial.X 1 ^ k :
      MvPolynomial (Fin 2) K) := by
  have hdeg0 : 1 ≤ (Polynomial.C A * (Polynomial.X : K[X]) ^ m).natDegree := by
    rwa [Polynomial.natDegree_C_mul_X_pow m A hA]
  have hdeg1 : 1 ≤ ((Polynomial.X : K[X]) ^ k).natDegree := by
    rwa [Polynomial.natDegree_X_pow]
  have hcop : Nat.Coprime (Polynomial.C A * (Polynomial.X : K[X]) ^ m).natDegree
      ((Polynomial.X : K[X]) ^ k).natDegree := by
    rw [Polynomial.natDegree_C_mul_X_pow m A hA, Polynomial.natDegree_X_pow]
    exact hmk
  have hirr := sepDiffMv_irreducible_of_coprime hdeg0 hdeg1 hcop
  simpa [sepDiffMv] using hirr

/-- **Adjacent Pascal Column Leading-Form Irreducibility over `ℚ` (`c4-padepoly` Theorem 2.1)**:
For every `m ≥ 1`, the leading weighted-homogeneous form `(m + 1) * x ^ m - y ^ (m + 1)` of the
adjacent-column collision curve `(m + 1) (x)_m = (y)_{m + 1}` is `Irreducible` in `ℚ[x][y]`,
even when `m + 1` is a perfect power. -/
theorem adjacent_column_leading_form_irreducible_rat {m : ℕ} (hm : 1 ≤ m) :
    Irreducible (Polynomial.C (Polynomial.C ((m + 1 : ℚ)) * Polynomial.X ^ m) -
      Polynomial.X ^ (m + 1) : Polynomial (Polynomial ℚ)) := by
  have hcop : Nat.Coprime m (m + 1) :=
    Nat.coprime_self_add_right.mpr (Nat.coprime_one_right m)
  have hne : ((m + 1 : ℚ)) ≠ 0 := by exact_mod_cast (by omega : m + 1 ≠ 0)
  exact coprime_leading_form_irreducible hm (by omega) hcop hne

/-- **Coprime-Shift Column Leading-Form Irreducibility over `ℚ` (`c4-padepoly` Theorem 2.1
Case 1)**: For `1 ≤ m`, `1 ≤ δ` with `Nat.Coprime m δ`, the leading weighted-homogeneous form
`(m + δ)_δ * x ^ m - y ^ (m + δ)` of `(m + δ)_δ (x)_m = (y)_{m + δ}` is `Irreducible` in
`ℚ[x][y]`. -/
theorem coprime_shift_leading_form_irreducible_rat {m δ : ℕ}
    (hm : 1 ≤ m) (hδ : 1 ≤ δ) (hmδ : Nat.Coprime m δ) :
    Irreducible (Polynomial.C (Polynomial.C (((m + δ).descFactorial δ : ℕ) : ℚ) *
      Polynomial.X ^ m) - Polynomial.X ^ (m + δ) : Polynomial (Polynomial ℚ)) := by
  have hcop : Nat.Coprime m (m + δ) := Nat.coprime_self_add_right.mpr hmδ
  have hpos : 0 < (m + δ).descFactorial δ := Nat.descFactorial_pos.mpr (by omega)
  have hne : (((m + δ).descFactorial δ : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hpos.ne'
  exact coprime_leading_form_irreducible hm (by omega) hcop hne

end LeadingFormIrreducibility

end SingmastersConjecture.Outer
