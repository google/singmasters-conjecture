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
public import SingmastersConjecture.Outer.SmoothBlock
public import Mathlib.Data.Nat.Factorial.BigOperators
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.GCD.BigOperators
public import Mathlib.Data.Nat.Prime.Factorial
public import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-!
# Falling-Factorial Toy Model (H9)

This module formalizes Hypothesis H9 for the falling factorial `n.descFactorial m`:

1. Clean non-trivial multiplicity `descSolSet` and `descMultiplicity` (`2 ≤ m < n`), excluding
   trivial solutions `m = 0`, `m = 1`, and duplicate factorials `m = n`, with unconditional
   finiteness for all `t : ℕ` and emptiness for `t < 6`.
2. Monotonicity in both arguments, column injectivity (`injOn_snd_descSolSet`), additive
   splitting, overlapping-block cancellation (`descFactorial_cancel_overlap`), and concrete
   verified examples `5040` (`(10)_4 = (7)_6`), `720` (`(10)_3 = (6)_5`), and `210`
   (`(15)_2 = (7)_3`).
3. Exact smooth-block rigidity without `m!` denominator: direct divisibility, exact `p`-adic
   valuation sum, `n₂`-smoothness, exact large-prime column certificate, and exact coprime-array
   rough-part decomposition reusing `roughPart` and `coprime_array_of_prod_eq` from
   `SingmastersConjecture.Outer.SmoothBlock`.
4. The 2-line Runge theorem `descFactorial_two_eq_four_imp_le_three` (`(n)_2 = (m)_4 → m ≤ 3`)
   and its contrast with binomial coefficients (`Nat.choose 21 2 = 210 = Nat.choose 10 4`).
-/

@[expose] public section

namespace SingmastersConjecture

/-! ## Section 1: Non-Trivial Falling-Factorial Multiplicity -/

/-- Non-trivial falling-factorial representations `(n, m)` of `t`: `2 ≤ m < n` and
`n.descFactorial m = t`. Explicitly excludes `m = 0`, `m = 1` (`(t)_1 = t`), and `m = n`
(the duplicate `(n)_n = (n)_{n-1} = n!`). -/
def descSolSet (t : ℕ) : Set (ℕ × ℕ) :=
  {p : ℕ × ℕ | 2 ≤ p.2 ∧ p.2 < p.1 ∧ p.1.descFactorial p.2 = t}

/-- Non-trivial falling-factorial multiplicity of `t`. -/
noncomputable def descMultiplicity (t : ℕ) : ℕ :=
  (descSolSet t).ncard

/-- Monotonicity of `n.descFactorial m` in the second argument when `b ≤ n`. -/
theorem descFactorial_le_descFactorial_right {n a b : ℕ}
    (hab : a ≤ b) (hbn : b ≤ n) : n.descFactorial a ≤ n.descFactorial b := by
  rw [← Nat.descFactorial_mul_descFactorial hab]
  exact Nat.le_mul_of_pos_left _ (Nat.descFactorial_pos.mpr (by omega))

/-- Strict monotonicity of `n.descFactorial m` in the second argument when `a < b < n`.
Note that `b < n` is sharp because `n.descFactorial (n - 1) = n.descFactorial n = n!`. -/
theorem descFactorial_lt_descFactorial_right {n a b : ℕ}
    (hab : a < b) (hbn : b < n) : n.descFactorial a < n.descFactorial b := by
  have hstep : n.descFactorial a < n.descFactorial (a + 1) := by
    rw [Nat.descFactorial_succ]
    have hpos : 0 < n.descFactorial a := Nat.descFactorial_pos.mpr (by omega)
    calc n.descFactorial a = 1 * n.descFactorial a := (one_mul _).symm
      _ < (n - a) * n.descFactorial a := Nat.mul_lt_mul_of_pos_right (by omega) hpos
  exact lt_of_lt_of_le hstep (descFactorial_le_descFactorial_right (by omega) (by omega))

/-- Coordinate and value bounds for every member of `descSolSet t`. -/
theorem descSolSet_bounds {t n m : ℕ} (hmem : (n, m) ∈ descSolSet t) :
    2 ≤ m ∧ m < n ∧ 2 * n ≤ t ∧ 6 ≤ t := by
  rcases hmem with ⟨hm2, hmn, hdesc⟩
  have h2le : n.descFactorial 2 ≤ t := by
    rw [← hdesc]
    exact descFactorial_le_descFactorial_right hm2 (by omega)
  have hd2 : n.descFactorial 2 = (n - 1) * n := by
    simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, mul_one, Nat.sub_zero]
  have h2n : 2 * n ≤ (n - 1) * n := Nat.mul_le_mul_right n (by omega)
  exact ⟨hm2, hmn, by omega, by omega⟩

/-- There are no non-trivial falling-factorial representations for `t < 6`. -/
theorem descSolSet_eq_empty_of_lt_six {t : ℕ} (ht : t < 6) : descSolSet t = ∅ := by
  ext ⟨n, m⟩
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hmem
  have h6 : 6 ≤ t := (descSolSet_bounds hmem).2.2.2
  omega

/-- For `t < 6`, `descMultiplicity t = 0`. -/
theorem descMultiplicity_eq_zero_of_lt_six {t : ℕ} (ht : t < 6) : descMultiplicity t = 0 := by
  rw [descMultiplicity, descSolSet_eq_empty_of_lt_six ht, Set.ncard_empty]

/-- Unconditional finiteness of `descSolSet t` for every `t : ℕ`. -/
theorem descSolSet_finite (t : ℕ) : (descSolSet t).Finite := by
  refine ((Finset.range (t + 1) ×ˢ Finset.range (t + 1)).finite_toSet).subset ?_
  rintro ⟨n, m⟩ hmem
  obtain ⟨_, hmn, h2n, _⟩ := descSolSet_bounds hmem
  simp only [Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio]
  exact ⟨by omega, by omega⟩

/-! ## Section 2: Monotonicity, Column Injectivity & Overlapping-Block Cancellation -/

/-- Strict monotonicity of `n.descFactorial m` in the first argument for `1 ≤ m ≤ n₁ < n₂`. -/
theorem descFactorial_lt_descFactorial_left {m n₁ n₂ : ℕ}
    (hm : 1 ≤ m) (hmn₁ : m ≤ n₁) (hlt : n₁ < n₂) :
    n₁.descFactorial m < n₂.descFactorial m := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  rw [Nat.descFactorial_succ, Nat.descFactorial_succ]
  calc (n₁ - k) * n₁.descFactorial k
      < (n₂ - k) * n₁.descFactorial k :=
        Nat.mul_lt_mul_of_pos_right (by omega) (Nat.descFactorial_pos.mpr (by omega))
    _ ≤ (n₂ - k) * n₂.descFactorial k :=
        Nat.mul_le_mul_left _ (Nat.descFactorial_le k hlt.le)

/-- Column injectivity: for `1 ≤ m` and `m ≤ n₁, n₂`, `n₁.descFactorial m = n₂.descFactorial m`
implies `n₁ = n₂`. -/
theorem descFactorial_eq_imp_left_eq {m n₁ n₂ : ℕ}
    (hm : 1 ≤ m) (hmn₁ : m ≤ n₁) (hmn₂ : m ≤ n₂)
    (heq : n₁.descFactorial m = n₂.descFactorial m) : n₁ = n₂ := by
  rcases lt_trichotomy n₁ n₂ with hlt | rfl | hgt
  · exact absurd heq (ne_of_lt (descFactorial_lt_descFactorial_left hm hmn₁ hlt))
  · rfl
  · exact absurd heq.symm (ne_of_lt (descFactorial_lt_descFactorial_left hm hmn₂ hgt))

/-- The column projection `Prod.snd` is injective on `descSolSet t` for every `t : ℕ`. -/
theorem injOn_snd_descSolSet (t : ℕ) : Set.InjOn Prod.snd (descSolSet t) := by
  rintro ⟨n₁, m₁⟩ ⟨hm₁, hlt₁, h₁⟩ ⟨n₂, m₂⟩ ⟨_, hlt₂, h₂⟩ heq
  dsimp only at heq
  subst heq
  exact Prod.ext
    (descFactorial_eq_imp_left_eq (by omega) (by omega) (by omega) (h₁.trans h₂.symm)) rfl

/-- Additive block splitting:
`n.descFactorial (a + b) = n.descFactorial a * (n - a).descFactorial b`. -/
theorem descFactorial_add_eq (n a b : ℕ) :
    n.descFactorial (a + b) = n.descFactorial a * (n - a).descFactorial b := by
  have h := Nat.descFactorial_mul_descFactorial
    (k := a) (m := a + b) (n := n) (Nat.le_add_right a b)
  rw [Nat.add_sub_cancel_left, mul_comm] at h
  exact h.symm

/-- If two equal falling-factorial blocks overlap (`n₂ < n₁` and `n₁ - m₁ < n₂`), then the lower
block must extend strictly below the upper block (`n₂ - m₂ < n₁ - m₁`). -/
theorem descFactorial_overlap_lower_lt {n₁ m₁ n₂ m₂ : ℕ}
    (h : n₁.descFactorial m₁ = n₂.descFactorial m₂)
    (hmn₁ : m₁ ≤ n₁) (hmn₂ : m₂ ≤ n₂) (hn : n₂ < n₁) (hov : n₁ - m₁ < n₂) :
    n₂ - m₂ < n₁ - m₁ := by
  by_contra hle
  have hle' : n₁ - m₁ ≤ n₂ - m₂ := by omega
  have hm₁_eq : m₁ = (n₁ - n₂) + (m₁ - (n₁ - n₂)) := by omega
  have hsub : n₁ - (n₁ - n₂) = n₂ := by omega
  have hsplit : n₁.descFactorial m₁ =
      n₁.descFactorial (n₁ - n₂) * n₂.descFactorial (m₁ - (n₁ - n₂)) := by
    conv_lhs => rw [hm₁_eq]
    rw [descFactorial_add_eq, hsub]
  have htop : 2 ≤ n₁.descFactorial (n₁ - n₂) := by
    calc 2 ≤ n₁ := by omega
      _ = n₁.descFactorial 1 := (Nat.descFactorial_one n₁).symm
      _ ≤ n₁.descFactorial (n₁ - n₂) :=
          descFactorial_le_descFactorial_right (by omega) (by omega)
  have hrem : n₂.descFactorial m₂ ≤ n₂.descFactorial (m₁ - (n₁ - n₂)) :=
    descFactorial_le_descFactorial_right (by omega) (by omega)
  have hpos : 0 < n₂.descFactorial m₂ := Nat.descFactorial_pos.mpr hmn₂
  have hstrict : n₂.descFactorial m₂ < n₁.descFactorial m₁ := by
    rw [hsplit]
    calc n₂.descFactorial m₂
        < 2 * n₂.descFactorial m₂ := by omega
      _ ≤ n₁.descFactorial (n₁ - n₂) * n₂.descFactorial (m₁ - (n₁ - n₂)) :=
          Nat.mul_le_mul htop hrem
  omega

/-- Overlapping-block cancellation: cancelling the common overlap `(n₁ - m₁, n₂]` reduces any
overlapping falling-factorial collision to a disjoint equal-block identity. -/
theorem descFactorial_cancel_overlap {n₁ m₁ n₂ m₂ : ℕ}
    (h : n₁.descFactorial m₁ = n₂.descFactorial m₂)
    (hmn₁ : m₁ ≤ n₁) (hmn₂ : m₂ ≤ n₂) (hn : n₂ < n₁) (hov : n₁ - m₁ < n₂) :
    n₁.descFactorial (n₁ - n₂) =
      (n₁ - m₁).descFactorial ((n₁ - m₁) - (n₂ - m₂)) := by
  have hlow : n₂ - m₂ < n₁ - m₁ :=
    descFactorial_overlap_lower_lt h hmn₁ hmn₂ hn hov
  set k : ℕ := n₂ - (n₁ - m₁)
  have hm₁_eq : m₁ = (n₁ - n₂) + k := by omega
  have hm₂_eq : m₂ = k + ((n₁ - m₁) - (n₂ - m₂)) := by omega
  have hsub₁ : n₁ - (n₁ - n₂) = n₂ := by omega
  have hsub₂ : n₂ - k = n₁ - m₁ := by omega
  have hlhs : n₁.descFactorial m₁ = n₁.descFactorial (n₁ - n₂) * n₂.descFactorial k := by
    rw [hm₁_eq, descFactorial_add_eq, hsub₁]
  have hrhs : n₂.descFactorial m₂ =
      n₂.descFactorial k * (n₁ - m₁).descFactorial ((n₁ - m₁) - (n₂ - m₂)) := by
    conv_lhs => rw [hm₂_eq]
    rw [descFactorial_add_eq, hsub₂]
  have hmul : n₁.descFactorial (n₁ - n₂) * n₂.descFactorial k =
      (n₁ - m₁).descFactorial ((n₁ - m₁) - (n₂ - m₂)) * n₂.descFactorial k := by
    rw [← hlhs, h, hrhs, mul_comm]
  exact Nat.mul_right_cancel (Nat.descFactorial_pos.mpr (by omega : k ≤ n₂)) hmul

/-- Concrete overlapping collision: `(10)_4 = (7)_6 = 5040` (overlapping at `7`). -/
theorem descFactorial_ten_four_eq_seven_six :
    Nat.descFactorial 10 4 = 5040 ∧ Nat.descFactorial 7 6 = 5040 := by
  decide

/-- Concrete disjoint collision obtained by cancelling `7`: `(10)_3 = (6)_5 = 720`. -/
theorem descFactorial_ten_three_eq_six_five :
    Nat.descFactorial 10 3 = 720 ∧ Nat.descFactorial 6 5 = 720 := by
  decide

/-- Concrete disjoint collision `(15)_2 = (7)_3 = 210`. -/
theorem descFactorial_fifteen_two_eq_seven_three :
    Nat.descFactorial 15 2 = 210 ∧ Nat.descFactorial 7 3 = 210 := by
  decide

/-- `2 ≤ descMultiplicity 5040`, witnessed by `(10, 4)` and `(7, 6)`. -/
theorem two_le_descMultiplicity_5040 : 2 ≤ descMultiplicity 5040 := by
  have hsub : ({(10, 4), (7, 6)} : Set (ℕ × ℕ)) ⊆ descSolSet 5040 := by
    intro p hp
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rcases hp with rfl | rfl <;> exact ⟨by decide, by decide, by decide⟩
  calc 2 = ({(10, 4), (7, 6)} : Set (ℕ × ℕ)).ncard :=
        (Set.ncard_pair (by decide : ((10, 4) : ℕ × ℕ) ≠ (7, 6))).symm
    _ ≤ descMultiplicity 5040 := Set.ncard_le_ncard hsub (descSolSet_finite 5040)

/-- `2 ≤ descMultiplicity 720`, witnessed by `(10, 3)` and `(6, 5)`. -/
theorem two_le_descMultiplicity_720 : 2 ≤ descMultiplicity 720 := by
  have hsub : ({(10, 3), (6, 5)} : Set (ℕ × ℕ)) ⊆ descSolSet 720 := by
    intro p hp
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rcases hp with rfl | rfl <;> exact ⟨by decide, by decide, by decide⟩
  calc 2 = ({(10, 3), (6, 5)} : Set (ℕ × ℕ)).ncard :=
        (Set.ncard_pair (by decide : ((10, 3) : ℕ × ℕ) ≠ (6, 5))).symm
    _ ≤ descMultiplicity 720 := Set.ncard_le_ncard hsub (descSolSet_finite 720)

/-- `2 ≤ descMultiplicity 210`, witnessed by `(15, 2)` and `(7, 3)`. -/
theorem two_le_descMultiplicity_210 : 2 ≤ descMultiplicity 210 := by
  have hsub : ({(15, 2), (7, 3)} : Set (ℕ × ℕ)) ⊆ descSolSet 210 := by
    intro p hp
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rcases hp with rfl | rfl <;> exact ⟨by decide, by decide, by decide⟩
  calc 2 = ({(15, 2), (7, 3)} : Set (ℕ × ℕ)).ncard :=
        (Set.ncard_pair (by decide : ((15, 2) : ℕ × ℕ) ≠ (7, 3))).symm
    _ ≤ descMultiplicity 210 := Set.ncard_le_ncard hsub (descSolSet_finite 210)

/-! ## Section 3: Exact Smooth-Block Rigidity Without `m!` Denominator -/

/-- Direct divisibility without `m!`: every integer `x ∈ (n - m, n]` divides `n.descFactorial m`. -/
theorem dvd_descFactorial_of_mem_Ioc {n m x : ℕ}
    (hlo : n - m < x) (hhi : x ≤ n) : x ∣ n.descFactorial m := by
  rw [Nat.descFactorial_eq_prod_range]
  have hmem : n - x ∈ Finset.range m := Finset.mem_range.mpr (by omega)
  have heq : n - (n - x) = x := by omega
  rw [← heq]
  exact Finset.dvd_prod_of_mem (fun i => n - i) hmem

/-- Exact `p`-adic valuation sum for a falling factorial (no `- v_p(m!)` term). -/
theorem padicValNat_descFactorial {p n m : ℕ} (hp : p.Prime) (hmn : m ≤ n) :
    padicValNat p (n.descFactorial m) = ∑ i ∈ Finset.range m, padicValNat p (n - i) := by
  rw [Nat.descFactorial_eq_prod_range, ← Nat.factorization_def _ hp,
    Nat.factorization_prod_apply (fun i hi => by
      rw [Finset.mem_range] at hi
      omega)]
  exact Finset.sum_congr rfl fun i _ => Nat.factorization_def (n - i) hp

/-- Equal falling factorials have identically equal `p`-adic valuation sums for every prime `p`. -/
theorem padicValNat_sum_eq_of_descFactorial_eq {p n₁ m₁ n₂ m₂ : ℕ} (hp : p.Prime)
    (h : n₁.descFactorial m₁ = n₂.descFactorial m₂) (hmn₁ : m₁ ≤ n₁) (hmn₂ : m₂ ≤ n₂) :
    ∑ i ∈ Finset.range m₁, padicValNat p (n₁ - i) =
      ∑ j ∈ Finset.range m₂, padicValNat p (n₂ - j) := by
  rw [← padicValNat_descFactorial hp hmn₁, h, padicValNat_descFactorial hp hmn₂]

/-- Every prime divisor of `n.descFactorial m` (with `m ≤ n`) satisfies `p ≤ n`. -/
theorem prime_le_of_dvd_descFactorial {p n m : ℕ} (hp : p.Prime)
    (hdvd : p ∣ n.descFactorial m) (hmn : m ≤ n) : p ≤ n := by
  have hfac : p ∣ n.factorial := by
    rw [← Nat.factorial_mul_descFactorial hmn]
    exact dvd_mul_of_dvd_right hdvd _
  exact hp.dvd_factorial.mp hfac

/-- Exact smooth-block rigidity without `m!`: if `n₁.descFactorial m₁ = t = n₂.descFactorial m₂`
and `m₂ ≤ n₂`, then every `x ∈ (n₁ - m₁, n₁]` divides `t` directly and is `n₂`-smooth. -/
theorem smooth_block_of_descFactorial_eq {t n₁ m₁ n₂ m₂ x : ℕ}
    (h₁ : n₁.descFactorial m₁ = t) (h₂ : n₂.descFactorial m₂ = t)
    (hmn₂ : m₂ ≤ n₂) (hlo : n₁ - m₁ < x) (hhi : x ≤ n₁) :
    x ∣ t ∧ ∀ p : ℕ, p.Prime → p ∣ x → p ≤ n₂ := by
  have hxt : x ∣ t := h₁ ▸ dvd_descFactorial_of_mem_Ioc hlo hhi
  refine ⟨hxt, fun p hp hpx => ?_⟩
  exact prime_le_of_dvd_descFactorial hp (h₂.symm ▸ dvd_trans hpx hxt) hmn₂

/-- Corollary: no prime strictly exceeding `n₂` can lie in the block `(n₁ - m₁, n₁]`. -/
theorem no_prime_in_block_gt_of_descFactorial_eq {t n₁ m₁ n₂ m₂ p : ℕ}
    (h₁ : n₁.descFactorial m₁ = t) (h₂ : n₂.descFactorial m₂ = t)
    (hmn₂ : m₂ ≤ n₂) (hp : p.Prime) (hlo : n₁ - m₁ < p) (hhi : p ≤ n₁) :
    p ≤ n₂ :=
  (smooth_block_of_descFactorial_eq h₁ h₂ hmn₂ hlo hhi).2 p hp dvd_rfl

/-- Exact large-prime column certificate for falling factorials: if a prime `p ∣ t` satisfies
`0 < t < p.descFactorial (m₁ + 1)`, then every representation `n₂.descFactorial m₂ = t` has
`m₂ ≤ m₁`. -/
theorem no_larger_column_of_large_prime_descFactorial {t p m₁ : ℕ}
    (hp : p.Prime) (hdvd : p ∣ t) (ht : 0 < t) (hlt : t < p.descFactorial (m₁ + 1))
    {n₂ m₂ : ℕ} (h₂ : n₂.descFactorial m₂ = t) : m₂ ≤ m₁ := by
  have hmn₂ : m₂ ≤ n₂ := Nat.descFactorial_pos.mp (h₂.symm ▸ ht)
  have hpn₂ : p ≤ n₂ := prime_le_of_dvd_descFactorial hp (h₂.symm ▸ hdvd) hmn₂
  by_contra hgt
  have hge : m₁ + 1 ≤ m₂ := by omega
  have hle : p.descFactorial (m₁ + 1) ≤ t := by
    calc p.descFactorial (m₁ + 1)
        ≤ n₂.descFactorial (m₁ + 1) := Nat.descFactorial_le (m₁ + 1) hpn₂
      _ ≤ n₂.descFactorial m₂ := descFactorial_le_descFactorial_right hge hmn₂
      _ = t := h₂
  omega

/-- Corollary of `no_larger_column_of_large_prime_descFactorial` for `descSolSet t`. -/
theorem no_larger_column_of_large_prime_descSolSet {t p m₁ : ℕ}
    (hp : p.Prime) (hdvd : p ∣ t) (hlt : t < p.descFactorial (m₁ + 1))
    {n₂ m₂ : ℕ} (hmem : (n₂, m₂) ∈ descSolSet t) : m₂ ≤ m₁ :=
  no_larger_column_of_large_prime_descFactorial hp hdvd
    (by have := (descSolSet_bounds hmem).2.2.2; omega) hlt hmem.2.2

/-- Exact `B`-rough-part product equality for equal falling factorials (zero `m'!/m!` correction,
valid for every cutoff `B : ℕ`). -/
theorem roughPart_prod_eq_of_descFactorial_eq {n m n' m' B : ℕ}
    (h : n.descFactorial m = n'.descFactorial m') (hmn : m ≤ n) (hm'n' : m' ≤ n') :
    ∏ i ∈ Finset.range m, roughPart B (n - i) =
      ∏ j ∈ Finset.range m', roughPart B (n' - j) := by
  rw [← roughPart_prod B (fun i hi => by rw [Finset.mem_range] at hi; omega),
    ← roughPart_prod B (fun j hj => by rw [Finset.mem_range] at hj; omega),
    ← Nat.descFactorial_eq_prod_range, ← Nat.descFactorial_eq_prod_range, h]

/-- Exact coprime-array rough-part decomposition for a falling-factorial collision
`n.descFactorial m = n'.descFactorial m'` with `m ≤ m'`. Reuses `roughPart` and
`coprime_array_of_prod_eq` from `Outer/SmoothBlock.lean`, with zero `m'!/m!` correction. -/
theorem coprime_array_of_descFactorial_eq {n m n' m' : ℕ}
    (h : n.descFactorial m = n'.descFactorial m')
    (hmm' : m ≤ m') (hmn : m ≤ n) (hm'n' : m' ≤ n') :
    let a : ℕ → ℕ → ℕ := fun i j => Nat.gcd (roughPart m' (n - i)) (roughPart m' (n' - j))
    (∀ i ∈ Finset.range m, ∏ j ∈ Finset.range m', a i j = roughPart m' (n - i)) ∧
    (∀ j ∈ Finset.range m', ∏ i ∈ Finset.range m, a i j = roughPart m' (n' - j)) ∧
    (∀ i₁ ∈ Finset.range m, ∀ j₁ ∈ Finset.range m',
      ∀ i₂ ∈ Finset.range m, ∀ j₂ ∈ Finset.range m',
      (i₁, j₁) ≠ (i₂, j₂) → (a i₁ j₁).Coprime (a i₂ j₂)) :=
  coprime_array_of_prod_eq
    (roughPart_prod_eq_of_descFactorial_eq (B := m') h hmn hm'n')
    (fun _ hi₁ _ hi₂ hne =>
      roughPart_coprime_of_sub_lt hmm' hmn (Finset.mem_range.mp hi₁) (Finset.mem_range.mp hi₂) hne)
    (fun _ hj₁ _ hj₂ hne =>
      roughPart_coprime_of_sub_lt le_rfl hm'n' (Finset.mem_range.mp hj₁)
        (Finset.mem_range.mp hj₂) hne)

/-! ## Section 4: 2-Line Runge Theorem & Contrast with Binomial Coefficients -/

/-- Exact Runge square identity for four consecutive integers:
`m(m - 1)(m - 2)(m - 3) + 1 = (m(m - 3) + 1)^2` for all `4 ≤ m`. -/
theorem descFactorial_four_add_one_eq_sq {m : ℕ} (hm : 4 ≤ m) :
    m.descFactorial 4 + 1 = (m * (m - 3) + 1) ^ 2 := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 4 := ⟨m - 4, by omega⟩
  have hd : (k + 4).descFactorial 4 = (k + 1) * ((k + 2) * ((k + 3) * (k + 4))) := by
    simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, mul_one, Nat.sub_zero]
    have e1 : k + 4 - 3 = k + 1 := by omega
    have e2 : k + 4 - 2 = k + 2 := by omega
    have e3 : k + 4 - 1 = k + 3 := by omega
    rw [e1, e2, e3]
  have e4 : k + 4 - 3 = k + 1 := by omega
  rw [hd, e4]
  ring

/-- 2-line Runge theorem for falling factorials: `n.descFactorial 2 = m.descFactorial 4` forces
`m ≤ 3` (because `(j + 1)(j + 2) + 1` lies strictly between consecutive squares `(j + 1)^2` and
`(j + 2)^2`, whereas `m.descFactorial 4 + 1 = (m(m - 3) + 1)^2`). -/
theorem descFactorial_two_eq_four_imp_le_three {n m : ℕ}
    (h : n.descFactorial 2 = m.descFactorial 4) : m ≤ 3 := by
  by_contra hm
  have hm4 : 4 ≤ m := by omega
  have hpos : 0 < n.descFactorial 2 := by
    rw [h, Nat.descFactorial_pos]
    omega
  have hn2 : 2 ≤ n := Nat.descFactorial_pos.mp hpos
  obtain ⟨j, rfl⟩ : ∃ j, n = j + 2 := ⟨n - 2, by omega⟩
  have h2 : (j + 2).descFactorial 2 = (j + 1) * (j + 2) := by
    simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, mul_one, Nat.sub_zero]
    have e : j + 2 - 1 = j + 1 := by omega
    rw [e]
  set u : ℕ := m * (m - 3) + 1
  have heq : (j + 1) * (j + 2) + 1 = u ^ 2 := by
    rw [← h2, h]
    exact descFactorial_four_add_one_eq_sq hm4
  have hlt1 : (j + 1) ^ 2 < u ^ 2 := by
    have hsum1 : (j + 1) ^ 2 + (j + 2) = u ^ 2 := by
      rw [← heq]
      ring
    omega
  have hlt2 : u ^ 2 < (j + 2) ^ 2 := by
    have hsum2 : u ^ 2 + (j + 1) = (j + 2) ^ 2 := by
      rw [← heq]
      ring
    omega
  rcases le_or_gt u (j + 1) with hle | hgt
  · have hsq : u ^ 2 ≤ (j + 1) ^ 2 := Nat.pow_le_pow_left hle 2
    omega
  · have hsq : (j + 2) ^ 2 ≤ u ^ 2 := Nat.pow_le_pow_left (by omega) 2
    omega

/-- Corollary: there is no non-trivial solution (`4 ≤ m`) to
`n.descFactorial 2 = m.descFactorial 4`. -/
theorem no_nontrivial_descFactorial_two_eq_four :
    ¬ ∃ n m : ℕ, 4 ≤ m ∧ n.descFactorial 2 = m.descFactorial 4 := by
  rintro ⟨n, m, hm, h⟩
  have hle : m ≤ 3 := descFactorial_two_eq_four_imp_le_three h
  omega

/-- Corollary: no `t : ℕ` admits non-trivial falling-factorial representations in both column `2`
and column `4`. -/
theorem not_mem_descSolSet_two_and_four {t n m : ℕ}
    (h2 : (n, 2) ∈ descSolSet t) (h4 : (m, 4) ∈ descSolSet t) : False := by
  have hle : m ≤ 3 := descFactorial_two_eq_four_imp_le_three (h2.2.2.trans h4.2.2.symm)
  have hm4 : 4 < m := h4.2.1
  omega

/-- Contrast with Pascal's triangle: binomial coefficients DO have the non-trivial `(2, 4)`
collision `C(21, 2) = C(10, 4) = 210` (because `4! / 2! = 12` is not a square, breaking Runge's
method). -/
theorem choose_two_eq_four_has_solution :
    Nat.choose 21 2 = 210 ∧ Nat.choose 10 4 = 210 := by
  rw [Nat.choose_eq_descFactorial_div_factorial, Nat.choose_eq_descFactorial_div_factorial]
  decide

end SingmastersConjecture
