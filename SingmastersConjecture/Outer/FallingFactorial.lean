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
@[expose] public section
namespace SingmastersConjecture
def descSolSet (t : ℕ) : Set (ℕ × ℕ) :=
  {p : ℕ × ℕ | 2 ≤ p.2 ∧ p.2 < p.1 ∧ p.1.descFactorial p.2 = t}
noncomputable def descMultiplicity (t : ℕ) : ℕ := (descSolSet t).ncard
theorem descFactorial_le_descFactorial_right {n a b : ℕ}
    (hab : a ≤ b) (hbn : b ≤ n) : n.descFactorial a ≤ n.descFactorial b := by
  rw [← Nat.descFactorial_mul_descFactorial hab]
  exact Nat.le_mul_of_pos_left _ (Nat.descFactorial_pos.mpr (by omega))
theorem descFactorial_lt_descFactorial_right {n a b : ℕ}
    (hab : a < b) (hbn : b < n) : n.descFactorial a < n.descFactorial b := by
  refine lt_of_lt_of_le ?_ (descFactorial_le_descFactorial_right (by omega : a + 1 ≤ b) hbn.le)
  rw [Nat.descFactorial_succ]
  simpa using Nat.mul_lt_mul_of_pos_right (by omega : 1 < n - a)
    (Nat.descFactorial_pos.mpr (by omega : a ≤ n))
theorem descSolSet_bounds {t n m : ℕ} (hmem : (n, m) ∈ descSolSet t) :
    2 ≤ m ∧ m < n ∧ 2 * n ≤ t ∧ 6 ≤ t := by
  rcases hmem with ⟨hm2, hmn, hdesc⟩
  have h2le : (n - 1) * n ≤ t := by
    simpa [Nat.descFactorial_succ] using
      (descFactorial_le_descFactorial_right hm2 hmn.le).trans_eq hdesc
  have := Nat.mul_le_mul_right n (by omega : 2 ≤ n - 1)
  exact ⟨hm2, hmn, by omega, by omega⟩
theorem descSolSet_eq_empty_of_lt_six {t : ℕ} (ht : t < 6) : descSolSet t = ∅ :=
  Set.eq_empty_of_forall_notMem fun ⟨_, _⟩ hm => by have := (descSolSet_bounds hm).2.2.2; omega
theorem descMultiplicity_eq_zero_of_lt_six {t : ℕ} (ht : t < 6) : descMultiplicity t = 0 := by
  rw [descMultiplicity, descSolSet_eq_empty_of_lt_six ht, Set.ncard_empty]
theorem descSolSet_finite (t : ℕ) : (descSolSet t).Finite :=
  ((Finset.range (t + 1) ×ˢ Finset.range (t + 1)).finite_toSet).subset fun ⟨_, _⟩ hm => by
    obtain ⟨_, hmn, h2n, _⟩ := descSolSet_bounds hm
    simp only [Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio]
    exact ⟨by omega, by omega⟩
theorem descFactorial_lt_descFactorial_left {m n₁ n₂ : ℕ}
    (hm : 1 ≤ m) (hmn₁ : m ≤ n₁) (hlt : n₁ < n₂) :
    n₁.descFactorial m < n₂.descFactorial m := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  rw [Nat.descFactorial_succ, Nat.descFactorial_succ]
  exact (Nat.mul_lt_mul_of_pos_right (by omega) (Nat.descFactorial_pos.mpr (by omega))).trans_le
    (Nat.mul_le_mul_left _ (Nat.descFactorial_le k hlt.le))
theorem descFactorial_eq_imp_left_eq {m n₁ n₂ : ℕ}
    (hm : 1 ≤ m) (hmn₁ : m ≤ n₁) (hmn₂ : m ≤ n₂)
    (heq : n₁.descFactorial m = n₂.descFactorial m) : n₁ = n₂ := by
  rcases lt_trichotomy n₁ n₂ with hlt | rfl | hgt
  · exact absurd heq (descFactorial_lt_descFactorial_left hm hmn₁ hlt).ne
  · rfl
  · exact absurd heq.symm (descFactorial_lt_descFactorial_left hm hmn₂ hgt).ne
theorem injOn_snd_descSolSet (t : ℕ) : Set.InjOn Prod.snd (descSolSet t) := by
  rintro ⟨n₁, m₁⟩ ⟨hm₁, hlt₁, h₁⟩ ⟨n₂, m₂⟩ ⟨_, hlt₂, h₂⟩ (rfl : m₁ = m₂)
  exact Prod.ext (descFactorial_eq_imp_left_eq (by omega) hlt₁.le hlt₂.le (h₁.trans h₂.symm)) rfl
theorem descFactorial_add_eq (n a b : ℕ) :
    n.descFactorial (a + b) = n.descFactorial a * (n - a).descFactorial b := by
  have h := Nat.descFactorial_mul_descFactorial (k := a) (m := a + b) (n := n)
    (Nat.le_add_right a b)
  rwa [Nat.add_sub_cancel_left, mul_comm, eq_comm] at h
theorem descFactorial_overlap_lower_lt {n₁ m₁ n₂ m₂ : ℕ}
    (h : n₁.descFactorial m₁ = n₂.descFactorial m₂)
    (hmn₁ : m₁ ≤ n₁) (hmn₂ : m₂ ≤ n₂) (hn : n₂ < n₁) (hov : n₁ - m₁ < n₂) :
    n₂ - m₂ < n₁ - m₁ := by
  by_contra hle
  have hsplit : n₁.descFactorial m₁ =
      n₁.descFactorial (n₁ - n₂) * n₂.descFactorial (m₁ - (n₁ - n₂)) := by
    conv_lhs => rw [show m₁ = (n₁ - n₂) + (m₁ - (n₁ - n₂)) by omega]
    rw [descFactorial_add_eq, show n₁ - (n₁ - n₂) = n₂ by omega]
  have htop : 2 ≤ n₁.descFactorial (n₁ - n₂) := (by omega : 2 ≤ n₁).trans
    ((Nat.descFactorial_one n₁).symm.trans_le
      (descFactorial_le_descFactorial_right (by omega) (by omega)))
  have hrem := descFactorial_le_descFactorial_right (n := n₂) (a := m₂)
    (b := m₁ - (n₁ - n₂)) (by omega) (by omega)
  have hpos := Nat.descFactorial_pos.mpr hmn₂; have := Nat.mul_le_mul htop hrem; omega
theorem descFactorial_cancel_overlap {n₁ m₁ n₂ m₂ : ℕ}
    (h : n₁.descFactorial m₁ = n₂.descFactorial m₂)
    (hmn₁ : m₁ ≤ n₁) (hmn₂ : m₂ ≤ n₂) (hn : n₂ < n₁) (hov : n₁ - m₁ < n₂) :
    n₁.descFactorial (n₁ - n₂) = (n₁ - m₁).descFactorial ((n₁ - m₁) - (n₂ - m₂)) := by
  have hlow := descFactorial_overlap_lower_lt h hmn₁ hmn₂ hn hov; set k := n₂ - (n₁ - m₁)
  have hlhs : n₁.descFactorial m₁ = n₁.descFactorial (n₁ - n₂) * n₂.descFactorial k := by
    conv_lhs => rw [show m₁ = (n₁ - n₂) + k by omega]
    rw [descFactorial_add_eq, show n₁ - (n₁ - n₂) = n₂ by omega]
  have hrhs : n₂.descFactorial m₂ =
      n₂.descFactorial k * (n₁ - m₁).descFactorial ((n₁ - m₁) - (n₂ - m₂)) := by
    conv_lhs => rw [show m₂ = k + ((n₁ - m₁) - (n₂ - m₂)) by omega]
    rw [descFactorial_add_eq, show n₂ - k = n₁ - m₁ by omega]
  exact Nat.mul_right_cancel (Nat.descFactorial_pos.mpr (by omega : k ≤ n₂))
    (by rw [← hlhs, h, hrhs, mul_comm])
theorem descFactorial_ten_four_eq_seven_six :
    Nat.descFactorial 10 4 = 5040 ∧ Nat.descFactorial 7 6 = 5040 := by decide
theorem descFactorial_ten_three_eq_six_five :
    Nat.descFactorial 10 3 = 720 ∧ Nat.descFactorial 6 5 = 720 := by decide
theorem descFactorial_fifteen_two_eq_seven_three :
    Nat.descFactorial 15 2 = 210 ∧ Nat.descFactorial 7 3 = 210 := by decide
private lemma two_le_descMult_of_pair {t : ℕ} {p q : ℕ × ℕ} (hne : p ≠ q)
    (hp : p ∈ descSolSet t) (hq : q ∈ descSolSet t) : 2 ≤ descMultiplicity t :=
  (Set.ncard_pair hne).symm.trans_le
    (Set.ncard_le_ncard (by rintro _ (rfl | rfl) <;> assumption) (descSolSet_finite t))
theorem two_le_descMultiplicity_5040 : 2 ≤ descMultiplicity 5040 :=
  two_le_descMult_of_pair (p := (10, 4)) (q := (7, 6)) (by decide)
    ⟨by decide, by decide, by decide⟩ ⟨by decide, by decide, by decide⟩
theorem two_le_descMultiplicity_720 : 2 ≤ descMultiplicity 720 :=
  two_le_descMult_of_pair (p := (10, 3)) (q := (6, 5)) (by decide)
    ⟨by decide, by decide, by decide⟩ ⟨by decide, by decide, by decide⟩
theorem two_le_descMultiplicity_210 : 2 ≤ descMultiplicity 210 :=
  two_le_descMult_of_pair (p := (15, 2)) (q := (7, 3)) (by decide)
    ⟨by decide, by decide, by decide⟩ ⟨by decide, by decide, by decide⟩
theorem dvd_descFactorial_of_mem_Ioc {n m x : ℕ}
    (hlo : n - m < x) (hhi : x ≤ n) : x ∣ n.descFactorial m := by
  rw [Nat.descFactorial_eq_prod_range, show x = n - (n - x) by omega]
  exact Finset.dvd_prod_of_mem (fun i => n - i) (Finset.mem_range.mpr (by omega))
theorem padicValNat_descFactorial {p n m : ℕ} (hp : p.Prime) (hmn : m ≤ n) :
    padicValNat p (n.descFactorial m) = ∑ i ∈ Finset.range m, padicValNat p (n - i) := by
  rw [Nat.descFactorial_eq_prod_range, ← Nat.factorization_def _ hp,
    Nat.factorization_prod_apply fun i hi => by have := Finset.mem_range.mp hi; omega]
  exact Finset.sum_congr rfl fun i _ => Nat.factorization_def (n - i) hp
theorem padicValNat_sum_eq_of_descFactorial_eq {p n₁ m₁ n₂ m₂ : ℕ} (hp : p.Prime)
    (h : n₁.descFactorial m₁ = n₂.descFactorial m₂) (hmn₁ : m₁ ≤ n₁) (hmn₂ : m₂ ≤ n₂) :
    ∑ i ∈ Finset.range m₁, padicValNat p (n₁ - i) =
      ∑ j ∈ Finset.range m₂, padicValNat p (n₂ - j) := by
  rw [← padicValNat_descFactorial hp hmn₁, h, padicValNat_descFactorial hp hmn₂]
theorem prime_le_of_dvd_descFactorial {p n m : ℕ} (hp : p.Prime)
    (hdvd : p ∣ n.descFactorial m) (hmn : m ≤ n) : p ≤ n :=
  hp.dvd_factorial.mp (Nat.factorial_mul_descFactorial hmn ▸ dvd_mul_of_dvd_right hdvd _)
theorem smooth_block_of_descFactorial_eq {t n₁ m₁ n₂ m₂ x : ℕ}
    (h₁ : n₁.descFactorial m₁ = t) (h₂ : n₂.descFactorial m₂ = t)
    (hmn₂ : m₂ ≤ n₂) (hlo : n₁ - m₁ < x) (hhi : x ≤ n₁) :
    x ∣ t ∧ ∀ p : ℕ, p.Prime → p ∣ x → p ≤ n₂ :=
  have hxt : x ∣ t := h₁ ▸ dvd_descFactorial_of_mem_Ioc hlo hhi
  ⟨hxt, fun _ hp hpx => prime_le_of_dvd_descFactorial hp (h₂.symm ▸ dvd_trans hpx hxt) hmn₂⟩
theorem no_prime_in_block_gt_of_descFactorial_eq {t n₁ m₁ n₂ m₂ p : ℕ}
    (h₁ : n₁.descFactorial m₁ = t) (h₂ : n₂.descFactorial m₂ = t)
    (hmn₂ : m₂ ≤ n₂) (hp : p.Prime) (hlo : n₁ - m₁ < p) (hhi : p ≤ n₁) : p ≤ n₂ :=
  (smooth_block_of_descFactorial_eq h₁ h₂ hmn₂ hlo hhi).2 p hp dvd_rfl
theorem no_larger_column_of_large_prime_descFactorial {t p m₁ : ℕ}
    (hp : p.Prime) (hdvd : p ∣ t) (ht : 0 < t) (hlt : t < p.descFactorial (m₁ + 1))
    {n₂ m₂ : ℕ} (h₂ : n₂.descFactorial m₂ = t) : m₂ ≤ m₁ := by
  have hmn₂ : m₂ ≤ n₂ := Nat.descFactorial_pos.mp (h₂.symm ▸ ht)
  have hpn₂ : p ≤ n₂ := prime_le_of_dvd_descFactorial hp (h₂.symm ▸ hdvd) hmn₂
  by_contra hgt
  have := (Nat.descFactorial_le (m₁ + 1) hpn₂).trans
    ((descFactorial_le_descFactorial_right (by omega) hmn₂).trans_eq h₂); omega
theorem no_larger_column_of_large_prime_descSolSet {t p m₁ : ℕ}
    (hp : p.Prime) (hdvd : p ∣ t) (hlt : t < p.descFactorial (m₁ + 1))
    {n₂ m₂ : ℕ} (hmem : (n₂, m₂) ∈ descSolSet t) : m₂ ≤ m₁ :=
  no_larger_column_of_large_prime_descFactorial hp hdvd
    (by have := (descSolSet_bounds hmem).2.2.2; omega) hlt hmem.2.2
theorem roughPart_prod_eq_of_descFactorial_eq {n m n' m' B : ℕ}
    (h : n.descFactorial m = n'.descFactorial m') (hmn : m ≤ n) (hm'n' : m' ≤ n') :
    ∏ i ∈ Finset.range m, roughPart B (n - i) =
      ∏ j ∈ Finset.range m', roughPart B (n' - j) := by
  rw [← roughPart_prod B fun i hi => by have := Finset.mem_range.mp hi; omega,
    ← roughPart_prod B fun j hj => by have := Finset.mem_range.mp hj; omega,
    ← Nat.descFactorial_eq_prod_range, ← Nat.descFactorial_eq_prod_range, h]
theorem coprime_array_of_descFactorial_eq {n m n' m' : ℕ}
    (h : n.descFactorial m = n'.descFactorial m')
    (hmm' : m ≤ m') (hmn : m ≤ n) (hm'n' : m' ≤ n') :
    let a : ℕ → ℕ → ℕ := fun i j => Nat.gcd (roughPart m' (n - i)) (roughPart m' (n' - j))
    (∀ i ∈ Finset.range m, ∏ j ∈ Finset.range m', a i j = roughPart m' (n - i)) ∧
    (∀ j ∈ Finset.range m', ∏ i ∈ Finset.range m, a i j = roughPart m' (n' - j)) ∧
    (∀ i₁ ∈ Finset.range m, ∀ j₁ ∈ Finset.range m',
      ∀ i₂ ∈ Finset.range m, ∀ j₂ ∈ Finset.range m',
      (i₁, j₁) ≠ (i₂, j₂) → (a i₁ j₁).Coprime (a i₂ j₂)) :=
  coprime_array_of_prod_eq (roughPart_prod_eq_of_descFactorial_eq (B := m') h hmn hm'n')
    (fun _ hi₁ _ hi₂ hne => roughPart_coprime_of_sub_lt hmm' hmn
      (Finset.mem_range.mp hi₁) (Finset.mem_range.mp hi₂) hne)
    (fun _ hj₁ _ hj₂ hne => roughPart_coprime_of_sub_lt le_rfl hm'n'
      (Finset.mem_range.mp hj₁) (Finset.mem_range.mp hj₂) hne)
theorem descFactorial_four_add_one_eq_sq {m : ℕ} (hm : 4 ≤ m) :
    m.descFactorial 4 + 1 = (m * (m - 3) + 1) ^ 2 := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 4 := ⟨m - 4, by omega⟩
  simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, mul_one, Nat.sub_zero,
    show k + 4 - 3 = k + 1 by omega, show k + 4 - 2 = k + 2 by omega,
    show k + 4 - 1 = k + 3 by omega]; ring
theorem descFactorial_two_eq_four_imp_le_three {n m : ℕ}
    (h : n.descFactorial 2 = m.descFactorial 4) : m ≤ 3 := by
  by_contra hm
  have hm4 : 4 ≤ m := by omega
  have hn2 : 2 ≤ n := Nat.descFactorial_pos.mp (h ▸ Nat.descFactorial_pos.mpr hm4)
  obtain ⟨j, rfl⟩ : ∃ j, n = j + 2 := ⟨n - 2, by omega⟩
  set q := m * (m - 3) + 1
  have heq : (j + 1) * (j + 2) + 1 = q ^ 2 := by
    rw [← descFactorial_four_add_one_eq_sq hm4, ← h]
    simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, mul_one, Nat.sub_zero,
      show j + 2 - 1 = j + 1 by omega]
  have hlt1 : j + 1 < q := by by_contra! hle; have := Nat.mul_le_mul hle hle; nlinarith
  have hlt2 : q < j + 2 := by by_contra! hle; have := Nat.mul_le_mul hle hle; nlinarith
  omega
theorem no_nontrivial_descFactorial_two_eq_four :
    ¬ ∃ n m : ℕ, 4 ≤ m ∧ n.descFactorial 2 = m.descFactorial 4 :=
  fun ⟨_, _, hm, h⟩ => by have := descFactorial_two_eq_four_imp_le_three h; omega
theorem not_mem_descSolSet_two_and_four {t n m : ℕ}
    (h2 : (n, 2) ∈ descSolSet t) (h4 : (m, 4) ∈ descSolSet t) : False := by
  have := descFactorial_two_eq_four_imp_le_three (h2.2.2.trans h4.2.2.symm); have := h4.2.1; omega
theorem choose_two_eq_four_has_solution : Nat.choose 21 2 = 210 ∧ Nat.choose 10 4 = 210 := by
  rw [Nat.choose_eq_descFactorial_div_factorial, Nat.choose_eq_descFactorial_div_factorial]; decide
end SingmastersConjecture
