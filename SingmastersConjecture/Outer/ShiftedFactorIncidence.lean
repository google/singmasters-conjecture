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
@[expose] public section
namespace SingmastersConjecture.Outer
open scoped BigOperators
open Polynomial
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
  | cons a s _ ih => rw [Finset.prod_cons, Finset.sum_cons, zpow_add₀ hx, ih]
private lemma nat_eq_iff_forall_prime_padicValNat {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    a = b ↔ ∀ p : ℕ, p.Prime → padicValNat p a = padicValNat p b := by
  refine ⟨fun h _ _ => h ▸ rfl, fun h => Nat.factorization_inj ha hb <| Finsupp.ext fun p => ?_⟩
  by_cases hp : p.Prime
  · rw [Nat.factorization_def a hp, Nat.factorization_def b hp]; exact h p hp
  · rw [Nat.factorization_eq_zero_of_not_prime a hp, Nat.factorization_eq_zero_of_not_prime b hp]
private lemma fintype_zpow_eq_one_iff {ι : Type*} [Fintype ι] (x : ι → ℕ)
    (hx : ∀ k, 1 ≤ x k) (w : ι → ℤ) :
    (∀ p : ℕ, p.Prime → ∑ k : ι, w k * (padicValNat p (x k) : ℤ) = 0) ↔
      ∏ k : ι, ((x k : ℕ) : ℚ) ^ w k = 1 := by
  set A : ℕ := ∏ k : ι, x k ^ (w k).toNat; set B : ℕ := ∏ k : ι, x k ^ (-w k).toNat
  have hx_ne : ∀ k, x k ≠ 0 := fun k => by have := hx k; omega
  have hA_ne : A ≠ 0 := Finset.prod_ne_zero_iff.mpr fun k _ => pow_ne_zero _ (hx_ne k)
  have hB_ne : B ≠ 0 := Finset.prod_ne_zero_iff.mpr fun k _ => pow_ne_zero _ (hx_ne k)
  have hprod_eq : (∏ k : ι, ((x k : ℕ) : ℚ) ^ w k) = (A : ℚ) / (B : ℚ) := by
    have hterm : ∀ k : ι, ((x k : ℕ) : ℚ) ^ w k =
        (((x k ^ (w k).toNat : ℕ) : ℚ)) / (((x k ^ (-w k).toNat : ℕ) : ℚ)) := fun k => by
      have hq : ((x k : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (hx_ne k)
      conv_lhs => rw [show w k = ((w k).toNat : ℤ) - ((-w k).toNat : ℤ) by omega]
      rw [zpow_sub₀ hq, zpow_natCast, zpow_natCast, Nat.cast_pow, Nat.cast_pow]
    simp_rw [hterm]; rw [Finset.prod_div_distrib]; simp only [A, B, Nat.cast_prod]
  rw [hprod_eq, div_eq_one_iff_eq (Nat.cast_ne_zero.mpr hB_ne), Nat.cast_inj,
    nat_eq_iff_forall_prime_padicValNat hA_ne hB_ne]
  refine forall_congr' fun p => imp_congr_right fun hp => ?_
  have : Fact p.Prime := ⟨hp⟩
  have hval : ∀ e : ι → ℕ, padicValNat p (∏ k : ι, x k ^ e k) =
      ∑ k : ι, e k * padicValNat p (x k) := fun e => by
    rw [padicValNat_prod Finset.univ _ p fun k _ => pow_ne_zero _ (hx_ne k)]
    exact Finset.sum_congr rfl fun k _ => padicValNat.pow _ _
  rw [hval (fun k => (w k).toNat), hval (fun k => (-w k).toNat)]
  have hdiff : ∑ k : ι, w k * (padicValNat p (x k) : ℤ) =
      ((∑ k : ι, (w k).toNat * padicValNat p (x k) : ℕ) : ℤ) -
        ((∑ k : ι, (-w k).toNat * padicValNat p (x k) : ℕ) : ℤ) := by
    push_cast; rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ => by
      rw [← sub_mul, show ((w k).toNat : ℤ) - ((-w k).toNat : ℤ) = w k by omega]
  rw [hdiff, sub_eq_zero, Nat.cast_inj]
theorem shifted_factor_zpow_eq_one_iff {r : ℕ} (ns ms : Fin r → ℕ)
    (hmn : ∀ i, ms i < ns i) (c : (i : Fin r) → Fin (ms i) → ℤ) :
    (∀ p : ℕ, p.Prime →
      ∑ i : Fin r, ∑ j : Fin (ms i), c i j * (padicValNat p (ns i - j.1) : ℤ) = 0) ↔
      ∏ i : Fin r, ∏ j : Fin (ms i), ((ns i - j.1 : ℕ) : ℚ) ^ c i j = 1 := by
  simpa only [Fintype.sum_sigma, Fintype.prod_sigma] using
    fintype_zpow_eq_one_iff (ι := Σ i : Fin r, Fin (ms i)) (fun s => ns s.1 - s.2.1)
      (fun s => by have := s.2.isLt; have := hmn s.1; omega) (fun s => c s.1 s.2)
theorem prod_shifted_factor_real_eq_prod_one_sub_div {r : ℕ} (ns ms : Fin r → ℕ)
    (hmn : ∀ i, ms i < ns i) (c : (i : Fin r) → Fin (ms i) → ℤ)
    (hbal : ∀ i, ∑ j : Fin (ms i), c i j = 0) :
    (∏ i : Fin r, ∏ j : Fin (ms i), ((ns i - j.1 : ℕ) : ℝ) ^ c i j) =
      ∏ i : Fin r, ∏ j : Fin (ms i), (1 - (j.1 : ℝ) / (ns i : ℝ)) ^ c i j := by
  refine Finset.prod_congr rfl fun i _ => ?_
  have hni_ne : (ns i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (lt_of_le_of_lt (Nat.zero_le _) (hmn i)).ne'
  have hfac : ∀ j : Fin (ms i), ((ns i - j.1 : ℕ) : ℝ) ^ c i j =
      (ns i : ℝ) ^ c i j * (1 - (j.1 : ℝ) / (ns i : ℝ)) ^ c i j := fun j => by
    have hsplit : ((ns i - j.1 : ℕ) : ℝ) = (ns i : ℝ) * (1 - (j.1 : ℝ) / (ns i : ℝ)) := by
      rw [Nat.cast_sub (lt_trans j.isLt (hmn i)).le]; field_simp [hni_ne]
    rw [hsplit, mul_zpow]
  simp_rw [hfac]
  rw [Finset.prod_mul_distrib, prod_const_zpow Finset.univ (ns i : ℝ) hni_ne (c i), hbal i,
    zpow_zero, one_mul]
theorem shifted_factor_one_sub_div_zpow_eq_one_iff {r : ℕ} (ns ms : Fin r → ℕ)
    (hmn : ∀ i, ms i < ns i) (c : (i : Fin r) → Fin (ms i) → ℤ)
    (hbal : ∀ i, ∑ j : Fin (ms i), c i j = 0) :
    (∀ p : ℕ, p.Prime →
      ∑ i : Fin r, ∑ j : Fin (ms i), c i j * (padicValNat p (ns i - j.1) : ℤ) = 0) ↔
      ∏ i : Fin r, ∏ j : Fin (ms i), (1 - (j.1 : ℝ) / (ns i : ℝ)) ^ c i j = 1 := by
  rw [shifted_factor_zpow_eq_one_iff ns ms hmn c,
    ← prod_shifted_factor_real_eq_prod_one_sub_div ns ms hmn c hbal]
  set Pq : ℚ := ∏ i : Fin r, ∏ j : Fin (ms i), ((ns i - j.1 : ℕ) : ℚ) ^ c i j
  have hcast : (Pq : ℝ) = ∏ i : Fin r, ∏ j : Fin (ms i), ((ns i - j.1 : ℕ) : ℝ) ^ c i j := by
    simp [Pq]
  rw [← hcast]
  exact ⟨fun h => by rw [h, Rat.cast_one],
    fun h => Rat.cast_injective (α := ℝ) (h.trans (Rat.cast_one (α := ℝ)).symm)⟩
theorem balanced_disjoint_from_block_constant {r : ℕ} (ms : Fin r → ℕ)
    (hm1 : ∀ i, 1 ≤ ms i) (c : (i : Fin r) → Fin (ms i) → ℤ) (d : Fin r → ℤ)
    (hconst : ∀ i j, c i j = d i) (hbal : ∀ i, ∑ j : Fin (ms i), c i j = 0) :
    (∀ i, d i = 0) ∧ (∀ i j, c i j = 0) := by
  have hd : ∀ i, d i = 0 := fun i => by
    have hsum := hbal i; simp_rw [hconst i] at hsum
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_eq_zero] at hsum
    exact hsum.resolve_left (by have := hm1 i; omega)
  exact ⟨hd, fun i j => by rw [hconst i j, hd i]⟩
def witness24310Ns : Fin 2 → ℕ := ![221, 17]
def witness24310Ms : Fin 2 → ℕ := ![2, 8]
def witness24310Weights : (i : Fin 2) → Fin (witness24310Ms i) → ℤ
  | ⟨0, _⟩ => ![1, -1]
  | ⟨1, _⟩ => ![-1, 1, 1, 0, -1, -1, 1, 0]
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
  have hmn : ∀ i, witness24310Ms i < witness24310Ns i := fun i => by fin_cases i <;> decide
  have hprod : ∏ i : Fin 2, ∏ j : Fin (witness24310Ms i),
      ((witness24310Ns i - j.1 : ℕ) : ℚ) ^ witness24310Weights i j = 1 := by
    rw [Fin.prod_univ_two]
    change (∏ j : Fin 2, ((221 - j.1 : ℕ) : ℚ) ^ (![1, -1] j)) *
        (∏ j : Fin 8, ((17 - j.1 : ℕ) : ℚ) ^ (![-1, 1, 1, 0, -1, -1, 1, 0] j)) = 1
    rw [Fin.prod_univ_two, Fin.prod_univ_eight]; simp only [Fin.isValue, Matrix.cons_val]; norm_num
  refine ⟨by norm_num [Nat.choose_two_right], by decide, fun i => by fin_cases i <;> decide,
    fun i j => by fin_cases i <;> fin_cases j <;> decide, rfl, fun i => ?_, by norm_num, hprod,
    (shifted_factor_zpow_eq_one_iff witness24310Ns witness24310Ms hmn witness24310Weights).mpr
      hprod⟩
  fin_cases i
  · change ∑ j : Fin 2, (![1, -1] : Fin 2 → ℤ) j = 0
    rw [Fin.sum_univ_two]; simp only [Fin.isValue, Matrix.cons_val]; norm_num
  · change ∑ j : Fin 8, (![-1, 1, 1, 0, -1, -1, 1, 0] : Fin 8 → ℤ) j = 0
    rw [Fin.sum_univ_eight]; simp only [Fin.isValue, Matrix.cons_val]; norm_num
end MultiplicativeKernel
def isSmoothNat (M x : ℕ) : Prop := ∀ p : ℕ, p.Prime → p ∣ x → p ≤ M
theorem isSmoothNat_iff (M x : ℕ) : isSmoothNat M x ↔ x ≠ 0 ∧ ∀ p ∈ x.primeFactors, p ≤ M := by
  refine ⟨fun h => ?_, fun ⟨hx, h⟩ p hp hdvd => h p (Nat.mem_primeFactors.mpr ⟨hp, hdvd, hx⟩)⟩
  have hx : x ≠ 0 := by
    rintro rfl; obtain ⟨p, hMp, hp⟩ := Nat.exists_infinite_primes (M + 1)
    have := h p hp (dvd_zero p); omega
  exact ⟨hx, fun p hp => let ⟨hp', hdvd, _⟩ := Nat.mem_primeFactors.mp hp; h p hp' hdvd⟩
instance instDecidableIsSmoothNat (M x : ℕ) : Decidable (isSmoothNat M x) :=
  decidable_of_iff' (x ≠ 0 ∧ ∀ p ∈ x.primeFactors, p ≤ M) (isSmoothNat_iff M x)
section SmoothFactorCap
private lemma prod_range_sub_eq_factorial (k : ℕ) :
    (∏ j ∈ Finset.range k, (k - j)) = k.factorial := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ']
    simp only [Nat.succ_sub_succ_eq_sub, Nat.sub_zero, ih, Nat.factorial_succ, mul_comm]
private lemma prod_erase_dist_eq_mul_factorial {m j₀ : ℕ} (hj₀ : j₀ < m) :
    (∏ j ∈ (Finset.range m).erase j₀, Nat.dist j j₀) =
      j₀.factorial * (m - 1 - j₀).factorial := by
  induction m with
  | zero => omega
  | succ m ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj₀ with hlt | rfl
    · have herase : (Finset.range (m + 1)).erase j₀ = insert m ((Finset.range m).erase j₀) := by
        ext x; simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_insert]; omega
      rw [herase, Finset.prod_insert (by simp [Finset.mem_erase]), ih hlt, Nat.dist_comm,
        Nat.dist_eq_sub_of_le hlt.le, show m + 1 - 1 - j₀ = (m - 1 - j₀) + 1 by omega,
        show m - j₀ = (m - 1 - j₀) + 1 by omega, Nat.factorial_succ]
      ring
    · have herase : (Finset.range ( j₀ + 1)).erase j₀ = Finset.range j₀ := by
        ext x; simp only [Finset.mem_erase, Finset.mem_range]; omega
      rw [herase, Finset.prod_congr rfl fun j hj =>
          Nat.dist_eq_sub_of_le (Finset.mem_range.mp hj).le,
        prod_range_sub_eq_factorial, Nat.add_sub_cancel, Nat.sub_self, Nat.factorial_zero, mul_one]
private lemma mul_factorial_dvd_factorial {m j₀ : ℕ} (hj₀ : j₀ < m) :
    j₀.factorial * (m - 1 - j₀).factorial ∣ (m - 1).factorial :=
  ⟨(m - 1).choose j₀, by
    linear_combination -Nat.choose_mul_factorial_mul_factorial (k := j₀) (n := m - 1) (by omega)⟩
private lemma padicValNat_sub_le_dist {n m p j j₀ : ℕ} (hp : p.Prime) (hmn : m < n)
    (hj : j < m) (hj₀ : j₀ < m) (hne : j ≠ j₀)
    (hmax : padicValNat p (n - j) ≤ padicValNat p (n - j₀)) :
    padicValNat p (n - j) ≤ padicValNat p (Nat.dist j j₀) := by
  have : Fact p.Prime := ⟨hp⟩; set k := padicValNat p (n - j)
  have hdvd1 : p ^ k ∣ n - j := pow_padicValNat_dvd
  have hdvd2 : p ^ k ∣ n - j₀ := dvd_trans (pow_dvd_pow p hmax) pow_padicValNat_dvd
  refine (padicValNat_dvd_iff_le (Nat.dist_pos_of_ne hne).ne').mp ?_
  rcases le_total j j₀ with hle | hle
  · rw [Nat.dist_eq_sub_of_le hle, show j₀ - j = (n - j) - (n - j₀) by omega]
    exact Nat.dvd_sub hdvd1 hdvd2
  · rw [Nat.dist_comm, Nat.dist_eq_sub_of_le hle, show j - j₀ = (n - j₀) - (n - j) by omega]
    exact Nat.dvd_sub hdvd2 hdvd1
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
  · exact ⟨∅, Finset.empty_subset S, by simp [hS0], by simp,
      by simp [Nat.one_le_iff_ne_zero, Nat.factorial_ne_zero]⟩
  set P := (Finset.Iic M).filter Nat.Prime
  have hex : ∀ p : ℕ, ∃ j₀ ∈ S, ∀ j ∈ S, padicValNat p (n - j) ≤ padicValNat p (n - j₀) :=
    fun p => Finset.exists_max_image S (fun j => padicValNat p (n - j)) hSne
  let jMax : ℕ → ℕ := fun p => Classical.choose (hex p)
  have hjMax_mem : ∀ p, jMax p ∈ S := fun p => (Classical.choose_spec (hex p)).1
  have hjMax_le : ∀ p, ∀ j ∈ S, padicValNat p (n - j) ≤ padicValNat p (n - jMax p) :=
    fun p => (Classical.choose_spec (hex p)).2
  set R := P.image jMax; set U := S \ R; have hUS : U ⊆ S := Finset.sdiff_subset
  have hcard : S.card ≤ P.card + U.card := by
    refine (Finset.card_le_card (t := R ∪ U) fun j hj => ?_).trans
      ((Finset.card_union_le R U).trans (Nat.add_le_add_right Finset.card_image_le U.card))
    exact if hjR : j ∈ R then Finset.mem_union_left U hjR
      else Finset.mem_union_right R (Finset.mem_sdiff.mpr ⟨hj, hjR⟩)
  have hfac_ne : ∀ j ∈ U, n - j ≠ 0 := fun j hj => by
    have := Finset.mem_range.mp (Finset.mem_filter.mp (hUS hj)).1; omega
  have hdvd : (∏ j ∈ U, (n - j)) ∣ (m - 1).factorial := by
    rw [← Nat.factorization_le_iff_dvd (Finset.prod_ne_zero_iff.mpr hfac_ne)
      (Nat.factorial_ne_zero _)]
    intro p
    by_cases hp : p.Prime
    · have : Fact p.Prime := ⟨hp⟩
      rw [Nat.factorization_def _ hp, Nat.factorization_def _ hp,
        padicValNat_prod U (fun j => n - j) p hfac_ne]
      by_cases hpM : p ≤ M
      · have hpP : p ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_Iic.mpr hpM, hp⟩
        have hj₀_lt : jMax p < m := Finset.mem_range.mp (Finset.mem_filter.mp (hjMax_mem p)).1
        have hU_erase : U ⊆ (Finset.range m).erase (jMax p) := fun j hj =>
          Finset.mem_erase.mpr ⟨fun heq => (Finset.mem_sdiff.mp (heq ▸ hj)).2
            (Finset.mem_image.mpr ⟨p, hpP, rfl⟩), (Finset.mem_filter.mp (hUS hj)).1⟩
        have hle1 : (∑ j ∈ U, padicValNat p (n - j)) ≤
            ∑ j ∈ (Finset.range m).erase (jMax p), padicValNat p (Nat.dist j (jMax p)) :=
          (Finset.sum_le_sum fun j hj => padicValNat_sub_le_dist hp hmn
            (Finset.mem_range.mp (Finset.mem_filter.mp (hUS hj)).1) hj₀_lt
            (Finset.mem_erase.mp (hU_erase hj)).1 (hjMax_le p j (hUS hj))).trans
            (Finset.sum_le_sum_of_subset hU_erase)
        have hsum_eq : (∑ j ∈ (Finset.range m).erase (jMax p),
            padicValNat p (Nat.dist j (jMax p))) =
              padicValNat p ((jMax p).factorial * (m - 1 - jMax p).factorial) := by
          rw [← padicValNat_prod _ _ p
            (fun j hj => (Nat.dist_pos_of_ne (Finset.mem_erase.mp hj).1).ne'),
            prod_erase_dist_eq_mul_factorial hj₀_lt]
        have hle3 : padicValNat p ((jMax p).factorial * (m - 1 - jMax p).factorial) ≤
            padicValNat p (m - 1).factorial := by
          rw [← Nat.factorization_def _ hp, ← Nat.factorization_def _ hp]
          exact (Nat.factorization_le_iff_dvd
            (mul_ne_zero (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _))
            (Nat.factorial_ne_zero _)).mpr (mul_factorial_dvd_factorial hj₀_lt) p
        exact hle1.trans (hsum_eq.le.trans hle3)
      · rw [Finset.sum_eq_zero fun j hj => padicValNat.eq_zero_of_not_dvd fun hd =>
          hpM ((Finset.mem_filter.mp (hUS hj)).2 p hp hd)]
        exact Nat.zero_le _
    · rw [Nat.factorization_eq_zero_of_not_prime _ hp]; exact Nat.zero_le _
  refine ⟨U, hUS, hcard, hdvd, ?_⟩
  calc (n - m + 1) ^ U.card = ∏ _j ∈ U, (n - m + 1) := (Finset.prod_const _).symm
    _ ≤ ∏ j ∈ U, (n - j) := Finset.prod_le_prod' fun j hj => by
        have := Finset.mem_range.mp (Finset.mem_filter.mp (hUS hj)).1; omega
    _ ≤ (m - 1).factorial := Nat.le_of_dvd (Nat.factorial_pos _) hdvd
theorem erdos_smooth_factors_in_block_le (M n m : ℕ) (hm : 2 ≤ m) (h2m : 2 * m ≤ n) :
    let S := (Finset.range m).filter (fun j => isSmoothNat M (n - j))
    (S.card : ℝ) ≤ (((Finset.Iic M).filter Nat.Prime).card : ℝ) +
      (m : ℝ) * Real.log (m : ℝ) / Real.log ((n - m : ℕ) : ℝ) := by
  dsimp only
  obtain ⟨U, _, hcard, _, hpow⟩ := erdos_smooth_factors_subset_dvd_factorial M n m (by omega)
  have hpow_nm : (n - m) ^ U.card ≤ m ^ m :=
    ((Nat.pow_le_pow_left (by omega) U.card).trans hpow).trans
      ((Nat.factorial_le_pow (m - 1)).trans
        ((Nat.pow_le_pow_left (by omega) (m - 1)).trans
          (Nat.pow_le_pow_right (by omega) (by omega))))
  have hnm_gt : (1 : ℝ) < ((n - m : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 < n - m)
  have hlog_pos : 0 < Real.log ((n - m : ℕ) : ℝ) := Real.log_pos hnm_gt
  have hlog_le := Real.log_le_log (pow_pos (by linarith) U.card)
    (by exact_mod_cast hpow_nm : (((n - m : ℕ) : ℝ) ^ U.card) ≤ (m : ℝ) ^ m)
  rw [Real.log_pow, Real.log_pow] at hlog_le
  have hU_le := (le_div_iff₀ hlog_pos).mpr hlog_le
  have hcard_real : (((Finset.range m).filter (fun j => isSmoothNat M (n - j))).card : ℝ) ≤
      (((Finset.Iic M).filter Nat.Prime).card : ℝ) + (U.card : ℝ) := by exact_mod_cast hcard
  linarith
end SmoothFactorCap
section LeadingFormIrreducibility
theorem coprime_leading_form_irreducible {K : Type*} [Field K] {m k : ℕ}
    (hm : 1 ≤ m) (hk : 1 ≤ k) (hmk : Nat.Coprime m k) {A : K} (hA : A ≠ 0) :
    Irreducible (Polynomial.C (Polynomial.C A * Polynomial.X ^ m) - Polynomial.X ^ k :
      Polynomial (Polynomial K)) := by
  have hirr := sepDiff_irreducible_of_coprime
    (A := (Polynomial.X : K[X]) ^ k) (B := Polynomial.C A * (Polynomial.X : K[X]) ^ m)
    (by rwa [Polynomial.natDegree_X_pow]) (by rwa [Polynomial.natDegree_C_mul_X_pow m A hA])
    (by rw [Polynomial.natDegree_X_pow, Polynomial.natDegree_C_mul_X_pow m A hA]; exact hmk.symm)
  simp only [Polynomial.map_pow, Polynomial.map_X] at hirr
  exact Associated.irreducible ⟨-1, by simp [sub_eq_add_neg, add_comm]⟩ hirr
theorem coprime_leading_form_mv_irreducible {K : Type*} [Field K] {m k : ℕ}
    (hm : 1 ≤ m) (hk : 1 ≤ k) (hmk : Nat.Coprime m k) {A : K} (hA : A ≠ 0) :
    Irreducible (MvPolynomial.C A * MvPolynomial.X 0 ^ m - MvPolynomial.X 1 ^ k :
      MvPolynomial (Fin 2) K) := by
  simpa [sepDiffMv] using sepDiffMv_irreducible_of_coprime
    (A := Polynomial.C A * (Polynomial.X : K[X]) ^ m) (B := (Polynomial.X : K[X]) ^ k)
    (by rwa [Polynomial.natDegree_C_mul_X_pow m A hA]) (by rwa [Polynomial.natDegree_X_pow])
    (by rw [Polynomial.natDegree_C_mul_X_pow m A hA, Polynomial.natDegree_X_pow]; exact hmk)
theorem adjacent_column_leading_form_irreducible_rat {m : ℕ} (hm : 1 ≤ m) :
    Irreducible (Polynomial.C (Polynomial.C ((m + 1 : ℚ)) * Polynomial.X ^ m) -
      Polynomial.X ^ (m + 1) : Polynomial (Polynomial ℚ)) :=
  coprime_leading_form_irreducible hm (by omega)
    (Nat.coprime_self_add_right.mpr (Nat.coprime_one_right m))
    (by exact_mod_cast (by omega : m + 1 ≠ 0))
theorem coprime_shift_leading_form_irreducible_rat {m δ : ℕ}
    (hm : 1 ≤ m) (hδ : 1 ≤ δ) (hmδ : Nat.Coprime m δ) :
    Irreducible (Polynomial.C (Polynomial.C (((m + δ).descFactorial δ : ℕ) : ℚ) *
      Polynomial.X ^ m) - Polynomial.X ^ (m + δ) : Polynomial (Polynomial ℚ)) :=
  coprime_leading_form_irreducible hm (by omega) (Nat.coprime_self_add_right.mpr hmδ)
    (Nat.cast_ne_zero.mpr (Nat.descFactorial_pos.mpr (by omega)).ne')
end LeadingFormIrreducibility
end SingmastersConjecture.Outer
