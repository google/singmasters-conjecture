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

public import Mathlib

/-!
# Abstract Tate Canonical Height Quadratic Form

Proves `tate_canonical_height_quadratic_form`: given a naive height `h : A → ℝ` on an additive
abelian group satisfying bounded duplication and parallelogram defects, constructs the canonical
Tate height `ĥ` and proves its quadratic-form expansion on 4-generator linear combinations.
-/

@[expose] public section

namespace SingmastersConjecture

/-- Existence and quadratic-form expansion of the Tate canonical height on `A`. -/
theorem tate_canonical_height_quadratic_form {A : Type*} [AddCommGroup A]
    (h : A → ℝ) (Cp Cm CB : ℝ) (hCp : 0 ≤ Cp) (hCm : 0 ≤ Cm) (_hCB : 0 ≤ CB)
    (h0 : h 0 = 0)
    (hneg : ∀ x : A, h (-x) = h x)
    (hdup_up : ∀ x : A, h (x + x) ≤ 4 * h x + Cp)
    (hdup_lo : ∀ x : A, 4 * h x - h (x + x) ≤ Cm)
    (hbi : ∀ x y : A, h (x + y) + h (x - y) ≤ 2 * h x + 2 * h y + CB) :
    ∃ hhat : A → ℝ,
      (∀ x : A, h x - Cm / 3 ≤ hhat x ∧ hhat x ≤ h x + Cp / 3) ∧
      (∀ (x : A) (n : ℕ), hhat ((2 ^ n : ℕ) • x) = (4 : ℝ) ^ n * hhat x) ∧
      (∀ x : A, hhat (-x) = hhat x) ∧
      (hhat 0 = 0) ∧
      (∀ (P : Fin 4 → A) (m : Fin 4 → ℤ),
        hhat (m 0 • P 0 + m 1 • P 1 + m 2 • P 2 + m 3 • P 3) =
          ∑ i : Fin 4, ∑ j : Fin 4,
            (m i : ℝ) * (m j : ℝ) * ((hhat (P i + P j) - hhat (P i - P j)) / 4)) :=
by
  let a : A → ℕ → ℝ := fun x n => h ((2 ^ n : ℕ) • x) / (4 : ℝ) ^ n
  have ha_step : ∀ (x : A) (n : ℕ),
      -Cm / (4 : ℝ) ^ (n + 1) ≤ a x (n + 1) - a x n ∧
      a x (n + 1) - a x n ≤ Cp / (4 : ℝ) ^ (n + 1) := by
    intro x n
    set y : A := (2 ^ n : ℕ) • x
    have hy2 : (2 ^ (n + 1) : ℕ) • x = y + y := by
      rw [pow_succ', mul_nsmul, two_nsmul, smul_add]
    have h4p1 : (0 : ℝ) < (4 : ℝ) ^ (n + 1) := by positivity
    have hdiff : a x (n + 1) - a x n = (h (y + y) - 4 * h y) / (4 : ℝ) ^ (n + 1) := by
      simp only [a, hy2]
      rw [pow_succ]
      field_simp
      rfl
    have hup := hdup_up y
    have hlo := hdup_lo y
    rw [hdiff]
    exact ⟨div_le_div_of_nonneg_right (by linarith) h4p1.le,
           div_le_div_of_nonneg_right (by linarith) h4p1.le⟩
  have h_cauchy : ∀ x : A, CauchySeq (a x) := by
    intro x
    let C : ℝ := max Cp Cm
    have hC1 : Cp ≤ C := le_max_left Cp Cm
    have hC2 : Cm ≤ C := le_max_right Cp Cm
    apply cauchySeq_of_le_geometric (1 / 4 : ℝ) (C / 4) (by norm_num)
    intro n
    rw [Real.dist_eq, abs_sub_comm, abs_le]
    have hs := ha_step x n
    have h4p1 : (4 : ℝ) ^ (n + 1) = 4 * (4 : ℝ) ^ n := by rw [pow_succ']
    have hpow : (C / 4) * (1 / 4 : ℝ) ^ n = C / (4 : ℝ) ^ (n + 1) := by
      rw [one_div, inv_pow, h4p1]
      ring
    rw [hpow]
    constructor
    · calc -(C / (4 : ℝ) ^ (n + 1)) = -C / (4 : ℝ) ^ (n + 1) := by ring
        _ ≤ -Cm / (4 : ℝ) ^ (n + 1) := div_le_div_of_nonneg_right (by linarith) (by positivity)
        _ ≤ a x (n + 1) - a x n := hs.1
    · calc a x (n + 1) - a x n ≤ Cp / (4 : ℝ) ^ (n + 1) := hs.2
        _ ≤ C / (4 : ℝ) ^ (n + 1) := div_le_div_of_nonneg_right hC1 (by positivity)
  have h_ex : ∀ x : A, ∃ L : ℝ, Filter.Tendsto (a x) Filter.atTop (nhds L) :=
    fun x => cauchySeq_tendsto_of_complete (h_cauchy x)
  let hhat : A → ℝ := fun x => Classical.choose (h_ex x)
  have hh_tendsto : ∀ x : A, Filter.Tendsto (a x) Filter.atTop (nhds (hhat x)) :=
    fun x => Classical.choose_spec (h_ex x)
  have h_bound_N : ∀ (x : A) (N : ℕ),
      h x - Cm / 3 * (1 - 1 / (4 : ℝ) ^ N) ≤ a x N ∧
      a x N ≤ h x + Cp / 3 * (1 - 1 / (4 : ℝ) ^ N) := by
    intro x N
    induction N with
    | zero =>
      simp [a]
    | succ N ih =>
      have hs := ha_step x N
      have h4ne : (4 : ℝ) ^ N ≠ 0 := by positivity
      have hid_m : Cm / 3 * (1 - 1 / (4 : ℝ) ^ N) + Cm / (4 : ℝ) ^ (N + 1) =
          Cm / 3 * (1 - 1 / (4 : ℝ) ^ (N + 1)) := by
        rw [pow_succ]
        field_simp
        ring
      have hid_p : Cp / 3 * (1 - 1 / (4 : ℝ) ^ N) + Cp / (4 : ℝ) ^ (N + 1) =
          Cp / 3 * (1 - 1 / (4 : ℝ) ^ (N + 1)) := by
        rw [pow_succ]
        field_simp
        ring
      have hneg_div : -Cm / (4 : ℝ) ^ (N + 1) = -(Cm / (4 : ℝ) ^ (N + 1)) := by ring
      constructor <;> linarith
  have hh_diff : ∀ x : A, h x - Cm / 3 ≤ hhat x ∧ hhat x ≤ h x + Cp / 3 := by
    intro x
    have h_all : ∀ N : ℕ, h x - Cm / 3 ≤ a x N ∧ a x N ≤ h x + Cp / 3 := by
      intro N
      have hb := h_bound_N x N
      have hm_nn : 0 ≤ Cm / 3 * (1 / (4 : ℝ) ^ N) := by positivity
      have hp_nn : 0 ≤ Cp / 3 * (1 / (4 : ℝ) ^ N) := by positivity
      constructor <;> linarith
    exact ⟨ge_of_tendsto (hh_tendsto x) (Filter.Eventually.of_forall fun N => (h_all N).1),
           le_of_tendsto (hh_tendsto x) (Filter.Eventually.of_forall fun N => (h_all N).2)⟩
  have hh_zero : hhat 0 = 0 := by
    have ha0 : a 0 = fun _ => (0 : ℝ) := by
      funext n
      simp [a, h0]
    exact tendsto_nhds_unique (hh_tendsto 0) (ha0 ▸ tendsto_const_nhds)
  have hh_neg : ∀ x : A, hhat (-x) = hhat x := by
    intro x
    have haneg : a (-x) = a x := by
      funext n
      simp [a, smul_neg, hneg]
    exact tendsto_nhds_unique (hh_tendsto (-x)) (haneg ▸ hh_tendsto x)
  have hh_dup : ∀ x : A, hhat (x + x) = 4 * hhat x := by
    intro x
    have ha_dup : a (x + x) = fun n => 4 * a x (n + 1) := by
      funext n
      simp only [a]
      have hx2 : (2 ^ n : ℕ) • (x + x) = (2 ^ (n + 1) : ℕ) • x := by
        rw [← two_nsmul, ← mul_nsmul, pow_succ']
      rw [hx2, pow_succ]
      ring
    have ht : Filter.Tendsto (fun n => 4 * a x (n + 1)) Filter.atTop (nhds (4 * hhat x)) :=
      ((Filter.tendsto_add_atTop_iff_nat 1).mpr (hh_tendsto x)).const_mul 4
    exact tendsto_nhds_unique (hh_tendsto (x + x)) (ha_dup ▸ ht)
  have hh_pow2 : ∀ (x : A) (n : ℕ), hhat ((2 ^ n : ℕ) • x) = (4 : ℝ) ^ n * hhat x := by
    intro x n
    induction n with
    | zero =>
      simp
    | succ n ih =>
      rw [pow_succ', mul_nsmul, two_nsmul, smul_add, hh_dup, ih, pow_succ']
      ring
  have hh_para_le : ∀ x y : A, hhat (x + y) + hhat (x - y) ≤ 2 * hhat x + 2 * hhat y := by
    intro x y
    have h_n : ∀ n : ℕ,
        a (x + y) n + a (x - y) n ≤ 2 * a x n + 2 * a y n + CB * (1 / 4 : ℝ) ^ n := by
      intro n
      have hb := hbi ((2 ^ n : ℕ) • x) ((2 ^ n : ℕ) • y)
      rw [← smul_add, ← smul_sub] at hb
      have h4p : (0 : ℝ) < (4 : ℝ) ^ n := by positivity
      have heqL : a (x + y) n + a (x - y) n =
          (h ((2 ^ n : ℕ) • (x + y)) + h ((2 ^ n : ℕ) • (x - y))) / (4 : ℝ) ^ n := by
        simp only [a]
        ring
      have heqR : 2 * a x n + 2 * a y n + CB * (1 / 4 : ℝ) ^ n =
          (2 * h ((2 ^ n : ℕ) • x) + 2 * h ((2 ^ n : ℕ) • y) + CB) / (4 : ℝ) ^ n := by
        simp only [a, one_div, inv_pow]
        ring
      rw [heqL, heqR]
      exact div_le_div_of_nonneg_right hb h4p.le
    have htL : Filter.Tendsto (fun n => a (x + y) n + a (x - y) n) Filter.atTop
        (nhds (hhat (x + y) + hhat (x - y))) :=
      (hh_tendsto (x + y)).add (hh_tendsto (x - y))
    have htR0 : Filter.Tendsto (fun n => 2 * a x n + 2 * a y n + CB * (1 / 4 : ℝ) ^ n) Filter.atTop
        (nhds (2 * hhat x + 2 * hhat y + CB * 0)) :=
      (((hh_tendsto x).const_mul 2).add ((hh_tendsto y).const_mul 2)).add
        ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_mul CB)
    have htR : Filter.Tendsto (fun n => 2 * a x n + 2 * a y n + CB * (1 / 4 : ℝ) ^ n) Filter.atTop
        (nhds (2 * hhat x + 2 * hhat y)) := by
      simpa using htR0
    exact le_of_tendsto_of_tendsto htL htR (Filter.Eventually.of_forall h_n)
  have hh_para : ∀ x y : A, hhat (x + y) + hhat (x - y) = 2 * hhat x + 2 * hhat y := by
    intro x y
    have h1 := hh_para_le x y
    have h2 := hh_para_le (x + y) (x - y)
    have hxy1 : (x + y) + (x - y) = x + x := by abel
    have hxy2 : (x + y) - (x - y) = y + y := by abel
    rw [hxy1, hxy2, hh_dup x, hh_dup y] at h2
    linarith
  let B : A → A → ℝ := fun x y => (hhat (x + y) - hhat (x - y)) / 4
  have B_symm : ∀ x y : A, B x y = B y x := by
    intro x y
    simp only [B, add_comm x y]
    rw [show x - y = -(y - x) by abel, hh_neg]
  have B_diag : ∀ x : A, B x x = hhat x := by
    intro x
    simp only [B, sub_self, hh_zero, hh_dup]
    ring
  have B_zero_left : ∀ y : A, B 0 y = 0 := by
    intro y
    simp only [B, zero_add, zero_sub, hh_neg]
    ring
  have B_mid : ∀ x₁ x₂ y : A, B (x₁ + x₂) y + B (x₁ - x₂) y = 2 * B x₁ y := by
    intro x₁ x₂ y
    have hp1 := hh_para (x₁ + y) x₂
    have hp2 := hh_para (x₁ - y) x₂
    have ha1 : (x₁ + y) + x₂ = (x₁ + x₂) + y := by abel
    have ha2 : (x₁ + y) - x₂ = (x₁ - x₂) + y := by abel
    have ha3 : (x₁ - y) + x₂ = (x₁ + x₂) - y := by abel
    have ha4 : (x₁ - y) - x₂ = (x₁ - x₂) - y := by abel
    rw [ha1, ha2] at hp1
    rw [ha3, ha4] at hp2
    simp only [B]
    linarith
  have B_neg_left : ∀ x y : A, B (-x) y = -B x y := by
    intro x y
    have hm := B_mid 0 x y
    simp only [zero_add, zero_sub, B_zero_left] at hm
    linarith
  have B_add_left : ∀ x₁ x₂ y : A, B (x₁ + x₂) y = B x₁ y + B x₂ y := by
    intro x₁ x₂ y
    have hm1 := B_mid x₁ x₂ y
    have hm2 := B_mid x₂ x₁ y
    rw [add_comm x₂ x₁, show x₂ - x₁ = -(x₁ - x₂) by abel, B_neg_left] at hm2
    linarith
  have B_nsmul_left : ∀ (n : ℕ) (x y : A), B (n • x) y = (n : ℝ) * B x y := by
    intro n x y
    induction n with
    | zero =>
      simp [B_zero_left]
    | succ n ih =>
      rw [succ_nsmul, B_add_left, ih]
      push_cast
      ring
  have B_zsmul_left : ∀ (k : ℤ) (x y : A), B (k • x) y = (k : ℝ) * B x y := by
    intro k x y
    cases k with
    | ofNat n =>
      rw [Int.ofNat_eq_natCast, natCast_zsmul, B_nsmul_left]
      push_cast
      rfl
    | negSucc n =>
      rw [negSucc_zsmul, B_neg_left, B_nsmul_left]
      push_cast
      ring
  have B_add_right : ∀ x y₁ y₂ : A, B x (y₁ + y₂) = B x y₁ + B x y₂ := by
    intro x y₁ y₂
    rw [B_symm, B_add_left, B_symm y₁ x, B_symm y₂ x]
  have B_zsmul_right : ∀ (k : ℤ) (x y : A), B x (k • y) = (k : ℝ) * B x y := by
    intro k x y
    rw [B_symm, B_zsmul_left, B_symm y x]
  refine ⟨hhat, hh_diff, hh_pow2, hh_neg, hh_zero, ?_⟩
  intro P m
  change hhat (m 0 • P 0 + m 1 • P 1 + m 2 • P 2 + m 3 • P 3) =
    ∑ i : Fin 4, ∑ j : Fin 4, (m i : ℝ) * (m j : ℝ) * B (P i) (P j)
  rw [← B_diag]
  simp only [B_add_left, B_add_right, B_zsmul_left, B_zsmul_right, Fin.sum_univ_four]
  ring

end SingmastersConjecture
