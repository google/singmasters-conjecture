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
  have ha_step : ∀ (x : A) (n : ℕ), -Cm / (4 : ℝ) ^ (n + 1) ≤ a x (n + 1) - a x n ∧
      a x (n + 1) - a x n ≤ Cp / (4 : ℝ) ^ (n + 1) := fun x n => by
    set y := (2 ^ n : ℕ) • x
    have hy2 : (2 ^ (n + 1) : ℕ) • x = y + y := by rw [pow_succ', mul_nsmul, two_nsmul, smul_add]
    have h4p : (0 : ℝ) < (4 : ℝ) ^ (n + 1) := by positivity
    have hd : a x (n + 1) - a x n = (h (y + y) - 4 * h y) / (4 : ℝ) ^ (n + 1) := by
      simp only [a, hy2]; rw [pow_succ]; field_simp; rfl
    rw [hd]; exact ⟨div_le_div_of_nonneg_right (by linarith [hdup_lo y]) h4p.le,
      div_le_div_of_nonneg_right (by linarith [hdup_up y]) h4p.le⟩
  have h_cauchy : ∀ x : A, CauchySeq (a x) := fun x =>
    cauchySeq_of_le_geometric (1 / 4 : ℝ) (max Cp Cm / 4) (by norm_num) fun n => by
      rw [Real.dist_eq, abs_sub_comm, abs_le]; have hs := ha_step x n
      have hp : (max Cp Cm / 4) * (1 / 4 : ℝ) ^ n = max Cp Cm / (4 : ℝ) ^ (n + 1) := by
        rw [one_div, inv_pow, pow_succ']; ring
      have hn : -(max Cp Cm / (4 : ℝ) ^ (n + 1)) = -(max Cp Cm) / (4 : ℝ) ^ (n + 1) := by ring
      rw [hp]; exact ⟨hn ▸ (div_le_div_of_nonneg_right (by linarith [le_max_right Cp Cm])
          (by positivity)).trans hs.1,
        hs.2.trans (div_le_div_of_nonneg_right (le_max_left Cp Cm) (by positivity))⟩
  let hhat : A → ℝ := fun x => Classical.choose (cauchySeq_tendsto_of_complete (h_cauchy x))
  have hh_tendsto : ∀ x, Filter.Tendsto (a x) Filter.atTop (nhds (hhat x)) :=
    fun x => Classical.choose_spec (cauchySeq_tendsto_of_complete (h_cauchy x))
  have h_bound_N : ∀ (x : A) (N : ℕ), h x - Cm / 3 * (1 - 1 / (4 : ℝ) ^ N) ≤ a x N ∧
      a x N ≤ h x + Cp / 3 * (1 - 1 / (4 : ℝ) ^ N) := fun x N => by
    induction N with
    | zero => simp [a]
    | succ N ih =>
      have hs := ha_step x N; have h4ne : (4 : ℝ) ^ N ≠ 0 := by positivity
      have hid : ∀ c : ℝ, c / 3 * (1 - 1 / (4 : ℝ) ^ N) + c / (4 : ℝ) ^ (N + 1) =
          c / 3 * (1 - 1 / (4 : ℝ) ^ (N + 1)) := fun c => by rw [pow_succ]; field_simp; ring
      have := hid Cm; have := hid Cp
      have hneg_div : -Cm / (4 : ℝ) ^ (N + 1) = -(Cm / (4 : ℝ) ^ (N + 1)) := by ring
      constructor <;> linarith
  have hh_diff : ∀ x : A, h x - Cm / 3 ≤ hhat x ∧ hhat x ≤ h x + Cp / 3 := fun x =>
    have h_all : ∀ N : ℕ, h x - Cm / 3 ≤ a x N ∧ a x N ≤ h x + Cp / 3 := fun N => by
      have hb := h_bound_N x N
      have : 0 ≤ Cm / 3 * (1 / (4 : ℝ) ^ N) := by positivity
      have : 0 ≤ Cp / 3 * (1 / (4 : ℝ) ^ N) := by positivity
      constructor <;> linarith
    ⟨ge_of_tendsto (hh_tendsto x) (Filter.Eventually.of_forall fun N => (h_all N).1),
     le_of_tendsto (hh_tendsto x) (Filter.Eventually.of_forall fun N => (h_all N).2)⟩
  have hh_zero : hhat 0 = 0 := tendsto_nhds_unique (hh_tendsto 0)
    ((show a 0 = fun _ => (0 : ℝ) from funext fun _ => by simp [a, h0]) ▸ tendsto_const_nhds)
  have hh_neg : ∀ x : A, hhat (-x) = hhat x := fun x => tendsto_nhds_unique (hh_tendsto (-x))
    ((show a (-x) = a x from funext fun _ => by simp [a, smul_neg, hneg]) ▸ hh_tendsto x)
  have hh_dup : ∀ x : A, hhat (x + x) = 4 * hhat x := fun x => by
    have ha_dup : a (x + x) = fun n => 4 * a x (n + 1) := funext fun n => by
      simp only [a, show (2 ^ n : ℕ) • (x + x) = (2 ^ (n + 1) : ℕ) • x by
        rw [← two_nsmul, ← mul_nsmul, pow_succ'], pow_succ]; ring
    exact tendsto_nhds_unique (hh_tendsto (x + x))
      (ha_dup ▸ ((Filter.tendsto_add_atTop_iff_nat 1).mpr (hh_tendsto x)).const_mul 4)
  have hh_pow2 : ∀ (x : A) (n : ℕ), hhat ((2 ^ n : ℕ) • x) = (4 : ℝ) ^ n * hhat x := fun x n => by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', mul_nsmul, two_nsmul, smul_add, hh_dup, ih, pow_succ']; ring
  have hh_para_le : ∀ x y : A,
      hhat (x + y) + hhat (x - y) ≤ 2 * hhat x + 2 * hhat y := fun x y => by
    have h_n : ∀ n : ℕ, a (x + y) n + a (x - y) n ≤ 2 * a x n + 2 * a y n + CB * (1 / 4 : ℝ) ^ n :=
      fun n => by
        have hb := hbi ((2 ^ n : ℕ) • x) ((2 ^ n : ℕ) • y); rw [← smul_add, ← smul_sub] at hb
        rw [show a (x + y) n + a (x - y) n = (h ((2 ^ n : ℕ) • (x + y)) +
            h ((2 ^ n : ℕ) • (x - y))) / (4 : ℝ) ^ n by simp only [a]; ring,
          show 2 * a x n + 2 * a y n + CB * (1 / 4 : ℝ) ^ n = (2 * h ((2 ^ n : ℕ) • x) +
            2 * h ((2 ^ n : ℕ) • y) + CB) / (4 : ℝ) ^ n by simp only [a, one_div, inv_pow]; ring]
        exact div_le_div_of_nonneg_right hb (by positivity)
    have ht0 := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num)
    have ht1 := ((hh_tendsto x).const_mul 2).add ((hh_tendsto y).const_mul 2)
    have htR : Filter.Tendsto (fun n => 2 * a x n + 2 * a y n + CB * (1 / 4 : ℝ) ^ n) Filter.atTop
        (nhds (2 * hhat x + 2 * hhat y)) := by simpa using ht1.add (ht0.const_mul CB)
    exact le_of_tendsto_of_tendsto ((hh_tendsto (x + y)).add (hh_tendsto (x - y))) htR
      (Filter.Eventually.of_forall h_n)
  have hh_para : ∀ x y : A, hhat (x + y) + hhat (x - y) = 2 * hhat x + 2 * hhat y := fun x y => by
    have h1 := hh_para_le x y; have h2 := hh_para_le (x + y) (x - y)
    rw [show (x + y) + (x - y) = x + x by abel, show (x + y) - (x - y) = y + y by abel,
      hh_dup x, hh_dup y] at h2; linarith
  let B : A → A → ℝ := fun x y => (hhat (x + y) - hhat (x - y)) / 4
  have B_symm : ∀ x y : A, B x y = B y x := fun x y => by
    simp only [B, add_comm x y]; rw [show x - y = -(y - x) by abel, hh_neg]
  have B_diag : ∀ x : A, B x x = hhat x := fun x => by
    simp only [B, sub_self, hh_zero, hh_dup]; ring
  have B_zero : ∀ y : A, B 0 y = 0 := fun y => by simp only [B, zero_add, zero_sub, hh_neg]; ring
  have B_mid : ∀ x₁ x₂ y : A, B (x₁ + x₂) y + B (x₁ - x₂) y = 2 * B x₁ y := fun x₁ x₂ y => by
    have hp1 := hh_para (x₁ + y) x₂; have hp2 := hh_para (x₁ - y) x₂
    rw [show (x₁ + y) + x₂ = (x₁ + x₂) + y by abel,
      show (x₁ + y) - x₂ = (x₁ - x₂) + y by abel] at hp1
    rw [show (x₁ - y) + x₂ = (x₁ + x₂) - y by abel,
      show (x₁ - y) - x₂ = (x₁ - x₂) - y by abel] at hp2
    simp only [B]; linarith
  have B_neg_l : ∀ x y : A, B (-x) y = -B x y := fun x y => by
    have hm := B_mid 0 x y; simp only [zero_add, zero_sub, B_zero] at hm; linarith
  have B_add_l : ∀ x₁ x₂ y : A, B (x₁ + x₂) y = B x₁ y + B x₂ y := fun x₁ x₂ y => by
    have hm1 := B_mid x₁ x₂ y; have hm2 := B_mid x₂ x₁ y
    rw [add_comm x₂ x₁, show x₂ - x₁ = -(x₁ - x₂) by abel, B_neg_l] at hm2; linarith
  have B_nsmul_l : ∀ (n : ℕ) (x y : A), B (n • x) y = (n : ℝ) * B x y := fun n x y => by
    induction n with
    | zero => simp [B_zero]
    | succ n ih => rw [succ_nsmul, B_add_l, ih]; push_cast; ring
  have B_zsmul_l : ∀ (k : ℤ) (x y : A), B (k • x) y = (k : ℝ) * B x y := fun k x y => by
    cases k with
    | ofNat n => rw [Int.ofNat_eq_natCast, natCast_zsmul, B_nsmul_l]; push_cast; rfl
    | negSucc n => rw [negSucc_zsmul, B_neg_l, B_nsmul_l]; push_cast; ring
  have B_add_r : ∀ x y₁ y₂ : A, B x (y₁ + y₂) = B x y₁ + B x y₂ := fun x y₁ y₂ => by
    rw [B_symm, B_add_l, B_symm y₁ x, B_symm y₂ x]
  have B_zsmul_r : ∀ (k : ℤ) (x y : A), B x (k • y) = (k : ℝ) * B x y := fun k x y => by
    rw [B_symm, B_zsmul_l, B_symm y x]
  refine ⟨hhat, hh_diff, hh_pow2, hh_neg, hh_zero, fun P m => ?_⟩
  change hhat (m 0 • P 0 + m 1 • P 1 + m 2 • P 2 + m 3 • P 3) =
    ∑ i : Fin 4, ∑ j : Fin 4, (m i : ℝ) * (m j : ℝ) * B (P i) (P j)
  rw [← B_diag]; simp only [B_add_l, B_add_r, B_zsmul_l, B_zsmul_r, Fin.sum_univ_four]; ring

end SingmastersConjecture
