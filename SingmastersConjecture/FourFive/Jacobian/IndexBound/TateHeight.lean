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
public import SingmastersConjecture.FourFive.Defs
public import SingmastersConjecture.FourFive.Jacobian.Defs

@[expose] public section

namespace SingmastersConjecture

set_option maxHeartbeats 1000000 in
-- Ported proof from LEMMA proof graph.
theorem tate_height_quadratic_form {A : Type*} [AddCommGroup A]
    (h : A → ℝ) (C_minus C_plus C_B : ℝ)
    (hCm : 0 ≤ C_minus) (hCp : 0 ≤ C_plus) (hCB : 0 ≤ C_B)
    (hh_nonneg : ∀ x : A, 0 ≤ h x)
    (h_dup : ∀ x : A, 4 * h x - C_minus ≤ h ((2 : ℕ) • x) ∧
      h ((2 : ℕ) • x) ≤ 4 * h x + C_plus)
    (h_para : ∀ x y : A, h (x + y) + h (x - y) ≤ 2 * h x + 2 * h y + C_B) :
    (∀ x : A, 0 ≤ tateHeight h x) ∧
    tateHeight h 0 = 0 ∧
    (∀ x : A, h x - C_minus / 3 ≤ tateHeight h x ∧ tateHeight h x ≤ h x + C_plus / 3) ∧
    (∀ x : A, tateHeight h (-x) = tateHeight h x) ∧
    (∀ (n : ℕ) (x : A), tateHeight h (n • x) = (n : ℝ) ^ 2 * tateHeight h x) ∧
    (∀ x y : A, Real.sqrt (tateHeight h (x + y)) ≤
      Real.sqrt (tateHeight h x) + Real.sqrt (tateHeight h y)) ∧
    (∀ x y z : A,
      (tateHeight h (x + y + z) - tateHeight h (x + y) - tateHeight h z) / 2 =
      (tateHeight h (x + z) - tateHeight h x - tateHeight h z) / 2 +
      (tateHeight h (y + z) - tateHeight h y - tateHeight h z) / 2) ∧
    (∀ (v : Fin 4 → A) (a b : Fin 4 → ℤ),
      (tateHeight h ((∑ i : Fin 4, a i • v i) + (∑ j : Fin 4, b j • v j)) -
       tateHeight h (∑ i : Fin 4, a i • v i) -
       tateHeight h (∑ j : Fin 4, b j • v j)) / 2 =
      ∑ i : Fin 4, ∑ j : Fin 4, (a i : ℝ) * (b j : ℝ) *
        ((tateHeight h (v i + v j) - tateHeight h (v i) - tateHeight h (v j)) / 2)) ∧
    (∀ (v : Fin 4 → A) (m : Fin 4 → ℤ),
      tateHeight h (∑ i : Fin 4, m i • v i) =
      ∑ i : Fin 4, ∑ j : Fin 4, (m i : ℝ) * (m j : ℝ) *
        ((tateHeight h (v i + v j) - tateHeight h (v i) - tateHeight h (v j)) / 2)) :=
by
  have _ := hCB
  let a : A → ℕ → ℝ := fun x n => h ((2 ^ n : ℕ) • x) / (4 : ℝ) ^ n
  have ha_step : ∀ (x : A) (n : ℕ),
      -C_minus / (4 : ℝ) ^ (n + 1) ≤ a x (n + 1) - a x n ∧
      a x (n + 1) - a x n ≤ C_plus / (4 : ℝ) ^ (n + 1) := by
    intro x n
    set y : A := (2 ^ n : ℕ) • x
    have hy2 : (2 ^ (n + 1) : ℕ) • x = (2 : ℕ) • y := by
      rw [pow_succ, mul_nsmul]
    have h4p1 : (0 : ℝ) < (4 : ℝ) ^ (n + 1) := by positivity
    have hdiff : a x (n + 1) - a x n = (h ((2 : ℕ) • y) - 4 * h y) / (4 : ℝ) ^ (n + 1) := by
      simp only [a, hy2]
      rw [pow_succ]
      field_simp
      rfl
    have hdy := h_dup y
    rw [hdiff]
    exact ⟨div_le_div_of_nonneg_right (by linarith [hdy.1]) h4p1.le,
           div_le_div_of_nonneg_right (by linarith [hdy.2]) h4p1.le⟩
  have h_cauchy : ∀ x : A, CauchySeq (a x) := by
    intro x
    let C : ℝ := max C_plus C_minus
    have hC1 : C_plus ≤ C := le_max_left C_plus C_minus
    have hC2 : C_minus ≤ C := le_max_right C_plus C_minus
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
        _ ≤ -C_minus / (4 : ℝ) ^ (n + 1) := div_le_div_of_nonneg_right (by linarith) (by positivity)
        _ ≤ a x (n + 1) - a x n := hs.1
    · calc a x (n + 1) - a x n ≤ C_plus / (4 : ℝ) ^ (n + 1) := hs.2
        _ ≤ C / (4 : ℝ) ^ (n + 1) := div_le_div_of_nonneg_right hC1 (by positivity)
  have hh_tendsto : ∀ x : A, Filter.Tendsto (a x) Filter.atTop (nhds (tateHeight h x)) := by
    intro x
    obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete (h_cauchy x)
    have heq : tateHeight h x = L := hL.limUnder_eq
    rwa [heq]
  have hh_nonneg_hat : ∀ x : A, 0 ≤ tateHeight h x := fun x =>
    ge_of_tendsto (hh_tendsto x)
      (Filter.Eventually.of_forall fun n => div_nonneg (hh_nonneg _) (by positivity))
  have hh_zero : tateHeight h 0 = 0 := by
    have ha0 : a 0 = fun n => h 0 * (1 / 4 : ℝ) ^ n := by
      funext n
      simp only [a, smul_zero]
      rw [div_eq_mul_inv, one_div, inv_pow]
    have ht0 : Filter.Tendsto (fun n : ℕ => h 0 * (1 / 4 : ℝ) ^ n) Filter.atTop (nhds (h 0 * 0)) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_mul (h 0)
    rw [mul_zero] at ht0
    exact tendsto_nhds_unique (hh_tendsto 0) (ha0 ▸ ht0)
  have h_bound_N : ∀ (x : A) (N : ℕ),
      h x - C_minus / 3 * (1 - 1 / (4 : ℝ) ^ N) ≤ a x N ∧
      a x N ≤ h x + C_plus / 3 * (1 - 1 / (4 : ℝ) ^ N) := by
    intro x N
    induction N with
    | zero =>
      simp [a]
    | succ N ih =>
      have hs := ha_step x N
      have h4ne : (4 : ℝ) ^ N ≠ 0 := by positivity
      have hid_m : C_minus / 3 * (1 - 1 / (4 : ℝ) ^ N) + C_minus / (4 : ℝ) ^ (N + 1) =
          C_minus / 3 * (1 - 1 / (4 : ℝ) ^ (N + 1)) := by
        rw [pow_succ]
        field_simp
        ring
      have hid_p : C_plus / 3 * (1 - 1 / (4 : ℝ) ^ N) + C_plus / (4 : ℝ) ^ (N + 1) =
          C_plus / 3 * (1 - 1 / (4 : ℝ) ^ (N + 1)) := by
        rw [pow_succ]
        field_simp
        ring
      have hneg_div : -C_minus / (4 : ℝ) ^ (N + 1) = -(C_minus / (4 : ℝ) ^ (N + 1)) := by ring
      constructor <;> linarith
  have hh_diff : ∀ x : A, h x - C_minus / 3 ≤ tateHeight h x ∧ tateHeight h x ≤ h x + C_plus / 3 :=
      by
    intro x
    have h_all : ∀ N : ℕ, h x - C_minus / 3 ≤ a x N ∧ a x N ≤ h x + C_plus / 3 := by
      intro N
      have hb := h_bound_N x N
      have hm_nn : 0 ≤ C_minus / 3 * (1 / (4 : ℝ) ^ N) := by positivity
      have hp_nn : 0 ≤ C_plus / 3 * (1 / (4 : ℝ) ^ N) := by positivity
      constructor <;> linarith
    exact ⟨ge_of_tendsto (hh_tendsto x) (Filter.Eventually.of_forall fun N => (h_all N).1),
           le_of_tendsto (hh_tendsto x) (Filter.Eventually.of_forall fun N => (h_all N).2)⟩
  have hh_dup : ∀ x : A, tateHeight h (x + x) = 4 * tateHeight h x := by
    intro x
    have ha_dup : a (x + x) = fun n => 4 * a x (n + 1) := by
      funext n
      simp only [a]
      have hx2 : (2 ^ n : ℕ) • (x + x) = (2 ^ (n + 1) : ℕ) • x := by
        rw [← two_nsmul, ← mul_nsmul, pow_succ']
      rw [hx2, pow_succ]
      ring
    have ht : Filter.Tendsto (fun n => 4 * a x (n + 1)) Filter.atTop (nhds (4 * tateHeight h x)) :=
      ((Filter.tendsto_add_atTop_iff_nat 1).mpr (hh_tendsto x)).const_mul 4
    exact tendsto_nhds_unique (hh_tendsto (x + x)) (ha_dup ▸ ht)
  have hh_para_le : ∀ x y : A,
      tateHeight h (x + y) + tateHeight h (x - y) ≤ 2 * tateHeight h x + 2 * tateHeight h y := by
    intro x y
    have h_n : ∀ n : ℕ,
        a (x + y) n + a (x - y) n ≤ 2 * a x n + 2 * a y n + C_B * (1 / 4 : ℝ) ^ n := by
      intro n
      have hb := h_para ((2 ^ n : ℕ) • x) ((2 ^ n : ℕ) • y)
      rw [← smul_add, ← smul_sub] at hb
      have h4p : (0 : ℝ) < (4 : ℝ) ^ n := by positivity
      have heqL : a (x + y) n + a (x - y) n =
          (h ((2 ^ n : ℕ) • (x + y)) + h ((2 ^ n : ℕ) • (x - y))) / (4 : ℝ) ^ n := by
        simp only [a]
        ring
      have heqR : 2 * a x n + 2 * a y n + C_B * (1 / 4 : ℝ) ^ n =
          (2 * h ((2 ^ n : ℕ) • x) + 2 * h ((2 ^ n : ℕ) • y) + C_B) / (4 : ℝ) ^ n := by
        simp only [a, one_div, inv_pow]
        ring
      rw [heqL, heqR]
      exact div_le_div_of_nonneg_right hb h4p.le
    have htL : Filter.Tendsto (fun n => a (x + y) n + a (x - y) n) Filter.atTop
        (nhds (tateHeight h (x + y) + tateHeight h (x - y))) :=
      (hh_tendsto (x + y)).add (hh_tendsto (x - y))
    have htR0 : Filter.Tendsto (fun n => 2 * a x n + 2 * a y n + C_B * (1 / 4 : ℝ) ^ n) Filter.atTop
        (nhds (2 * tateHeight h x + 2 * tateHeight h y + C_B * 0)) :=
      (((hh_tendsto x).const_mul 2).add ((hh_tendsto y).const_mul 2)).add
        ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_mul C_B)
    have htR : Filter.Tendsto (fun n => 2 * a x n + 2 * a y n + C_B * (1 / 4 : ℝ) ^ n) Filter.atTop
        (nhds (2 * tateHeight h x + 2 * tateHeight h y)) := by
      simpa using htR0
    exact le_of_tendsto_of_tendsto htL htR (Filter.Eventually.of_forall h_n)
  have hh_neg_le : ∀ x : A, tateHeight h (-x) ≤ tateHeight h x := by
    intro x
    have h0 := hh_para_le 0 x
    rw [zero_add, zero_sub, hh_zero] at h0
    linarith
  have hh_neg : ∀ x : A, tateHeight h (-x) = tateHeight h x := fun x =>
    le_antisymm (hh_neg_le x) (by simpa using hh_neg_le (-x))
  have hh_para : ∀ x y : A,
      tateHeight h (x + y) + tateHeight h (x - y) = 2 * tateHeight h x + 2 * tateHeight h y := by
    intro x y
    have h1 := hh_para_le x y
    have h2 := hh_para_le (x + y) (x - y)
    have hxy1 : (x + y) + (x - y) = x + x := by abel
    have hxy2 : (x + y) - (x - y) = y + y := by abel
    rw [hxy1, hxy2, hh_dup x, hh_dup y] at h2
    linarith
  let B : A → A → ℝ := fun x y => (tateHeight h (x + y) - tateHeight h x - tateHeight h y) / 2
  have B_alt : ∀ x y : A, B x y = (tateHeight h (x + y) - tateHeight h (x - y)) / 4 := by
    intro x y
    have hp := hh_para x y
    simp only [B]
    linarith
  have B_symm : ∀ x y : A, B x y = B y x := by
    intro x y
    simp only [B, add_comm x y]
    ring
  have B_diag : ∀ x : A, B x x = tateHeight h x := by
    intro x
    simp only [B, hh_dup]
    ring
  have B_zero_left : ∀ y : A, B 0 y = 0 := by
    intro y
    simp only [B, zero_add, hh_zero]
    ring
  have B_mid : ∀ x₁ x₂ y : A, B (x₁ + x₂) y + B (x₁ - x₂) y = 2 * B x₁ y := by
    intro x₁ x₂ y
    rw [B_alt, B_alt, B_alt]
    have hp1 := hh_para (x₁ + y) x₂
    have hp2 := hh_para (x₁ - y) x₂
    have ha1 : (x₁ + y) + x₂ = (x₁ + x₂) + y := by abel
    have ha2 : (x₁ + y) - x₂ = (x₁ - x₂) + y := by abel
    have ha3 : (x₁ - y) + x₂ = (x₁ + x₂) - y := by abel
    have ha4 : (x₁ - y) - x₂ = (x₁ - x₂) - y := by abel
    rw [ha1, ha2] at hp1
    rw [ha3, ha4] at hp2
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
  have B_nsmul_right : ∀ (n : ℕ) (x y : A), B x (n • y) = (n : ℝ) * B x y := by
    intro n x y
    rw [B_symm, B_nsmul_left, B_symm y x]
  have B_zsmul_right : ∀ (k : ℤ) (x y : A), B x (k • y) = (k : ℝ) * B x y := by
    intro k x y
    rw [B_symm, B_zsmul_left, B_symm y x]
  have hh_nsmul : ∀ (n : ℕ) (x : A), tateHeight h (n • x) = (n : ℝ) ^ 2 * tateHeight h x := by
    intro n x
    rw [← B_diag, B_nsmul_left, B_nsmul_right, B_diag]
    ring
  have hh_tri : ∀ x y : A,
      Real.sqrt (tateHeight h (x + y)) ≤ Real.sqrt (tateHeight h x) + Real.sqrt (tateHeight h y) :=
        by
    intro x y
    set X := tateHeight h x
    set Y := tateHeight h y
    set Z := B x y
    have hX : 0 ≤ X := hh_nonneg_hat x
    have hY : 0 ≤ Y := hh_nonneg_hat y
    have hQ_rat : ∀ r : ℚ, 0 ≤ (r : ℝ) ^ 2 * X + 2 * (r : ℝ) * Z + Y := by
      intro r
      have hden_pos : (0 : ℝ) < (r.den : ℝ) := by exact_mod_cast r.pos
      have hcomb : 0 ≤ tateHeight h (r.num • x + (r.den : ℤ) • y) := hh_nonneg_hat _
      have hexp : tateHeight h (r.num • x + (r.den : ℤ) • y) =
          (r.num : ℝ) ^ 2 * X + 2 * (r.num : ℝ) * (r.den : ℝ) * Z + (r.den : ℝ) ^ 2 * Y := by
        rw [← B_diag, B_add_left, B_add_right, B_add_right,
          B_zsmul_left, B_zsmul_right, B_zsmul_left, B_zsmul_right,
          B_zsmul_left, B_zsmul_right, B_zsmul_left, B_zsmul_right,
          B_diag, B_diag, B_symm y x]
        push_cast
        ring
      rw [hexp] at hcomb
      have hr : (r : ℝ) = (r.num : ℝ) / (r.den : ℝ) := by
        rw [Rat.cast_def]
      rw [hr]
      have hdiv : ((r.num : ℝ) / (r.den : ℝ)) ^ 2 * X + 2 * ((r.num : ℝ) / (r.den : ℝ)) * Z + Y =
          ((r.num : ℝ) ^ 2 * X + 2 * (r.num : ℝ) * (r.den : ℝ) * Z + (r.den : ℝ) ^ 2 * Y) /
            (r.den : ℝ) ^ 2 := by
        field_simp
      rw [hdiv]
      exact div_nonneg hcomb (sq_nonneg _)
    have hQ_real : ∀ t : ℝ, 0 ≤ t ^ 2 * X + 2 * t * Z + Y := by
      intro t
      by_contra hlt
      push Not at hlt
      set val := t ^ 2 * X + 2 * t * Z + Y
      set K := (2 * |t| + 1) * X + 2 * |Z|
      have hK : 0 ≤ K := by positivity
      set eps := min (1 : ℝ) ((-val) / (2 * (K + 1)))
      have heps : 0 < eps := by
        apply lt_min (by norm_num)
        exact div_pos (by linarith) (by linarith)
      obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (show t < t + eps by linarith)
      have hdiff_le : |(r : ℝ) - t| ≤ eps := by
        rw [abs_of_pos (by linarith)]
        linarith
      have hdiff_le1 : |(r : ℝ) - t| ≤ 1 := le_trans hdiff_le (min_le_left _ _)
      have hrt_bound : |(r : ℝ) + t| ≤ 2 * |t| + 1 := by
        have h1 : (r : ℝ) + t = ((r : ℝ) - t) + 2 * t := by ring
        rw [h1]
        calc |((r : ℝ) - t) + 2 * t| ≤ |(r : ℝ) - t| + |2 * t| := abs_add_le _ _
          _ ≤ 1 + 2 * |t| := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith
          _ = 2 * |t| + 1 := by ring
      have hQdiff : ((r : ℝ) ^ 2 * X + 2 * (r : ℝ) * Z + Y) - val ≤ eps * K := by
        have hfac : ((r : ℝ) ^ 2 * X + 2 * (r : ℝ) * Z + Y) - val =
            ((r : ℝ) - t) * (((r : ℝ) + t) * X + 2 * Z) := by
          simp only [val]
          ring
        rw [hfac]
        calc ((r : ℝ) - t) * (((r : ℝ) + t) * X + 2 * Z)
            ≤ |((r : ℝ) - t) * (((r : ℝ) + t) * X + 2 * Z)| := le_abs_self _
          _ = |(r : ℝ) - t| * |((r : ℝ) + t) * X + 2 * Z| := abs_mul _ _
          _ ≤ eps * K := by
              apply mul_le_mul hdiff_le _ (abs_nonneg _) heps.le
              calc |((r : ℝ) + t) * X + 2 * Z|
                  ≤ |((r : ℝ) + t) * X| + |2 * Z| := abs_add_le _ _
                _ = |(r : ℝ) + t| * X + 2 * |Z| := by
                    rw [abs_mul, abs_of_nonneg hX, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
                _ ≤ (2 * |t| + 1) * X + 2 * |Z| := by nlinarith
      have hepsK : eps * K ≤ (-val) / 2 := by
        have hle2 : eps ≤ (-val) / (2 * (K + 1)) := min_le_right _ _
        have hK1 : 0 < K + 1 := by linarith
        calc eps * K ≤ ((-val) / (2 * (K + 1))) * K := mul_le_mul_of_nonneg_right hle2 hK
          _ ≤ ((-val) / (2 * (K + 1))) * (K + 1) := by
              apply mul_le_mul_of_nonneg_left (by linarith)
              exact div_nonneg (by linarith) (by linarith)
          _ = (-val) / 2 := by field_simp
      have hQr := hQ_rat r
      linarith
    have hcs : Z ^ 2 ≤ X * Y := by
      rcases eq_or_lt_of_le hX with hX0 | hXpos
      · have hZ0 : Z = 0 := by
          by_contra hZne
          have h1 := hQ_real (-(Y + 1) / (2 * Z))
          rw [← hX0] at h1
          have h2 : 2 * (-(Y + 1) / (2 * Z)) * Z + Y = -1 := by
            field_simp
            ring
          linarith
        rw [hZ0, ← hX0]
        norm_num
      · have h1 := hQ_real (-Z / X)
        have h2 : (-Z / X) ^ 2 * X + 2 * (-Z / X) * Z + Y = (X * Y - Z ^ 2) / X := by
          field_simp
          ring
        rw [h2] at h1
        have h3 : 0 ≤ X * Y - Z ^ 2 := by
          have := mul_nonneg h1 hXpos.le
          rwa [div_mul_cancel₀ _ hXpos.ne'] at this
        linarith
    have hZ_le : Z ≤ Real.sqrt X * Real.sqrt Y := by
      rw [← Real.sqrt_mul hX]
      calc Z ≤ |Z| := le_abs_self Z
        _ = Real.sqrt (Z ^ 2) := (Real.sqrt_sq_eq_abs Z).symm
        _ ≤ Real.sqrt (X * Y) := Real.sqrt_le_sqrt hcs
    have hsum_le : tateHeight h (x + y) ≤ (Real.sqrt X + Real.sqrt Y) ^ 2 := by
      have hxy : tateHeight h (x + y) = X + Y + 2 * Z := by
        simp only [X, Y, Z, B]
        ring
      have hsq : (Real.sqrt X + Real.sqrt Y) ^ 2 = X + Y + 2 * (Real.sqrt X * Real.sqrt Y) := by
        have hx2 := Real.sq_sqrt hX
        have hy2 := Real.sq_sqrt hY
        nlinarith
      linarith
    calc Real.sqrt (tateHeight h (x + y))
        ≤ Real.sqrt ((Real.sqrt X + Real.sqrt Y) ^ 2) := Real.sqrt_le_sqrt hsum_le
      _ = Real.sqrt X + Real.sqrt Y := Real.sqrt_sq (by positivity)
  have hB_bilin4 : ∀ (v : Fin 4 → A) (a b : Fin 4 → ℤ),
      B (∑ i : Fin 4, a i • v i) (∑ j : Fin 4, b j • v j) =
      ∑ i : Fin 4, ∑ j : Fin 4, (a i : ℝ) * (b j : ℝ) * B (v i) (v j) := by
    intro v a b
    simp only [Fin.sum_univ_four, B_add_left, B_add_right, B_zsmul_left, B_zsmul_right]
    ring
  have hquad4 : ∀ (v : Fin 4 → A) (m : Fin 4 → ℤ),
      tateHeight h (∑ i : Fin 4, m i • v i) =
      ∑ i : Fin 4, ∑ j : Fin 4, (m i : ℝ) * (m j : ℝ) * B (v i) (v j) := by
    intro v m
    rw [← B_diag, hB_bilin4 v m m]
  exact ⟨hh_nonneg_hat, hh_zero, hh_diff, hh_neg, hh_nsmul, hh_tri, B_add_left, hB_bilin4, hquad4⟩

end SingmastersConjecture
