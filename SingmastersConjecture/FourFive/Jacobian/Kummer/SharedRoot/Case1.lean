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
public import SingmastersConjecture.FourFive.Jacobian.Kummer.Defs
public import SingmastersConjecture.FourFive.Jacobian.Kummer.SharedRoot.Defs

@[expose] public section

namespace SingmastersConjecture

open Polynomial in
private lemma c1_rkummerRat45_quad (r₁ r₂ m c : ℚ) :
    rkummerRat45 ((X - C r₁) * (X - C r₂)) (C m * (X - C r₁) + C c) =
      ![1, r₁ + r₂, r₁ * r₂,
        (1 / 5 : ℚ) * m ^ 2 - (r₁ + r₂) * ((r₁ + r₂) ^ 2 - r₁ * r₂ - 5)] := by
  set a : Polynomial ℚ := (X - C r₁) * (X - C r₂); set b : Polynomial ℚ := C m * (X - C r₁) + C c
  have hdeg : a.natDegree = 2 := by
    rw [natDegree_mul (X_sub_C_ne_zero r₁) (X_sub_C_ne_zero r₂),
      natDegree_X_sub_C, natDegree_X_sub_C]
  have ha_exp : a = X ^ 2 - C (r₁ + r₂) * X + C (r₁ * r₂) := by
    simp only [a, map_add, map_mul]; ring
  rw [rkummerRat45, if_neg (by omega), if_neg (by omega), if_pos hdeg,
    show a.coeff 1 = -(r₁ + r₂) by rw [ha_exp]; simp [coeff_X_pow],
    show a.coeff 0 = r₁ * r₂ by rw [ha_exp]; simp [coeff_X_pow, coeff_C],
    show b.coeff 1 = m by simp [b, coeff_X], neg_neg]

private inductive C1E | z | o
private inductive C1D | d0 | d1 | d2
private def c1Val (s₁ s₂ : ℚ) : Fin 4 → ℚ | 0 => 1 | 1 => s₁ | 2 => s₂ | 3 => 1
private def c1E : Fin 4 → C1E | 0 => .z | 1 => .z | 2 => .z | 3 => .o
private def c1ENat : C1E → ℕ | .z => 0 | .o => 1
private def c1DNat : C1D → ℕ | .d0 => 0 | .d1 => 1 | .d2 => 2
private def c1Add : C1E → C1E → C1D | .z, .z => .d0 | .z, .o | .o, .z => .d1 | .o, .o => .d2
private def c1Sym (D2 P W : ℚ) : C1D → C1D → ℚ
  | .d0, .d0 => 2 * D2 ^ 2 | .d1, .d0 | .d0, .d1 => D2 * P
  | .d2, .d0 | .d0, .d2 => P ^ 2 - 2 * D2 * W | .d1, .d1 => 2 * D2 * W
  | .d2, .d1 | .d1, .d2 => P * W | .d2, .d2 => 2 * W ^ 2
private def c1Diag (D2 W : ℚ) : C1D → ℚ | .d0 => D2 ^ 2 | .d1 => D2 * W | .d2 => W ^ 2

private def c1DeltaA (s₁ s₂ : ℚ) : Fin 4 → ℚ
  | 0 => 4 * s₁ ^ 4 - 12 * s₁ ^ 2 * s₂ - 20 * s₁ ^ 2 + 4 * s₂ ^ 2 + 20 * s₂ + 16
  | 1 => 8 * s₁ ^ 5 - 32 * s₁ ^ 3 * s₂ - 40 * s₁ ^ 3 + 24 * s₁ * s₂ ^ 2 + 80 * s₁ * s₂ +
      32 * s₁ + 40
  | 2 => 4 * s₁ ^ 6 - 20 * s₁ ^ 4 * s₂ - 20 * s₁ ^ 4 + 24 * s₁ ^ 2 * s₂ ^ 2 + 60 * s₁ ^ 2 * s₂ +
      16 * s₁ ^ 2 + 20 * s₁ - 4 * s₂ ^ 3 - 20 * s₂ ^ 2 - 16 * s₂
  | 3 => s₁ ^ 7 - 6 * s₁ ^ 5 * s₂ + 10 * s₁ ^ 5 + 10 * s₁ ^ 3 * s₂ ^ 2 - 40 * s₁ ^ 3 * s₂ -
      31 * s₁ ^ 3 - 120 * s₁ ^ 2 - 4 * s₁ * s₂ ^ 3 + 30 * s₁ * s₂ ^ 2 + 62 * s₁ * s₂ + 40 * s₁ +
      120 * s₂ + 200
private def c1DeltaB (s₁ s₂ : ℚ) : Fin 4 → ℚ
  | 0 => -4 * s₁ ^ 3 * s₂ + 8 * s₁ * s₂ ^ 2 + 20 * s₁ * s₂ + 20
  | 1 => -8 * s₁ ^ 4 * s₂ + 24 * s₁ ^ 2 * s₂ ^ 2 + 40 * s₁ ^ 2 * s₂ - 8 * s₂ ^ 3 - 40 * s₂ ^ 2 -
      32 * s₂
  | 2 => -4 * s₁ ^ 5 * s₂ + 16 * s₁ ^ 3 * s₂ ^ 2 + 20 * s₁ ^ 3 * s₂ - 12 * s₁ * s₂ ^ 3 -
      40 * s₁ * s₂ ^ 2 - 16 * s₁ * s₂ - 20 * s₂
  | 3 => -s₁ ^ 6 * s₂ + 5 * s₁ ^ 4 * s₂ ^ 2 - 10 * s₁ ^ 4 * s₂ - 6 * s₁ ^ 2 * s₂ ^ 3 +
      30 * s₁ ^ 2 * s₂ ^ 2 + 31 * s₁ ^ 2 * s₂ + 120 * s₁ * s₂ + s₂ ^ 4 - 10 * s₂ ^ 3 -
      31 * s₂ ^ 2 - 40 * s₂ + 16
private lemma c1_fin4 {P : Fin 4 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) :
    ∀ i : Fin 4, P i := fun i => by fin_cases i <;> assumption
private lemma c1_fin4_sym {P : Fin 4 → Fin 4 → Prop} (hs : ∀ i j, P i j → P j i)
    (h00 : P 0 0) (h01 : P 0 1) (h02 : P 0 2) (h03 : P 0 3) (h11 : P 1 1)
    (h12 : P 1 2) (h13 : P 1 3) (h22 : P 2 2) (h23 : P 2 3) (h33 : P 3 3) :
    ∀ i j : Fin 4, P i j := fun i j => by
  fin_cases i <;> fin_cases j <;> first | assumption | exact hs _ _ (by assumption)
private lemma c1_v (a b c d : ℚ) : ![a, b, c, d] 0 = a ∧ ![a, b, c, d] 1 = b ∧
    ![a, b, c, d] 2 = c ∧ ![a, b, c, d] 3 = d := ⟨rfl, rfl, rfl, rfl⟩
private lemma c1_add_nat : ∀ u v : C1E, c1ENat u + c1ENat v = c1DNat (c1Add u v) := by
  rintro ⟨⟩ ⟨⟩ <;> rfl
private lemma c1_vec_split (s₁ s₂ x : ℚ) (k : Fin 4) :
    ![1, s₁, s₂, x] k = c1Val s₁ s₂ k * x ^ c1ENat (c1E k) := by
  fin_cases k <;> simp [c1Val, c1E, c1ENat]
private lemma c1_lift_sym {D D2 s₁ s₂ x y P W : ℚ}
    (hD : D ^ 2 = D2) (hp : D ^ 2 * (x + y) = P) (hw : D ^ 2 * (x * y) = W) (a b c d : Fin 4) :
    D ^ 4 * rkummerSymPair45 ![1, s₁, s₂, x] ![1, s₁, s₂, y] a b c d =
      c1Val s₁ s₂ a * c1Val s₁ s₂ b * c1Val s₁ s₂ c * c1Val s₁ s₂ d *
        c1Sym D2 P W (c1Add (c1E a) (c1E b)) (c1Add (c1E c) (c1E d)) := by
  have hsp : ∀ i j : C1D,
      D ^ 4 * (x ^ c1DNat i * y ^ c1DNat j + x ^ c1DNat j * y ^ c1DNat i) = c1Sym D2 P W i j := by
    rintro ⟨⟩ ⟨⟩ <;> simp only [c1DNat, c1Sym, ← hD, ← hp, ← hw] <;> ring
  rw [rkummerSymPair45, c1_vec_split s₁ s₂ x a, c1_vec_split s₁ s₂ x b, c1_vec_split s₁ s₂ y c,
    c1_vec_split s₁ s₂ y d, c1_vec_split s₁ s₂ x c, c1_vec_split s₁ s₂ x d, c1_vec_split s₁ s₂ y a,
    c1_vec_split s₁ s₂ y b, ← hsp (c1Add (c1E a) (c1E b)) (c1Add (c1E c) (c1E d)),
    ← c1_add_nat (c1E a) (c1E b), ← c1_add_nat (c1E c) (c1E d)]
  simp only [pow_add]; ring
private lemma c1_lift_diag {D D2 s₁ s₂ x y W : ℚ}
    (hD : D ^ 2 = D2) (hw : D ^ 2 * (x * y) = W) (a b : Fin 4) :
    D ^ 4 * rkummerDiagPair45 ![1, s₁, s₂, x] ![1, s₁, s₂, y] a b =
      (c1Val s₁ s₂ a * c1Val s₁ s₂ b) ^ 2 * c1Diag D2 W (c1Add (c1E a) (c1E b)) := by
  have hdp : ∀ i : C1D, D ^ 4 * (x * y) ^ c1DNat i = c1Diag D2 W i := by
    rintro ⟨⟩ <;> simp only [c1DNat, c1Diag, ← hD, ← hw] <;> ring
  rw [rkummerDiagPair45, c1_vec_split s₁ s₂ x a, c1_vec_split s₁ s₂ x b, c1_vec_split s₁ s₂ y a,
    c1_vec_split s₁ s₂ y b, ← hdp (c1Add (c1E a) (c1E b)), ← c1_add_nat (c1E a) (c1E b)]
  simp only [mul_pow, pow_add]; ring
private lemma c1_delta_lin {s₁ s₂ r : ℚ} (hr : r ^ 2 = s₁ * r - s₂) (i : Fin 4) :
    rkummerDeltaR45 ![0, 1, r, r ^ 2] i = c1DeltaA s₁ s₂ i * r + c1DeltaB s₁ s₂ i := by
  have step : ∀ {n : ℕ} {a b : ℚ}, r ^ n = a * r + b →
      r ^ (n + 1) = (s₁ * a + b) * r + (-s₂ * a) := fun {_ a _} h => by
    rw [pow_succ', h]; linear_combination a * hr
  have hr2 : r ^ 2 = s₁ * r + (-s₂) := by linear_combination hr
  have hr3 := step hr2; have hr4 := step hr3; have hr5 := step hr4
  have hr6 := step hr5; have hr7 := step hr6; have hr8 := step hr7
  revert i; refine c1_fin4 ?_ ?_ ?_ ?_
  · change rkummerDelta1R45 _ = _; simp only [rkummerDelta1R45, c1_v, c1DeltaA, c1DeltaB]
    linear_combination 4 * hr5 - 20 * hr3
  · change rkummerDelta2R45 _ = _; simp only [rkummerDelta2R45, c1_v, c1DeltaA, c1DeltaB]
    linear_combination 8 * hr6 - 40 * hr4 + 32 * hr
  · change rkummerDelta3R45 _ = _; simp only [rkummerDelta3R45, c1_v, c1DeltaA, c1DeltaB]
    linear_combination 4 * hr7 - 20 * hr5 + 16 * hr3 + 20 * hr
  · change rkummerDelta4R45 _ = _; simp only [rkummerDelta4R45, c1_v, c1DeltaA, c1DeltaB]
    linear_combination hr8 + 10 * hr6 - 31 * hr4 - 120 * hr3 + 40 * hr

theorem j45_shared_root_deg2_case1_alg (r₁ r₂ y₁ y₂ : ℚ) (hr : r₁ ≠ r₂)
    (hy₁ : y₁ ≠ 0) (hy₂ : y₂ ≠ 0)
    (hF₁ : y₁ ^ 2 = (curvePoly45 ℚ).eval r₁) (hF₂ : y₂ ^ 2 = (curvePoly45 ℚ).eval r₂) :
    let a := (Polynomial.X - Polynomial.C r₁) * (Polynomial.X - Polynomial.C r₂)
    let b₁ := Polynomial.C ((y₂ - y₁) / (r₂ - r₁)) * (Polynomial.X - Polynomial.C r₁) +
        Polynomial.C y₁
    let b₂ := Polynomial.C ((-y₂ - y₁) / (r₂ - r₁)) * (Polynomial.X - Polynomial.C r₁) +
        Polynomial.C y₁
    let H₁ := Polynomial.C ((curvePoly45 ℚ).derivative.eval r₁ / (2 * y₁)) *
      (Polynomial.X - Polynomial.C r₁) + Polynomial.C y₁
    let H₂ := Polynomial.C ((curvePoly45 ℚ).derivative.eval r₂ / (2 * y₂)) *
      (Polynomial.X - Polynomial.C r₂) + Polynomial.C y₂
    let d₁ := rkummerDeltaR45 ![0, 1, r₁, r₁ ^ 2]
    let d₂ := rkummerDeltaR45 ![0, 1, r₂, r₂ ^ 2]
    (∀ i : Fin 4, d₁ i = 4 * (polyF45 ℚ).eval r₁ * rkummerRat45 ((Polynomial.X -
      Polynomial.C r₁) ^ 2) H₁ i) ∧
    (∀ i : Fin 4, d₂ i = 4 * (polyF45 ℚ).eval r₂ * rkummerRat45 ((Polynomial.X -
      Polynomial.C r₂) ^ 2) H₂ i) ∧
    (4 * (polyF45 ℚ).eval r₁ ≠ 0 ∧ 4 * (polyF45 ℚ).eval r₂ ≠ 0) ∧
    (∀ i j : Fin 4,
      d₁ i * d₂ j + d₁ j * d₂ i =
        2 * (r₁ - r₂) ^ 4 * rkummerBiquad45 i j (rkummerRat45 a b₁) (rkummerRat45 a b₂)) := by
  open Polynomial in
  have hEvalf : ∀ r : ℚ, (polyF45 ℚ).eval r = r ^ 5 - 5 * r ^ 3 + 4 * r + 5 := fun _ => by
    simp [polyF45]
  have hEvalF : ∀ r : ℚ, (curvePoly45 ℚ).eval r = 5 * (r ^ 5 - 5 * r ^ 3 + 4 * r + 5) := fun r => by
    simp [curvePoly45, hEvalf]
  have hDerivF : ∀ r : ℚ, (curvePoly45 ℚ).derivative.eval r = 5 * (5 * r ^ 4 - 15 * r ^ 2 + 4) := by
    have hd : (curvePoly45 ℚ).derivative = C 5 * (5 * X ^ 4 - 15 * X ^ 2 + 4) := by
      simp [curvePoly45, polyF45, map_ofNat]; ring
    intro r; rw [hd]; simp
  have hdbl : ∀ (r y : ℚ), y ≠ 0 → y ^ 2 = (curvePoly45 ℚ).eval r →
      let H := C ((curvePoly45 ℚ).derivative.eval r / (2 * y)) * (X - C r) + C y
      4 * (polyF45 ℚ).eval r ≠ 0 ∧ ∀ i : Fin 4, rkummerDeltaR45 ![0, 1, r, r ^ 2] i =
        4 * (polyF45 ℚ).eval r * rkummerRat45 ((X - C r) ^ 2) H i := by
    intro r y hy hF; dsimp only
    set fr : ℚ := r ^ 5 - 5 * r ^ 3 + 4 * r + 5
    have hysq : y ^ 2 = 5 * fr := hF.trans (hEvalF r)
    have hfr_ne : fr ≠ 0 := fun h0 => pow_ne_zero 2 hy (by rw [hysq, h0, mul_zero])
    refine ⟨by rw [hEvalf]; exact mul_ne_zero (by norm_num) hfr_ne, fun i => ?_⟩
    rw [hEvalf, show (X - C r) ^ 2 = (X - C r) * (X - C r) by ring, c1_rkummerRat45_quad, hDerivF]
    revert i; refine c1_fin4 ?_ ?_ ?_ ?_
    · change rkummerDelta1R45 _ = _; simp only [rkummerDelta1R45, c1_v]; ring
    · change rkummerDelta2R45 _ = _; simp only [rkummerDelta2R45, c1_v]; ring
    · change rkummerDelta3R45 _ = _; simp only [rkummerDelta3R45, c1_v]; ring
    · change rkummerDelta4R45 _ = _; simp only [rkummerDelta4R45, c1_v]
      have hterm : 4 * fr * ((1 / 5 : ℚ) * (5 * (5 * r ^ 4 - 15 * r ^ 2 + 4) / (2 * y)) ^ 2) =
          (5 * r ^ 4 - 15 * r ^ 2 + 4) ^ 2 := by
        rw [show (5 * (5 * r ^ 4 - 15 * r ^ 2 + 4) / (2 * y)) ^ 2 =
          25 * (5 * r ^ 4 - 15 * r ^ 2 + 4) ^ 2 / (4 * y ^ 2) by field_simp [hy]; ring, hysq]
        field_simp [hfr_ne]; ring
      dsimp only [fr] at hterm; linear_combination -hterm
  have hdbl1 := hdbl r₁ y₁ hy₁ hF₁; have hdbl2 := hdbl r₂ y₂ hy₂ hF₂
  refine ⟨hdbl1.2, hdbl2.2, ⟨hdbl1.1, hdbl2.1⟩, ?_⟩
  set s₁ : ℚ := r₁ + r₂; set s₂ : ℚ := r₁ * r₂; set Δ : ℚ := r₁ - r₂; set D2 : ℚ := s₁ ^ 2 - 4 * s₂
  set m₁ : ℚ := (y₂ - y₁) / (r₂ - r₁); set m₂ : ℚ := (-y₂ - y₁) / (r₂ - r₁)
  set P : ℚ := s₁ * (s₁ ^ 2 - s₂ - 5)
  set x₄ : ℚ := (1 / 5 : ℚ) * m₁ ^ 2 - P; set y₄ : ℚ := (1 / 5 : ℚ) * m₂ ^ 2 - P
  set f₁ : ℚ := r₁ ^ 5 - 5 * r₁ ^ 3 + 4 * r₁ + 5; set f₂ : ℚ := r₂ ^ 5 - 5 * r₂ ^ 3 + 4 * r₂ + 5
  set P_num : ℚ := 2 * (s₁ * s₂ ^ 2 - 5 * s₁ * s₂ + 4 * s₁ + 10)
  set W_num : ℚ := -20 * s₁ ^ 3 - 16 * s₁ ^ 2 * s₂ + 20 * s₁ * s₂ + 100 * s₁ +
    s₂ ^ 4 + 10 * s₂ ^ 3 + 33 * s₂ ^ 2 + 40 * s₂ + 16
  set Q_f : ℚ := s₁ ^ 4 - 3 * s₁ ^ 2 * s₂ + s₂ ^ 2 - 5 * s₁ ^ 2 + 5 * s₂ + 4
  have hΔ : Δ ≠ 0 := sub_ne_zero.mpr hr; have hΔ' : r₂ - r₁ ≠ 0 := sub_ne_zero.mpr hr.symm
  have hΔ2 : Δ ^ 2 = D2 := by dsimp only [Δ, D2, s₁, s₂]; ring
  have hy1_sq : y₁ ^ 2 = 5 * f₁ := hF₁.trans (hEvalF r₁)
  have hy2_sq : y₂ ^ 2 = 5 * f₂ := hF₂.trans (hEvalF r₂)
  have hm_sum : Δ ^ 2 * (m₁ ^ 2 + m₂ ^ 2) = 10 * (f₁ + f₂) := by
    rw [show Δ ^ 2 * (m₁ ^ 2 + m₂ ^ 2) = 2 * (y₁ ^ 2 + y₂ ^ 2) by
      dsimp only [m₁, m₂, Δ]; field_simp [hΔ']; ring, hy1_sq, hy2_sq]; ring
  have hm_prod : Δ * (m₁ * m₂) = 5 * Q_f := by
    have hnum : (y₂ - y₁) * (-y₂ - y₁) = 5 * (Δ * Q_f) := by
      have hf : f₁ - f₂ = Δ * Q_f := by dsimp only [f₁, f₂, Δ, Q_f, s₁, s₂]; ring
      linear_combination hy1_sq - hy2_sq + 5 * hf
    rw [show m₁ * m₂ = 5 * (Δ * Q_f) / Δ ^ 2 by
      dsimp only [m₁, m₂]
      rw [div_mul_div_comm, hnum, show (r₂ - r₁) * (r₂ - r₁) = Δ ^ 2 by dsimp only [Δ]; ring]]
    field_simp [hΔ]
  have hp : Δ ^ 2 * (x₄ + y₄) = P_num := by
    rw [show Δ ^ 2 * (x₄ + y₄) = (1 / 5 : ℚ) * (Δ ^ 2 * (m₁ ^ 2 + m₂ ^ 2)) - 2 * Δ ^ 2 * P by
      dsimp only [x₄, y₄]; ring, hm_sum, hΔ2]; dsimp only [D2, f₁, f₂, P, P_num, s₁, s₂]; ring
  have hw : Δ ^ 2 * (x₄ * y₄) = W_num := by
    have hsq : Δ ^ 2 * (((1 / 5 : ℚ) * m₁ ^ 2) * ((1 / 5 : ℚ) * m₂ ^ 2)) = Q_f ^ 2 := by
      rw [show Δ ^ 2 * (((1 / 5 : ℚ) * m₁ ^ 2) * ((1 / 5 : ℚ) * m₂ ^ 2)) =
        ((1 / 5 : ℚ) * (Δ * (m₁ * m₂))) ^ 2 by ring, hm_prod]; ring
    rw [show Δ ^ 2 * (x₄ * y₄) = Δ ^ 2 * (((1 / 5 : ℚ) * m₁ ^ 2) * ((1 / 5 : ℚ) * m₂ ^ 2)) -
      P * (1 / 5 : ℚ) * (Δ ^ 2 * (m₁ ^ 2 + m₂ ^ 2)) + Δ ^ 2 * P ^ 2 by dsimp only [x₄, y₄]; ring,
      hsq, hm_sum, hΔ2]; dsimp only [D2, f₁, f₂, Q_f, P, W_num, s₁, s₂]; ring
  have hX_eq : rkummerRat45 ((X - C r₁) * (X - C r₂)) (C m₁ * (X - C r₁) + C y₁) =
      ![1, s₁, s₂, x₄] := c1_rkummerRat45_quad r₁ r₂ m₁ y₁
  have hY_eq : rkummerRat45 ((X - C r₁) * (X - C r₂)) (C m₂ * (X - C r₁) + C y₁) =
      ![1, s₁, s₂, y₄] := c1_rkummerRat45_quad r₁ r₂ m₂ y₁
  have hlhs : ∀ i j : Fin 4,
      rkummerDeltaR45 ![0, 1, r₁, r₁ ^ 2] i * rkummerDeltaR45 ![0, 1, r₂, r₂ ^ 2] j +
      rkummerDeltaR45 ![0, 1, r₁, r₁ ^ 2] j * rkummerDeltaR45 ![0, 1, r₂, r₂ ^ 2] i =
        2 * c1DeltaA s₁ s₂ i * c1DeltaA s₁ s₂ j * s₂ +
        (c1DeltaA s₁ s₂ i * c1DeltaB s₁ s₂ j + c1DeltaA s₁ s₂ j * c1DeltaB s₁ s₂ i) * s₁ +
        2 * c1DeltaB s₁ s₂ i * c1DeltaB s₁ s₂ j := fun i j => by
    rw [c1_delta_lin (by dsimp only [s₁, s₂]; ring : r₁ ^ 2 = s₁ * r₁ - s₂) i,
      c1_delta_lin (by dsimp only [s₁, s₂]; ring : r₂ ^ 2 = s₁ * r₂ - s₂) j,
      c1_delta_lin (by dsimp only [s₁, s₂]; ring : r₁ ^ 2 = s₁ * r₁ - s₂) j,
      c1_delta_lin (by dsimp only [s₁, s₂]; ring : r₂ ^ 2 = s₁ * r₂ - s₂) i]
    linear_combination (-(c1DeltaA s₁ s₂ i * c1DeltaB s₁ s₂ j) -
      c1DeltaA s₁ s₂ j * c1DeltaB s₁ s₂ i) * (rfl : r₁ + r₂ = s₁) -
      2 * c1DeltaA s₁ s₂ i * c1DeltaA s₁ s₂ j * (rfl : r₁ * r₂ = s₂)
  have hm4 : ∀ a b : ℚ, Δ ^ 4 * (a * b) = a * (Δ ^ 4 * b) := fun _ _ => by ring
  refine c1_fin4_sym (fun i j h => by
      rw [add_comm, show ∀ X Y : Fin 4 → ℚ, rkummerBiquad45 j i X Y = rkummerBiquad45 i j X Y from
        fun _ _ => by fin_cases i <;> fin_cases j <;> rfl]; exact h)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    (rw [hX_eq, hY_eq, hlhs]
     dsimp only [rkummerBiquad45, rkummerB11_45, rkummerB12_45, rkummerB13_45, rkummerB14_45,
       rkummerB22_45, rkummerB23_45, rkummerB24_45, rkummerB33_45, rkummerB34_45, rkummerB44_45]
     conv_rhs =>
       rw [mul_assoc]; arg 2
       simp only [mul_add, mul_sub, hm4, c1_lift_sym hΔ2 hp hw, c1_lift_diag hΔ2 hw]
     dsimp only [c1DeltaA, c1DeltaB, c1Val, c1E, c1Add, c1Sym, c1Diag, D2, P_num, W_num]
     clear_value s₁ s₂; ring)

end SingmastersConjecture
