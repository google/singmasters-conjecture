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

public import SingmastersConjecture.FourFive.Jacobian.Kummer.BiquadDegLeOne.Common

@[expose] public section

namespace SingmastersConjecture

open Polynomial

set_option maxHeartbeats 2500000 in
-- Polynomial identities (including ten 4-variable biquadratic `ring` checks) for coprime deg-2/1.
theorem j45_biquad_deg2_deg1_coprime_algebra (a₁ b₁ : Polynomial ℚ)
    (hred1 : IsReducedMumford45 a₁ b₁) (hdeg1 : a₁.natDegree = 2)
    (v y₂ : ℚ) (hy2 : y₂ ^ 2 = (curvePoly45 ℚ).eval v) (hav : a₁.eval v ≠ 0) :
    let s₁ := -a₁.coeff 1
    let s₂ := a₁.coeff 0
    let av := a₁.eval v
    let E₁ := s₁ + v
    let E₂ := s₂ + s₁ * v
    let E₃ := s₂ * v
    let H_p := Polynomial.C av * b₁ + Polynomial.C (y₂ - b₁.eval v) * a₁
    let H_m := Polynomial.C av * b₁ + Polynomial.C (-y₂ - b₁.eval v) * a₁
    let c₂p := H_p.coeff 2
    let c₁p := H_p.coeff 1
    let c₀p := H_p.coeff 0
    let c₂m := H_m.coeff 2
    let c₁m := H_m.coeff 1
    let c₀m := H_m.coeff 0
    let z : Fin 4 → ℚ :=
      ![5 * av ^ 2, c₂p ^ 2 - 5 * av ^ 2 * E₁,
        -25 * av ^ 2 - 2 * c₂p * c₁p - E₁ * (c₂p ^ 2 - 5 * av ^ 2 * E₁) - 5 * av ^ 2 * E₂,
        5 * E₁ * E₂ * av ^ 2 - E₂ * c₂p ^ 2 + c₁p ^ 2]
    let w : Fin 4 → ℚ :=
      ![5 * av ^ 2, c₂m ^ 2 - 5 * av ^ 2 * E₁,
        -25 * av ^ 2 - 2 * c₂m * c₁m - E₁ * (c₂m ^ 2 - 5 * av ^ 2 * E₁) - 5 * av ^ 2 * E₂,
        5 * E₁ * E₂ * av ^ 2 - E₂ * c₂m ^ 2 + c₁m ^ 2]
    a₁ * (Polynomial.X - Polynomial.C v) =
      Polynomial.X ^ 3 - Polynomial.C E₁ * Polynomial.X ^ 2 +
        Polynomial.C E₂ * Polynomial.X - Polynomial.C E₃ ∧
    (H_p = Polynomial.C c₂p * Polynomial.X ^ 2 + Polynomial.C c₁p * Polynomial.X +
      Polynomial.C c₀p ∧
     H_m = Polynomial.C c₂m * Polynomial.X ^ 2 + Polynomial.C c₁m * Polynomial.X +
       Polynomial.C c₀m) ∧
    (a₁ ∣ H_p - Polynomial.C av * b₁ ∧
     (Polynomial.X - Polynomial.C v) ∣ H_p - Polynomial.C av * Polynomial.C y₂ ∧
     a₁ * (Polynomial.X - Polynomial.C v) ∣ Polynomial.C (av ^ 2) * curvePoly45 ℚ - H_p ^ 2) ∧
    (a₁ ∣ H_m - Polynomial.C av * b₁ ∧
     (Polynomial.X - Polynomial.C v) ∣ H_m - Polynomial.C av * (-Polynomial.C y₂) ∧
     a₁ * (Polynomial.X - Polynomial.C v) ∣ Polynomial.C (av ^ 2) * curvePoly45 ℚ - H_m ^ 2) ∧
    (∀ i j : Fin 4,
      z i * w j + z j * w i =
        2 * (25 * av ^ 2) * rkummerBiquad45 i j (rkummerRat45 a₁ b₁) ![0, 1, v, v ^ 2]) := by
  intro s₁ s₂ av E₁ E₂ E₃ H_p H_m c₂p c₁p c₀p c₂m c₁m c₀m z w
  rcases hred1 with ⟨ha₁_monic, _, hb₁_lt, ha₁_dvd⟩
  let β₁ := b₁.coeff 1; let β₀ := b₁.coeff 0
  have ha₁_deg : a₁.degree = (2 : ℕ) := by rw [degree_eq_natDegree ha₁_monic.ne_zero, hdeg1]
  have ha₁_eq : a₁ = X ^ 2 - C s₁ * X + C s₂ := poly_monic_deg2_eq ha₁_monic hdeg1
  have hb₁_eq : b₁ = C β₁ * X + C β₀ := poly_deg_lt2_eq (ha₁_deg ▸ hb₁_lt)
  have hav_eq : av = v ^ 2 - s₁ * v + s₂ := by dsimp only [av]; rw [ha₁_eq]; simp
  have hb₁_v : b₁.eval v = β₁ * v + β₀ := by rw [hb₁_eq]; simp
  let A₁ := s₁ ^ 4 - 3 * s₁ ^ 2 * s₂ - 5 * s₁ ^ 2 + s₂ ^ 2 + 5 * s₂ + 4
  let A₀ := -s₁ ^ 3 * s₂ + 2 * s₁ * s₂ ^ 2 + 5 * s₁ * s₂ + 5
  let R₁ := 5 * A₁ - s₁ * β₁ ^ 2 - 2 * β₁ * β₀; let R₀ := 5 * A₀ + s₂ * β₁ ^ 2 - β₀ ^ 2
  have hrem0 : C R₁ * X + C R₀ = 0 := by
    let qp : Polynomial ℚ := C 5 * X ^ 3 + C (5 * s₁) * X ^ 2 +
      C (5 * s₁ ^ 2 - 5 * s₂ - 25) * X + C (5 * s₁ ^ 3 - 10 * s₁ * s₂ - 25 * s₁ - β₁ ^ 2)
    have hid : curvePoly45 ℚ - b₁ ^ 2 - a₁ * qp = C R₁ * X + C R₀ := by
      rw [ha₁_eq, hb₁_eq]
      simp only [curvePoly45, polyF45, qp, R₁, R₀, A₁, A₀, C_add, C_sub, C_mul, C_pow, C_neg,
        map_ofNat]; ring
    exact eq_zero_of_dvd_of_degree_lt (hid ▸ dvd_sub ha₁_dvd (dvd_mul_right a₁ qp))
      (by rw [ha₁_deg]; compute_degree!)
  have hR₁ : R₁ = 0 := by simpa using congrArg (fun p : Polynomial ℚ => p.coeff 1) hrem0
  have hR₀ : R₀ = 0 := by simpa using congrArg (fun p : Polynomial ℚ => p.coeff 0) hrem0
  let x₄ := (1 / 5 : ℚ) * β₁ ^ 2 - s₁ * (s₁ ^ 2 - s₂ - 5)
  let q := x₄ + s₁ * (s₁ ^ 2 - s₂ - 5); let q11 := A₁ - s₁ * q; let q02 := A₀ + s₂ * q
  have hq20 : β₁ ^ 2 = 5 * q := by dsimp only [q, x₄]; ring
  have hq11 : 2 * β₁ * β₀ = 5 * q11 := by dsimp only [q11]; linear_combination -hR₁ - s₁ * hq20
  have hq02 : β₀ ^ 2 = 5 * q02 := by dsimp only [q02]; linear_combination -hR₀ + s₂ * hq20
  have hcop : IsCoprime a₁ (X - C v) := by
    refine ⟨C av⁻¹, -C av⁻¹ * (X - C (s₁ - v)), ?_⟩
    rw [show C av⁻¹ * a₁ + -C av⁻¹ * (X - C (s₁ - v)) * (X - C v) = C av⁻¹ * C av by
        rw [ha₁_eq, hav_eq]; simp only [C_add, C_sub, C_mul, C_pow]; ring,
      ← C_mul, inv_mul_cancel₀ hav, map_one]
  let U := v * β₁ + β₀; let V := (v ^ 2 + s₂) * β₁ + s₁ * β₀
  have hH_all : ∀ σ : ℚ, σ ^ 2 = (curvePoly45 ℚ).eval v →
      let H := C av * b₁ + C (σ - b₁.eval v) * a₁
      (H.coeff 2 = -U + σ ∧ H.coeff 1 = V - s₁ * σ) ∧
      H = C (H.coeff 2) * X ^ 2 + C (H.coeff 1) * X + C (H.coeff 0) ∧
      (a₁ ∣ H - C av * b₁ ∧ (X - C v) ∣ H - C av * C σ ∧
        a₁ * (X - C v) ∣ C (av ^ 2) * curvePoly45 ℚ - H ^ 2) := by
    intro σ hσ H
    have hform : H = C (-U + σ) * X ^ 2 + C (V - s₁ * σ) * X + C (av * β₀ + s₂ * (σ - U)) := by
      dsimp only [H, U, V]; rw [hb₁_v, ha₁_eq, hb₁_eq, hav_eq]
      simp only [C_add, C_sub, C_mul, C_pow, C_neg]; ring
    obtain ⟨hc2, hc1, hc0⟩ : H.coeff 2 = _ ∧ H.coeff 1 = _ ∧ H.coeff 0 = _ := by
      rw [hform]; exact poly_quad_coeffs _ _ _
    have ha1_H : a₁ ∣ H - C av * b₁ := ⟨C (σ - b₁.eval v), by dsimp only [H]; ring⟩
    have hH_ev : H.eval v = av * σ := by
      dsimp only [H, av]; simp only [eval_add, eval_mul, eval_C]; ring
    refine ⟨⟨hc2, hc1⟩, by rw [hc2, hc1, hc0]; exact hform, ha1_H,
      by rw [dvd_iff_isRoot, IsRoot.def, eval_sub, eval_mul, eval_C, eval_C, hH_ev, sub_self],
      hcop.mul_dvd (by
        rw [show C (av ^ 2) * curvePoly45 ℚ - H ^ 2 =
          C (av ^ 2) * (curvePoly45 ℚ - b₁ ^ 2) - (H - C av * b₁) * (H + C av * b₁) by
          rw [C_pow]; ring]
        exact dvd_sub (dvd_mul_of_dvd_right ha₁_dvd _) (dvd_mul_of_dvd_left ha1_H _))
        (by
          rw [dvd_iff_isRoot, IsRoot.def, eval_sub, eval_mul, eval_pow, eval_C, hH_ev, ← hσ]
          ring)⟩
  obtain ⟨⟨hc₂p, hc₁p⟩, hHp_canon, hHp_dvds⟩ := hH_all y₂ hy2
  obtain ⟨⟨hc₂m, hc₁m⟩, hHm_canon, hHm_dvds⟩ := hH_all (-y₂) (by rw [neg_sq]; exact hy2)
  rw [map_neg] at hHm_dvds
  refine ⟨by rw [ha₁_eq]; dsimp only [E₁, E₂, E₃]; simp only [C_add, C_mul]; ring,
    ⟨hHp_canon, hHm_canon⟩, hHp_dvds, hHm_dvds, ?_⟩
  let F₅ := v ^ 5 - 5 * v ^ 3 + 4 * v + 5
  have hy2' : y₂ ^ 2 = 5 * F₅ := hy2.trans (curvePoly45_eval v)
  let U2 := v ^ 2 * q + v * q11 + q02
  let twoUV := 2 * v * (v ^ 2 + s₂) * q + (v ^ 2 + s₂ + s₁ * v) * q11 + 2 * s₁ * q02
  let V2 := (v ^ 2 + s₂) ^ 2 * q + s₁ * (v ^ 2 + s₂) * q11 + s₁ ^ 2 * q02
  let A_lin : Fin 4 → ℚ :=
    ![av ^ 2, U2 + F₅ - av ^ 2 * E₁,
      -5 * av ^ 2 + twoUV + (2 * s₁ - E₁) * F₅ - E₁ * (U2 - av ^ 2 * E₁) - av ^ 2 * E₂,
      E₁ * E₂ * av ^ 2 - E₂ * U2 + V2 + (s₁ ^ 2 - E₂) * F₅]
  let α : Fin 4 → ℚ := ![0, v, s₂, s₂ * (s₁ - v)]
  let γ : Fin 4 → ℚ := ![0, 1, s₁ - v, s₁ ^ 2 - s₁ * v - s₂]
  let BB (a b : Fin 4) : ℚ :=
    4 * (α a * α b) * q + 2 * (α a * γ b + α b * γ a) * q11 + 4 * (γ a * γ b) * q02
  let B_vec : Fin 4 → ℚ := fun i => -2 * (α i * β₁ + γ i * β₀)
  have hU2 : U ^ 2 = 5 * U2 := by
    dsimp only [U, U2]; linear_combination v ^ 2 * hq20 + v * hq11 + hq02
  have h2UV : 2 * (U * V) = 5 * twoUV := by
    dsimp only [U, V, twoUV]
    linear_combination 2 * v * (v ^ 2 + s₂) * hq20 + (v ^ 2 + s₂ + s₁ * v) * hq11 + 2 * s₁ * hq02
  have hV2 : V ^ 2 = 5 * V2 := by
    dsimp only [V, V2]
    linear_combination (v ^ 2 + s₂) ^ 2 * hq20 + s₁ * (v ^ 2 + s₂) * hq11 + s₁ ^ 2 * hq02
  have hsplit : ∀ (σ c₂ c₁ : ℚ), c₂ = -U + σ → c₁ = V - s₁ * σ → σ ^ 2 = 5 * F₅ →
      ∀ i : Fin 4, ![5 * av ^ 2, c₂ ^ 2 - 5 * av ^ 2 * E₁,
        -25 * av ^ 2 - 2 * c₂ * c₁ - E₁ * (c₂ ^ 2 - 5 * av ^ 2 * E₁) - 5 * av ^ 2 * E₂,
        5 * E₁ * E₂ * av ^ 2 - E₂ * c₂ ^ 2 + c₁ ^ 2] i = 5 * A_lin i + B_vec i * σ := by
    intro σ c₂ c₁ hc₂ hc₁ hσ i
    fin_cases i <;>
      dsimp only [A_lin, B_vec, α, γ, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    · ring
    · rw [hc₂]; dsimp only [U]; linear_combination hU2 + hσ
    · rw [hc₂, hc₁]; dsimp only [E₁, U, V]
      linear_combination h2UV - (s₁ + v) * hU2 + (2 * s₁ - (s₁ + v)) * hσ
    · rw [hc₂, hc₁]; dsimp only [E₂, U, V]
      linear_combination -(s₂ + s₁ * v) * hU2 + hV2 + (s₁ ^ 2 - (s₂ + s₁ * v)) * hσ
  have hz_sp : ∀ i, z i = 5 * A_lin i + B_vec i * y₂ := hsplit y₂ c₂p c₁p hc₂p hc₁p hy2'
  have hw_sp : ∀ i, w i = 5 * A_lin i - B_vec i * y₂ := fun i => by
    have := hsplit (-y₂) c₂m c₁m hc₂m hc₁m (by rw [neg_sq]; exact hy2') i; linarith
  have h10 : ∀ a b : Fin 4, a ≤ b → A_lin a * A_lin b - F₅ * BB a b =
      av ^ 2 * rkummerBiquad45 a b ![1, s₁, s₂, x₄] ![0, 1, v, v ^ 2] := by
    intro a b hab
    rw [show x₄ = q - s₁ * (s₁ ^ 2 - s₂ - 5) by dsimp only [q]; ring]
    fin_cases a <;> fin_cases b <;> first
      | (exfalso; revert hab; decide)
      | (dsimp only [A_lin, α, γ, BB, U2, twoUV, V2, q11, q02, A₁, A₀, F₅, E₁, E₂,
          rkummerBiquad45, rkummerB11_45, rkummerB12_45, rkummerB13_45, rkummerB14_45,
          rkummerB22_45, rkummerB23_45, rkummerB24_45, rkummerB33_45, rkummerB34_45, rkummerB44_45,
          rkummerSymPair45, rkummerDiagPair45, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; rw [hav_eq]; ring)
  intro i j
  have hBB : B_vec i * B_vec j = 5 * BB i j := by
    dsimp only [B_vec, BB]
    linear_combination 4 * (α i * α j) * hq20 + 2 * (α i * γ j + α j * γ i) * hq11 +
      4 * (γ i * γ j) * hq02
  have hzw : z i * w j + z j * w i = 50 * (A_lin i * A_lin j - F₅ * BB i j) := by
    rw [hz_sp i, hw_sp j, hz_sp j, hw_sp i]
    linear_combination -2 * y₂ ^ 2 * hBB - 2 * (5 * BB i j) * hy2'
  have hpoly : A_lin i * A_lin j - F₅ * BB i j =
      av ^ 2 * rkummerBiquad45 i j ![1, s₁, s₂, x₄] ![0, 1, v, v ^ 2] :=
    (le_total i j).elim (h10 i j) fun hji => by
      rw [biquad45_comm_ij, mul_comm (A_lin i), show BB i j = BB j i by dsimp only [BB]; ring]
      exact h10 j i hji
  rw [hzw, rkummerRat45_deg2 hdeg1]; linear_combination 50 * hpoly

end SingmastersConjecture
