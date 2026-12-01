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
public import SingmastersConjecture.FourFive.Jacobian.LocDefs
public import SingmastersConjecture.FourFive.Jacobian.ThreeSaturation.LocHelpers

@[expose] public section

namespace SingmastersConjecture

set_option maxHeartbeats 1000000 in
-- Newton-Hensel algebraic identities over ZLoc45 q require extra heartbeats.
theorem j45_case4_newton (q : ℕ) [Fact q.Prime]
    (a b : Polynomial ℚ) (hab : IsReducedMumford45 a b) (hdeg : a.natDegree = 2)
    (k : ℕ) (hk : 1 ≤ k) (c₁ c₀ : ZLoc45 q) (hc₁_nz : redZLoc45 q c₁ ≠ 0)
    (hc₁_eq : (c₁ : ℚ) = (q : ℚ) ^ k * (-a.coeff 1))
    (hc₀_eq : (c₀ : ℚ) = (q : ℚ) ^ k * a.coeff 0) :
    ∃ r₂ y₂ e_rem : ZLoc45 q,
      redZLoc45 q r₂ = redZLoc45 q c₀ * (redZLoc45 q c₁)⁻¹ ∧
      (y₂ : ℚ) = b.coeff 1 * (r₂ : ℚ) + b.coeff 0 ∧
      (e_rem : ℚ) = b.coeff 1 * ((q : ℚ) ^ k * (r₂ : ℚ) ^ 2 - (c₁ : ℚ) * (r₂ : ℚ) + (c₀ : ℚ)) ∧
      redZLoc45 q e_rem = 0 := by
  have hq_ne : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : q.Prime).ne_zero
  have hqk : (q : ℚ) ^ k ≠ 0 := pow_ne_zero k hq_ne
  set s₁ : ℚ := -a.coeff 1; set s₂ : ℚ := a.coeff 0
  set b₁ : ℚ := b.coeff 1; set b₀ : ℚ := b.coeff 0
  have ha_eq : a = Polynomial.X ^ 2 - Polynomial.C s₁ * Polynomial.X + Polynomial.C s₂ :=
    poly_deg2_eq hab.1 hdeg
  have hdega : a.degree = (2 : WithBot ℕ) := by
    rw [Polynomial.degree_eq_natDegree hab.1.ne_zero, hdeg]; rfl
  have hb_eq : b = Polynomial.C b₁ * Polynomial.X + Polynomial.C b₀ :=
    ts_poly_deg_lt2_eq (hdega ▸ hab.2.2.1)
  let q₂ : ℚ := 5 * s₁
  let q₁ : ℚ := 5 * s₁ ^ 2 - 5 * s₂ - 25
  let q₀ : ℚ := 5 * s₁ ^ 3 - 10 * s₁ * s₂ - 25 * s₁ - b₁ ^ 2
  let q_exp : Polynomial ℚ :=
    Polynomial.C 5 * Polynomial.X ^ 3 + Polynomial.C q₂ * Polynomial.X ^ 2 +
      Polynomial.C q₁ * Polynomial.X + Polynomial.C q₀
  let R : Polynomial ℚ := (curvePoly45 ℚ - b ^ 2) - a * q_exp
  have hR_eq : R = Polynomial.C (20 + s₁ * q₀ - s₂ * q₁ - 2 * b₁ * b₀) * Polynomial.X +
      Polynomial.C (25 - s₂ * q₀ - b₀ ^ 2) := by
    dsimp only [R]; rw [ha_eq, hb_eq]
    simp only [curvePoly45, polyF45, q_exp, q₂, q₁, q₀, map_ofNat, map_add, map_sub,
      map_mul, map_pow]; ring
  have hR_zero : R = 0 := by
    refine Polynomial.eq_zero_of_dvd_of_degree_lt (dvd_sub hab.2.2.2 (dvd_mul_right a q_exp)) ?_
    rw [hR_eq, hdega]
    exact lt_of_le_of_lt ((Polynomial.degree_add_le _ _).trans (max_le
      (Polynomial.degree_C_mul_X_le _) (Polynomial.degree_C_le.trans (by decide)))) (by decide)
  have hF_sub_b : curvePoly45 ℚ - b ^ 2 = a * q_exp := sub_eq_zero.mp hR_zero
  have h2b₁b₀ : 2 * b₁ * b₀ = 20 + s₁ * q₀ - s₂ * q₁ := by
    have h := congrArg (fun p : Polynomial ℚ => p.coeff 1) hR_zero
    rw [hR_eq] at h
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X,
      Polynomial.coeff_C, Polynomial.coeff_zero] at h
    norm_num at h; linarith
  have hb₀_sq : b₀ ^ 2 = 25 - s₂ * q₀ := by
    have h := congrArg (fun p : Polynomial ℚ => p.coeff 0) hR_zero
    rw [hR_eq] at h
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X,
      Polynomial.coeff_C, Polynomial.coeff_zero] at h
    norm_num at h; linarith
  have hcoe : ((2 : ZLoc45 q) : ℚ) = 2 ∧ ((4 : ZLoc45 q) : ℚ) = 4 ∧ ((5 : ZLoc45 q) : ℚ) = 5 ∧
      ((10 : ZLoc45 q) : ℚ) = 10 ∧ ((20 : ZLoc45 q) : ℚ) = 20 ∧ ((25 : ZLoc45 q) : ℚ) = 25 :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  let qA : ZLoc45 q := (q : ZLoc45 q)
  have hqA_mod : redZLoc45 q qA = 0 := by rw [map_natCast, ZMod.natCast_self]
  have hqk_mod : ∀ m : ℕ, 1 ≤ m → redZLoc45 q (qA ^ m) = 0 := fun m hm => by
    rw [map_pow, hqA_mod, zero_pow (by omega)]
  let U_A : ZLoc45 q := 5 * c₁ ^ 3 - 10 * qA ^ k * c₁ * c₀ - 25 * qA ^ (2 * k) * c₁
  let Q₁_A : ZLoc45 q := 5 * c₁ ^ 2 - 5 * qA ^ k * c₀ - 25 * qA ^ (2 * k)
  let W_A : ZLoc45 q := 20 * qA ^ (4 * k) + c₁ * U_A - qA ^ k * c₀ * Q₁_A
  let A₂ : ZLoc45 q := c₁ ^ 2 - 4 * qA ^ k * c₀
  let A₁ : ZLoc45 q := -(2 * c₁ * W_A + 4 * qA ^ k * (25 * qA ^ (4 * k) - c₀ * U_A))
  let A₀ : ZLoc45 q := W_A ^ 2
  have hA₂_nz : redZLoc45 q A₂ ≠ 0 := by
    simp only [A₂, map_sub, map_pow, map_mul, map_ofNat, hqk_mod k hk, mul_zero, zero_mul,
      sub_zero]
    exact pow_ne_zero 2 hc₁_nz
  obtain ⟨A2_inv, _, hA2_mul, _⟩ := zloc_inv_of_red_ne_zero hA₂_nz
  let B : ℚ := (q : ℚ) ^ (3 * k) * b₁ ^ 2
  have hs₁_eq : s₁ = (c₁ : ℚ) / (q : ℚ) ^ k := by field_simp; linarith [hc₁_eq]
  have hs₂_eq : s₂ = (c₀ : ℚ) / (q : ℚ) ^ k := by field_simp; linarith [hc₀_eq]
  have hB_quad0 : (A₂ : ℚ) * B ^ 2 + (A₁ : ℚ) * B + (A₀ : ℚ) = 0 := by
    have hid : (20 + s₁ * q₀ - s₂ * q₁) ^ 2 - 4 * b₁ ^ 2 * (25 - s₂ * q₀) = 0 := by
      rw [← h2b₁b₀, ← hb₀_sq]; ring
    have hdiff : (A₂ : ℚ) * B ^ 2 + (A₁ : ℚ) * B + (A₀ : ℚ) =
        (q : ℚ) ^ (8 * k) * ((20 + s₁ * q₀ - s₂ * q₁) ^ 2 - 4 * b₁ ^ 2 * (25 - s₂ * q₀)) := by
      dsimp only [A₂, A₁, A₀, W_A, Q₁_A, U_A, B, q₀, q₁, qA]
      push_cast; rw [hs₁_eq, hs₂_eq]
      have hp : ∀ n, (q : ℚ) ^ (n * k) = ((q : ℚ) ^ k) ^ n := fun n => by
        rw [← pow_mul, mul_comm n k]
      rw [hp 2, hp 3, hp 4, hp 8]; simp only [hcoe]; field_simp; ring
    rw [hdiff, hid, mul_zero]
  have hB_mem : B ∈ ZLoc45 q := zloc_quad_integral (β₁ := A₁ * A2_inv) (β₀ := A₀ * A2_inv) <| by
    have h1 : (A₂ : ℚ) * (A2_inv : ℚ) = 1 := by simpa using congrArg Subtype.val hA2_mul
    push_cast; linear_combination (A2_inv : ℚ) * hB_quad0 - B ^ 2 * h1
  let B_loc : ZLoc45 q := ⟨B, hB_mem⟩
  obtain ⟨c1_inv, _, hc1_mul, hc1_inv_mod⟩ := zloc_inv_of_red_ne_zero hc₁_nz
  let α : ZLoc45 q → ZLoc45 q := fun r => qA ^ k * r ^ 2 - c₁ * r + c₀
  let α' : ZLoc45 q → ZLoc45 q := fun r => 2 * qA ^ k * r - c₁
  have hα'_inv : ∀ r : ZLoc45 q, ∃ d : ZLoc45 q, α' r * d = 1 := fun r => by
    have hnz : redZLoc45 q (α' r) ≠ 0 := by
      simp only [α', map_sub, map_mul, map_ofNat, hqk_mod k hk, mul_zero, zero_mul, zero_sub]
      exact neg_ne_zero.mpr hc₁_nz
    obtain ⟨d, _, hd, _⟩ := zloc_inv_of_red_ne_zero hnz; exact ⟨d, hd⟩
  have hstep : ∀ r δ d : ZLoc45 q, α' r * d = 1 →
      α (r - δ * d) = α r - δ + qA ^ k * (δ * d) ^ 2 := fun r δ d hd => by
    dsimp only [α, α'] at hd ⊢; linear_combination -δ * hd
  let r₀ : ZLoc45 q := c₀ * c1_inv
  have hα₀ : α r₀ = qA ^ k * r₀ ^ 2 := by
    dsimp only [α, r₀]; linear_combination -c₀ * hc1_mul
  obtain ⟨d₀, hd₀⟩ := hα'_inv r₀
  let r₁ : ZLoc45 q := r₀ - qA ^ k * r₀ ^ 2 * d₀
  let u₁ : ZLoc45 q := (r₀ ^ 2 * d₀) ^ 2
  have hα₁ : α r₁ = qA ^ (3 * k) * u₁ := by
    rw [show r₁ = r₀ - (qA ^ k * r₀ ^ 2) * d₀ from rfl, hstep _ _ _ hd₀, hα₀, sub_self, zero_add]
    dsimp only [u₁]; rw [show 3 * k = k + (k + k) by omega, pow_add, pow_add]; ring
  obtain ⟨d₁, hd₁⟩ := hα'_inv r₁
  let r₂ : ZLoc45 q := r₁ - qA ^ (3 * k) * u₁ * d₁
  let u₂ : ZLoc45 q := (u₁ * d₁) ^ 2
  have hα₂ : α r₂ = qA ^ (7 * k) * u₂ := by
    rw [show r₂ = r₁ - (qA ^ (3 * k) * u₁) * d₁ from rfl, hstep _ _ _ hd₁, hα₁, sub_self, zero_add]
    dsimp only [u₂]; rw [show 7 * k = k + (3 * k + 3 * k) by omega, pow_add, pow_add]; ring
  have hr₂_mod : redZLoc45 q r₂ = redZLoc45 q c₀ * (redZLoc45 q c₁)⁻¹ := by
    simp only [r₂, r₁, r₀, map_sub, map_mul, hqk_mod k hk, hqk_mod (3 * k) (by omega),
      zero_mul, sub_zero, hc1_inv_mod]
  let Q_r2 : ZLoc45 q :=
    5 * qA ^ (3 * k) * r₂ ^ 3 + 5 * qA ^ (2 * k) * c₁ * r₂ ^ 2 +
      (5 * qA ^ k * c₁ ^ 2 - 5 * qA ^ (2 * k) * c₀ - 25 * qA ^ (3 * k)) * r₂ + (U_A - B_loc)
  have hα₂Q : (q : ℚ) ^ k * (r₂ : ℚ) ^ 2 - (c₁ : ℚ) * (r₂ : ℚ) + (c₀ : ℚ) =
      (q : ℚ) ^ (7 * k) * (u₂ : ℚ) := by
    simpa [α, qA] using congrArg Subtype.val hα₂
  have ha_ev : (q : ℚ) ^ k * a.eval (r₂ : ℚ) = (q : ℚ) ^ (7 * k) * (u₂ : ℚ) := by
    rw [ha_eq]
    simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_mul, Polynomial.eval_C, hs₁_eq, hs₂_eq]
    rw [← hα₂Q]; field_simp
  have hQ_ev : (q : ℚ) ^ (3 * k) * q_exp.eval (r₂ : ℚ) = (Q_r2 : ℚ) := by
    dsimp only [Q_r2, U_A, B_loc, B, q_exp, q₂, q₁, q₀, qA]
    simp only [map_mul, map_sub, map_pow, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_sub,
      Subring.coe_add, Subring.coe_mul, SubmonoidClass.coe_pow, SubringClass.coe_natCast,
      AddSubgroupClass.coe_sub, hs₁_eq, hs₂_eq]
    have hp : ∀ n, (q : ℚ) ^ (n * k) = ((q : ℚ) ^ k) ^ n := fun n => by
      rw [← pow_mul, mul_comm n k]
    rw [hp 2, hp 3]; simp only [hcoe]; field_simp
  let y₂_Q : ℚ := b₁ * (r₂ : ℚ) + b₀
  have hy₂_sq : y₂_Q ^ 2 =
      (curvePoly45 ℚ).eval (r₂ : ℚ) - (q : ℚ) ^ (3 * k) * (u₂ : ℚ) * (Q_r2 : ℚ) := by
    have hev := congrArg (Polynomial.eval (r₂ : ℚ)) hF_sub_b
    have hbev : b.eval (r₂ : ℚ) = y₂_Q := by rw [hb_eq]; simp [y₂_Q]
    simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_mul, hbev] at hev
    have hprod : (q : ℚ) ^ (4 * k) * ((curvePoly45 ℚ).eval (r₂ : ℚ) - y₂_Q ^ 2) =
        (q : ℚ) ^ (4 * k) * ((q : ℚ) ^ (3 * k) * (u₂ : ℚ) * (Q_r2 : ℚ)) := by
      rw [hev]
      calc (q : ℚ) ^ (4 * k) * (a.eval (r₂ : ℚ) * q_exp.eval (r₂ : ℚ))
          = ((q : ℚ) ^ k * a.eval (r₂ : ℚ)) * ((q : ℚ) ^ (3 * k) * q_exp.eval (r₂ : ℚ)) := by
            rw [show 4 * k = k + 3 * k by omega, pow_add]; ring
        _ = (q : ℚ) ^ (7 * k) * (u₂ : ℚ) * (Q_r2 : ℚ) := by rw [ha_ev, hQ_ev]
        _ = (q : ℚ) ^ (4 * k) * ((q : ℚ) ^ (3 * k) * (u₂ : ℚ) * (Q_r2 : ℚ)) := by
            rw [show 7 * k = 4 * k + 3 * k by omega, pow_add]; ring
    linarith [mul_left_cancel₀ (pow_ne_zero (4 * k) hq_ne) hprod]
  let y₂_sq_loc : ZLoc45 q :=
    5 * (r₂ ^ 5 - 5 * r₂ ^ 3 + 4 * r₂ + 5) - qA ^ (3 * k) * u₂ * Q_r2
  have hy₂_mem : y₂_Q ∈ ZLoc45 q := zloc_quad_integral (β₁ := 0) (β₀ := -y₂_sq_loc) <| by
    dsimp only [y₂_sq_loc, qA]; push_cast; simp only [hcoe]
    have hF : (curvePoly45 ℚ).eval (r₂ : ℚ) =
        5 * ((r₂ : ℚ) ^ 5 - 5 * (r₂ : ℚ) ^ 3 + 4 * (r₂ : ℚ) + 5) := by
      simp [curvePoly45, polyF45]
    linarith [hy₂_sq, hF]
  let e_rat : ℚ := b₁ * ((q : ℚ) ^ k * (r₂ : ℚ) ^ 2 - (c₁ : ℚ) * (r₂ : ℚ) + (c₀ : ℚ))
  let e_sq_loc : ZLoc45 q := qA * (B_loc * qA ^ (11 * k - 1) * u₂ ^ 2)
  have he_sq : e_rat ^ 2 = (e_sq_loc : ℚ) := by
    dsimp only [e_rat, e_sq_loc, B_loc, B, qA]; rw [hα₂Q]; push_cast
    have hp : (q : ℚ) ^ (14 * k) = (q : ℚ) ^ (3 * k) * ((q : ℚ) * (q : ℚ) ^ (11 * k - 1)) := by
      rw [show 14 * k = 3 * k + (1 + (11 * k - 1)) by omega, pow_add, pow_add, pow_one]
    calc (b₁ * ((q : ℚ) ^ (7 * k) * (u₂ : ℚ))) ^ 2
        = b₁ ^ 2 * (q : ℚ) ^ (14 * k) * (u₂ : ℚ) ^ 2 := by
          rw [mul_pow, mul_pow, ← pow_mul, show 7 * k * 2 = 14 * k by omega]; ring
      _ = _ := by rw [hp]; ring
  have he_mem : e_rat ∈ ZLoc45 q := zloc_quad_integral (β₁ := 0) (β₀ := -e_sq_loc) <| by
    push_cast; linarith [he_sq]
  refine ⟨r₂, ⟨y₂_Q, hy₂_mem⟩, ⟨e_rat, he_mem⟩, hr₂_mod, rfl, rfl, ?_⟩
  have hsq : (⟨e_rat, he_mem⟩ : ZLoc45 q) ^ 2 = e_sq_loc := Subtype.ext (by push_cast; exact he_sq)
  exact sq_eq_zero_iff.mp <| by
    rw [← map_pow, hsq]; dsimp only [e_sq_loc]; rw [map_mul, hqA_mod, zero_mul]

set_option maxHeartbeats 1000000 in
-- Case 4 saturation witness over ZLoc45 q combines several polynomial identities.
theorem j45_saturation_case4_witness (q : ℕ) [Fact q.Prime] [Fact ((5 : ZMod q) ≠ 0)]
    (h2 : (2 : ZMod q) ≠ 0) (hsf : Squarefree (polyF45 (ZMod q)))
    (a b : Polynomial ℚ) (hab : IsReducedMumford45 a b) (hdeg : a.natDegree = 2)
    (k : ℕ) (hk : 1 ≤ k) (c₁ c₀ : ZLoc45 q) (hc₁_nz : redZLoc45 q c₁ ≠ 0)
    (hc₁_eq : (c₁ : ℚ) = (q : ℚ) ^ k * (-a.coeff 1))
    (hc₀_eq : (c₀ : ℚ) = (q : ℚ) ^ k * a.coeff 0)
    (a₀ : Polynomial (ZLoc45 q))
    (ha₀_def : a₀ = Polynomial.C ((q : ZLoc45 q) ^ k) * Polynomial.X ^ 2 -
      Polynomial.C c₁ * Polynomial.X + Polynomial.C c₀) :
    a₀.map (redZLoc45 q) ≠ 0 ∧
    ∃ u : CoordRing45Loc q, coordRing45LocToMod q u = 1 ∧
      ⟨a₀, 0⟩ * u ∈ Ideal.comap (coordRing45LocToQ q) (j45MumfordIdeal a b) *
        Ideal.comap (coordRing45LocToQ q) (j45MumfordIdeal a (-b)) := by
  obtain ⟨r₂, y₂, e_rem, hr₂_mod, hy₂_eq, he_eq, he_mod⟩ :=
    j45_case4_newton q a b hab hdeg k hk c₁ c₀ hc₁_nz hc₁_eq hc₀_eq
  have hq_ne : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : q.Prime).ne_zero
  have h5_nz : (5 : ZMod q) ≠ 0 := Fact.out
  let qA : ZLoc45 q := (q : ZLoc45 q)
  have hqA_ne : qA ≠ 0 := fun h0 => hq_ne (by simpa [qA] using congrArg Subtype.val h0)
  have : IsDomain (ZLoc45 q) := Function.Injective.isDomain (ZLoc45 q).subtype Subtype.val_injective
  set c₁_bar := redZLoc45 q c₁; set c₀_bar := redZLoc45 q c₀
  set r₀_bar := redZLoc45 q r₂; set y₂_bar := redZLoc45 q y₂
  set a₀_bar := a₀.map (redZLoc45 q)
  have hqA_mod : redZLoc45 q qA = 0 := by rw [map_natCast, ZMod.natCast_self]
  have hqk_mod : redZLoc45 q (qA ^ k) = 0 := by rw [map_pow, hqA_mod, zero_pow (by omega)]
  have ha₀_bar_eq : a₀_bar = -Polynomial.C c₁_bar * Polynomial.X + Polynomial.C c₀_bar := by
    dsimp only [a₀_bar]; rw [ha₀_def]
    simp [c₁_bar, c₀_bar, show k ≠ 0 by omega]
  have ha₀_bar_nz : a₀_bar ≠ 0 := fun h0 => hc₁_nz <| by
    have := congrArg (fun p : Polynomial (ZMod q) => p.coeff 1) h0
    rw [ha₀_bar_eq, ← Polynomial.C_neg] at this; simpa using this
  have ha₀_bar_fac : a₀_bar = -Polynomial.C c₁_bar * (Polynomial.X - Polynomial.C r₀_bar) := by
    have hc₀ : c₀_bar = c₁_bar * r₀_bar := by
      rw [hr₂_mod, mul_left_comm, mul_inv_cancel₀ hc₁_nz, mul_one]
    rw [ha₀_bar_eq, hc₀, Polynomial.C_mul]; ring
  set b₁ := b.coeff 1; set b₀ := b.coeff 0
  have ha_eq : a = Polynomial.X ^ 2 - Polynomial.C (-a.coeff 1) * Polynomial.X +
      Polynomial.C (a.coeff 0) := poly_deg2_eq hab.1 hdeg
  have hdega : a.degree = (2 : WithBot ℕ) := by
    rw [Polynomial.degree_eq_natDegree hab.1.ne_zero, hdeg]; rfl
  have hb_eq : b = Polynomial.C b₁ * Polynomial.X + Polynomial.C b₀ :=
    ts_poly_deg_lt2_eq (hdega ▸ hab.2.2.1)
  set a₀Q := a₀.map (ZLoc45 q).subtype
  have ha₀Q_coeff : a₀Q = Polynomial.C ((q : ℚ) ^ k) * Polynomial.X ^ 2 -
      Polynomial.C (c₁ : ℚ) * Polynomial.X + Polynomial.C (c₀ : ℚ) := by
    dsimp only [a₀Q]; rw [ha₀_def]; simp
  have ha₀Q_eq : a₀Q = Polynomial.C ((q : ℚ) ^ k) * a := by
    rw [ha₀Q_coeff, hc₁_eq, hc₀_eq]; conv_rhs => rw [ha_eq]
    simp only [Polynomial.C_mul]; ring
  have ha_of_a₀Q : a = Polynomial.C (((q : ℚ) ^ k)⁻¹) * a₀Q := by
    rw [ha₀Q_eq, ← mul_assoc, ← Polynomial.C_mul, inv_mul_cancel₀ (pow_ne_zero k hq_ne),
      Polynomial.C_1, one_mul]
  set Isat := Ideal.comap (coordRing45LocToQ q) (j45MumfordIdeal a b)
  set Ibarsat := Ideal.comap (coordRing45LocToQ q) (j45MumfordIdeal a (-b))
  have ha₀_in : ∀ b' : Polynomial ℚ, (⟨a₀, 0⟩ : CoordRing45Loc q) ∈
      Ideal.comap (coordRing45LocToQ q) (j45MumfordIdeal a b') := fun b' => by
    rw [Ideal.mem_comap,
      show coordRing45LocToQ q ⟨a₀, 0⟩ = ⟨a₀Q, 0⟩ by simp [coordRing45LocToQ, a₀Q], ha₀Q_eq,
      show (⟨Polynomial.C ((q : ℚ) ^ k) * a, 0⟩ : CoordRing45 ℚ) =
        ⟨Polynomial.C ((q : ℚ) ^ k), 0⟩ * ⟨a, 0⟩ by apply QuadraticAlgebra.ext <;> simp]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert _ _))
  let z_im : Polynomial (ZLoc45 q) :=
    Polynomial.C (qA ^ k) * Polynomial.X + Polynomial.C (qA ^ k * r₂ - c₁)
  let z_re : Polynomial (ZLoc45 q) :=
    Polynomial.C (-qA ^ k * y₂) * Polynomial.X +
      Polynomial.C ((c₁ - qA ^ k * r₂) * y₂ + e_rem)
  let z_A : CoordRing45Loc q := ⟨z_re, z_im⟩
  let z_A' : CoordRing45Loc q := ⟨z_re, -z_im⟩
  let z_imQ := z_im.map (ZLoc45 q).subtype
  let z_reQ := z_re.map (ZLoc45 q).subtype
  have hz_reQ : z_reQ = -z_imQ * b + Polynomial.C b₁ * a₀Q := by
    dsimp only [z_reQ, z_imQ, z_re, z_im]; rw [ha₀Q_coeff]; conv_rhs => rw [hb_eq]
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X]
    simp only [map_add (ZLoc45 q).subtype, map_sub (ZLoc45 q).subtype,
      map_neg (ZLoc45 q).subtype, map_mul (ZLoc45 q).subtype,
      map_pow (ZLoc45 q).subtype, map_natCast (ZLoc45 q).subtype,
      Subring.coe_subtype, qA, hy₂_eq, he_eq, Polynomial.C_add, Polynomial.C_sub,
      Polynomial.C_mul, Polynomial.C_neg, Polynomial.C_pow]
    ring
  have hzA_mem : z_A ∈ Isat := by
    rw [Ideal.mem_comap, show coordRing45LocToQ q z_A =
        ⟨z_imQ, 0⟩ * ⟨-b, 1⟩ + ⟨Polynomial.C b₁, 0⟩ * ⟨a₀Q, 0⟩ by
      apply QuadraticAlgebra.ext <;> simp [coordRing45LocToQ, z_A, z_reQ, z_imQ, hz_reQ]]
    have h2' : (⟨a₀Q, 0⟩ : CoordRing45 ℚ) ∈ j45MumfordIdeal a b := by
      simpa [coordRing45LocToQ, a₀Q] using Ideal.mem_comap.mp (ha₀_in b)
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert_of_mem _ rfl)))
      (Ideal.mul_mem_left _ _ h2')
  have hzA'_mem : z_A' ∈ Ibarsat := by
    rw [Ideal.mem_comap, show coordRing45LocToQ q z_A' =
        ⟨-z_imQ, 0⟩ * ⟨-(-b), 1⟩ + ⟨Polynomial.C b₁, 0⟩ * ⟨a₀Q, 0⟩ by
      apply QuadraticAlgebra.ext <;> simp [coordRing45LocToQ, z_A', z_reQ, z_imQ, hz_reQ]]
    have h2' : (⟨a₀Q, 0⟩ : CoordRing45 ℚ) ∈ j45MumfordIdeal a (-b) := by
      simpa [coordRing45LocToQ, a₀Q] using Ideal.mem_comap.mp (ha₀_in (-b))
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert_of_mem _ rfl)))
      (Ideal.mul_mem_left _ _ h2')
  have hz_im_mod : z_im.map (redZLoc45 q) = -Polynomial.C c₁_bar := by
    simp [z_im, hqA_mod, zero_pow (show k ≠ 0 by omega), c₁_bar]
  have hz_re_mod : z_re.map (redZLoc45 q) = Polynomial.C (c₁_bar * y₂_bar) := by
    simp [z_re, hqA_mod, zero_pow (show k ≠ 0 by omega), he_mod, c₁_bar, y₂_bar]
  refine ⟨ha₀_bar_nz, ?_⟩
  by_cases hy₂_0 : y₂_bar = 0
  · let pA : Polynomial (ZLoc45 q) := z_re ^ 2 - curvePoly45 (ZLoc45 q) * z_im ^ 2
    have hpA_mem : (⟨pA, 0⟩ : CoordRing45Loc q) ∈ Isat * Ibarsat := by
      have hz_prod : z_A * z_A' = ⟨pA, 0⟩ := by
        apply QuadraticAlgebra.ext <;> simp [z_A, z_A', pA] <;> ring
      exact hz_prod ▸ Ideal.mul_mem_mul hzA_mem hzA'_mem
    rcases hab.2.2.2 with ⟨qQ, hqQ⟩
    let hQ : Polynomial ℚ := Polynomial.C (b₁ ^ 2) * a₀Q - 2 * z_imQ * b * Polynomial.C b₁ -
      Polynomial.C (((q : ℚ) ^ k)⁻¹) * qQ * z_imQ ^ 2
    have hpQ_eq : pA.map (ZLoc45 q).subtype = a₀Q * hQ := by
      have hFQ : (curvePoly45 (ZLoc45 q)).map (ZLoc45 q).subtype = curvePoly45 ℚ := by
        simp [curvePoly45, polyF45]
      dsimp only [pA]
      rw [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_mul, Polynomial.map_pow, hFQ]
      change z_reQ ^ 2 - curvePoly45 ℚ * z_imQ ^ 2 = a₀Q * hQ
      rw [hz_reQ, show curvePoly45 ℚ = b ^ 2 + a * qQ by linear_combination hqQ, ha_of_a₀Q]
      dsimp only [hQ]; rw [Polynomial.C_pow]; ring
    obtain ⟨m, hA, hhA_eq⟩ := poly_clear_q q hQ
    have hpow_eq : Polynomial.C (qA ^ m) * pA = a₀ * hA := by
      apply Polynomial.map_injective (ZLoc45 q).subtype Subtype.val_injective
      simp only [Polynomial.map_mul, Polynomial.map_C, Subring.coe_subtype, Subring.coe_pow,
        Subring.coe_natCast, qA]
      change Polynomial.C ((q : ℚ) ^ m) * pA.map (ZLoc45 q).subtype =
          a₀Q * hA.map (ZLoc45 q).subtype
      rw [hpQ_eq, hhA_eq]; ring
    have hex_h : ∃ h : Polynomial (ZLoc45 q), pA = a₀ * h := by
      clear hhA_eq
      induction m generalizing hA with
      | zero => exact ⟨hA, by simpa using hpow_eq⟩
      | succ m ih =>
        have hmod0 : a₀_bar * hA.map (redZLoc45 q) = 0 := by
          rw [← Polynomial.map_mul, ← hpow_eq, Polynomial.map_mul, Polynomial.map_C, map_pow,
            hqA_mod, zero_pow (Nat.succ_ne_zero m), Polynomial.C_0, zero_mul]
        obtain ⟨hA', hhA'⟩ := poly_red_eq_zero ((mul_eq_zero.mp hmod0).resolve_left ha₀_bar_nz)
        have hCq_ne : Polynomial.C (q : ZLoc45 q) ≠ 0 :=
          fun h0 => hqA_ne (Polynomial.C_eq_zero.mp h0)
        refine ih hA' (mul_left_cancel₀ hCq_ne ?_)
        calc Polynomial.C (q : ZLoc45 q) * (Polynomial.C (qA ^ m) * pA)
            = Polynomial.C (qA ^ (m + 1)) * pA := by rw [pow_succ', Polynomial.C_mul, mul_assoc]
          _ = a₀ * (Polynomial.C (q : ZLoc45 q) * hA') := by rw [hpow_eq, hhA']
          _ = Polynomial.C (q : ZLoc45 q) * (a₀ * hA') := by ring
    obtain ⟨h, hh_eq⟩ := hex_h
    have ha₀h_mem : (⟨a₀, 0⟩ : CoordRing45Loc q) * ⟨h, 0⟩ ∈ Isat * Ibarsat := by
      rw [show (⟨a₀, 0⟩ : CoordRing45Loc q) * ⟨h, 0⟩ = ⟨pA, 0⟩ by
        apply QuadraticAlgebra.ext <;> simp [hh_eq]]
      exact hpA_mem
    set h_bar := h.map (redZLoc45 q)
    have hF_mod : (curvePoly45 (ZLoc45 q)).map (redZLoc45 q) = 5 * polyF45 (ZMod q) := by
      simp [curvePoly45, polyF45]
    have hpA_mod : pA.map (redZLoc45 q) = -Polynomial.C (5 * c₁_bar ^ 2) * polyF45 (ZMod q) := by
      dsimp only [pA]
      rw [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_mul, Polynomial.map_pow, hF_mod,
        hz_re_mod, hz_im_mod, hy₂_0, mul_zero, Polynomial.C_0, zero_pow (by norm_num), zero_sub,
        neg_sq, ← Polynomial.C_pow, show (5 : Polynomial (ZMod q)) = Polynomial.C 5 from rfl,
        Polynomial.C_mul]; ring
    have hfac_mod : Polynomial.C (5 * c₁_bar) * polyF45 (ZMod q) =
        (Polynomial.X - Polynomial.C r₀_bar) * h_bar := by
      refine mul_left_cancel₀ (neg_ne_zero.mpr (Polynomial.C_ne_zero.mpr hc₁_nz)) ?_
      calc -Polynomial.C c₁_bar * (Polynomial.C (5 * c₁_bar) * polyF45 (ZMod q))
          = -Polynomial.C (5 * c₁_bar ^ 2) * polyF45 (ZMod q) := by
            rw [neg_mul, ← mul_assoc, ← Polynomial.C_mul,
              show c₁_bar * (5 * c₁_bar) = 5 * c₁_bar ^ 2 by ring, ← neg_mul]
        _ = (a₀ * h).map (redZLoc45 q) := by rw [← hh_eq, hpA_mod]
        _ = -Polynomial.C c₁_bar * ((Polynomial.X - Polynomial.C r₀_bar) * h_bar) := by
            rw [Polynomial.map_mul, show a₀.map (redZLoc45 q) = a₀_bar from rfl, ha₀_bar_fac,
              mul_assoc]
    set μ := h_bar.eval r₀_bar
    have hμ_nz : μ ≠ 0 := fun hμ => by
      rcases Polynomial.dvd_iff_isRoot.mpr hμ with ⟨w, hw⟩
      have hdvd : (Polynomial.X - Polynomial.C r₀_bar) * (Polynomial.X - Polynomial.C r₀_bar) ∣
          polyF45 (ZMod q) := ⟨Polynomial.C ((5 * c₁_bar)⁻¹) * w, by
        have hinv : Polynomial.C ((5 * c₁_bar)⁻¹) * Polynomial.C (5 * c₁_bar) = 1 := by
          rw [← Polynomial.C_mul, inv_mul_cancel₀ (mul_ne_zero h5_nz hc₁_nz), Polynomial.C_1]
        linear_combination -polyF45 (ZMod q) * hinv + Polynomial.C ((5 * c₁_bar)⁻¹) * hfac_mod +
          Polynomial.C ((5 * c₁_bar)⁻¹) * (Polynomial.X - Polynomial.C r₀_bar) * hw⟩
      have hd0 := Polynomial.natDegree_eq_zero_of_isUnit (hsf _ hdvd)
      rw [Polynomial.natDegree_X_sub_C] at hd0; exact one_ne_zero hd0
    obtain ⟨s_bar, hs_bar⟩ := Polynomial.dvd_iff_isRoot.mpr (by simp [Polynomial.IsRoot.def, μ] :
      (h_bar - Polynomial.C μ).IsRoot r₀_bar)
    obtain ⟨η, hη⟩ := redZLoc45_surj q μ⁻¹
    obtain ⟨γ, hγ⟩ := redZLoc45_surj q (-c₁_bar)⁻¹
    obtain ⟨s_A, hs_A⟩ := Polynomial.map_surjective (redZLoc45 q) (redZLoc45_surj q) s_bar
    let u : CoordRing45Loc q :=
      ⟨Polynomial.C η, 0⟩ * (⟨h, 0⟩ - ⟨s_A, 0⟩ * ⟨Polynomial.C γ, 0⟩ * ⟨a₀, 0⟩)
    have hu_eq : u = ⟨Polynomial.C η * (h - s_A * Polynomial.C γ * a₀), 0⟩ := by
      apply QuadraticAlgebra.ext <;> simp [u]
    refine ⟨u, ?_, ?_⟩
    · apply QuadraticAlgebra.ext
      · change u.re.map (redZLoc45 q) = 1; rw [hu_eq]
        simp only [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_C, hη, hγ, hs_A]
        change Polynomial.C μ⁻¹ * (h_bar - s_bar * Polynomial.C (-c₁_bar)⁻¹ * a₀_bar) = 1
        rw [ha₀_bar_fac]
        have h1 : Polynomial.C (-c₁_bar)⁻¹ * (-Polynomial.C c₁_bar) = 1 := by
          rw [← Polynomial.C_neg, ← Polynomial.C_mul, inv_mul_cancel₀ (neg_ne_zero.mpr hc₁_nz),
            Polynomial.C_1]
        have h2' : Polynomial.C μ⁻¹ * Polynomial.C μ = 1 := by
          rw [← Polynomial.C_mul, inv_mul_cancel₀ hμ_nz, Polynomial.C_1]
        linear_combination h2' - Polynomial.C μ⁻¹ * s_bar * (Polynomial.X - Polynomial.C r₀_bar) *
          h1 + Polynomial.C μ⁻¹ * hs_bar
      · change u.im.map (redZLoc45 q) = 0; rw [hu_eq]; simp
    · rw [show (⟨a₀, 0⟩ : CoordRing45Loc q) * u = ⟨Polynomial.C η, 0⟩ *
        (⟨a₀, 0⟩ * ⟨h, 0⟩ - ⟨s_A * Polynomial.C γ, 0⟩ * (⟨a₀, 0⟩ * ⟨a₀, 0⟩)) by
        apply QuadraticAlgebra.ext
        · simp [u]; ring
        · simp [u]]
      exact Ideal.mul_mem_left _ _ (Ideal.sub_mem _ ha₀h_mem
        (Ideal.mul_mem_left _ _ (Ideal.mul_mem_mul (ha₀_in b) (ha₀_in (-b)))))
  · set lam : ZMod q := 2 * c₁_bar * y₂_bar
    have hlam_nz : lam ≠ 0 := mul_ne_zero (mul_ne_zero h2 hc₁_nz) hy₂_0
    obtain ⟨η, hη⟩ := redZLoc45_surj q lam⁻¹
    let u : CoordRing45Loc q := ⟨Polynomial.C η, 0⟩ * (z_A + z_A')
    refine ⟨u, ?_, ?_⟩
    · apply QuadraticAlgebra.ext
      · change u.re.map (redZLoc45 q) = 1
        rw [show u.re = Polynomial.C η * (2 * z_re) by simp [u, z_A, z_A', two_mul],
          Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_ofNat, Polynomial.map_C, hη,
          hz_re_mod, show (2 : Polynomial (ZMod q)) = Polynomial.C 2 from rfl,
          ← Polynomial.C_mul, ← Polynomial.C_mul,
          show lam⁻¹ * (2 * (c₁_bar * y₂_bar)) = lam⁻¹ * lam by dsimp only [lam]; ring,
          inv_mul_cancel₀ hlam_nz, Polynomial.C_1]
      · change u.im.map (redZLoc45 q) = 0
        rw [show u.im = 0 by simp [u, z_A, z_A'], Polynomial.map_zero]
    · rw [show (⟨a₀, 0⟩ : CoordRing45Loc q) * u =
        ⟨Polynomial.C η, 0⟩ * (z_A * ⟨a₀, 0⟩ + ⟨a₀, 0⟩ * z_A') by dsimp only [u]; ring]
      exact Ideal.mul_mem_left _ _ (Ideal.add_mem _ (Ideal.mul_mem_mul hzA_mem (ha₀_in (-b)))
        (Ideal.mul_mem_mul (ha₀_in b) hzA'_mem))

end SingmastersConjecture
