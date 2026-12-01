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
public import SingmastersConjecture.FourFive.Sieve.Defs
public import SingmastersConjecture.FourFive.Sieve.CantorSoundness.Common
public import SingmastersConjecture.FourFive.Sieve.CantorSoundness.Mumford

/-!
# Mordell–Weil Sieve Cantor Soundness: Harley Genus-2 Addition and Doubling
-/

@[expose] public section

namespace SingmastersConjecture

open Mathlib.Tactic in
local macro "fset" rest:setArgsRest : tactic =>
  `(tactic| (set $rest:setArgsRest; rw [s45_fNat_eq]; try dsimp -zeta only))

/-- Shared final reduction and class-group step for Harley addition and doubling. -/
theorem s45_harleyPart2_sound (p : ℕ) (hp : Sieve45GoodPrime p)
    [Fact p.Prime] [Fact ((5 : ZMod p) ≠ 0)] (h2 : (2 : ZMod p) ≠ 0)
    (u11 u10 u21 u20 v11 v10 v21 v20 r s1p s0p winv : ℕ)
    (hv1 : s45Valid p (s45Deg2 u11 u10 v11 v10))
    (hv2 : s45Valid p (s45Deg2 u21 u20 v21 v20))
    (hwinv : (((r * s1p % p) * winv) % p) = 1)
    (ha12_dvd : s45DivA p (s45Deg2 u11 u10 v11 v10) * s45DivA p (s45Deg2 u21 u20 v21 v20) ∣
      curvePoly45 (ZMod p) - (s45DivB p (s45Deg2 u21 u20 v21 v20) +
        s45DivA p (s45Deg2 u21 u20 v21 v20) *
          (Polynomial.C ((((winv * s1p % p) * s1p) % p : ℕ) : ZMod p) * Polynomial.X +
           Polynomial.C ((((winv * s1p % p) * s0p) % p : ℕ) : ZMod p))) ^ 2)
    (hcomp_id : j45MumfordIdeal (s45DivA p (s45Deg2 u11 u10 v11 v10))
          (s45DivB p (s45Deg2 u11 u10 v11 v10)) *
        j45MumfordIdeal (s45DivA p (s45Deg2 u21 u20 v21 v20))
          (s45DivB p (s45Deg2 u21 u20 v21 v20)) =
      j45MumfordIdeal (s45DivA p (s45Deg2 u11 u10 v11 v10) *
          s45DivA p (s45Deg2 u21 u20 v21 v20))
        (s45DivB p (s45Deg2 u21 u20 v21 v20) +
          s45DivA p (s45Deg2 u21 u20 v21 v20) *
            (Polynomial.C ((((winv * s1p % p) * s1p) % p : ℕ) : ZMod p) * Polynomial.X +
             Polynomial.C ((((winv * s1p % p) * s0p) % p : ℕ) : ZMod p)))) :
    let res := sieve45HarleyPart2 p u11 u10 u21 u20 v21 v20 r s1p s0p winv
    s45Valid p (s45Div2ToDiv res) ∧
    s45ToJ p hp h2 (s45Div2ToDiv res) =
      s45ToJ p hp h2 (s45Deg2 u11 u10 v11 v10) + s45ToJ p hp h2 (s45Deg2 u21 u20 v21 v20) := by
  have hp_pos : 0 < p := hp.1.pos
  have hp_ge3 : 3 ≤ p := by have := hp.1.two_le; have := hp.2.1; omega
  set a1 := s45DivA p (s45Deg2 u11 u10 v11 v10)
  set b1 := s45DivB p (s45Deg2 u11 u10 v11 v10)
  set a2 := s45DivA p (s45Deg2 u21 u20 v21 v20)
  set b2 := s45DivB p (s45Deg2 u21 u20 v21 v20)
  set s1 : ZMod p := ((((winv * s1p % p) * s1p) % p : ℕ) : ZMod p)
  set s0 : ZMod p := ((((winv * s1p % p) * s0p) % p : ℕ) : ZMod p)
  set y := b2 + a2 * (Polynomial.C s1 * Polynomial.X + Polynomial.C s0)
  have hwinv_z : (r : ZMod p) * s1p * winv = 1 := by
    have := congrArg (Nat.cast : ℕ → ZMod p) hwinv; simpa [ZMod.natCast_mod, Nat.cast_mul]
  have hs1_mul_inv : s1 * ((((winv * r % p) * r) % p : ℕ) : ZMod p) = 1 := by
    simp only [s1, ZMod.natCast_mod, Nat.cast_mul]
    calc (winv : ZMod p) * s1p * s1p * (winv * r * r) =
          (r * s1p * winv) * (r * s1p * winv) := by ring
      _ = 1 := by rw [hwinv_z, mul_one]
  have hs1_ne : s1 ≠ 0 := fun h0 => by
    rw [h0, zero_mul] at hs1_mul_inv; exact zero_ne_one hs1_mul_inv
  dsimp only; unfold sieve45HarleyPart2
  fset s1inv_n := ((winv * r % p) * r) % p with hs1inv_n
  fset s1_n := ((winv * s1p % p) * s1p) % p with hs1_n
  fset s0_n := ((winv * s1p % p) * s0p) % p with hs0_n
  fset B2_n := (s0_n + s1_n * u21) % p with hB2_n
  fset B1_n := (s0_n * u21 + s1_n * u20 + v21) % p with hB1_n
  fset B0_n := (s0_n * u20 + v20) % p with hB0_n
  fset c3_n := (u11 + u21) % p with hc3_n
  fset c2_n := (u10 + u20 + u11 * u21) % p with hc2_n
  fset s1inv2_n := (s1inv_n * s1inv_n) % p with hs1inv2_n
  fset u1n := ((2 * s1_n * B2_n + 2 * p - 5) * s1inv2_n + p - c3_n) % p with hu1n
  fset u0n := ((B2_n * B2_n + 2 * s1_n * B1_n) * s1inv2_n + 2 * p - (c3_n * u1n) % p - c2_n) % p
    with hu0n
  fset q0_n := (B2_n + p - (s1_n * u1n) % p) % p with hq0_n
  fset v1n := (s1_n * u0n + q0_n * u1n + p - B1_n) % p with hv1n
  fset v0n := (q0_n * u0n + p - B0_n) % p with hv0n
  dsimp only [s45Div2ToDiv]
  clear_value s1inv_n s1_n s0_n B2_n B1_n B0_n c3_n c2_n s1inv2_n u1n u0n q0_n v1n v0n
  have hs1n_z : (s1_n : ZMod p) = s1 := by rw [hs1_n]
  have hs0n_z : (s0_n : ZMod p) = s0 := by rw [hs0_n]
  have hB2 : (B2_n : ZMod p) = s0 + s1 * u21 := by
    rw [hB2_n]; simp [hs1n_z, hs0n_z, ZMod.natCast_mod]
  have hB1 : (B1_n : ZMod p) = s0 * u21 + s1 * u20 + v21 := by
    rw [hB1_n]; simp [hs1n_z, hs0n_z, ZMod.natCast_mod]
  have hB0 : (B0_n : ZMod p) = s0 * u20 + v20 := by rw [hB0_n]; simp [hs0n_z, ZMod.natCast_mod]
  have hc3 : (c3_n : ZMod p) = (u11 : ZMod p) + u21 := by rw [hc3_n]; simp [ZMod.natCast_mod]
  have hc2 : (c2_n : ZMod p) = (u10 : ZMod p) + u20 + u11 * u21 := by
    rw [hc2_n]; simp [ZMod.natCast_mod]
  have hs1inv2 : (s1inv2_n : ZMod p) * s1 ^ 2 = 1 := by
    rw [show (s1inv2_n : ZMod p) = (s1inv_n : ZMod p) ^ 2 by
      rw [hs1inv2_n]; simp [ZMod.natCast_mod, sq], ← mul_pow, mul_comm, hs1_mul_inv, one_pow]
  have hu1n_z : (u1n : ZMod p) = (2 * s1 * B2_n - 5) * s1inv2_n - c3_n := by
    have hc3_lt : c3_n < p := hc3_n ▸ Nat.mod_lt _ hp_pos
    rw [hu1n, s45_natCast_sub (by omega), Nat.cast_add, Nat.cast_mul, Nat.cast_sub (by omega)]
    simp [hs1n_z]
  have hu0n_z : (u0n : ZMod p) = ((B2_n : ZMod p) ^ 2 + 2 * s1 * B1_n) * s1inv2_n - c3_n * u1n -
      c2_n := by
    have h1 := Nat.mod_lt (c3_n * u1n) hp_pos; have h2' : c2_n < p := hc2_n ▸ Nat.mod_lt _ hp_pos
    rw [hu0n, s45_natCast_sub (by omega), Nat.cast_sub (by omega), ZMod.natCast_mod]
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, ZMod.natCast_self, hs1n_z]; ring
  have hq0_z : (q0_n : ZMod p) = B2_n - s1 * u1n := by
    have := Nat.mod_lt (s1_n * u1n) hp_pos
    rw [hq0_n, s45_natCast_sub (by omega), ZMod.natCast_mod]; simp [hs1n_z]
  have hv1n_z : (v1n : ZMod p) = s1 * u0n + q0_n * u1n - B1_n := by
    have : B1_n < p := hB1_n ▸ Nat.mod_lt _ hp_pos
    rw [hv1n, s45_natCast_sub (by omega)]; simp [hs1n_z]
  have hv0n_z : (v0n : ZMod p) = q0_n * u0n - B0_n := by
    have : B0_n < p := hB0_n ▸ Nat.mod_lt _ hp_pos
    rw [hv0n, s45_natCast_sub (by omega)]; simp
  have hy_exp : y = Polynomial.C s1 * Polynomial.X ^ 3 + Polynomial.C (B2_n : ZMod p) *
      Polynomial.X ^ 2 + Polynomial.C (B1_n : ZMod p) * Polynomial.X +
      Polynomial.C (B0_n : ZMod p) := by
    dsimp only [y, a2, b2, s45DivA, s45DivB]; rw [hB2, hB1, hB0]; simp only [map_add, map_mul]; ring
  set a3 := s45DivA p (s45Deg2 u1n u0n v1n v0n)
  set b3 := s45DivB p (s45Deg2 u1n u0n v1n v0n)
  have ha3_eq : a1 * a2 * (Polynomial.C (-(s1 ^ 2)) * a3) = curvePoly45 (ZMod p) - y ^ 2 := by
    rcases ha12_dvd with ⟨Q, hQ⟩
    set D := (curvePoly45 (ZMod p) - y ^ 2) - a1 * a2 * (Polynomial.C (-(s1 ^ 2)) * a3)
    have hD_dvd : a1 * a2 ∣ D :=
      ⟨Q - Polynomial.C (-(s1 ^ 2)) * a3, by dsimp only [D]; linear_combination hQ⟩
    have ha12_deg : (a1 * a2).natDegree = 4 := by
      rw [Polynomial.natDegree_mul (s45_divA_ne p _) (s45_divA_ne p _)]
      dsimp only [a1, a2, s45DivA]; rw [s45_deg2_natDeg, s45_deg2_natDeg]
    have hsu1 : s1 ^ 2 * (u1n : ZMod p) = 2 * s1 * B2_n - 5 - s1 ^ 2 * c3_n := by
      rw [hu1n_z]; linear_combination (2 * s1 * B2_n - 5) * hs1inv2
    set d1 : ZMod p := (u11 : ZMod p) * u20 + u10 * u21
    set d0 : ZMod p := (u10 : ZMod p) * u20
    set e1 := 2 * s1 * B2_n - 5 - s1 ^ 2 * c3_n
    set e0 := (B2_n : ZMod p) ^ 2 + 2 * s1 * B1_n - c3_n * e1 - s1 ^ 2 * c2_n
    have hsu0 : s1 ^ 2 * (u0n : ZMod p) = e0 := by
      rw [hu0n_z]; linear_combination ((B2_n : ZMod p) ^ 2 + 2 * s1 * B1_n) * hs1inv2 - c3_n * hsu1
    have hD_eq : D = Polynomial.C (-25 - (2 * s1 * B0_n + 2 * B2_n * B1_n) +
          (s1 ^ 2 * d1 + c2_n * e1 + c3_n * e0)) * Polynomial.X ^ 3 +
        Polynomial.C (-((B1_n : ZMod p) ^ 2 + 2 * B2_n * B0_n) +
          (s1 ^ 2 * d0 + d1 * e1 + c2_n * e0)) * Polynomial.X ^ 2 +
        Polynomial.C (20 - 2 * B1_n * B0_n + (d0 * e1 + d1 * e0)) * Polynomial.X +
        Polynomial.C (25 - (B0_n : ZMod p) ^ 2 + d0 * e0) := by
      have ha3s : Polynomial.C (-(s1 ^ 2)) * a3 = -(Polynomial.C (s1 ^ 2) * Polynomial.X ^ 2 +
          Polynomial.C e1 * Polynomial.X + Polynomial.C e0) := by
        dsimp only [a3, s45DivA]; rw [← hsu1, ← hsu0]; simp only [map_neg, map_mul]; ring
      dsimp only [D]; rw [hy_exp, ha3s]
      have ha12_e : a1 * a2 = Polynomial.X ^ 4 + Polynomial.C (c3_n : ZMod p) * Polynomial.X ^ 3 +
          Polynomial.C (c2_n : ZMod p) * Polynomial.X ^ 2 + Polynomial.C d1 * Polynomial.X +
          Polynomial.C d0 := by
        dsimp only [a1, a2, s45DivA, d1, d0]; rw [hc3, hc2]; simp only [map_add, map_mul]; ring
      rw [ha12_e]; dsimp only [curvePoly45, polyF45, e1, e0]
      simp only [map_neg, map_add, map_sub, map_mul, map_pow, map_ofNat]; ring
    have hD_deg : D.natDegree ≤ 3 := by rw [hD_eq]; compute_degree!
    have hD_zero : D = 0 := by
      by_contra hne0; have := Polynomial.natDegree_le_of_dvd hD_dvd hne0; omega
    exact (sub_eq_zero.mp hD_zero).symm
  have hb3_eq : (-(Polynomial.C s1 * Polynomial.X + Polynomial.C (q0_n : ZMod p))) * a3 + b3 = -y :=
    by
    rw [hy_exp]; dsimp only [a3, b3, s45DivA, s45DivB]
    rw [hv1n_z, hv0n_z, hq0_z]; simp only [map_add, map_sub, map_mul]; ring
  rcases s45_red_sound p hp h2 (a1 * a2) y a3
    (-(Polynomial.C s1 * Polynomial.X + Polynomial.C (q0_n : ZMod p))) b3 (-(s1 ^ 2))
    (neg_ne_zero.mpr (pow_ne_zero 2 hs1_ne)) (mul_ne_zero (s45_divA_ne p _) (s45_divA_ne p _))
    (s45_divA_ne p _) ha3_eq hb3_eq with ⟨hd_12, hd_3, hclass_3⟩
  have hv_res : s45Valid p (s45Deg2 u1n u0n v1n v0n) :=
    ⟨hu1n ▸ Nat.mod_lt _ hp_pos, hu0n ▸ Nat.mod_lt _ hp_pos,
     hv1n ▸ Nat.mod_lt _ hp_pos, hv0n ▸ Nat.mod_lt _ hp_pos, hd_3⟩
  refine ⟨hv_res, ?_⟩
  rw [s45_toJ_eq p hp h2 _ hv_res, s45_toJ_eq p hp h2 _ hv1, s45_toJ_eq p hp h2 _ hv2]
  exact hclass_3.trans (s45_mumClass_add_of_ideal p hp h2 a1 b1 a2 b2 y
    (s45_divA_ne p _) (s45_divA_ne p _) hv1.2.2.2.2 hv2.2.2.2.2 hd_12 hcomp_id)

/-- Soundness of Harley degree-2+2 addition witness `sieve45HarleyWit`. -/
theorem s45_harleyWit_sound (p : ℕ) (hp : Sieve45GoodPrime p)
    [Fact p.Prime] [Fact ((5 : ZMod p) ≠ 0)] (h2 : (2 : ZMod p) ≠ 0)
    (d1 d2 : Sieve45Div2) (winv : ℕ)
    (hv1 : s45Valid p (s45Div2ToDiv d1)) (hv2 : s45Valid p (s45Div2ToDiv d2))
    (hne : (sieve45HarleyWit p d1 d2 winv).1 ≠ p) :
    s45Valid p (s45Div2ToDiv (sieve45HarleyWit p d1 d2 winv)) ∧
    s45ToJ p hp h2 (s45Div2ToDiv (sieve45HarleyWit p d1 d2 winv)) =
      s45ToJ p hp h2 (s45Div2ToDiv d1) + s45ToJ p hp h2 (s45Div2ToDiv d2) := by
  have hp_pos : 0 < p := hp.1.pos
  rcases d1 with ⟨u11, u10, v11, v10⟩; rcases d2 with ⟨u21, u20, v21, v20⟩
  revert hne; unfold sieve45HarleyWit; rw [s45_beq_false_of_ne (ne_of_lt hv1.1)]; dsimp only
  fset z1 := (u11 + p - u21) % p with hz1_def
  fset z2 := (u20 + p - u10) % p with hz2_def
  fset z3 := (u11 * z1 + z2) % p with hz3_def
  fset r := (z2 * z3 + z1 * z1 % p * u10) % p with hr_def
  fset w1 := (v11 + p - v21) % p with hw1_def
  fset w0 := (v10 + p - v20) % p with hw0_def
  fset t := (w1 * z1) % p with ht_def
  fset s1p := (w1 * z3 + w0 * z1 + p - t * u11 % p) % p with hs1p_def
  fset s0p := (w0 * z3 + p - t * u10 % p) % p with hs0p_def
  clear_value z1 z2 z3 r w1 w0 t s1p s0p
  cases hok : Nat.beq ((r * s1p % p * winv) % p) 1 with
  | false => exact fun hne => absurd rfl hne
  | true =>
    intro _; have hwinv := Nat.eq_of_beq_eq_true hok
    have hz1 : (z1 : ZMod p) = (u11 : ZMod p) - u21 := by
      have := hv2.1; rw [hz1_def, s45_natCast_sub (by omega), Nat.cast_add, ZMod.natCast_self]; ring
    have hz2 : (z2 : ZMod p) = (u20 : ZMod p) - u10 := by
      have := hv1.2.1; rw [hz2_def, s45_natCast_sub (by omega), Nat.cast_add, ZMod.natCast_self]
      ring
    have hz3 : (z3 : ZMod p) = (u11 : ZMod p) * z1 + z2 := by rw [hz3_def]; simp [ZMod.natCast_mod]
    have hr : (r : ZMod p) = (z2 : ZMod p) * z3 + z1 ^ 2 * u10 := by
      rw [hr_def]; simp [ZMod.natCast_mod, sq]
    have hw1 : (w1 : ZMod p) = (v11 : ZMod p) - v21 := by
      have := hv2.2.2.1; rw [hw1_def, s45_natCast_sub (by omega), Nat.cast_add, ZMod.natCast_self]
      ring
    have hw0 : (w0 : ZMod p) = (v10 : ZMod p) - v20 := by
      have := hv2.2.2.2.1
      rw [hw0_def, s45_natCast_sub (by omega), Nat.cast_add, ZMod.natCast_self]; ring
    have ht : (t : ZMod p) = (w1 : ZMod p) * z1 := by rw [ht_def]; simp [ZMod.natCast_mod]
    have hs1p : (s1p : ZMod p) = (w1 : ZMod p) * z3 + w0 * z1 - t * u11 := by
      have := Nat.mod_lt (t * u11) hp_pos
      rw [hs1p_def, s45_natCast_sub (by omega), ZMod.natCast_mod, Nat.cast_add, Nat.cast_add,
        Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, ZMod.natCast_self]; ring
    have hs0p : (s0p : ZMod p) = (w0 : ZMod p) * z3 - t * u10 := by
      have := Nat.mod_lt (t * u10) hp_pos
      rw [hs0p_def, s45_natCast_sub (by omega), ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul,
        Nat.cast_mul, ZMod.natCast_self]; ring
    have hwinv_z : (r : ZMod p) * s1p * winv = 1 := by
      have := congrArg (Nat.cast : ℕ → ZMod p) hwinv; simpa [ZMod.natCast_mod, Nat.cast_mul]
    set a1 := s45DivA p (s45Deg2 u11 u10 v11 v10); set b1 := s45DivB p (s45Deg2 u11 u10 v11 v10)
    set a2 := s45DivA p (s45Deg2 u21 u20 v21 v20); set b2 := s45DivB p (s45Deg2 u21 u20 v21 v20)
    set s1 : ZMod p := ((((winv * s1p % p) * s1p) % p : ℕ) : ZMod p)
    set s0 : ZMod p := ((((winv * s1p % p) * s0p) % p : ℕ) : ZMod p)
    set y := b2 + a2 * (Polynomial.C s1 * Polynomial.X + Polynomial.C s0)
    set rinv : ZMod p := (winv : ZMod p) * s1p
    have hrinv_eq : (r : ZMod p) * rinv = 1 := by linear_combination hwinv_z
    set e1 := Polynomial.C rinv *
      (Polynomial.C ((z1 : ZMod p) ^ 2 - z3) - Polynomial.C (z1 : ZMod p) * Polynomial.X)
    set e2 := Polynomial.C rinv *
      (Polynomial.C (z1 : ZMod p) * Polynomial.X + Polynomial.C (z3 : ZMod p))
    have hbez_12 : e1 * a1 + e2 * a2 = 1 := by
      have hstep : (Polynomial.C ((z1 : ZMod p) ^ 2 - z3) -
            Polynomial.C (z1 : ZMod p) * Polynomial.X) * a1 +
          (Polynomial.C (z1 : ZMod p) * Polynomial.X + Polynomial.C (z3 : ZMod p)) * a2 =
          Polynomial.C (r : ZMod p) := by
        dsimp only [a1, a2, s45DivA]; rw [hr, hz3, hz1, hz2]
        simp only [map_add, map_sub, map_mul, map_pow]; ring
      have hlin : e1 * a1 + e2 * a2 = Polynomial.C rinv * Polynomial.C (r : ZMod p) := by
        rw [← hstep]; dsimp only [e1, e2]; ring
      rw [hlin, ← map_mul, mul_comm, hrinv_eq, map_one]
    have ha1_dvd_yb1 : a1 ∣ y - b1 := by
      have hs1_c : s1 = rinv * s1p := by simp [s1, rinv, ZMod.natCast_mod, Nat.cast_mul]
      have hs0_c : s0 = rinv * s0p := by simp [s0, rinv, ZMod.natCast_mod, Nat.cast_mul]
      have hpoly_s : Polynomial.C (s1p : ZMod p) * Polynomial.X + Polynomial.C (s0p : ZMod p) =
          (b1 - b2) * (Polynomial.C (z1 : ZMod p) * Polynomial.X + Polynomial.C (z3 : ZMod p)) -
          Polynomial.C (t : ZMod p) * a1 := by
        dsimp only [a1, b1, b2, s45DivA, s45DivB]; rw [hs1p, hs0p, ht, hw1, hw0]
        simp only [map_add, map_sub, map_mul]; ring
      refine ⟨-e1 * (b1 - b2) - Polynomial.C (rinv * t) * a2, ?_⟩
      have he2_eq : Polynomial.C rinv *
          (a2 * (Polynomial.C (z1 : ZMod p) * Polynomial.X + Polynomial.C (z3 : ZMod p))) =
          1 - e1 * a1 := by
        have : e2 * a2 = 1 - e1 * a1 := by linear_combination hbez_12
        rw [← this]; dsimp only [e2]; ring
      rw [show y - b1 = (b2 - b1) + Polynomial.C rinv *
          (a2 * (Polynomial.C (s1p : ZMod p) * Polynomial.X + Polynomial.C (s0p : ZMod p))) by
          dsimp only [y]; rw [hs1_c, hs0_c]; simp only [map_mul]; ring, hpoly_s]
      simp only [map_mul]; linear_combination (b1 - b2) * he2_eq
    have ha2_dvd_yb2 : a2 ∣ y - b2 := ⟨Polynomial.C s1 * Polynomial.X + Polynomial.C s0, by
      dsimp only [y]; ring⟩
    have ha12_dvd_Fy2 : a1 * a2 ∣ curvePoly45 (ZMod p) - y ^ 2 := by
      rcases hv1.2.2.2.2 with ⟨c1, hc1⟩; rcases ha1_dvd_yb1 with ⟨q1, hq1⟩
      rcases hv2.2.2.2.2 with ⟨c2, hc2⟩; rcases ha2_dvd_yb2 with ⟨q2, hq2⟩
      exact ⟨e2 * (c1 - q1 * (y + b1)) + e1 * (c2 - q2 * (y + b2)), by
        linear_combination -(curvePoly45 (ZMod p) - y ^ 2) * hbez_12 +
          e1 * a1 * (hc2 - (y + b2) * hq2) + e2 * a2 * (hc1 - (y + b1) * hq1)⟩
    have hcomp_id := s45_mum_mul_ideal_eq_of_dvd p hp h2 a1 b1 a2 b2 y
      (s45_divA_ne p _) (s45_divA_ne p _) hv1.2.2.2.2 hv2.2.2.2.2
      ha1_dvd_yb1 ha2_dvd_yb2 ha12_dvd_Fy2
    exact s45_harleyPart2_sound p hp h2 u11 u10 u21 u20 v11 v10 v21 v20 r s1p s0p winv hv1 hv2
      hwinv ha12_dvd_Fy2 hcomp_id

/-- Soundness of Harley degree-2 doubling witness `sieve45HarleyDblWit`. -/
theorem s45_harleyDblWit_sound (p : ℕ) (hp : Sieve45GoodPrime p)
    [Fact p.Prime] [Fact ((5 : ZMod p) ≠ 0)] (h2 : (2 : ZMod p) ≠ 0)
    (d : Sieve45Div2) (winv : ℕ) (hv : s45Valid p (s45Div2ToDiv d))
    (hne : (sieve45HarleyDblWit p d winv).1 ≠ p) :
    s45Valid p (s45Div2ToDiv (sieve45HarleyDblWit p d winv)) ∧
    s45ToJ p hp h2 (s45Div2ToDiv (sieve45HarleyDblWit p d winv)) =
      s45ToJ p hp h2 (s45Div2ToDiv d) + s45ToJ p hp h2 (s45Div2ToDiv d) := by
  have hp_pos : 0 < p := hp.1.pos
  rcases d with ⟨u1, u0, v1, v0⟩
  revert hne; unfold sieve45HarleyDblWit; rw [s45_beq_false_of_ne (ne_of_lt hv.1)]; dsimp only
  fset u1_2 := (u1 * u1) % p with hu1_2_def
  fset k1 := (15 * u1_2 + p - (10 * u0) % p + p - 25 % p) % p with hk1_def
  fset k0 := (20 * u1 * u0 + 25 * u1 + 2 * p - (v1 * v1) % p - (5 * u1_2 % p * u1) % p) % p
    with hk0_def
  fset z0 := (2 * (v0 + p - (u1 * v1) % p)) % p with hz0_def
  fset z1 := (p - (2 * v1) % p) % p with hz1_def
  fset r := (4 * (v0 * v0 + u0 * (v1 * v1 % p) + p - (u1 * v0 % p * v1) % p)) % p with hr_def
  fset t := (k1 * z1) % p with ht_def
  fset s1p := (k1 * z0 + k0 * z1 + p - (t * u1) % p) % p with hs1p_def
  fset s0p := (k0 * z0 + p - (t * u0) % p) % p with hs0p_def
  clear_value u1_2 k1 k0 z0 z1 r t s1p s0p
  cases hok : Nat.beq ((r * s1p % p * winv) % p) 1 with
  | false => exact fun hne => absurd rfl hne
  | true =>
    intro _; have hwinv := Nat.eq_of_beq_eq_true hok
    have hu1_2_z : (u1_2 : ZMod p) = (u1 : ZMod p) ^ 2 := by
      rw [hu1_2_def]; simp [ZMod.natCast_mod, sq]
    have hk1 : (k1 : ZMod p) = 15 * (u1 : ZMod p) ^ 2 - 10 * u0 - 25 := by
      have h1 := Nat.mod_lt (10 * u0) hp_pos; have h2' := Nat.mod_lt 25 hp_pos
      rw [hk1_def, s45_natCast_sub (by omega), Nat.cast_add, Nat.cast_sub (by omega)]
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, ZMod.natCast_mod, ZMod.natCast_self,
        hu1_2_z]; ring
    have hk0 : (k0 : ZMod p) =
        20 * (u1 : ZMod p) * u0 + 25 * u1 - (v1 : ZMod p) ^ 2 - 5 * (u1 : ZMod p) ^ 3 := by
      have h1 := Nat.mod_lt (v1 * v1) hp_pos; have h2' := Nat.mod_lt (5 * u1_2 % p * u1) hp_pos
      rw [hk0_def, s45_natCast_sub (by omega), Nat.cast_sub (by omega)]
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, ZMod.natCast_mod, ZMod.natCast_self,
        hu1_2_z]; ring
    have hz0 : (z0 : ZMod p) = 2 * ((v0 : ZMod p) - u1 * v1) := by
      have := Nat.mod_lt (u1 * v1) hp_pos
      rw [hz0_def, ZMod.natCast_mod, Nat.cast_mul, Nat.cast_sub (by omega)]
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, ZMod.natCast_mod, ZMod.natCast_self]
      ring
    have hz1 : (z1 : ZMod p) = -2 * (v1 : ZMod p) := by
      rw [hz1_def, s45_natCast_neg_mod p hp_pos]; simp
    have hr : (r : ZMod p) = 4 * ((v0 : ZMod p) ^ 2 + u0 * v1 ^ 2 - u1 * v0 * v1) := by
      have := Nat.mod_lt (u1 * v0 % p * v1) hp_pos
      rw [hr_def, ZMod.natCast_mod, Nat.cast_mul, Nat.cast_sub (by omega)]
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, ZMod.natCast_mod, ZMod.natCast_self]
      ring
    have ht : (t : ZMod p) = (k1 : ZMod p) * z1 := by rw [ht_def]; simp [ZMod.natCast_mod]
    have hs1p : (s1p : ZMod p) = (k1 : ZMod p) * z0 + k0 * z1 - t * u1 := by
      have := Nat.mod_lt (t * u1) hp_pos
      rw [hs1p_def, s45_natCast_sub (by omega)]; simp [ZMod.natCast_mod]
    have hs0p : (s0p : ZMod p) = (k0 : ZMod p) * z0 - t * u0 := by
      have := Nat.mod_lt (t * u0) hp_pos
      rw [hs0p_def, s45_natCast_sub (by omega)]; simp [ZMod.natCast_mod]
    have hwinv_z : (r : ZMod p) * s1p * winv = 1 := by
      have := congrArg (Nat.cast : ℕ → ZMod p) hwinv; simpa [ZMod.natCast_mod, Nat.cast_mul]
    set rinv : ZMod p := (winv : ZMod p) * s1p
    have hrinv_eq : (r : ZMod p) * rinv = 1 := by linear_combination hwinv_z
    set a := s45DivA p (s45Deg2 u1 u0 v1 v0); set b := s45DivB p (s45Deg2 u1 u0 v1 v0)
    set s1 : ZMod p := ((((winv * s1p % p) * s1p) % p : ℕ) : ZMod p)
    set s0 : ZMod p := ((((winv * s1p % p) * s0p) % p : ℕ) : ZMod p)
    set y := b + a * (Polynomial.C s1 * Polynomial.X + Polynomial.C s0)
    rcases hv.2.2.2.2 with ⟨Q, hQ⟩
    set Qexp : Polynomial (ZMod p) :=
      (5 * Polynomial.X - Polynomial.C (10 * (u1 : ZMod p))) * a +
      (Polynomial.C (k1 : ZMod p) * Polynomial.X + Polynomial.C (k0 : ZMod p))
    have hQ_eq : Q = Qexp := by
      have hdiff_deg : ((curvePoly45 (ZMod p) - b ^ 2) - a * Qexp).natDegree < 2 := by
        rw [show (curvePoly45 (ZMod p) - b ^ 2) - a * Qexp =
            Polynomial.C (20 - 2 * (v1 : ZMod p) * v0 - (k1 : ZMod p) * u0 - k0 * u1 -
              5 * u0 ^ 2 + 20 * u1 ^ 2 * u0) * Polynomial.X +
            Polynomial.C (25 - (v0 : ZMod p) ^ 2 - (k0 : ZMod p) * u0 + 10 * u1 * u0 ^ 2) by
            dsimp only [Qexp, a, b, s45DivA, s45DivB, curvePoly45, polyF45]
            rw [hk1, hk0]; simp only [map_add, map_sub, map_mul, map_pow, map_ofNat]; ring]
        exact s45_deg1_lt2 _ _
      have ha_deg : a.natDegree = 2 := by dsimp only [a, s45DivA]; exact s45_deg2_natDeg _ _
      have hQ' : curvePoly45 (ZMod p) - b ^ 2 = a * Q := hQ
      have hdiff0 : (curvePoly45 (ZMod p) - b ^ 2) - a * Qexp = 0 := by
        by_contra hne0
        have hdvd : a ∣ (curvePoly45 (ZMod p) - b ^ 2) - a * Qexp :=
          ⟨Q - Qexp, by linear_combination hQ'⟩
        have := Polynomial.natDegree_le_of_dvd hdvd hne0; omega
      exact mul_left_cancel₀ (s45_divA_ne p _) (by linear_combination -hQ + hdiff0)
    have ha_dvd_rem : a ∣ Q - 2 * b * (Polynomial.C s1 * Polynomial.X + Polynomial.C s0) := by
      have hs1_c : s1 = rinv * s1p := by simp [s1, rinv, ZMod.natCast_mod, Nat.cast_mul]
      have hs0_c : s0 = rinv * s0p := by simp [s0, rinv, ZMod.natCast_mod, Nat.cast_mul]
      have hbez_2b : (2 * b) * (Polynomial.C (z1 : ZMod p) * Polynomial.X +
          Polynomial.C (z0 : ZMod p)) + Polynomial.C (4 * (v1 : ZMod p) ^ 2) * a =
          Polynomial.C (r : ZMod p) := by
        dsimp only [a, b, s45DivA, s45DivB]; rw [hz0, hz1, hr]
        simp only [map_add, map_sub, map_mul, map_neg, map_pow, map_ofNat]; ring
      have hs_mod : Polynomial.C (s1p : ZMod p) * Polynomial.X + Polynomial.C (s0p : ZMod p) =
          (Polynomial.C (k1 : ZMod p) * Polynomial.X + Polynomial.C (k0 : ZMod p)) *
            (Polynomial.C (z1 : ZMod p) * Polynomial.X + Polynomial.C (z0 : ZMod p)) -
          Polynomial.C (t : ZMod p) * a := by
        dsimp only [a, s45DivA]; rw [hs1p, hs0p, ht]; simp only [map_add, map_sub, map_mul]; ring
      refine ⟨(5 * Polynomial.X - Polynomial.C (10 * (u1 : ZMod p))) +
        Polynomial.C rinv * (Polynomial.C (4 * (v1 : ZMod p) ^ 2) *
          (Polynomial.C (k1 : ZMod p) * Polynomial.X + Polynomial.C (k0 : ZMod p)) +
          2 * b * Polynomial.C (t : ZMod p)), ?_⟩
      rw [hQ_eq]; dsimp only [Qexp]
      rw [show Polynomial.C s1 * Polynomial.X + Polynomial.C s0 = Polynomial.C rinv *
          (Polynomial.C (s1p : ZMod p) * Polynomial.X + Polynomial.C (s0p : ZMod p)) by
          rw [hs1_c, hs0_c]; simp only [map_mul]; ring, hs_mod]
      have hr1 : Polynomial.C rinv * Polynomial.C (r : ZMod p) = 1 := by
        rw [← map_mul, mul_comm, hrinv_eq, map_one]
      linear_combination -(Polynomial.C (k1 : ZMod p) * Polynomial.X + Polynomial.C (k0 : ZMod p)) *
        (Polynomial.C rinv * hbez_2b + hr1)
    have haa_dvd_Fy2 : a * a ∣ curvePoly45 (ZMod p) - y ^ 2 := by
      rcases ha_dvd_rem with ⟨qrem, hqrem⟩
      exact ⟨qrem - (Polynomial.C s1 * Polynomial.X + Polynomial.C s0) ^ 2, by
        dsimp only [y]; linear_combination hQ + a * hqrem⟩
    have ha_dvd_yb : a ∣ y - b := ⟨Polynomial.C s1 * Polynomial.X + Polynomial.C s0, by
      dsimp only [y]; ring⟩
    have hcomp_id := s45_mum_mul_ideal_eq_of_dvd p hp h2 a b a b y
      (s45_divA_ne p _) (s45_divA_ne p _) hv.2.2.2.2 hv.2.2.2.2 ha_dvd_yb ha_dvd_yb haa_dvd_Fy2
    exact s45_harleyPart2_sound p hp h2 u1 u0 u1 u0 v1 v0 v1 v0 r s1p s0p winv hv hv hwinv
      haa_dvd_Fy2 hcomp_id

end SingmastersConjecture
