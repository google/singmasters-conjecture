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

/-!
# Mordell–Weil Sieve Cantor Soundness: HarleyPart2 (Pillar 6)

Proves `sieve45_cantor_harley_part2`.
-/

@[expose] public section

namespace SingmastersConjecture

set_option maxHeartbeats 4000000 in
-- Ported proof from LEMMA graph requires >200k heartbeats
/-- Cantor soundness component `sieve45_cantor_harley_part2`. -/
theorem sieve45_cantor_harley_part2 (p : ℕ) (hp : Sieve45GoodPrime p)
    [Fact p.Prime] [Fact ((5 : ZMod p) ≠ 0)] (h2 : (2 : ZMod p) ≠ 0)
    (valid : Sieve45Div → Prop) (toJ : Sieve45Div → J45 (ZMod p))
    (toClass : ∀ (a b : Polynomial (ZMod p)), a ≠ 0 →
      a ∣ curvePoly45 (ZMod p) - b ^ 2 → J45 (ZMod p))
    (hv_iff : ∀ d, valid d ↔ match d with
      | some none => True
      | some (some (Sum.inl (u0, v0))) => u0 < p ∧ v0 < p ∧
          (Polynomial.X - Polynomial.C (u0 : ZMod p)) ∣ curvePoly45 (ZMod p) -
            (Polynomial.C (v0 : ZMod p)) ^ 2
      | some (some (Sum.inr (u1, u0, v1, v0))) => u1 < p ∧ u0 < p ∧ v1 < p ∧ v0 < p ∧
          (Polynomial.X ^ 2 + Polynomial.C (u1 : ZMod p) * Polynomial.X +
            Polynomial.C (u0 : ZMod p)) ∣
            curvePoly45 (ZMod p) - (Polynomial.C (v1 : ZMod p) * Polynomial.X +
              Polynomial.C (v0 : ZMod p)) ^ 2
      | none => False)
    (htoJ0 : ∀ h1 hd, toJ s45Zero = toClass 1 0 h1 hd)
    (htoJ1 : ∀ u0 v0 (_ : u0 < p) (_ : v0 < p) ha hd,
      toJ (s45Deg1 u0 v0) = toClass (Polynomial.X -
        Polynomial.C (u0 : ZMod p)) (Polynomial.C (v0 : ZMod p)) ha hd)
    (htoJ2 : ∀ u1 u0 v1 v0 (_ : u1 < p) (_ : u0 < p) (_ : v1 < p) (_ : v0 < p) ha hd,
      toJ (s45Deg2 u1 u0 v1 v0) =
        toClass (Polynomial.X ^ 2 + Polynomial.C (u1 : ZMod p) * Polynomial.X +
          Polynomial.C (u0 : ZMod p))
          (Polynomial.C (v1 : ZMod p) * Polynomial.X + Polynomial.C (v0 : ZMod p)) ha hd)
    (hEq : ∀ a1 b1 a2 b2 ha1 hd1 ha2 hd2,
      j45MumfordIdeal a1 b1 = j45MumfordIdeal a2 b2 →
      toClass a1 b1 ha1 hd1 = toClass a2 b2 ha2 hd2)
    (hRed : ∀ (a b ap qb2 bp : Polynomial (ZMod p)) (c : ZMod p),
        ∀ (_ : c ≠ 0) (ha : a ≠ 0) (hap : ap ≠ 0),
        a * (Polynomial.C c * ap) = curvePoly45 (ZMod p) - b ^ 2 →
        qb2 * ap + bp = -b →
        ∃ (hd1 : a ∣ curvePoly45 (ZMod p) - b ^ 2)
          (hd2 : ap ∣ curvePoly45 (ZMod p) - bp ^ 2),
          toClass ap bp hap hd2 = toClass a b ha hd1)
    (hAddIdeal : ∀ a1 b1 a2 b2 y : Polynomial (ZMod p),
        ∀ (ha1 : a1 ≠ 0) (ha2 : a2 ≠ 0)
          (hd1 : a1 ∣ curvePoly45 (ZMod p) - b1 ^ 2)
          (hd2 : a2 ∣ curvePoly45 (ZMod p) - b2 ^ 2)
          (hd12 : a1 * a2 ∣ curvePoly45 (ZMod p) - y ^ 2),
        j45MumfordIdeal a1 b1 * j45MumfordIdeal a2 b2 = j45MumfordIdeal (a1 * a2) y →
        toClass (a1 * a2) y (mul_ne_zero ha1 ha2) hd12 =
          toClass a1 b1 ha1 hd1 + toClass a2 b2 ha2 hd2) :
    ∀ (u11 u10 u21 u20 v11 v10 v21 v20 r s1p s0p winv : Nat),
      valid (s45Deg2 u11 u10 v11 v10) → valid (s45Deg2 u21 u20 v21 v20) →
      (((r * s1p % p) * winv) % p) = 1 →
      let a1 := Polynomial.X ^ 2 + Polynomial.C (u11 : ZMod p) * Polynomial.X +
          Polynomial.C (u10 : ZMod p)
      let b1 := Polynomial.C (v11 : ZMod p) * Polynomial.X + Polynomial.C (v10 : ZMod p)
      let a2 := Polynomial.X ^ 2 + Polynomial.C (u21 : ZMod p) * Polynomial.X +
          Polynomial.C (u20 : ZMod p)
      let b2 := Polynomial.C (v21 : ZMod p) * Polynomial.X + Polynomial.C (v20 : ZMod p)
      let y := b2 + a2 * (Polynomial.C ((((winv * s1p % p) * s1p) % p : Nat) : ZMod p) *
          Polynomial.X +
        Polynomial.C ((((winv * s1p % p) * s0p) % p : Nat) : ZMod p))
      a1 * a2 ∣ curvePoly45 (ZMod p) - y ^ 2 →
      j45MumfordIdeal a1 b1 * j45MumfordIdeal a2 b2 = j45MumfordIdeal (a1 * a2) y →
      let res := sieve45HarleyPart2 p u11 u10 u21 u20 v21 v20 r s1p s0p winv
      valid (s45Div2ToDiv res) ∧
      toJ (s45Div2ToDiv res) = toJ (s45Deg2 u11 u10 v11 v10) + toJ (s45Deg2 u21 u20 v21 v20) :=
  by
  have _ := h2
  have s45_deg2_monic {q : ℕ} [Fact q.Prime] (u1 u0 : ZMod q) :
      (Polynomial.X ^ 2 + Polynomial.C u1 * Polynomial.X + Polynomial.C u0).Monic := by
    rw [add_assoc]; exact Polynomial.monic_X_pow_add (by compute_degree!)
  have s45_deg2_natDeg {q : ℕ} [Fact q.Prime] (u1 u0 : ZMod q) :
      (Polynomial.X ^ 2 + Polynomial.C u1 * Polynomial.X + Polynomial.C u0).natDegree = 2 := by
    rw [add_assoc, Polynomial.natDegree_add_eq_left_of_natDegree_lt (by compute_degree!)]; simp
  have s45_deg1_lt2 {q : ℕ} [Fact q.Prime] (v1 v0 : ZMod q) :
      (Polynomial.C v1 * Polynomial.X + Polynomial.C v0).natDegree < 2 := by compute_degree!
  have s45_deg3_lt4 {q : ℕ} [Fact q.Prime] (c3 c2 c1 c0 : ZMod q) :
      (Polynomial.C c3 * Polynomial.X ^ 3 + Polynomial.C c2 * Polynomial.X ^ 2 +
        Polynomial.C c1 * Polynomial.X + Polynomial.C c0).natDegree < 4 := by compute_degree!
  have s45_fNat_eq {α : Type} (n : Nat) (k : Nat → α) : sieve45FNat n k = k n := by cases n <;> rfl
  have s45_ne_of_beq_false {a b : ℕ} (h : Nat.beq a b = false) : a ≠ b := by
    intro heq; subst heq; rw [Nat.beq_refl] at h; cases h
  have s45_beq_false_of_ne {a b : ℕ} (h : a ≠ b) : Nat.beq a b = false := by
    cases hb : Nat.beq a b with | false => rfl | true => exact absurd (Nat.eq_of_beq_eq_true hb) h
  let s45DivA (q : ℕ) (d : Sieve45Div) : Polynomial (ZMod q) := match d with
    | some none => 1
    | some (some (Sum.inl (u0, _))) => Polynomial.X - Polynomial.C (u0 : ZMod q)
    | some (some (Sum.inr (u1, u0, _, _))) => Polynomial.X ^ 2 + Polynomial.C (u1 : ZMod q) *
      Polynomial.X + Polynomial.C (u0 : ZMod q)
    | none => 1
  let s45DivB (q : ℕ) (d : Sieve45Div) : Polynomial (ZMod q) := match d with
    | some none => 0
    | some (some (Sum.inl (_, v0))) => Polynomial.C (v0 : ZMod q)
    | some (some (Sum.inr (_, _, v1, v0))) => Polynomial.C (v1 : ZMod q) * Polynomial.X +
      Polynomial.C (v0 : ZMod q)
    | none => 0
  let s45Valid (q : ℕ) (d : Sieve45Div) : Prop := match d with
    | some none => True
    | some (some (Sum.inl (u0, v0))) => u0 < q ∧ v0 <
      q ∧ s45DivA q (s45Deg1 u0 v0) ∣ curvePoly45 (ZMod q) - (s45DivB q (s45Deg1 u0 v0)) ^ 2
    | some (some (Sum.inr (u1, u0, v1, v0))) => u1 < q ∧ u0 < q ∧ v1 < q ∧ v0 < q ∧
        s45DivA q (s45Deg2 u1 u0 v1 v0) ∣ curvePoly45 (ZMod q) -
          (s45DivB q (s45Deg2 u1 u0 v1 v0)) ^ 2
    | none => False
  have s45_divA_monic (q : ℕ) [Fact q.Prime] (d : Sieve45Div) : (s45DivA q d).Monic := by
    rcases d with _ | (_ | (⟨_, _⟩ | ⟨_, _, _, _⟩))
    · exact Polynomial.monic_one
    · exact Polynomial.monic_one
    · exact Polynomial.monic_X_sub_C _
    · exact s45_deg2_monic _ _
  have s45_divA_ne (q : ℕ) [Fact q.Prime] (d : Sieve45Div) : s45DivA q d ≠ 0 :=
      (s45_divA_monic q d).ne_zero
  have s45_valid_dvd (q : ℕ) (d : Sieve45Div) (hd : s45Valid q d) :
      s45DivA q d ∣ curvePoly45 (ZMod q) - (s45DivB q d) ^ 2 := by
    rcases d with _ | (_ | (⟨_, _⟩ | ⟨_, _, _, _⟩))
    · exact False.elim hd
    · exact one_dvd _
    · exact hd.2.2
    · exact hd.2.2.2.2
  let s45MumIdeal {q : ℕ} [Fact q.Prime] (a b : Polynomial (ZMod q)) : Ideal (CoordRing45 (ZMod q))
      := j45MumfordIdeal a b
  have hs45Valid_iff : ∀ d, valid d ↔ s45Valid p d := hv_iff
  let s45MumClass (a b : Polynomial (ZMod p)) (ha : a ≠ 0) (hd : a ∣ curvePoly45 (ZMod p) -
      b ^ 2) : J45 (ZMod p) := toClass a b ha hd
  let s45ToJ (d : Sieve45Div) : J45 (ZMod p) := toJ d
  have s45_toJ_eq (d : Sieve45Div) (h : s45Valid p d) :
      s45ToJ d = s45MumClass (s45DivA p d) (s45DivB p d) (s45_divA_ne p d) (s45_valid_dvd p d h) :=
        by
    rcases d with _ | (_ | (⟨u0, v0⟩ | ⟨u1, u0, v1, v0⟩))
    · exact False.elim h
    · exact htoJ0 _ _
    · exact htoJ1 u0 v0 h.1 h.2.1 _ _
    · exact htoJ2 u1 u0 v1 v0 h.1 h.2.1 h.2.2.1 h.2.2.2.1 _ _
  have s45_mumClass_eq_of_ideal : ∀ a1 b1 a2 b2 ha1 hd1 ha2 hd2,
      s45MumIdeal a1 b1 = s45MumIdeal a2 b2 →
      s45MumClass a1 b1 ha1 hd1 = s45MumClass a2 b2 ha2 hd2 := hEq
  have s45_red_sound : ∀ (a b ap qb2 bp : Polynomial (ZMod p)) (c : ZMod p),
      ∀ (_ : c ≠ 0) (ha : a ≠ 0) (hap : ap ≠ 0),
      a * (Polynomial.C c * ap) = curvePoly45 (ZMod p) - b ^ 2 →
      qb2 * ap + bp = -b →
      ∃ (hd1 : a ∣ curvePoly45 (ZMod p) - b ^ 2)
        (hd2 : ap ∣ curvePoly45 (ZMod p) - bp ^ 2),
        s45MumClass ap bp hap hd2 = s45MumClass a b ha hd1 := hRed
  have s45_harleyPart2_sound
      (u11 u10 u21 u20 v11 v10 v21 v20 r s1p s0p winv : Nat)
      (hv1 : s45Valid p (s45Deg2 u11 u10 v11 v10)) (hv2 : s45Valid p (s45Deg2 u21 u20 v21 v20))
      (hwinv : (((r * s1p % p) * winv) % p) = 1)
      (ha12_dvd : s45DivA p (s45Deg2 u11 u10 v11 v10) * s45DivA p (s45Deg2 u21 u20 v21 v20) ∣
        curvePoly45 (ZMod p) - (s45DivB p (s45Deg2 u21 u20 v21 v20) +
          s45DivA p (s45Deg2 u21 u20 v21 v20) *
            (Polynomial.C ((((winv * s1p % p) * s1p) % p : Nat) : ZMod p) * Polynomial.X +
             Polynomial.C ((((winv * s1p % p) * s0p) % p : Nat) : ZMod p))) ^ 2)
      (hcomp_id : s45MumIdeal (s45DivA p (s45Deg2 u11 u10 v11 v10)) (s45DivB p (s45Deg2 u11 u10 v11
        v10)) *
          s45MumIdeal (s45DivA p (s45Deg2 u21 u20 v21 v20)) (s45DivB p (s45Deg2 u21 u20 v21 v20)) =
        s45MumIdeal (s45DivA p (s45Deg2 u11 u10 v11 v10) * s45DivA p (s45Deg2 u21 u20 v21 v20))
          (s45DivB p (s45Deg2 u21 u20 v21 v20) +
            s45DivA p (s45Deg2 u21 u20 v21 v20) *
              (Polynomial.C ((((winv * s1p % p) * s1p) % p : Nat) : ZMod p) * Polynomial.X +
               Polynomial.C ((((winv * s1p % p) * s0p) % p : Nat) : ZMod p)))) :
      let res := sieve45HarleyPart2 p u11 u10 u21 u20 v21 v20 r s1p s0p winv
      s45Valid p (s45Div2ToDiv res) ∧
      s45ToJ (s45Div2ToDiv res) = s45ToJ (s45Deg2 u11 u10 v11 v10) +
        s45ToJ (s45Deg2 u21 u20 v21 v20) := by
    have hp_pos : 0 < p := hp.1.pos
    have hp_ge3 : 3 ≤ p := by have := hp.1.two_le; have := hp.2.1; omega
    set a1 := s45DivA p (s45Deg2 u11 u10 v11 v10)
    set b1 := s45DivB p (s45Deg2 u11 u10 v11 v10)
    set a2 := s45DivA p (s45Deg2 u21 u20 v21 v20)
    set b2 := s45DivB p (s45Deg2 u21 u20 v21 v20)
    set s1 : ZMod p := ((((winv * s1p % p) * s1p) % p : Nat) : ZMod p)
    set s0 : ZMod p := ((((winv * s1p % p) * s0p) % p : Nat) : ZMod p)
    set y := b2 + a2 * (Polynomial.C s1 * Polynomial.X + Polynomial.C s0)
    have hwinv_z : (r : ZMod p) * (s1p : ZMod p) * (winv : ZMod p) = 1 := by
      have := congrArg (Nat.cast : ℕ → ZMod p) hwinv; simpa [ZMod.natCast_mod,
          Nat.cast_mul] using this
    have hs1_eq : s1 = (winv : ZMod p) * (s1p : ZMod p) * (s1p : ZMod p) := by
      simp [s1, ZMod.natCast_mod, Nat.cast_mul]
    have hs1_mul_inv : s1 * ((((winv * r % p) * r) % p : Nat) : ZMod p) = 1 := by
      rw [hs1_eq]; simp only [ZMod.natCast_mod, Nat.cast_mul]
      calc (winv : ZMod p) * s1p * s1p * (winv * r * r) = (r * s1p * winv) * (r * s1p * winv) := by
            ring
        _ = 1 := by rw [hwinv_z, mul_one]
    have hs1_ne : s1 ≠ 0 := fun h0 => by
      rw [h0, zero_mul] at hs1_mul_inv; exact zero_ne_one hs1_mul_inv
    dsimp only
    unfold sieve45HarleyPart2
    set s1inv_n := ((winv * r % p) * r) % p with hs1inv_n; rw [s45_fNat_eq]; try dsimp -zeta only
    set s1_n := ((winv * s1p % p) * s1p) % p with hs1_n; rw [s45_fNat_eq]; try dsimp -zeta only
    set s0_n := ((winv * s1p % p) * s0p) % p with hs0_n; rw [s45_fNat_eq]; try dsimp -zeta only
    set B2_n := (s0_n + s1_n * u21) % p with hB2_n; rw [s45_fNat_eq]; try dsimp -zeta only
    set B1_n := (s0_n * u21 + s1_n * u20 +
        v21) % p with hB1_n; rw [s45_fNat_eq]; try dsimp -zeta only
    set B0_n := (s0_n * u20 + v20) % p with hB0_n; rw [s45_fNat_eq]; try dsimp -zeta only
    set c3_n := (u11 + u21) % p with hc3_n; rw [s45_fNat_eq]; try dsimp -zeta only
    set c2_n := (u10 + u20 + u11 * u21) % p with hc2_n; rw [s45_fNat_eq]; try dsimp -zeta only
    set s1inv2_n := (s1inv_n * s1inv_n) % p with hs1inv2_n; rw [s45_fNat_eq]; try dsimp -zeta only
    set u1n := ((2 * s1_n * B2_n + 2 * p - 5) * s1inv2_n + p -
        c3_n) % p with hu1n; rw [s45_fNat_eq]; try dsimp -zeta only
    set u0n := ((B2_n * B2_n + 2 * s1_n * B1_n) * s1inv2_n + 2 * p - (c3_n * u1n) % p -
        c2_n) % p with hu0n; rw [s45_fNat_eq]; try dsimp -zeta only
    set q0_n := (B2_n + p - (s1_n * u1n) % p) % p with hq0_n; rw [s45_fNat_eq]; try dsimp -zeta only
    set v1n := (s1_n * u0n + q0_n * u1n + p -
        B1_n) % p with hv1n; rw [s45_fNat_eq]; try dsimp -zeta only
    set v0n := (q0_n * u0n + p - B0_n) % p with hv0n; rw [s45_fNat_eq]; try dsimp -zeta only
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
      have : (s1inv2_n : ZMod p) = (s1inv_n : ZMod p) ^ 2 := by
        rw [hs1inv2_n]; simp [ZMod.natCast_mod, sq]
      rw [this, ← mul_pow, mul_comm, hs1_mul_inv, one_pow]
    have hu1n_z : (u1n : ZMod p) = (2 * s1 * B2_n - 5) * s1inv2_n - c3_n := by
      have h5le : 5 ≤ 2 * s1_n * B2_n + 2 * p := by omega
      have hc3le : c3_n ≤ (2 * s1_n * B2_n + 2 * p - 5) * s1inv2_n + p := by
        rw [hc3_n]; have := Nat.mod_lt (u11 + u21) hp_pos; omega
      rw [hu1n]
      simp only [ZMod.natCast_mod, Nat.cast_sub hc3le, Nat.cast_add, Nat.cast_mul,
        Nat.cast_sub h5le, ZMod.natCast_self, hs1n_z, Nat.cast_ofNat]
      ring
    have hu0n_z : (u0n : ZMod p) = ((B2_n : ZMod p) ^ 2 + 2 * s1 * B1_n) * s1inv2_n - c3_n * u1n -
        c2_n := by
      have hle1 : (c3_n * u1n) % p ≤ (B2_n * B2_n + 2 * s1_n * B1_n) * s1inv2_n + 2 * p := by
        have := Nat.mod_lt (c3_n * u1n) hp_pos; omega
      have hle2 : c2_n ≤ (B2_n * B2_n + 2 * s1_n * B1_n) * s1inv2_n + 2 * p - (c3_n * u1n) % p := by
        have h1 := Nat.mod_lt (c3_n * u1n) hp_pos
        have h2' : c2_n < p := by rw [hc2_n]; exact Nat.mod_lt _ hp_pos
        omega
      rw [hu0n]
      simp only [ZMod.natCast_mod, Nat.cast_sub hle2, Nat.cast_sub hle1, Nat.cast_add,
        Nat.cast_mul, ZMod.natCast_self, hs1n_z, Nat.cast_ofNat]
      ring
    have hq0_z : (q0_n : ZMod p) = B2_n - s1 * u1n := by
      have hle : (s1_n * u1n) % p ≤ B2_n + p := by have := Nat.mod_lt (s1_n * u1n) hp_pos; omega
      rw [hq0_n]
      simp only [ZMod.natCast_mod, Nat.cast_sub hle, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self,
          hs1n_z]
      ring
    have hv1n_z : (v1n : ZMod p) = s1 * u0n + q0_n * u1n - B1_n := by
      have hle : B1_n ≤ s1_n * u0n + q0_n * u1n + p := by
        have : B1_n < p := by rw [hB1_n]; exact Nat.mod_lt _ hp_pos
        omega
      rw [hv1n]
      simp only [ZMod.natCast_mod, Nat.cast_sub hle, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self,
          hs1n_z]
      ring
    have hv0n_z : (v0n : ZMod p) = q0_n * u0n - B0_n := by
      have hle : B0_n ≤ q0_n * u0n + p := by
        have : B0_n < p := by rw [hB0_n]; exact Nat.mod_lt _ hp_pos
        omega
      rw [hv0n]
      simp only [ZMod.natCast_mod, Nat.cast_sub hle, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self]
      ring
    have hy_exp : y = Polynomial.C s1 * Polynomial.X ^ 3 + Polynomial.C (B2_n : ZMod p) *
        Polynomial.X ^ 2 +
        Polynomial.C (B1_n : ZMod p) * Polynomial.X + Polynomial.C (B0_n : ZMod p) := by
      dsimp only [y, a2, b2, s45DivA, s45DivB]
      rw [hB2, hB1, hB0]; simp only [map_add, map_mul]; ring
    set a3 := s45DivA p (s45Deg2 u1n u0n v1n v0n)
    set b3 := s45DivB p (s45Deg2 u1n u0n v1n v0n)
    have ha3_eq : a1 * a2 * (Polynomial.C (-(s1 ^ 2)) * a3) = curvePoly45 (ZMod p) - y ^ 2 := by
      rcases ha12_dvd with ⟨Q, hQ⟩
      set D := (curvePoly45 (ZMod p) - y ^ 2) - a1 * a2 * (Polynomial.C (-(s1 ^ 2)) * a3)
      have hD_dvd : a1 * a2 ∣ D :=
        ⟨Q - Polynomial.C (-(s1 ^ 2)) * a3, by dsimp only [D]; linear_combination hQ⟩
      have ha12_deg : (a1 * a2).natDegree = 4 := by
        rw [Polynomial.natDegree_mul (s45_divA_ne p (s45Deg2 u11 u10 v11 v10)) (s45_divA_ne p
            (s45Deg2 u21 u20 v21 v20)),
          s45_deg2_natDeg, s45_deg2_natDeg]
      have hD_coeff : ∀ k : ℕ, 4 ≤ k → D.coeff k = 0 := by
        intro k hk
        set d1 : ZMod p := (u11 : ZMod p) * u20 + u10 * u21
        set d0 : ZMod p := (u10 : ZMod p) * u20
        set w : ZMod p := -(s1 ^ 2)
        have ha12_e : a1 * a2 = Polynomial.X ^ 4 + Polynomial.C (c3_n : ZMod p) * Polynomial.X ^ 3 +
            Polynomial.C (c2_n : ZMod p) * Polynomial.X ^ 2 +
            Polynomial.C d1 * Polynomial.X + Polynomial.C d0 := by
          dsimp only [a1, a2, s45DivA, d1, d0]; rw [hc3, hc2]; simp only [map_add, map_mul]; ring
        have hy2_e : y ^ 2 = Polynomial.C (-w) * Polynomial.X ^ 6 +
            Polynomial.C ((2 : ZMod p) * s1 * (B2_n : ZMod p)) * Polynomial.X ^ 5 +
            Polynomial.C ((B2_n : ZMod p) ^ 2 + 2 * s1 * (B1_n : ZMod p)) * Polynomial.X ^ 4 +
            Polynomial.C ((2 : ZMod p) * s1 * (B0_n : ZMod p) + 2 * (B2_n : ZMod p) *
              (B1_n : ZMod p)) * Polynomial.X ^ 3 +
            Polynomial.C ((B1_n : ZMod p) ^ 2 + 2 * (B2_n : ZMod p) * (B0_n : ZMod p)) *
              Polynomial.X ^ 2 +
            Polynomial.C ((2 : ZMod p) * (B1_n : ZMod p) * (B0_n : ZMod p)) * Polynomial.X +
            Polynomial.C ((B0_n : ZMod p) ^ 2) := by
          rw [hy_exp]; dsimp only [w]; simp only [neg_neg, map_add, map_mul, map_pow,
              map_ofNat]; ring
        have hF_e : curvePoly45 (ZMod p) = Polynomial.C (5 : ZMod p) * Polynomial.X ^ 5 -
            Polynomial.C (25 : ZMod p) * Polynomial.X ^ 3 +
            Polynomial.C (20 : ZMod p) * Polynomial.X + Polynomial.C (25 : ZMod p) := by
          dsimp only [curvePoly45, polyF45]; simp only [map_ofNat]; ring
        have hprod_e : a1 * a2 * (Polynomial.C w * a3) =
            Polynomial.C w * Polynomial.X ^ 6 +
            Polynomial.C (w * ((c3_n : ZMod p) + u1n)) * Polynomial.X ^ 5 +
            Polynomial.C (w * ((c2_n : ZMod p) + (c3_n : ZMod p) * u1n + u0n)) * Polynomial.X ^ 4 +
            Polynomial.C (w * (d1 + (c2_n : ZMod p) * u1n + (c3_n : ZMod p) * u0n)) *
              Polynomial.X ^ 3 +
            Polynomial.C (w * (d0 + d1 * (u1n : ZMod p) + (c2_n : ZMod p) * u0n)) *
              Polynomial.X ^ 2 +
            Polynomial.C (w * (d0 * (u1n : ZMod p) + d1 * (u0n : ZMod p))) * Polynomial.X +
            Polynomial.C (w * (d0 * (u0n : ZMod p))) := by
          rw [ha12_e]; dsimp only [a3, s45DivA]; simp only [map_add, map_mul]; ring
        change ((curvePoly45 (ZMod p) - y ^ 2) - a1 * a2 * (Polynomial.C w * a3)).coeff k = 0
        rw [hF_e, hy2_e, hprod_e]
        simp only [Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_C_mul,
          Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C]
        rcases (show k = 4 ∨ k = 5 ∨ k = 6 ∨ 7 ≤ k by omega) with rfl | rfl | rfl | hk7
        · simp only [show (4 : ℕ) ≠ 6 by decide, show (4 : ℕ) ≠ 5 by decide,
            show (4 : ℕ) ≠ 3 by decide, show (4 : ℕ) ≠ 2 by decide,
            show (1 : ℕ) ≠ 4 by decide, show (4 : ℕ) ≠ 0 by decide, ↓reduceIte,
            mul_zero, mul_one, sub_zero, zero_sub, add_zero, zero_add]
          dsimp only [w]; rw [hu0n_z]; linear_combination ((B2_n : ZMod p) ^ 2 +
            2 * s1 * B1_n) * hs1inv2
        · simp only [show (5 : ℕ) ≠ 6 by decide, show (5 : ℕ) ≠ 4 by decide,
            show (5 : ℕ) ≠ 3 by decide, show (5 : ℕ) ≠ 2 by decide,
            show (1 : ℕ) ≠ 5 by decide, show (5 : ℕ) ≠ 0 by decide, ↓reduceIte,
            mul_zero, mul_one, sub_zero, add_zero, zero_add]
          dsimp only [w]; rw [hu1n_z]; linear_combination (2 * s1 * B2_n - 5) * hs1inv2
        · simp only [show (6 : ℕ) ≠ 5 by decide, show (6 : ℕ) ≠ 4 by decide,
            show (6 : ℕ) ≠ 3 by decide, show (6 : ℕ) ≠ 2 by decide,
            show (1 : ℕ) ≠ 6 by decide, show (6 : ℕ) ≠ 0 by decide, ↓reduceIte,
            mul_zero, mul_one, sub_zero, zero_sub, add_zero]
          ring
        · simp only [show k ≠ 6 by omega, show k ≠ 5 by omega, show k ≠ 4 by omega,
            show k ≠ 3 by omega, show k ≠ 2 by omega, show (1 : ℕ) ≠ k by omega,
                show k ≠ 0 by omega,
            ↓reduceIte, mul_zero, sub_zero, add_zero]
      have hD_zero : D = 0 := by
        by_contra hne0
        have hge4 : 4 ≤ D.natDegree := by
          have := Polynomial.natDegree_le_of_dvd hD_dvd hne0; omega
        exact Polynomial.leadingCoeff_ne_zero.mpr hne0 (hD_coeff D.natDegree hge4)
      exact (sub_eq_zero.mp hD_zero).symm
    have hb3_eq : (-(Polynomial.C s1 * Polynomial.X + Polynomial.C (q0_n : ZMod p))) * a3 + b3 =
        -y := by
      rw [hy_exp]; dsimp only [a3, b3, s45DivA, s45DivB]
      rw [hv1n_z, hv0n_z, hq0_z]; simp only [map_add, map_sub, map_mul]; ring
    rcases s45_red_sound (a1 * a2) y a3 (-(Polynomial.C s1 * Polynomial.X +
        Polynomial.C (q0_n : ZMod p))) b3
      (-(s1 ^ 2)) (neg_ne_zero.mpr (pow_ne_zero 2 hs1_ne))
      (mul_ne_zero (s45_divA_ne p (s45Deg2 u11 u10 v11 v10)) (s45_divA_ne p (s45Deg2 u21 u20 v21
        v20)))
      (s45_divA_ne p (s45Deg2 u1n u0n v1n v0n)) ha3_eq hb3_eq with ⟨hd_12, hd_3, hclass_3⟩
    have hv_res : s45Valid p (s45Deg2 u1n u0n v1n v0n) :=
      ⟨by rw [hu1n]; exact Nat.mod_lt _ hp_pos, by rw [hu0n]; exact Nat.mod_lt _ hp_pos,
       by rw [hv1n]; exact Nat.mod_lt _ hp_pos, by rw [hv0n]; exact Nat.mod_lt _ hp_pos, hd_3⟩
    refine ⟨hv_res, ?_⟩
    rw [s45_toJ_eq _ hv_res, s45_toJ_eq _ hv1, s45_toJ_eq _ hv2]
    exact (hEq _ _ a3 b3 _ _ _ hd_3 rfl).trans (hclass_3.trans (hAddIdeal a1 b1 a2 b2 y _ _ _ _
        hd_12 hcomp_id))
  intro u11 u10 u21 u20 v11 v10 v21 v20 r s1p s0p winv hv1 hv2 hwinv
  dsimp only
  intro ha12 hcomp
  rcases s45_harleyPart2_sound u11 u10 u21 u20 v11 v10 v21 v20 r s1p s0p winv
    ((hs45Valid_iff _).mp hv1) ((hs45Valid_iff _).mp hv2) hwinv ha12 hcomp with ⟨hv_res, hJ_res⟩
  exact ⟨(hs45Valid_iff _).mpr hv_res, hJ_res⟩

end SingmastersConjecture
