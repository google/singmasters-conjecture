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
public import SingmastersConjecture.FourFive.KummerFastDefs
public import SingmastersConjecture.FourFive.Jacobian.Defs
public import SingmastersConjecture.FourFive.Jacobian.Kummer.Defs
public import SingmastersConjecture.FourFive.Jacobian.FiniteCerts.Defs

@[expose] public section

namespace SingmastersConjecture

set_option maxHeartbeats 1000000 in
-- Ported proof from LEMMA proof graph.
theorem j45_kummer_box8_k1_odd_val :
    ∀ k1 k2 k3 k4 : ℤ,
    k1 = 2 ∨ k1 = 3 ∨ k1 = 6 ∨ k1 = 7 ∨ k1 = 8 →
    IsPrimTuple45 ![k1, k2, k3, k4] →
    -8 ≤ k2 → k2 ≤ 8 → -8 ≤ k3 → k3 ≤ 8 → -8 ≤ k4 → k4 ≤ 8 →
    rkummerQuartic45 ![k1, k2, k3, k4] = 0 → False :=
by
  have hprim_contra : ∀ (p : ℕ) (a b c d : ℤ), 1 < p →
      IsPrimTuple45 ![a, b, c, d] →
      (p : ℤ) ∣ a → (p : ℤ) ∣ b → (p : ℤ) ∣ c → (p : ℤ) ∣ d → False := by
    intro p a b c d hp hprim ha hb hc hd
    have hpg : p ∣ rkummerGcd45 ![a, b, c, d] := by
      change p ∣ Nat.gcd (Nat.gcd a.natAbs b.natAbs) (Nat.gcd c.natAbs d.natAbs)
      exact Nat.dvd_gcd
        (Nat.dvd_gcd (Int.natCast_dvd.mp ha) (Int.natCast_dvd.mp hb))
        (Nat.dvd_gcd (Int.natCast_dvd.mp hc) (Int.natCast_dvd.mp hd))
    rw [show rkummerGcd45 ![a, b, c, d] = 1 from hprim] at hpg
    have := Nat.dvd_one.mp hpg
    omega
  have hdvd2_sq : ∀ x : ℤ, (2 : ℤ) ∣ x ^ 2 → (2 : ℤ) ∣ x := fun x h => by
    exact_mod_cast Int.Prime.dvd_pow' (n := x) (k := 2) (p := 2) (by norm_num) (by exact_mod_cast h)
  have hdvd3_sq : ∀ x : ℤ, (3 : ℤ) ∣ x ^ 2 → (3 : ℤ) ∣ x := fun x h => by
    exact_mod_cast Int.Prime.dvd_pow' (n := x) (k := 2) (p := 3) (by norm_num) (by exact_mod_cast h)
  have hdvd7_sq : ∀ x : ℤ, (7 : ℤ) ∣ x ^ 2 → (7 : ℤ) ∣ x := fun x h => by
    exact_mod_cast Int.Prime.dvd_pow' (n := x) (k := 2) (p := 7) (by norm_num) (by exact_mod_cast h)
  have h_master : ∀ k1 k2 k3 k4,
      (rA45 k1 k2 k3 * k4 - rB045 k1 k2 k3) ^ 2 -
        rA45 k1 k2 k3 * rkummerQuartic45 ![k1, k2, k3, k4] = 4 * k1 * rR45 k1 k2 k3 := by
    intro k1 k2 k3 k4
    simp only [rkummerQuartic45, rA45, rB045, rR45, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    ring
  have hQ_scale : ∀ p a b c k4,
      rkummerQuartic45 ![p * a, p * b, p * c, k4] =
        p ^ 2 * (rA45 a b c * k4 ^ 2 - 2 * p * rB045 a b c * k4 + p ^ 2 * rC45 a b c) := by
    intro p a b c k4
    simp only [rkummerQuartic45, rA45, rB045, rC45, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    ring
  have h_master_sq : ∀ k1 k2 k3 k4, rkummerQuartic45 ![k1, k2, k3, k4] = 0 →
      ∃ m : ℤ, rA45 k1 k2 k3 * k4 - rB045 k1 k2 k3 = 2 * m ∧ m ^ 2 = k1 * rR45 k1 k2 k3 := by
    intro k1 k2 k3 k4 hq
    have hm := h_master k1 k2 k3 k4
    rw [hq, mul_zero, sub_zero] at hm
    rcases hdvd2_sq (rA45 k1 k2 k3 * k4 - rB045 k1 k2 k3)
        ⟨2 * k1 * rR45 k1 k2 k3, by rw [hm]; ring⟩ with ⟨m, hm2⟩
    refine ⟨m, hm2, ?_⟩
    have h4 : 4 * m ^ 2 = 4 * (k1 * rR45 k1 k2 k3) := by
      rw [hm2] at hm; linear_combination hm
    linarith only [h4]
  have hR_mod_p_zero : ∀ (p : ℕ), (p = 2 ∨ p = 3 ∨ p = 7) →
      ∀ (k1 k2 k3 : ℤ), (p : ℤ) ∣ k1 → (p : ℤ) ∣ rR45 k1 k2 k3 →
      (p : ℤ) ∣ k2 ∧ (p : ℤ) ∣ k3 := by
    intro p hp k1 k2 k3 hk1 hR
    have hR0 : rR45 k1 k2 k3 - (5 * k2 ^ 5 + 4 * k2 ^ 4 * k3 - 5 * k2 ^ 2 * k3 ^ 3 + k3 ^ 5) =
        k1 * (25 * k1 ^ 4 + 20 * k1 ^ 3 * k2 + 16 * k1 ^ 3 * k3 + 75 * k1 ^ 2 * k2 * k3 +
          40 * k1 ^ 2 * k3 ^ 2 - 25 * k1 * k2 ^ 3 - 20 * k1 * k2 ^ 2 * k3 +
          25 * k1 * k2 * k3 ^ 2 + 33 * k1 * k3 ^ 3 - 25 * k2 ^ 3 * k3 -
          16 * k2 ^ 2 * k3 ^ 2 + 10 * k3 ^ 4) := by
      simp only [rR45]; ring
    have hdvd0 : (p : ℤ) ∣ 5 * k2 ^ 5 + 4 * k2 ^ 4 * k3 - 5 * k2 ^ 2 * k3 ^ 3 + k3 ^ 5 := by
      have hd1 : (p : ℤ) ∣
          rR45 k1 k2 k3 - (5 * k2 ^ 5 + 4 * k2 ^ 4 * k3 - 5 * k2 ^ 2 * k3 ^ 3 + k3 ^ 5) := by
        rw [hR0]; exact dvd_mul_of_dvd_left hk1 _
      simpa using dvd_sub hR hd1
    rcases hp with rfl | rfl | rfl
    · have hmod : ∀ u v : ZMod 2, 5 * u ^ 5 + 4 * u ^ 4 * v - 5 * u ^ 2 * v ^ 3 + v ^ 5 = 0 →
          u = 0 ∧ v = 0 := by decide
      have hz : 5 * (k2 : ZMod 2) ^ 5 + 4 * (k2 : ZMod 2) ^ 4 * (k3 : ZMod 2) -
          5 * (k2 : ZMod 2) ^ 2 * (k3 : ZMod 2) ^ 3 + (k3 : ZMod 2) ^ 5 = 0 := by
        have h0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mpr hdvd0
        push_cast at h0; exact h0
      obtain ⟨hu, hv⟩ := hmod _ _ hz
      exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd k2 2).mp hu,
        (ZMod.intCast_zmod_eq_zero_iff_dvd k3 2).mp hv⟩
    · have hmod : ∀ u v : ZMod 3, 5 * u ^ 5 + 4 * u ^ 4 * v - 5 * u ^ 2 * v ^ 3 + v ^ 5 = 0 →
          u = 0 ∧ v = 0 := by decide
      have hz : 5 * (k2 : ZMod 3) ^ 5 + 4 * (k2 : ZMod 3) ^ 4 * (k3 : ZMod 3) -
          5 * (k2 : ZMod 3) ^ 2 * (k3 : ZMod 3) ^ 3 + (k3 : ZMod 3) ^ 5 = 0 := by
        have h0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mpr hdvd0
        push_cast at h0; exact h0
      obtain ⟨hu, hv⟩ := hmod _ _ hz
      exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd k2 3).mp hu,
        (ZMod.intCast_zmod_eq_zero_iff_dvd k3 3).mp hv⟩
    · have hmod1 : ∀ w : ZMod 7, 5 * w ^ 5 + 4 * w ^ 4 - 5 * w ^ 2 + 1 ≠ 0 := by decide
      have h5ne : (5 : ZMod 7) ≠ 0 := by decide
      have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
      have hz : 5 * (k2 : ZMod 7) ^ 5 + 4 * (k2 : ZMod 7) ^ 4 * (k3 : ZMod 7) -
          5 * (k2 : ZMod 7) ^ 2 * (k3 : ZMod 7) ^ 3 + (k3 : ZMod 7) ^ 5 = 0 := by
        have h0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 7).mpr hdvd0
        push_cast at h0; exact h0
      have hv0 : (k3 : ZMod 7) = 0 := by
        by_contra hvne
        have h1 : 5 * ((k2 : ZMod 7) * (k3 : ZMod 7)⁻¹) ^ 5 +
            4 * ((k2 : ZMod 7) * (k3 : ZMod 7)⁻¹) ^ 4 -
            5 * ((k2 : ZMod 7) * (k3 : ZMod 7)⁻¹) ^ 2 + 1 = 0 := by
          apply mul_left_cancel₀ (pow_ne_zero 5 hvne)
          calc (k3 : ZMod 7) ^ 5 * (5 * ((k2 : ZMod 7) * (k3 : ZMod 7)⁻¹) ^ 5 +
                4 * ((k2 : ZMod 7) * (k3 : ZMod 7)⁻¹) ^ 4 -
                5 * ((k2 : ZMod 7) * (k3 : ZMod 7)⁻¹) ^ 2 + 1)
              = 5 * (k2 : ZMod 7) ^ 5 + 4 * (k2 : ZMod 7) ^ 4 * (k3 : ZMod 7) -
                5 * (k2 : ZMod 7) ^ 2 * (k3 : ZMod 7) ^ 3 + (k3 : ZMod 7) ^ 5 := by
                field_simp [hvne]
            _ = 0 := hz
            _ = (k3 : ZMod 7) ^ 5 * 0 := (mul_zero _).symm
        exact hmod1 _ h1
      have hu0 : (k2 : ZMod 7) = 0 := by
        rw [hv0] at hz
        have h5u : (5 : ZMod 7) * (k2 : ZMod 7) ^ 5 = 0 := by simpa using hz
        exact eq_zero_of_pow_eq_zero ((mul_eq_zero.mp h5u).resolve_left h5ne)
      exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd k2 7).mp hu0,
        (ZMod.intCast_zmod_eq_zero_iff_dvd k3 7).mp hv0⟩
  have hhom_A_dvd : ∀ (p : ℕ), p.Prime →
      ∀ (a b c k4 : ℤ), IsPrimTuple45 ![(p : ℤ) * a, (p : ℤ) * b, (p : ℤ) * c, k4] →
      rkummerQuartic45 ![(p : ℤ) * a, (p : ℤ) * b, (p : ℤ) * c, k4] = 0 →
      ¬ ((p : ℤ) ∣ k4) ∧ (p : ℤ) ∣ rA45 a b c := by
    intro p hp a b c k4 hprim hq
    have hnk4 : ¬ ((p : ℤ) ∣ k4) := fun hd =>
      hprim_contra p _ _ _ _ hp.one_lt hprim
        (dvd_mul_right _ _) (dvd_mul_right _ _) (dvd_mul_right _ _) hd
    have hq' : rA45 a b c * k4 ^ 2 - 2 * (p : ℤ) * rB045 a b c * k4 + (p : ℤ) ^ 2 * rC45 a b c =
        0 := by
      have hsc := hQ_scale (p : ℤ) a b c k4
      rw [hq] at hsc
      have hp2 : ((p : ℤ) ^ 2) ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.mpr hp.ne_zero)
      rcases mul_eq_zero.mp hsc.symm with h0 | h0
      · exact absurd h0 hp2
      · linarith only [h0]
    have hdvd_prod : (p : ℤ) ∣ rA45 a b c * k4 ^ 2 := by
      refine ⟨2 * rB045 a b c * k4 - (p : ℤ) * rC45 a b c, ?_⟩
      linarith only [hq']
    have : Fact p.Prime := ⟨hp⟩
    have hz : (rA45 a b c : ZMod p) * (k4 : ZMod p) ^ 2 = 0 := by
      have h0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hdvd_prod
      push_cast at h0; exact h0
    have hk4z : (k4 : ZMod p) ≠ 0 := fun h0 =>
      hnk4 ((ZMod.intCast_zmod_eq_zero_iff_dvd k4 p).mp h0)
    have hAz : (rA45 a b c : ZMod p) = 0 := by
      rcases mul_eq_zero.mp hz with h0 | h0
      · exact h0
      · exact absurd (eq_zero_of_pow_eq_zero h0) hk4z
    exact ⟨hnk4, (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hAz⟩
  have h2 : ∀ (ib : Fin 5) (ic : Fin 9) (iq : Fin 8),
      let b' : ℤ := (ib.1 : ℤ) - 2
      let c : ℤ := (ic.1 : ℤ) - 4
      let q : ℤ := (iq.1 : ℤ) - 4
      rkummerQuartic45 ![2, 4 * b', 2 * c, 2 * q + 1] ≠ 0 := by decide
  have h3 : ∀ (ib : Fin 5) (ic : Fin 5) (ik4 : Fin 17),
      let b : ℤ := (ib.1 : ℤ) - 2
      let c : ℤ := (ic.1 : ℤ) - 2
      let k4 : ℤ := (ik4.1 : ℤ) - 8
      (decide (k4 % 3 = 0) || decide ((b ^ 2 - 4 * c) % 3 ≠ 0) ||
        decide (rkummerQuartic45 ![3, 3 * b, 3 * c, k4] ≠ 0)) = true := by decide
  have h7 : ∀ (ib : Fin 3) (ic : Fin 3),
      let b : ℤ := (ib.1 : ℤ) - 1
      let c : ℤ := (ic.1 : ℤ) - 1
      (decide ((b ^ 2 - 4 * c) % 7 ≠ 0) || decide (b = 0 ∧ c = 0)) = true := by decide
  have h8 : ∀ (ib : Fin 5) (ic : Fin 9) (iq : Fin 8),
      let b' : ℤ := (ib.1 : ℤ) - 2
      let c : ℤ := (ic.1 : ℤ) - 4
      let q : ℤ := (iq.1 : ℤ) - 4
      rkummerQuartic45 ![8, 4 * b', 2 * c, 2 * q + 1] ≠ 0 := by decide
  intro k1 k2 k3 k4 hk1 hprim hk2_lo hk2_hi hk3_lo hk3_hi hk4_lo hk4_hi hq
  rcases h_master_sq k1 k2 k3 k4 hq with ⟨m, _, hm_sq⟩
  clear h_master hQ_scale h_master_sq
  rcases hk1 with rfl | rfl | rfl | rfl | rfl
  · rcases hdvd2_sq m ⟨rR45 2 k2 k3, hm_sq⟩ with ⟨m0, rfl⟩
    have hR2 : (2 : ℤ) ∣ rR45 2 k2 k3 := ⟨m0 ^ 2, by
      have h4 : 2 * (2 * m0 ^ 2) = 2 * rR45 2 k2 k3 := by linear_combination hm_sq
      linarith only [h4]⟩
    obtain ⟨hk2_2r, hk3_2r⟩ := hR_mod_p_zero 2 (Or.inl rfl) 2 k2 k3 (dvd_refl _) hR2
    rcases (by exact_mod_cast hk2_2r : (2 : ℤ) ∣ k2) with ⟨b, rfl⟩
    rcases (by exact_mod_cast hk3_2r : (2 : ℤ) ∣ k3) with ⟨c, rfl⟩
    have hprim' : IsPrimTuple45 ![((2 : ℕ) : ℤ) * 1, ((2 : ℕ) : ℤ) * b, ((2 : ℕ) : ℤ) * c, k4] := by
      norm_num; exact hprim
    have hq' : rkummerQuartic45 ![((2 : ℕ) : ℤ) * 1, ((2 : ℕ) : ℤ) * b, ((2 : ℕ) : ℤ) * c, k4] =
        0 := by
      norm_num; exact hq
    obtain ⟨hnk4r, hAdvdr⟩ := hhom_A_dvd 2 (by norm_num) 1 b c k4 hprim' hq'
    have hnk4 : ¬ ((2 : ℤ) ∣ k4) := fun h => hnk4r (by exact_mod_cast h)
    have hAdvd : (2 : ℤ) ∣ rA45 1 b c := by exact_mod_cast hAdvdr
    have hb_2 : (2 : ℤ) ∣ b := by
      rcases hAdvd with ⟨w, hw⟩
      exact hdvd2_sq b ⟨w + 2 * c, by simp only [rA45] at hw; linarith only [hw]⟩
    rcases hb_2 with ⟨b', rfl⟩
    let q : ℤ := (k4 - 1) / 2
    have hk4_odd : k4 % 2 = 1 := by by_contra hne; exact hnk4 ⟨k4 / 2, by omega⟩
    clear h3 h7 h8
    have hc := h2 ⟨(b' + 2).toNat, by omega⟩ ⟨(c + 4).toNat, by omega⟩ ⟨(q + 4).toNat, by omega⟩
    dsimp only at hc
    rw [show (((b' + 2).toNat : ℤ) - 2) = b' by omega,
        show (((c + 4).toNat : ℤ) - 4) = c by omega,
        show 2 * (((q + 4).toNat : ℤ) - 4) + 1 = k4 by omega] at hc
    rw [show (2 : ℤ) * (2 * b') = 4 * b' by ring] at hq
    exact hc hq
  · rcases hdvd3_sq m ⟨rR45 3 k2 k3, hm_sq⟩ with ⟨m0, rfl⟩
    have hR3 : (3 : ℤ) ∣ rR45 3 k2 k3 := ⟨m0 ^ 2, by
      have h9 : 3 * (3 * m0 ^ 2) = 3 * rR45 3 k2 k3 := by linear_combination hm_sq
      linarith only [h9]⟩
    obtain ⟨hk2_3r, hk3_3r⟩ := hR_mod_p_zero 3 (Or.inr (Or.inl rfl)) 3 k2 k3 (dvd_refl _) hR3
    rcases (by exact_mod_cast hk2_3r : (3 : ℤ) ∣ k2) with ⟨b, rfl⟩
    rcases (by exact_mod_cast hk3_3r : (3 : ℤ) ∣ k3) with ⟨c, rfl⟩
    have hprim' : IsPrimTuple45 ![((3 : ℕ) : ℤ) * 1, ((3 : ℕ) : ℤ) * b, ((3 : ℕ) : ℤ) * c, k4] := by
      norm_num; exact hprim
    have hq' : rkummerQuartic45 ![((3 : ℕ) : ℤ) * 1, ((3 : ℕ) : ℤ) * b, ((3 : ℕ) : ℤ) * c, k4] =
        0 := by
      norm_num; exact hq
    obtain ⟨hnk4r, hAdvdr⟩ := hhom_A_dvd 3 (by norm_num) 1 b c k4 hprim' hq'
    have hnk4 : ¬ ((3 : ℤ) ∣ k4) := fun h => hnk4r (by exact_mod_cast h)
    have hAdvd : (3 : ℤ) ∣ rA45 1 b c := by exact_mod_cast hAdvdr
    have hA_mod : (b ^ 2 - 4 * c) % 3 = 0 := Int.emod_eq_zero_of_dvd (by simpa [rA45] using hAdvd)
    clear h2 h7 h8
    have hc := h3 ⟨(b + 2).toNat, by omega⟩ ⟨(c + 2).toNat, by omega⟩ ⟨(k4 + 8).toNat, by omega⟩
    dsimp only at hc
    rw [show (((b + 2).toNat : ℤ) - 2) = b by omega,
        show (((c + 2).toNat : ℤ) - 2) = c by omega,
        show (((k4 + 8).toNat : ℤ) - 8) = k4 by omega] at hc
    simp only [Bool.or_eq_true, decide_eq_true_eq] at hc
    rcases hc with (hk4_3 | hA3) | hne
    · exact hnk4 ⟨k4 / 3, by omega⟩
    · exact hA3 hA_mod
    · exact hne hq
  · rcases hdvd2_sq m ⟨3 * rR45 6 k2 k3, by rw [hm_sq]; ring⟩ with ⟨m2, rfl⟩
    have hR2 : (2 : ℤ) ∣ rR45 6 k2 k3 := by
      have h1 : 2 * m2 ^ 2 = 3 * rR45 6 k2 k3 := by
        have h4 : 2 * (2 * m2 ^ 2) = 2 * (3 * rR45 6 k2 k3) := by linear_combination hm_sq
        linarith only [h4]
      exact ⟨m2 ^ 2 - rR45 6 k2 k3, by linarith only [h1]⟩
    rcases hdvd3_sq (2 * m2) ⟨2 * rR45 6 k2 k3, by rw [hm_sq]; ring⟩ with ⟨m3, hm3⟩
    have hR3 : (3 : ℤ) ∣ rR45 6 k2 k3 := by
      have h1 : 3 * m3 ^ 2 = 2 * rR45 6 k2 k3 := by
        have h9 : 3 * (3 * m3 ^ 2) = 3 * (2 * rR45 6 k2 k3) := by
          rw [hm3] at hm_sq; linear_combination hm_sq
        linarith only [h9]
      exact ⟨rR45 6 k2 k3 - m3 ^ 2, by linarith only [h1]⟩
    obtain ⟨hk2_2r, hk3_2r⟩ := hR_mod_p_zero 2 (Or.inl rfl) 6 k2 k3 ⟨3, rfl⟩ hR2
    obtain ⟨hk2_3r, hk3_3r⟩ := hR_mod_p_zero 3 (Or.inr (Or.inl rfl)) 6 k2 k3 ⟨2, rfl⟩ hR3
    have hk2_2 : (2 : ℤ) ∣ k2 := by exact_mod_cast hk2_2r
    have hk3_2 : (2 : ℤ) ∣ k3 := by exact_mod_cast hk3_2r
    have hk2_3 : (3 : ℤ) ∣ k2 := by exact_mod_cast hk2_3r
    have hk3_3 : (3 : ℤ) ∣ k3 := by exact_mod_cast hk3_3r
    rcases (⟨k2 / 6, by omega⟩ : (6 : ℤ) ∣ k2) with ⟨b, rfl⟩
    rcases (⟨k3 / 6, by omega⟩ : (6 : ℤ) ∣ k3) with ⟨c, rfl⟩
    have hprim2 : IsPrimTuple45 ![((2 : ℕ) : ℤ) * 3, ((2 : ℕ) : ℤ) * (3 * b),
        ((2 : ℕ) : ℤ) * (3 * c), k4] := by
      rw [show ((2 : ℕ) : ℤ) * 3 = 6 by norm_num,
          show ((2 : ℕ) : ℤ) * (3 * b) = 6 * b by norm_num; ring,
          show ((2 : ℕ) : ℤ) * (3 * c) = 6 * c by norm_num; ring]
      exact hprim
    have hq2 : rkummerQuartic45 ![((2 : ℕ) : ℤ) * 3, ((2 : ℕ) : ℤ) * (3 * b),
        ((2 : ℕ) : ℤ) * (3 * c), k4] = 0 := by
      rw [show ((2 : ℕ) : ℤ) * 3 = 6 by norm_num,
          show ((2 : ℕ) : ℤ) * (3 * b) = 6 * b by norm_num; ring,
          show ((2 : ℕ) : ℤ) * (3 * c) = 6 * c by norm_num; ring]
      exact hq
    obtain ⟨_, hA2r⟩ := hhom_A_dvd 2 (by norm_num) 3 (3 * b) (3 * c) k4 hprim2 hq2
    have hA2 : (2 : ℤ) ∣ rA45 3 (3 * b) (3 * c) := by exact_mod_cast hA2r
    have hb0 : b = 0 := by
      have h1 : ((3 * b) ^ 2 - 4 * 3 * (3 * c)) % 2 = 0 :=
        Int.emod_eq_zero_of_dvd (by simpa [rA45] using hA2)
      rcases (by omega : b = -1 ∨ b = 0 ∨ b = 1) with rfl | rfl | rfl <;> omega
    subst hb0
    have hprim3 : IsPrimTuple45 ![((3 : ℕ) : ℤ) * 2, ((3 : ℕ) : ℤ) * 0, ((3 : ℕ) : ℤ) * (2 * c),
        k4] := by
      rw [show ((3 : ℕ) : ℤ) * 2 = 6 by norm_num,
          show ((3 : ℕ) : ℤ) * 0 = 6 * 0 by norm_num,
          show ((3 : ℕ) : ℤ) * (2 * c) = 6 * c by norm_num; ring]
      exact hprim
    have hq3 : rkummerQuartic45 ![((3 : ℕ) : ℤ) * 2, ((3 : ℕ) : ℤ) * 0, ((3 : ℕ) : ℤ) * (2 * c),
        k4] = 0 := by
      rw [show ((3 : ℕ) : ℤ) * 2 = 6 by norm_num,
          show ((3 : ℕ) : ℤ) * 0 = 6 * 0 by norm_num,
          show ((3 : ℕ) : ℤ) * (2 * c) = 6 * c by norm_num; ring]
      exact hq
    obtain ⟨_, hA3r⟩ := hhom_A_dvd 3 (by norm_num) 2 0 (2 * c) k4 hprim3 hq3
    have hA3 : (3 : ℤ) ∣ rA45 2 0 (2 * c) := by exact_mod_cast hA3r
    have hc0 : c = 0 := by
      have h1 : ((0 : ℤ) ^ 2 - 4 * 2 * (2 * c)) % 3 = 0 :=
        Int.emod_eq_zero_of_dvd (by simpa [rA45] using hA3)
      omega
    subst hc0
    simp only [rkummerQuartic45, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hq
    norm_num at hq; omega
  · rcases hdvd7_sq m ⟨rR45 7 k2 k3, hm_sq⟩ with ⟨m0, rfl⟩
    have hR7 : (7 : ℤ) ∣ rR45 7 k2 k3 := ⟨m0 ^ 2, by
      have h49 : 7 * (7 * m0 ^ 2) = 7 * rR45 7 k2 k3 := by linear_combination hm_sq
      linarith only [h49]⟩
    obtain ⟨hk2_7r, hk3_7r⟩ := hR_mod_p_zero 7 (Or.inr (Or.inr rfl)) 7 k2 k3 (dvd_refl _) hR7
    rcases (by exact_mod_cast hk2_7r : (7 : ℤ) ∣ k2) with ⟨b, rfl⟩
    rcases (by exact_mod_cast hk3_7r : (7 : ℤ) ∣ k3) with ⟨c, rfl⟩
    have hprim' : IsPrimTuple45 ![((7 : ℕ) : ℤ) * 1, ((7 : ℕ) : ℤ) * b, ((7 : ℕ) : ℤ) * c, k4] := by
      norm_num; exact hprim
    have hq' : rkummerQuartic45 ![((7 : ℕ) : ℤ) * 1, ((7 : ℕ) : ℤ) * b, ((7 : ℕ) : ℤ) * c, k4] =
        0 := by
      norm_num; exact hq
    obtain ⟨_, hAdvdr⟩ := hhom_A_dvd 7 (by norm_num) 1 b c k4 hprim' hq'
    have hAdvd : (7 : ℤ) ∣ rA45 1 b c := by exact_mod_cast hAdvdr
    have hA_mod : (b ^ 2 - 4 * c) % 7 = 0 := Int.emod_eq_zero_of_dvd (by simpa [rA45] using hAdvd)
    clear h2 h3 h8
    have hc := h7 ⟨(b + 1).toNat, by omega⟩ ⟨(c + 1).toNat, by omega⟩
    dsimp only at hc
    rw [show (((b + 1).toNat : ℤ) - 1) = b by omega,
        show (((c + 1).toNat : ℤ) - 1) = c by omega] at hc
    simp only [Bool.or_eq_true, decide_eq_true_eq] at hc
    rcases hc with h | ⟨rfl, rfl⟩
    · exact h hA_mod
    · simp only [rkummerQuartic45, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hq
      norm_num at hq; omega
  · rcases hdvd2_sq m ⟨4 * rR45 8 k2 k3, by rw [hm_sq]; ring⟩ with ⟨m0, rfl⟩
    have hm0_sq : m0 ^ 2 = 2 * rR45 8 k2 k3 := by
      have h4 : 4 * m0 ^ 2 = 4 * (2 * rR45 8 k2 k3) := by linear_combination hm_sq
      linarith only [h4]
    rcases hdvd2_sq m0 ⟨rR45 8 k2 k3, hm0_sq⟩ with ⟨m0', rfl⟩
    have hm0'_sq : 2 * m0' ^ 2 = rR45 8 k2 k3 := by
      have h2 : 2 * (2 * m0' ^ 2) = 2 * rR45 8 k2 k3 := by linear_combination hm0_sq
      linarith only [h2]
    have hR2 : (2 : ℤ) ∣ rR45 8 k2 k3 := ⟨m0' ^ 2, hm0'_sq.symm⟩
    obtain ⟨hk2_2r, hk3_2r⟩ := hR_mod_p_zero 2 (Or.inl rfl) 8 k2 k3 ⟨4, rfl⟩ hR2
    rcases (by exact_mod_cast hk2_2r : (2 : ℤ) ∣ k2) with ⟨b, rfl⟩
    rcases (by exact_mod_cast hk3_2r : (2 : ℤ) ∣ k3) with ⟨c, rfl⟩
    have hprim' : IsPrimTuple45 ![((2 : ℕ) : ℤ) * 4, ((2 : ℕ) : ℤ) * b, ((2 : ℕ) : ℤ) * c, k4] := by
      norm_num; exact hprim
    have hq' : rkummerQuartic45 ![((2 : ℕ) : ℤ) * 4, ((2 : ℕ) : ℤ) * b, ((2 : ℕ) : ℤ) * c, k4] =
        0 := by
      norm_num; exact hq
    obtain ⟨hnk4r, hAdvdr⟩ := hhom_A_dvd 2 (by norm_num) 4 b c k4 hprim' hq'
    have hnk4 : ¬ ((2 : ℤ) ∣ k4) := fun h => hnk4r (by exact_mod_cast h)
    have hAdvd : (2 : ℤ) ∣ rA45 4 b c := by exact_mod_cast hAdvdr
    have hb_2 : (2 : ℤ) ∣ b := by
      rcases hAdvd with ⟨w, hw⟩
      exact hdvd2_sq b ⟨w + 8 * c, by simp only [rA45] at hw; linarith only [hw]⟩
    rcases hb_2 with ⟨b', rfl⟩
    let q : ℤ := (k4 - 1) / 2
    have hk4_odd : k4 % 2 = 1 := by by_contra hne; exact hnk4 ⟨k4 / 2, by omega⟩
    clear h2 h3 h7
    have hc := h8 ⟨(b' + 2).toNat, by omega⟩ ⟨(c + 4).toNat, by omega⟩ ⟨(q + 4).toNat, by omega⟩
    dsimp only at hc
    rw [show (((b' + 2).toNat : ℤ) - 2) = b' by omega,
        show (((c + 4).toNat : ℤ) - 4) = c by omega,
        show 2 * (((q + 4).toNat : ℤ) - 4) + 1 = k4 by omega] at hc
    rw [show (2 : ℤ) * (2 * b') = 4 * b' by ring] at hq
    exact hc hq

end SingmastersConjecture
