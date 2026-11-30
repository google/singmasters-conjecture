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
public import SingmastersConjecture.FourFive.Sieve.Defs
public import SingmastersConjecture.FourFive.Sieve.Stage2A.S0B0
public import SingmastersConjecture.FourFive.Sieve.Stage2A.S0B1
public import SingmastersConjecture.FourFive.Sieve.Stage2A.S0B2
public import SingmastersConjecture.FourFive.Sieve.Stage2A.S0B3
public import SingmastersConjecture.FourFive.Sieve.Stage2A.S0B4
public import SingmastersConjecture.FourFive.Sieve.Stage2A.S0B5
public import SingmastersConjecture.FourFive.Sieve.Stage2A.S0B6
public import SingmastersConjecture.FourFive.Sieve.Stage2A.S0B7
public import SingmastersConjecture.FourFive.Sieve.Stage2A.S0B8
public import SingmastersConjecture.FourFive.Sieve.Stage2A.S0B9
public import SingmastersConjecture.FourFive.Sieve.Stage2A.S0B10
public import SingmastersConjecture.FourFive.Sieve.Stage2A.S0B11
public import SingmastersConjecture.FourFive.Sieve.Stage2A.S0B12
public import SingmastersConjecture.FourFive.Sieve.Stage2A.S0B13
public import SingmastersConjecture.FourFive.Sieve.Stage2A.S0B14
public import SingmastersConjecture.FourFive.Sieve.Stage2A.S0B15
public import SingmastersConjecture.FourFive.Sieve.Stage2A.S0B16
public import SingmastersConjecture.FourFive.Sieve.Stage2A.S0B17
public import SingmastersConjecture.FourFive.Sieve.Stage2A.S0B18
public import SingmastersConjecture.FourFive.Sieve.Stage2A.S0B19
public import SingmastersConjecture.FourFive.Sieve.Stage2A.S0B20
public import SingmastersConjecture.FourFive.Sieve.Stage2A.S0B21
public import SingmastersConjecture.FourFive.Sieve.Stage2A.S0B22
public import SingmastersConjecture.FourFive.Sieve.Stage2A.S0B23
public import SingmastersConjecture.FourFive.Sieve.Stage2A.S0B24
public import SingmastersConjecture.FourFive.Sieve.Stage2A.S0B25
public import SingmastersConjecture.FourFive.Sieve.Stage2A.S0B26
public import SingmastersConjecture.FourFive.Sieve.Stage2A.S0B27
public import SingmastersConjecture.FourFive.Sieve.Stage2A.S0B28
public import SingmastersConjecture.FourFive.Sieve.Stage2A.S0B29
public import SingmastersConjecture.FourFive.Sieve.Stage2A.S0B30
public import SingmastersConjecture.FourFive.Sieve.Stage2A.S0B31
public import SingmastersConjecture.FourFive.Sieve.Stage2A.S0B32
public import SingmastersConjecture.FourFive.Sieve.Stage2A.S0B33

/-!
# Mordell–Weil Sieve Stage 2A Part0 (Pillar 6)

Proves `sieve45_stage2a_part_0` (ported from the LEMMA proof graph).
-/

@[expose] public section

namespace SingmastersConjecture

set_option maxHeartbeats 4000000 in
-- Ported certificate proof from LEMMA graph requires >200k heartbeats
/-- Stage 2A scalar-cascade certificate (`Part0`). -/
theorem sieve45_stage2a_part_0 (hArith : Sieve45AllArithSound) (hComb : Sieve45CombSound)
    (m : Fin 4 → ℤ)
    (hin : ∃ v ∈ knownVectors45 ∪ sieve45Stage1Impostors, ∀ i : Fin 4, (12600 : ℤ) ∣ (m i - v i))
    (hgp : Sieve45ValidAtGoodPrimes m) :
    ∃ v ∈ knownVectors45 ∪ ({![(81900 : ℤ), (81900 : ℤ), (0 : ℤ), (81901 : ℤ)]} : Finset (Fin 4 →
      ℤ)), ∀ i : Fin 4, (163800 : ℤ) ∣ (m i - v i) :=
  by
  have hstep_elim : ∀ (q : ℕ) (_ : 0 < q) (u0 u1 u2 u3 : ℤ)
      (A0 A1 A2 A3 : List ℕ) (extras : List (ℕ × ℕ × ℕ × ℕ × List ℕ))
      (ci0 ci1 ci2 ci3 : ℕ × ℕ × ℕ × ℕ) (r0 r1 r2 r3 : ℕ),
      A0.any (Nat.beq r0) = true → A1.any (Nat.beq r1) = true →
      A2.any (Nat.beq r2) = true → A3.any (Nat.beq r3) = true →
      (u0 % (q : ℤ)).toNat = (ci0.1 * r0 + ci0.2.1 * r1 + ci0.2.2.1 * r2 + ci0.2.2.2 * r3) % q →
      (u1 % (q : ℤ)).toNat = (ci1.1 * r0 + ci1.2.1 * r1 + ci1.2.2.1 * r2 + ci1.2.2.2 * r3) % q →
      (u2 % (q : ℤ)).toNat = (ci2.1 * r0 + ci2.2.1 * r1 + ci2.2.2.1 * r2 + ci2.2.2.2 * r3) % q →
      (u3 % (q : ℤ)).toNat = (ci3.1 * r0 + ci3.2.1 * r1 + ci3.2.2.1 * r2 + ci3.2.2.2 * r3) % q →
      (∀ e ∈ extras, e.2.2.2.2.any (Nat.beq (((e.1 : ℤ) * u0 + (e.2.1 : ℤ) * u1 +
        (e.2.2.1 : ℤ) * u2 + (e.2.2.2.1 : ℤ) * u3) % (q : ℤ)).toNat) = true) →
      ∀ (target : List (ℕ × ℕ × ℕ × ℕ)),
      A0.all (fun a0 => A1.all (fun a1 => A2.all (fun a2 => A3.all (fun a3 =>
        let x0 := (ci0.1 * a0 + ci0.2.1 * a1 + ci0.2.2.1 * a2 + ci0.2.2.2 * a3) % q
        let x1 := (ci1.1 * a0 + ci1.2.1 * a1 + ci1.2.2.1 * a2 + ci1.2.2.2 * a3) % q
        let x2 := (ci2.1 * a0 + ci2.2.1 * a1 + ci2.2.2.1 * a2 + ci2.2.2.2 * a3) % q
        let x3 := (ci3.1 * a0 + ci3.2.1 * a1 + ci3.2.2.1 * a2 + ci3.2.2.2 * a3) % q
        !(extras.all (fun e => e.2.2.2.2.any (Nat.beq ((e.1 * x0 + e.2.1 * x1 + e.2.2.1 * x2 +
          e.2.2.2.1 * x3) % q)))) ||
        target.any (fun t => Nat.beq x0 t.1 && Nat.beq x1 t.2.1 && Nat.beq x2 t.2.2.1 && Nat.beq x3
          t.2.2.2))))) = true →
      target.any (fun t => Nat.beq (u0 % (q : ℤ)).toNat t.1 && Nat.beq (u1 % (q : ℤ)).toNat t.2.1 &&
        Nat.beq (u2 % (q : ℤ)).toNat t.2.2.1 && Nat.beq (u3 % (q : ℤ)).toNat t.2.2.2) = true := by
    intro q hq u0 u1 u2 u3 A0 A1 A2 A3 extras ci0 ci1 ci2 ci3 r0 r1 r2 r3
      hr0 hr1 hr2 hr3 hu0 hu1 hu2 hu3 hex target hchk
    have hmem_of_any : ∀ {L : List ℕ} {x : ℕ}, L.any (Nat.beq x) = true → x ∈ L := by
      intro L x h; rcases List.any_eq_true.mp h with ⟨y, hy, hxy⟩
      rwa [Nat.eq_of_beq_eq_true hxy]
    have hchk' :=
        List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp hchk r0
        (hmem_of_any hr0)) r1 (hmem_of_any hr1)) r2 (hmem_of_any hr2)) r3 (hmem_of_any hr3)
    dsimp only at hchk'
    rw [← hu0, ← hu1, ← hu2, ← hu3] at hchk'
    have hall_ex : extras.all (fun e => e.2.2.2.2.any (Nat.beq ((e.1 * (u0 % (q : ℤ)).toNat +
        e.2.1 * (u1 % (q : ℤ)).toNat + e.2.2.1 * (u2 % (q : ℤ)).toNat +
        e.2.2.2.1 * (u3 % (q : ℤ)).toNat) % q))) = true := by
      rw [List.all_eq_true]
      intro e he
      have hhe := hex e he
      have hmod_nat : (((e.1 : ℤ) * u0 + (e.2.1 : ℤ) * u1 + (e.2.2.1 : ℤ) * u2 +
          (e.2.2.2.1 : ℤ) * u3) % (q : ℤ)).toNat =
          (e.1 * (u0 % (q : ℤ)).toNat + e.2.1 * (u1 % (q : ℤ)).toNat +
            e.2.2.1 * (u2 % (q : ℤ)).toNat + e.2.2.2.1 * (u3 % (q : ℤ)).toNat) % q := by
        have hqne : (q : ℤ) ≠ 0 := by omega
        have heq_z : ((e.1 : ℤ) * u0 + (e.2.1 : ℤ) * u1 + (e.2.2.1 : ℤ) * u2 +
            (e.2.2.2.1 : ℤ) * u3) % (q : ℤ) =
            ((e.1 * (u0 % (q : ℤ)).toNat + e.2.1 * (u1 % (q : ℤ)).toNat +
              e.2.2.1 * (u2 % (q : ℤ)).toNat + e.2.2.2.1 * (u3 % (q : ℤ)).toNat) % q : ℕ) := by
          rw [Int.natCast_emod]
          simp only [Nat.cast_add, Nat.cast_mul, Int.toNat_of_nonneg (Int.emod_nonneg _ hqne)]
          have h0 := (Int.emod_add_mul_ediv u0 (q : ℤ)).symm
          have h1 := (Int.emod_add_mul_ediv u1 (q : ℤ)).symm
          have h2 := (Int.emod_add_mul_ediv u2 (q : ℤ)).symm
          have h3 := (Int.emod_add_mul_ediv u3 (q : ℤ)).symm
          conv_lhs => rw [h0, h1, h2, h3]
          rw [show (e.1 : ℤ) * (u0 % q + q * (u0 / q)) + (e.2.1 : ℤ) * (u1 % q + q * (u1 / q)) +
              (e.2.2.1 : ℤ) * (u2 % q + q * (u2 / q)) + (e.2.2.2.1 : ℤ) * (u3 % q + q * (u3 / q)) =
              ((e.1 : ℤ) * (u0 % q) + (e.2.1 : ℤ) * (u1 % q) + (e.2.2.1 : ℤ) * (u2 % q) +
                (e.2.2.2.1 : ℤ) * (u3 % q)) +
              (q : ℤ) * ((e.1 : ℤ) * (u0 / q) + (e.2.1 : ℤ) * (u1 / q) + (e.2.2.1 : ℤ) * (u2 / q) +
                (e.2.2.2.1 : ℤ) * (u3 / q)) from by ring,
            Int.add_mul_emod_self_left]
        rw [heq_z, Int.toNat_natCast]
      rwa [← hmod_nat]
    rw [hall_ex] at hchk'; simpa using hchk'
  have hcinv_row : ∀ (q : ℕ) (hqne : (q : ℤ) ≠ 0) (s0 s1 s2 s3 target quot : ℤ) (a0 a1 a2 a3 : ℕ),
      (a0 : ℤ) * s0 + (a1 : ℤ) * s1 + (a2 : ℤ) * s2 + (a3 : ℤ) * s3 = target + (q : ℤ) * quot →
      (target % (q : ℤ)).toNat =
        (a0 * (s0 % (q : ℤ)).toNat + a1 * (s1 % (q : ℤ)).toNat +
         a2 * (s2 % (q : ℤ)).toNat + a3 * (s3 % (q : ℤ)).toNat) % q := by
    intro q hqne s0 s1 s2 s3 target quot a0 a1 a2 a3 heq
    have hz : target % (q : ℤ) =
        ((a0 * (s0 % (q : ℤ)).toNat + a1 * (s1 % (q : ℤ)).toNat +
          a2 * (s2 % (q : ℤ)).toNat + a3 * (s3 % (q : ℤ)).toNat) % q : ℕ) := by
      rw [Int.natCast_emod]
      simp only [Nat.cast_add, Nat.cast_mul, Int.toNat_of_nonneg (Int.emod_nonneg _ hqne)]
      have h0 := Int.emod_add_mul_ediv s0 (q : ℤ)
      have h1 := Int.emod_add_mul_ediv s1 (q : ℤ)
      have h2 := Int.emod_add_mul_ediv s2 (q : ℤ)
      have h3 := Int.emod_add_mul_ediv s3 (q : ℤ)
      symm
      rw [show (a0 : ℤ) * (s0 % q) + (a1 : ℤ) * (s1 % q) + (a2 : ℤ) * (s2 % q) +
          (a3 : ℤ) * (s3 % q) =
        target + (q : ℤ) * (quot - (a0 : ℤ) * (s0 / q) - (a1 : ℤ) * (s1 / q) -
          (a2 : ℤ) * (s2 / q) - (a3 : ℤ) * (s3 / q)) from by
          linear_combination heq + (a0 : ℤ) * h0 + (a1 : ℤ) * h1 + (a2 : ℤ) * h2 + (a3 : ℤ) * h3,
        Int.add_mul_emod_self_left]
    rw [hz, Int.toNat_natCast]
  have hknown_finish : ∀ (q : ℕ) (hqne : (q : ℤ) ≠ 0) (B_in B_out : ℤ) (hB : B_out = B_in * (q : ℤ))
      (m v u : Fin 4 → ℤ) (hu : ∀ i, m i - v i = B_in * u i),
      [(0, 0, 0, 0)].any (fun t => Nat.beq (u 0 % (q : ℤ)).toNat t.1 &&
        Nat.beq (u 1 % (q : ℤ)).toNat t.2.1 && Nat.beq (u 2 % (q : ℤ)).toNat t.2.2.1 &&
        Nat.beq (u 3 % (q : ℤ)).toNat t.2.2.2) = true →
      ∀ i : Fin 4, B_out ∣ (m i - v i) := by
    intro q hqne B_in B_out hB m v u hu hres i
    simp only [List.any_cons, List.any_nil, Bool.or_false, Bool.and_eq_true] at hres
    rcases hres with ⟨⟨⟨h0z, h1z⟩, h2z⟩, h3z⟩
    have hzd : ∀ x : ℤ, Nat.beq (x % (q : ℤ)).toNat 0 = true → (q : ℤ) ∣ x := fun x hx =>
      Int.dvd_of_emod_eq_zero
        (by have := Nat.eq_of_beq_eq_true hx; have hnn := Int.emod_nonneg x hqne; omega)
    have hqi : (q : ℤ) ∣ u i := by
      fin_cases i
      · exact hzd _ h0z
      · exact hzd _ h1z
      · exact hzd _ h2z
      · exact hzd _ h3z
    rcases hqi with ⟨w, hw⟩
    exact ⟨w, by rw [hu i, hw, hB]; ring⟩
  have h_after_0 : ∃ v ∈ knownVectors45 ∪ ({![(81900 : ℤ), (81900 : ℤ), (0 : ℤ),
      (81901 : ℤ)]} : Finset (Fin 4 → ℤ)), ∀ i : Fin 4, (163800 : ℤ) ∣ (m i - v i) := by
    rcases hin with ⟨v, hv, hdvd⟩
    choose u hu using hdvd
    have hmu : ∀ i : Fin 4, m i - v i = (12600 : ℤ) * u i := hu
    have hk_a : ∀ (v : Fin 4 → ℤ) (hv_k : v ∈ knownVectors45) (u : Fin 4 →
        ℤ) (hu : ∀ i : Fin 4, m i - v i = (12600 : ℤ) * u i),
        (v = ![(1 : ℤ), (0 : ℤ), (0 : ℤ), (0 : ℤ)] ∨ v = ![(-1 : ℤ), (0 : ℤ), (0 : ℤ),
          (0 : ℤ)] ∨ v = ![(0 : ℤ), (1 : ℤ), (0 : ℤ), (0 : ℤ)] ∨ v =
          ![(0 : ℤ), (-1 : ℤ), (0 : ℤ), (0 : ℤ)]) → ∃ v ∈ knownVectors45 ∪ ({![(81900 : ℤ),
          (81900 : ℤ), (0 : ℤ), (81901 : ℤ)]} : Finset (Fin 4 → ℤ)), ∀ i : Fin 4,
          (163800 : ℤ) ∣ (m i - v i) := by
      as_aux_lemma =>
        intro v hv_k u hu hdisj
        have hmu : ∀ i : Fin 4, m i - v i = (12600 : ℤ) * u i := hu
        let s0 : ℤ := (1 : ℤ) * u 0 + (1 : ℤ) * u 1 + (9 : ℤ) * u 2 + (4 : ℤ) * u 3
        let s1 : ℤ := (1 : ℤ) * u 0 + (8 : ℤ) * u 1 + (4 : ℤ) * u 2 + (3 : ℤ) * u 3
        let s2 : ℤ := (4 : ℤ) * u 0 + (1 : ℤ) * u 1 + (10 : ℤ) * u 2 + (2 : ℤ) * u 3
        let s3 : ℤ := (1 : ℤ) * u 0 + (6 : ℤ) * u 1 + (8 : ℤ) * u 2 + (3 : ℤ) * u 3
        have hqne : (13 : ℤ) ≠ 0 := by norm_num
        have hu_mod_0 := hcinv_row 13 hqne s0 s1 s2 s3 (u 0) ((3 : ℤ) * u 0 + (9 : ℤ) * u 1 +
            (15 : ℤ) * u 2 + (7 : ℤ) * u 3) 11 12 4 1 (by dsimp only [s0, s1, s2, s3]; ring)
        have hu_mod_1 := hcinv_row 13 hqne s0 s1 s2 s3 (u 1) ((5 : ℤ) * u 0 + (8 : ℤ) * u 1 +
            (19 : ℤ) * u 2 + (6 : ℤ) * u 3) 3 3 12 11 (by dsimp only [s0, s1, s2, s3]; ring)
        have hu_mod_2 := hcinv_row 13 hqne s0 s1 s2 s3 (u 2) ((4 : ℤ) * u 0 + (12 : ℤ) * u 1 +
            (19 : ℤ) * u 2 + (8 : ℤ) * u 3) 8 11 6 9 (by dsimp only [s0, s1, s2, s3]; ring)
        have hu_mod_3 := hcinv_row 13 hqne s0 s1 s2 s3 (u 3) ((2 : ℤ) * u 0 + (6 : ℤ) * u 1 +
            (12 : ℤ) * u 2 + (5 : ℤ) * u 3) 8 4 2 6 (by dsimp only [s0, s1, s2, s3]; ring)
        rcases hdisj with hv_eq | hv_eq | hv_eq | hv_eq
        · have hvt : (v 0, v 1, v 2, v 3) = ((1 : ℤ), (0 : ℤ), (0 : ℤ), (0 : ℤ)) := by
            rw [hv_eq]; rfl
          have hpr_0 := (sieve45_stage2a_s0_b8 hArith hComb m v u hmu hgp).2 _
              (by rw [hvt]; exact List.mem_cons_self)
          have hpr_1 := (sieve45_stage2a_s0_b7 hArith hComb m v u hmu hgp).2 _
              (by rw [hvt]; exact List.mem_cons_self)
          have hpr_2 := (sieve45_stage2a_s0_b30 hArith hComb m v u hmu hgp).2 _
              (by rw [hvt]; exact List.mem_cons_self)
          have hpr_3 := (sieve45_stage2a_s0_b2 hArith hComb m v u hmu hgp).2 _
              (by rw [hvt]; exact List.mem_cons_self)
          have hex_4 := (sieve45_stage2a_s0_b5 hArith hComb m v u hmu hgp).2 _
              (by rw [hvt]; exact List.mem_cons_self)
          have hex_6 := (sieve45_stage2a_s0_b7 hArith hComb m v u hmu hgp).1 _
              (by rw [hvt]; exact List.mem_cons_self)
          have hres := hstep_elim 13
              (by
                  norm_num) (u 0) (u 1) (u 2) (u 3) [0] [0, 9] [0, 5, 6, 11] [0, 2] ([(1, 10, 11,
                    3, [0, 6, 8, 9]), (7, 1, 8, 11, [0])] : List (ℕ × ℕ × ℕ × ℕ × List ℕ)) (11, 12,
                    4, 1) (3, 3, 12, 11) (8, 11, 6, 9) (8, 4, 2,
                    6) (s0 % (13 : ℤ)).toNat (s1 % (13 : ℤ)).toNat (s2 % (13 : ℤ)).toNat (s3 % (13 :
                    ℤ)).toNat hpr_0 hpr_1 hpr_2 hpr_3 hu_mod_0 hu_mod_1 hu_mod_2 hu_mod_3
                    (by
                        intro e he; simp only [List.mem_cons, List.not_mem_nil,
                        or_false] at he; rcases he with rfl | rfl <;> assumption) ([(0, 0, 0,
                        0)] : List (ℕ × ℕ × ℕ × ℕ)) (by decide +kernel)
          exact ⟨v, Finset.mem_union_left _ hv_k, hknown_finish 13 hqne (12600 : ℤ) (163800 : ℤ)
              (by norm_num) m v u hu hres⟩
        · have hvt : (v 0, v 1, v 2, v 3) = ((-1 : ℤ), (0 : ℤ), (0 : ℤ), (0 : ℤ)) := by
            rw [hv_eq]; rfl
          have hpr_0 := (sieve45_stage2a_s0_b8 hArith hComb m v u hmu hgp).2 _
              (by rw [hvt]; exact List.mem_cons_of_mem _ (List.mem_cons_self))
          have hpr_1 := (sieve45_stage2a_s0_b7 hArith hComb m v u hmu hgp).2 _
              (by rw [hvt]; exact List.mem_cons_of_mem _ (List.mem_cons_self))
          have hpr_2 := (sieve45_stage2a_s0_b31 hArith hComb m v u hmu hgp).1 _
              (by rw [hvt]; exact List.mem_cons_self)
          have hpr_3 := (sieve45_stage2a_s0_b3 hArith hComb m v u hmu hgp).2 _
              (by rw [hvt]; exact List.mem_cons_self)
          have hex_4 := (sieve45_stage2a_s0_b6 hArith hComb m v u hmu hgp).2 _
              (by rw [hvt]; exact List.mem_cons_self)
          have hex_5 := (sieve45_stage2a_s0_b2 hArith hComb m v u hmu hgp).1 _
              (by rw [hvt]; exact List.mem_cons_self)
          have hex_6 := (sieve45_stage2a_s0_b8 hArith hComb m v u hmu hgp).1 _
              (by rw [hvt]; exact List.mem_cons_self)
          have hres := hstep_elim 13
              (by
                  norm_num) (u 0) (u 1) (u 2) (u 3) [0] [0] [0, 2, 4, 8, 12] [0, 8, 11] ([(1, 10,
                    11, 3, [0, 4]), (1, 5, 5, 5, [0, 1, 2, 11]), (7, 1, 8, 11, [0,
                    10])] : List (ℕ × ℕ × ℕ × ℕ × List ℕ)) (11, 12, 4, 1) (3, 3, 12, 11) (8, 11, 6,
                    9) (8, 4, 2,
                    6) (s0 % (13 : ℤ)).toNat (s1 % (13 : ℤ)).toNat (s2 % (13 : ℤ)).toNat (s3 % (13 :
                    ℤ)).toNat hpr_0 hpr_1 hpr_2 hpr_3 hu_mod_0 hu_mod_1 hu_mod_2 hu_mod_3
                    (by
                        intro e he; simp only [List.mem_cons, List.not_mem_nil,
                        or_false] at he; rcases he with rfl | rfl
                        | rfl <;> assumption) ([(0, 0, 0, 0)] : List (ℕ × ℕ × ℕ × ℕ))
                          (by decide +kernel)
          exact ⟨v, Finset.mem_union_left _ hv_k, hknown_finish 13 hqne (12600 : ℤ) (163800 : ℤ)
              (by norm_num) m v u hu hres⟩
        · have hvt : (v 0, v 1, v 2, v 3) = ((0 : ℤ), (1 : ℤ), (0 : ℤ), (0 : ℤ)) := by
            rw [hv_eq]; rfl
          have hpr_0 := (sieve45_stage2a_s0_b8 hArith hComb m v u hmu hgp).2 _
              (by
                  rw [hvt]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.mem_cons_self)))
          have hpr_1 := (sieve45_stage2a_s0_b7 hArith hComb m v u hmu hgp).2 _
              (by
                  rw [hvt]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.mem_cons_self)))
          have hpr_2 := (sieve45_stage2a_s0_b18 hArith hComb m v u hmu hgp).2 _
              (by rw [hvt]; exact List.mem_cons_self)
          have hpr_3 := (sieve45_stage2a_s0_b29 hArith hComb m v u hmu hgp).1 _
              (by rw [hvt]; exact List.mem_cons_self)
          have hex_4 := sieve45_stage2a_s0_b33 hArith hComb m v u _
              (by rw [hvt]; exact List.mem_cons_self) hmu hgp
          have hex_6 := (sieve45_stage2a_s0_b11 hArith hComb m v u hmu hgp).2 _
              (by rw [hvt]; exact List.mem_cons_self)
          have hres := hstep_elim 13
              (by
                  norm_num) (u 0) (u 1) (u 2) (u 3) [0] [0] [0, 1, 3, 7, 8] [0, 2, 10] ([(1, 10,
                    11, 3, [0, 11]), (7, 1, 8, 11, [0, 8])] : List (ℕ × ℕ × ℕ × ℕ × List ℕ)) (11,
                    12, 4, 1) (3, 3, 12, 11) (8, 11, 6, 9) (8, 4, 2,
                    6) (s0 % (13 : ℤ)).toNat (s1 % (13 : ℤ)).toNat (s2 % (13 : ℤ)).toNat (s3 % (13 :
                    ℤ)).toNat hpr_0 hpr_1 hpr_2 hpr_3 hu_mod_0 hu_mod_1 hu_mod_2 hu_mod_3
                    (by
                        intro e he; simp only [List.mem_cons, List.not_mem_nil,
                        or_false] at he; rcases he with rfl | rfl <;> assumption) ([(0, 0, 0,
                        0)] : List (ℕ × ℕ × ℕ × ℕ)) (by decide +kernel)
          exact ⟨v, Finset.mem_union_left _ hv_k, hknown_finish 13 hqne (12600 : ℤ) (163800 : ℤ)
              (by norm_num) m v u hu hres⟩
        · have hvt : (v 0, v 1, v 2, v 3) = ((0 : ℤ), (-1 : ℤ), (0 : ℤ), (0 : ℤ)) := by
            rw [hv_eq]; rfl
          have hpr_0 := (sieve45_stage2a_s0_b8 hArith hComb m v u hmu hgp).2 _
              (by
                  rw [hvt]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.mem_cons_of_mem _ (List.mem_cons_self))))
          have hpr_1 := (sieve45_stage2a_s0_b7 hArith hComb m v u hmu hgp).2 _
              (by
                  rw [hvt]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.mem_cons_of_mem _ (List.mem_cons_self))))
          have hpr_2 := (sieve45_stage2a_s0_b19 hArith hComb m v u hmu hgp).1 _
              (by rw [hvt]; exact List.mem_cons_self)
          have hpr_3 := (sieve45_stage2a_s0_b29 hArith hComb m v u hmu hgp).2 _
              (by rw [hvt]; exact List.mem_cons_self)
          have hex_4 := (sieve45_stage2a_s0_b14 hArith hComb m v u hmu hgp).1 _
              (by rw [hvt]; exact List.mem_cons_self)
          have hres := hstep_elim 13
              (by
                  norm_num) (u 0) (u 1) (u 2) (u 3) [0] [0] [0, 5, 10, 12] [0, 11] ([(1, 10, 11, 3,
                    [0])] : List (ℕ × ℕ × ℕ × ℕ × List ℕ)) (11, 12, 4, 1) (3, 3, 12, 11) (8, 11, 6,
                    9) (8, 4, 2,
                    6) (s0 % (13 : ℤ)).toNat (s1 % (13 : ℤ)).toNat (s2 % (13 : ℤ)).toNat (s3 % (13 :
                    ℤ)).toNat hpr_0 hpr_1 hpr_2 hpr_3 hu_mod_0 hu_mod_1 hu_mod_2 hu_mod_3
                    (by
                        intro e he; simp only [List.mem_cons, List.not_mem_nil,
                        or_false] at he; rcases he with rfl; exact hex_4) ([(0, 0, 0,
                        0)] : List (ℕ × ℕ × ℕ × ℕ)) (by decide +kernel)
          exact ⟨v, Finset.mem_union_left _ hv_k, hknown_finish 13 hqne (12600 : ℤ) (163800 : ℤ)
              (by norm_num) m v u hu hres⟩
    have hk_b : ∀ (v : Fin 4 → ℤ) (hv_k : v ∈ knownVectors45) (u : Fin 4 →
        ℤ) (hu : ∀ i : Fin 4, m i - v i = (12600 : ℤ) * u i),
        (v = ![(0 : ℤ), (0 : ℤ), (1 : ℤ), (0 : ℤ)] ∨ v = ![(0 : ℤ), (0 : ℤ), (-1 : ℤ),
          (0 : ℤ)] ∨ v = ![(0 : ℤ), (0 : ℤ), (0 : ℤ), (1 : ℤ)] ∨ v =
          ![(0 : ℤ), (0 : ℤ), (0 : ℤ), (-1 : ℤ)]) → ∃ v ∈ knownVectors45 ∪ ({![(81900 : ℤ),
          (81900 : ℤ), (0 : ℤ), (81901 : ℤ)]} : Finset (Fin 4 → ℤ)), ∀ i : Fin 4,
          (163800 : ℤ) ∣ (m i - v i) := by
      as_aux_lemma =>
        intro v hv_k u hu hdisj
        have hmu : ∀ i : Fin 4, m i - v i = (12600 : ℤ) * u i := hu
        let s0 : ℤ := (1 : ℤ) * u 0 + (1 : ℤ) * u 1 + (9 : ℤ) * u 2 + (4 : ℤ) * u 3
        let s1 : ℤ := (1 : ℤ) * u 0 + (8 : ℤ) * u 1 + (4 : ℤ) * u 2 + (3 : ℤ) * u 3
        let s2 : ℤ := (4 : ℤ) * u 0 + (1 : ℤ) * u 1 + (10 : ℤ) * u 2 + (2 : ℤ) * u 3
        let s3 : ℤ := (1 : ℤ) * u 0 + (6 : ℤ) * u 1 + (8 : ℤ) * u 2 + (3 : ℤ) * u 3
        have hqne : (13 : ℤ) ≠ 0 := by norm_num
        have hu_mod_0 := hcinv_row 13 hqne s0 s1 s2 s3 (u 0) ((3 : ℤ) * u 0 + (9 : ℤ) * u 1 +
            (15 : ℤ) * u 2 + (7 : ℤ) * u 3) 11 12 4 1 (by dsimp only [s0, s1, s2, s3]; ring)
        have hu_mod_1 := hcinv_row 13 hqne s0 s1 s2 s3 (u 1) ((5 : ℤ) * u 0 + (8 : ℤ) * u 1 +
            (19 : ℤ) * u 2 + (6 : ℤ) * u 3) 3 3 12 11 (by dsimp only [s0, s1, s2, s3]; ring)
        have hu_mod_2 := hcinv_row 13 hqne s0 s1 s2 s3 (u 2) ((4 : ℤ) * u 0 + (12 : ℤ) * u 1 +
            (19 : ℤ) * u 2 + (8 : ℤ) * u 3) 8 11 6 9 (by dsimp only [s0, s1, s2, s3]; ring)
        have hu_mod_3 := hcinv_row 13 hqne s0 s1 s2 s3 (u 3) ((2 : ℤ) * u 0 + (6 : ℤ) * u 1 +
            (12 : ℤ) * u 2 + (5 : ℤ) * u 3) 8 4 2 6 (by dsimp only [s0, s1, s2, s3]; ring)
        rcases hdisj with hv_eq | hv_eq | hv_eq | hv_eq
        · have hvt : (v 0, v 1, v 2, v 3) = ((0 : ℤ), (0 : ℤ), (1 : ℤ), (0 : ℤ)) := by
            rw [hv_eq]; rfl
          have hpr_0 := (sieve45_stage2a_s0_b8 hArith hComb m v u hmu hgp).2 _
              (by
                  rw [hvt]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))))
          have hpr_1 := (sieve45_stage2a_s0_b7 hArith hComb m v u hmu hgp).2 _
              (by
                  rw [hvt]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))))
          have hpr_2 := (sieve45_stage2a_s0_b19 hArith hComb m v u hmu hgp).2 _
              (by rw [hvt]; exact List.mem_cons_self)
          have hpr_3 := sieve45_stage2a_s0_b0 hArith hComb m v u _
              (by rw [hvt]; exact List.mem_cons_self) hmu hgp
          have hex_4 := (sieve45_stage2a_s0_b14 hArith hComb m v u hmu hgp).1 _
              (by rw [hvt]; exact List.mem_cons_of_mem _ (List.mem_cons_self))
          have hex_5 := (sieve45_stage2a_s0_b10 hArith hComb m v u hmu hgp).1 _
              (by rw [hvt]; exact List.mem_cons_self)
          have hex_6 := (sieve45_stage2a_s0_b9 hArith hComb m v u hmu hgp).1 _
              (by rw [hvt]; exact List.mem_cons_self)
          have hres := hstep_elim 13
              (by
                  norm_num) (u 0) (u 1) (u 2) (u 3) [0] [0, 6] [0, 4, 5, 10, 11] [0, 4, 5, 6, 7, 8,
                    9, 12] ([(1, 10, 11, 3, [0]), (1, 5, 5, 5, [0, 8, 9]), (7, 1, 8, 11, [0,
                    1])] : List (ℕ × ℕ × ℕ × ℕ × List ℕ)) (11, 12, 4, 1) (3, 3, 12, 11) (8, 11, 6,
                    9) (8, 4, 2,
                    6) (s0 % (13 : ℤ)).toNat (s1 % (13 : ℤ)).toNat (s2 % (13 : ℤ)).toNat (s3 % (13 :
                    ℤ)).toNat hpr_0 hpr_1 hpr_2 hpr_3 hu_mod_0 hu_mod_1 hu_mod_2 hu_mod_3
                    (by
                        intro e he; simp only [List.mem_cons, List.not_mem_nil,
                        or_false] at he; rcases he with rfl | rfl
                        | rfl <;> assumption) ([(0, 0, 0, 0)] : List (ℕ × ℕ × ℕ × ℕ))
                          (by decide +kernel)
          exact ⟨v, Finset.mem_union_left _ hv_k, hknown_finish 13 hqne (12600 : ℤ) (163800 : ℤ)
              (by norm_num) m v u hu hres⟩
        · have hvt : (v 0, v 1, v 2, v 3) = ((0 : ℤ), (0 : ℤ), (-1 : ℤ), (0 : ℤ)) := by
            rw [hv_eq]; rfl
          have hpr_0 := (sieve45_stage2a_s0_b8 hArith hComb m v u hmu hgp).2 _
              (by
                  rw [hvt]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.mem_cons_self))))))
          have hpr_1 := (sieve45_stage2a_s0_b7 hArith hComb m v u hmu hgp).2 _
              (by
                  rw [hvt]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.mem_cons_self))))))
          have hpr_2 := (sieve45_stage2a_s0_b20 hArith hComb m v u hmu hgp).1 _
              (by rw [hvt]; exact List.mem_cons_self)
          have hpr_3 := (sieve45_stage2a_s0_b3 hArith hComb m v u hmu hgp).1 _
              (by rw [hvt]; exact List.mem_cons_self)
          have hex_4 := (sieve45_stage2a_s0_b14 hArith hComb m v u hmu hgp).2 _
              (by rw [hvt]; exact List.mem_cons_self)
          have hex_5 := (sieve45_stage2a_s0_b11 hArith hComb m v u hmu hgp).1 _
              (by rw [hvt]; exact List.mem_cons_self)
          have hres := hstep_elim 13
              (by
                  norm_num) (u 0) (u 1) (u 2) (u 3) [0] [0] [0, 2, 3, 8] [0, 1, 5, 6, 7, 8, 9,
                    10] ([(1, 10, 11, 3, [0, 7]), (1, 5, 5, 5, [0, 3,
                    5])] : List (ℕ × ℕ × ℕ × ℕ × List ℕ)) (11, 12, 4, 1) (3, 3, 12, 11) (8, 11, 6,
                    9) (8, 4, 2,
                    6) (s0 % (13 : ℤ)).toNat (s1 % (13 : ℤ)).toNat (s2 % (13 : ℤ)).toNat (s3 % (13 :
                    ℤ)).toNat hpr_0 hpr_1 hpr_2 hpr_3 hu_mod_0 hu_mod_1 hu_mod_2 hu_mod_3
                    (by
                        intro e he; simp only [List.mem_cons, List.not_mem_nil,
                        or_false] at he; rcases he with rfl | rfl <;> assumption) ([(0, 0, 0,
                        0)] : List (ℕ × ℕ × ℕ × ℕ)) (by decide +kernel)
          exact ⟨v, Finset.mem_union_left _ hv_k, hknown_finish 13 hqne (12600 : ℤ) (163800 : ℤ)
              (by norm_num) m v u hu hres⟩
        · have hvt : (v 0, v 1, v 2, v 3) = ((0 : ℤ), (0 : ℤ), (0 : ℤ), (1 : ℤ)) := by
            rw [hv_eq]; rfl
          have hpr_0 := (sieve45_stage2a_s0_b8 hArith hComb m v u hmu hgp).2 _
              (by
                  rw [hvt]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.mem_cons_of_mem _ (List.mem_cons_self)))))))
          have hpr_1 := (sieve45_stage2a_s0_b17 hArith hComb m v u hmu hgp).1 _
              (by rw [hvt]; exact List.mem_cons_self)
          have hpr_2 := (sieve45_stage2a_s0_b15 hArith hComb m v u hmu hgp).2 _
              (by rw [hvt]; exact List.mem_cons_self)
          have hpr_3 := (sieve45_stage2a_s0_b23 hArith hComb m v u hmu hgp).1 _
              (by rw [hvt]; exact List.mem_cons_self)
          have hex_4 := (sieve45_stage2a_s0_b14 hArith hComb m v u hmu hgp).2 _
              (by rw [hvt]; exact List.mem_cons_of_mem _ (List.mem_cons_self))
          have hex_5 := (sieve45_stage2a_s0_b9 hArith hComb m v u hmu hgp).2 _
              (by rw [hvt]; exact List.mem_cons_self)
          have hres := hstep_elim 13
              (by
                  norm_num) (u 0) (u 1) (u 2) (u 3) [0] [0] [0, 10] [0, 6] ([(1, 10, 11, 3, [0,
                    3]), (1, 5, 5, 5, [0, 1, 7, 10])] : List (ℕ × ℕ × ℕ × ℕ × List ℕ)) (11, 12, 4,
                    1) (3, 3, 12, 11) (8, 11, 6, 9) (8, 4, 2,
                    6) (s0 % (13 : ℤ)).toNat (s1 % (13 : ℤ)).toNat (s2 % (13 : ℤ)).toNat (s3 % (13 :
                    ℤ)).toNat hpr_0 hpr_1 hpr_2 hpr_3 hu_mod_0 hu_mod_1 hu_mod_2 hu_mod_3
                    (by
                        intro e he; simp only [List.mem_cons, List.not_mem_nil,
                        or_false] at he; rcases he with rfl | rfl <;> assumption) ([(0, 0, 0,
                        0)] : List (ℕ × ℕ × ℕ × ℕ)) (by decide +kernel)
          exact ⟨v, Finset.mem_union_left _ hv_k, hknown_finish 13 hqne (12600 : ℤ) (163800 : ℤ)
              (by norm_num) m v u hu hres⟩
        · have hvt : (v 0, v 1, v 2, v 3) = ((0 : ℤ), (0 : ℤ), (0 : ℤ), (-1 : ℤ)) := by
            rw [hv_eq]; rfl
          have hpr_0 := (sieve45_stage2a_s0_b8 hArith hComb m v u hmu hgp).2 _
              (by
                  rw [hvt]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))))))))
          have hpr_1 := (sieve45_stage2a_s0_b17 hArith hComb m v u hmu hgp).1 _
              (by rw [hvt]; exact List.mem_cons_of_mem _ (List.mem_cons_self))
          have hpr_2 := (sieve45_stage2a_s0_b15 hArith hComb m v u hmu hgp).2 _
              (by rw [hvt]; exact List.mem_cons_of_mem _ (List.mem_cons_self))
          have hpr_3 := (sieve45_stage2a_s0_b23 hArith hComb m v u hmu hgp).2 _
              (by rw [hvt]; exact List.mem_cons_self)
          have hex_4 := (sieve45_stage2a_s0_b22 hArith hComb m v u hmu hgp).1 _
              (by rw [hvt]; exact List.mem_cons_self)
          have hex_6 := (sieve45_stage2a_s0_b17 hArith hComb m v u hmu hgp).2 _
              (by rw [hvt]; exact List.mem_cons_self)
          have hres := hstep_elim 13
              (by
                  norm_num) (u 0) (u 1) (u 2) (u 3) [0] [0, 8] [0, 3] [0, 2, 7] ([(1, 10, 11, 3,
                    [0, 12]), (7, 1, 8, 11, [0])] : List (ℕ × ℕ × ℕ × ℕ × List ℕ)) (11, 12, 4,
                    1) (3, 3, 12, 11) (8, 11, 6, 9) (8, 4, 2,
                    6) (s0 % (13 : ℤ)).toNat (s1 % (13 : ℤ)).toNat (s2 % (13 : ℤ)).toNat (s3 % (13 :
                    ℤ)).toNat hpr_0 hpr_1 hpr_2 hpr_3 hu_mod_0 hu_mod_1 hu_mod_2 hu_mod_3
                    (by
                        intro e he; simp only [List.mem_cons, List.not_mem_nil,
                        or_false] at he; rcases he with rfl | rfl <;> assumption) ([(0, 0, 0,
                        0)] : List (ℕ × ℕ × ℕ × ℕ)) (by decide +kernel)
          exact ⟨v, Finset.mem_union_left _ hv_k, hknown_finish 13 hqne (12600 : ℤ) (163800 : ℤ)
              (by norm_num) m v u hu hres⟩
    have hk_c : ∀ (v : Fin 4 → ℤ) (hv_k : v ∈ knownVectors45) (u : Fin 4 →
        ℤ) (hu : ∀ i : Fin 4, m i - v i = (12600 : ℤ) * u i),
        (v = ![(1 : ℤ), (1 : ℤ), (1 : ℤ), (1 : ℤ)] ∨ v = ![(-1 : ℤ), (-1 : ℤ), (-1 : ℤ),
          (-1 : ℤ)] ∨ v = ![(1 : ℤ), (0 : ℤ), (2 : ℤ), (2 : ℤ)] ∨ v =
          ![(-1 : ℤ), (1 : ℤ), (1 : ℤ), (-1 : ℤ)]) → ∃ v ∈ knownVectors45 ∪ ({![(81900 : ℤ),
          (81900 : ℤ), (0 : ℤ), (81901 : ℤ)]} : Finset (Fin 4 → ℤ)), ∀ i : Fin 4,
          (163800 : ℤ) ∣ (m i - v i) := by
      as_aux_lemma =>
        intro v hv_k u hu hdisj
        have hmu : ∀ i : Fin 4, m i - v i = (12600 : ℤ) * u i := hu
        let s0 : ℤ := (1 : ℤ) * u 0 + (1 : ℤ) * u 1 + (9 : ℤ) * u 2 + (4 : ℤ) * u 3
        let s1 : ℤ := (1 : ℤ) * u 0 + (8 : ℤ) * u 1 + (4 : ℤ) * u 2 + (3 : ℤ) * u 3
        let s2 : ℤ := (4 : ℤ) * u 0 + (1 : ℤ) * u 1 + (10 : ℤ) * u 2 + (2 : ℤ) * u 3
        let s3 : ℤ := (1 : ℤ) * u 0 + (6 : ℤ) * u 1 + (8 : ℤ) * u 2 + (3 : ℤ) * u 3
        have hqne : (13 : ℤ) ≠ 0 := by norm_num
        have hu_mod_0 := hcinv_row 13 hqne s0 s1 s2 s3 (u 0) ((3 : ℤ) * u 0 + (9 : ℤ) * u 1 +
            (15 : ℤ) * u 2 + (7 : ℤ) * u 3) 11 12 4 1 (by dsimp only [s0, s1, s2, s3]; ring)
        have hu_mod_1 := hcinv_row 13 hqne s0 s1 s2 s3 (u 1) ((5 : ℤ) * u 0 + (8 : ℤ) * u 1 +
            (19 : ℤ) * u 2 + (6 : ℤ) * u 3) 3 3 12 11 (by dsimp only [s0, s1, s2, s3]; ring)
        have hu_mod_2 := hcinv_row 13 hqne s0 s1 s2 s3 (u 2) ((4 : ℤ) * u 0 + (12 : ℤ) * u 1 +
            (19 : ℤ) * u 2 + (8 : ℤ) * u 3) 8 11 6 9 (by dsimp only [s0, s1, s2, s3]; ring)
        have hu_mod_3 := hcinv_row 13 hqne s0 s1 s2 s3 (u 3) ((2 : ℤ) * u 0 + (6 : ℤ) * u 1 +
            (12 : ℤ) * u 2 + (5 : ℤ) * u 3) 8 4 2 6 (by dsimp only [s0, s1, s2, s3]; ring)
        rcases hdisj with hv_eq | hv_eq | hv_eq | hv_eq
        · have hvt : (v 0, v 1, v 2, v 3) = ((1 : ℤ), (1 : ℤ), (1 : ℤ), (1 : ℤ)) := by
            rw [hv_eq]; rfl
          have hpr_0 := (sieve45_stage2a_s0_b8 hArith hComb m v u hmu hgp).2 _
              (by
                  rw [hvt]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.mem_cons_self)))))))))
          have hpr_1 := (sieve45_stage2a_s0_b17 hArith hComb m v u hmu hgp).1 _
              (by
                  rw [hvt]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.mem_cons_self)))
          have hpr_2 := (sieve45_stage2a_s0_b20 hArith hComb m v u hmu hgp).2 _
              (by rw [hvt]; exact List.mem_cons_self)
          have hpr_3 := (sieve45_stage2a_s0_b24 hArith hComb m v u hmu hgp).1 _
              (by rw [hvt]; exact List.mem_cons_self)
          have hex_4 := (sieve45_stage2a_s0_b22 hArith hComb m v u hmu hgp).1 _
              (by rw [hvt]; exact List.mem_cons_of_mem _ (List.mem_cons_self))
          have hres := hstep_elim 13
              (by
                  norm_num) (u 0) (u 1) (u 2) (u 3) [0] [0] [0, 2, 6, 7, 12] [0, 6, 8] ([(1, 10,
                    11, 3, [0])] : List (ℕ × ℕ × ℕ × ℕ × List ℕ)) (11, 12, 4, 1) (3, 3, 12, 11) (8,
                    11, 6, 9) (8, 4, 2,
                    6) (s0 % (13 : ℤ)).toNat (s1 % (13 : ℤ)).toNat (s2 % (13 : ℤ)).toNat (s3 % (13 :
                    ℤ)).toNat hpr_0 hpr_1 hpr_2 hpr_3 hu_mod_0 hu_mod_1 hu_mod_2 hu_mod_3
                    (by
                        intro e he; simp only [List.mem_cons, List.not_mem_nil,
                        or_false] at he; rcases he with rfl; exact hex_4) ([(0, 0, 0,
                        0)] : List (ℕ × ℕ × ℕ × ℕ)) (by decide +kernel)
          exact ⟨v, Finset.mem_union_left _ hv_k, hknown_finish 13 hqne (12600 : ℤ) (163800 : ℤ)
              (by norm_num) m v u hu hres⟩
        · have hvt : (v 0, v 1, v 2, v 3) = ((-1 : ℤ), (-1 : ℤ), (-1 : ℤ), (-1 : ℤ)) := by
            rw [hv_eq]; rfl
          have hpr_0 := (sieve45_stage2a_s0_b8 hArith hComb m v u hmu hgp).2 _
              (by
                  rw [hvt]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.mem_cons_of_mem _ (List.mem_cons_self))))))))))
          have hpr_1 := (sieve45_stage2a_s0_b26 hArith hComb m v u hmu hgp).2 _
              (by rw [hvt]; exact List.mem_cons_self)
          have hpr_2 := (sieve45_stage2a_s0_b21 hArith hComb m v u hmu hgp).1 _
              (by rw [hvt]; exact List.mem_cons_self)
          have hpr_3 := (sieve45_stage2a_s0_b24 hArith hComb m v u hmu hgp).2 _
              (by rw [hvt]; exact List.mem_cons_self)
          have hex_4 := (sieve45_stage2a_s0_b22 hArith hComb m v u hmu hgp).2 _
              (by rw [hvt]; exact List.mem_cons_self)
          have hres := hstep_elim 13
              (by
                  norm_num) (u 0) (u 1) (u 2) (u 3) [0] [0, 8] [0, 1, 6, 11] [0, 7] ([(1, 10, 11,
                    3, [0])] : List (ℕ × ℕ × ℕ × ℕ × List ℕ)) (11, 12, 4, 1) (3, 3, 12, 11) (8, 11,
                    6, 9) (8, 4, 2,
                    6) (s0 % (13 : ℤ)).toNat (s1 % (13 : ℤ)).toNat (s2 % (13 : ℤ)).toNat (s3 % (13 :
                    ℤ)).toNat hpr_0 hpr_1 hpr_2 hpr_3 hu_mod_0 hu_mod_1 hu_mod_2 hu_mod_3
                    (by
                        intro e he; simp only [List.mem_cons, List.not_mem_nil,
                        or_false] at he; rcases he with rfl; exact hex_4) ([(0, 0, 0,
                        0)] : List (ℕ × ℕ × ℕ × ℕ)) (by decide +kernel)
          exact ⟨v, Finset.mem_union_left _ hv_k, hknown_finish 13 hqne (12600 : ℤ) (163800 : ℤ)
              (by norm_num) m v u hu hres⟩
        · have hvt : (v 0, v 1, v 2, v 3) = ((1 : ℤ), (0 : ℤ), (2 : ℤ), (2 : ℤ)) := by
            rw [hv_eq]; rfl
          have hpr_0 := (sieve45_stage2a_s0_b8 hArith hComb m v u hmu hgp).2 _
              (by
                  rw [hvt]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))))))))))
          have hpr_1 := (sieve45_stage2a_s0_b26 hArith hComb m v u hmu hgp).2 _
              (by rw [hvt]; exact List.mem_cons_of_mem _ (List.mem_cons_self))
          have hpr_2 := (sieve45_stage2a_s0_b31 hArith hComb m v u hmu hgp).2 _
              (by rw [hvt]; exact List.mem_cons_self)
          have hpr_3 := (sieve45_stage2a_s0_b30 hArith hComb m v u hmu hgp).1 _
              (by rw [hvt]; exact List.mem_cons_self)
          have hex_4 := (sieve45_stage2a_s0_b22 hArith hComb m v u hmu hgp).2 _
              (by rw [hvt]; exact List.mem_cons_of_mem _ (List.mem_cons_self))
          have hex_6 := (sieve45_stage2a_s0_b4 hArith hComb m v u hmu hgp).1 _
              (by rw [hvt]; exact List.mem_cons_self)
          have hres := hstep_elim 13
              (by
                  norm_num) (u 0) (u 1) (u 2) (u 3) [0] [0, 4] [0, 2, 6, 10, 11] [0, 3, 5] ([(1,
                    10, 11, 3, [0, 5]), (7, 1, 8, 11, [0,
                    12])] : List (ℕ × ℕ × ℕ × ℕ × List ℕ)) (11, 12, 4, 1) (3, 3, 12, 11) (8, 11, 6,
                    9) (8, 4, 2,
                    6) (s0 % (13 : ℤ)).toNat (s1 % (13 : ℤ)).toNat (s2 % (13 : ℤ)).toNat (s3 % (13 :
                    ℤ)).toNat hpr_0 hpr_1 hpr_2 hpr_3 hu_mod_0 hu_mod_1 hu_mod_2 hu_mod_3
                    (by
                        intro e he; simp only [List.mem_cons, List.not_mem_nil,
                        or_false] at he; rcases he with rfl | rfl <;> assumption) ([(0, 0, 0,
                        0)] : List (ℕ × ℕ × ℕ × ℕ)) (by decide +kernel)
          exact ⟨v, Finset.mem_union_left _ hv_k, hknown_finish 13 hqne (12600 : ℤ) (163800 : ℤ)
              (by norm_num) m v u hu hres⟩
        · have hvt : (v 0, v 1, v 2, v 3) = ((-1 : ℤ), (1 : ℤ), (1 : ℤ), (-1 : ℤ)) := by
            rw [hv_eq]; rfl
          have hpr_0 := (sieve45_stage2a_s0_b8 hArith hComb m v u hmu hgp).2 _
              (by
                  rw [hvt]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.mem_cons_self))))))))))))
          have hpr_1 := (sieve45_stage2a_s0_b26 hArith hComb m v u hmu hgp).2 _
              (by
                  rw [hvt]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.mem_cons_self)))
          have hpr_2 := (sieve45_stage2a_s0_b32 hArith hComb m v u hmu hgp).1 _
              (by rw [hvt]; exact List.mem_cons_self)
          have hpr_3 := (sieve45_stage2a_s0_b25 hArith hComb m v u hmu hgp).1 _
              (by rw [hvt]; exact List.mem_cons_self)
          have hex_4 := (sieve45_stage2a_s0_b15 hArith hComb m v u hmu hgp).1 _
              (by rw [hvt]; exact List.mem_cons_self)
          have hex_6 := (sieve45_stage2a_s0_b12 hArith hComb m v u hmu hgp).2 _
              (by rw [hvt]; exact List.mem_cons_self)
          have hres := hstep_elim 13
              (by
                  norm_num) (u 0) (u 1) (u 2) (u 3) [0] [0] [0, 1, 3] [0, 2, 7] ([(1, 10, 11, 3,
                    [0, 6]), (7, 1, 8, 11, [0, 12])] : List (ℕ × ℕ × ℕ × ℕ × List ℕ)) (11, 12, 4,
                    1) (3, 3, 12, 11) (8, 11, 6, 9) (8, 4, 2,
                    6) (s0 % (13 : ℤ)).toNat (s1 % (13 : ℤ)).toNat (s2 % (13 : ℤ)).toNat (s3 % (13 :
                    ℤ)).toNat hpr_0 hpr_1 hpr_2 hpr_3 hu_mod_0 hu_mod_1 hu_mod_2 hu_mod_3
                    (by
                        intro e he; simp only [List.mem_cons, List.not_mem_nil,
                        or_false] at he; rcases he with rfl | rfl <;> assumption) ([(0, 0, 0,
                        0)] : List (ℕ × ℕ × ℕ × ℕ)) (by decide +kernel)
          exact ⟨v, Finset.mem_union_left _ hv_k, hknown_finish 13 hqne (12600 : ℤ) (163800 : ℤ)
              (by norm_num) m v u hu hres⟩
    have hi_a : ∀ (v : Fin 4 → ℤ) (hv_i : v ∈ sieve45Stage1Impostors) (u : Fin 4 →
        ℤ) (hu : ∀ i : Fin 4, m i - v i = (12600 : ℤ) * u i),
        ∃ v ∈ knownVectors45 ∪ ({![(81900 : ℤ), (81900 : ℤ), (0 : ℤ),
          (81901 : ℤ)]} : Finset (Fin 4 → ℤ)), ∀ i : Fin 4, (163800 : ℤ) ∣ (m i - v i) := by
      as_aux_lemma =>
        intro v hv_i u hu
        have hmu : ∀ i : Fin 4, m i - v i = (12600 : ℤ) * u i := hu
        let s0 : ℤ := (1 : ℤ) * u 0 + (1 : ℤ) * u 1 + (9 : ℤ) * u 2 + (4 : ℤ) * u 3
        let s1 : ℤ := (1 : ℤ) * u 0 + (8 : ℤ) * u 1 + (4 : ℤ) * u 2 + (3 : ℤ) * u 3
        let s2 : ℤ := (4 : ℤ) * u 0 + (1 : ℤ) * u 1 + (10 : ℤ) * u 2 + (2 : ℤ) * u 3
        let s3 : ℤ := (1 : ℤ) * u 0 + (6 : ℤ) * u 1 + (8 : ℤ) * u 2 + (3 : ℤ) * u 3
        have hqne : (13 : ℤ) ≠ 0 := by norm_num
        have hu_mod_0 := hcinv_row 13 hqne s0 s1 s2 s3 (u 0) ((3 : ℤ) * u 0 + (9 : ℤ) * u 1 +
            (15 : ℤ) * u 2 + (7 : ℤ) * u 3) 11 12 4 1 (by dsimp only [s0, s1, s2, s3]; ring)
        have hu_mod_1 := hcinv_row 13 hqne s0 s1 s2 s3 (u 1) ((5 : ℤ) * u 0 + (8 : ℤ) * u 1 +
            (19 : ℤ) * u 2 + (6 : ℤ) * u 3) 3 3 12 11 (by dsimp only [s0, s1, s2, s3]; ring)
        have hu_mod_2 := hcinv_row 13 hqne s0 s1 s2 s3 (u 2) ((4 : ℤ) * u 0 + (12 : ℤ) * u 1 +
            (19 : ℤ) * u 2 + (8 : ℤ) * u 3) 8 11 6 9 (by dsimp only [s0, s1, s2, s3]; ring)
        have hu_mod_3 := hcinv_row 13 hqne s0 s1 s2 s3 (u 3) ((2 : ℤ) * u 0 + (6 : ℤ) * u 1 +
            (12 : ℤ) * u 2 + (5 : ℤ) * u 3) 8 4 2 6 (by dsimp only [s0, s1, s2, s3]; ring)
        have hv_cases := hv_i
        simp only [sieve45Stage1Impostors, Finset.mem_insert, Finset.mem_singleton] at hv_cases
        rcases hv_cases with hv_eq | hv_eq | hv_eq | hv_eq | hv_eq
        · have hvt : (v 0, v 1, v 2, v 3) = ((7561 : ℤ), (7560 : ℤ), (10080 : ℤ), (0 : ℤ)) := by
            rw [hv_eq]; rfl
          have hpr_0 := (sieve45_stage2a_s0_b4 hArith hComb m v u hmu hgp).2 _
              (by rw [hvt]; exact List.mem_cons_self)
          have hpr_1 := (sieve45_stage2a_s0_b21 hArith hComb m v u hmu hgp).2 _
              (by rw [hvt]; exact List.mem_cons_self)
          have hpr_2 := (sieve45_stage2a_s0_b27 hArith hComb m v u hmu hgp).1 _
              (by rw [hvt]; exact List.mem_cons_self)
          have hpr_3 := (sieve45_stage2a_s0_b25 hArith hComb m v u hmu hgp).2 _
              (by rw [hvt]; exact List.mem_cons_self)
          have hex_6 := (sieve45_stage2a_s0_b5 hArith hComb m v u hmu hgp).1 _
              (by rw [hvt]; exact List.mem_cons_self)
          have hres := hstep_elim 13
              (by
                  norm_num) (u 0) (u 1) (u 2) (u 3) [12] [3, 7] [0, 2, 7, 8] [5, 7] ([(7, 1, 8, 11,
                    [7])] : List (ℕ × ℕ × ℕ × ℕ × List ℕ)) (11, 12, 4, 1) (3, 3, 12, 11) (8, 11, 6,
                    9) (8, 4, 2,
                    6) (s0 % (13 : ℤ)).toNat (s1 % (13 : ℤ)).toNat (s2 % (13 : ℤ)).toNat (s3 % (13 :
                    ℤ)).toNat hpr_0 hpr_1 hpr_2 hpr_3 hu_mod_0 hu_mod_1 hu_mod_2 hu_mod_3
                    (by
                        intro e he; simp only [List.mem_cons, List.not_mem_nil,
                        or_false] at he; rcases he with rfl; exact hex_6) ([] : List (ℕ × ℕ × ℕ ×
                        ℕ)) (by decide +kernel)
          simp at hres
        · have hvt : (v 0, v 1, v 2, v 3) = ((6301 : ℤ), (6300 : ℤ), (2 : ℤ), (6302 : ℤ)) := by
            rw [hv_eq]; rfl
          have hpr_0 := (sieve45_stage2a_s0_b4 hArith hComb m v u hmu hgp).2 _
              (by rw [hvt]; exact List.mem_cons_of_mem _ (List.mem_cons_self))
          have hpr_1 := (sieve45_stage2a_s0_b21 hArith hComb m v u hmu hgp).2 _
              (by rw [hvt]; exact List.mem_cons_of_mem _ (List.mem_cons_self))
          have hpr_2 := (sieve45_stage2a_s0_b27 hArith hComb m v u hmu hgp).2 _
              (by rw [hvt]; exact List.mem_cons_self)
          have hpr_3 := (sieve45_stage2a_s0_b26 hArith hComb m v u hmu hgp).1 _
              (by rw [hvt]; exact List.mem_cons_self)
          have hex_6 := (sieve45_stage2a_s0_b18 hArith hComb m v u hmu hgp).1 _
              (by rw [hvt]; exact List.mem_cons_self)
          have hres := hstep_elim 13
              (by
                  norm_num) (u 0) (u 1) (u 2) (u 3) [10] [7, 11] [0, 1, 3, 5, 9] [0, 8, 11] ([(7,
                    1, 8, 11, ([] : List ℕ))] : List (ℕ × ℕ × ℕ × ℕ × List ℕ)) (11, 12, 4, 1) (3,
                    3, 12, 11) (8, 11, 6, 9) (8, 4, 2,
                    6) (s0 % (13 : ℤ)).toNat (s1 % (13 : ℤ)).toNat (s2 % (13 : ℤ)).toNat (s3 % (13 :
                    ℤ)).toNat hpr_0 hpr_1 hpr_2 hpr_3 hu_mod_0 hu_mod_1 hu_mod_2 hu_mod_3
                    (by
                        intro e he; simp only [List.mem_cons, List.not_mem_nil,
                        or_false] at he; rcases he with rfl; exact hex_6) ([] : List (ℕ × ℕ × ℕ ×
                        ℕ)) (by decide +kernel)
          simp at hres
        · have hvt : (v 0, v 1, v 2, v 3) = ((6300 : ℤ), (6300 : ℤ), (1 : ℤ), (6300 : ℤ)) := by
            rw [hv_eq]; rfl
          have hpr_0 := (sieve45_stage2a_s0_b4 hArith hComb m v u hmu hgp).2 _
              (by
                  rw [hvt]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.mem_cons_self)))
          have hpr_1 := (sieve45_stage2a_s0_b10 hArith hComb m v u hmu hgp).2 _
              (by rw [hvt]; exact List.mem_cons_self)
          have hpr_2 := (sieve45_stage2a_s0_b13 hArith hComb m v u hmu hgp).2 _
              (by rw [hvt]; exact List.mem_cons_self)
          have hpr_3 := sieve45_stage2a_s0_b1 hArith hComb m v u _
              (by rw [hvt]; exact List.mem_cons_self) hmu hgp
          have hex_4 := (sieve45_stage2a_s0_b15 hArith hComb m v u hmu hgp).1 _
              (by rw [hvt]; exact List.mem_cons_of_mem _ (List.mem_cons_self))
          have hex_6 := (sieve45_stage2a_s0_b13 hArith hComb m v u hmu hgp).1 _
              (by rw [hvt]; exact List.mem_cons_self)
          have hres := hstep_elim 13
              (by
                  norm_num) (u 0) (u 1) (u 2) (u 3) [10] [0, 7] [0, 1, 3, 7, 8] [0, 1, 2, 3, 4, 7,
                    8, 12] ([(1, 10, 11, 3, [6]), (7, 1, 8, 11,
                    [9])] : List (ℕ × ℕ × ℕ × ℕ × List ℕ)) (11, 12, 4, 1) (3, 3, 12, 11) (8, 11, 6,
                    9) (8, 4, 2,
                    6) (s0 % (13 : ℤ)).toNat (s1 % (13 : ℤ)).toNat (s2 % (13 : ℤ)).toNat (s3 % (13 :
                    ℤ)).toNat hpr_0 hpr_1 hpr_2 hpr_3 hu_mod_0 hu_mod_1 hu_mod_2 hu_mod_3
                    (by
                        intro e he; simp only [List.mem_cons, List.not_mem_nil,
                        or_false] at he; rcases he with rfl
                        | rfl <;> assumption) ([] : List (ℕ × ℕ × ℕ × ℕ)) (by decide +kernel)
          simp at hres
        · have hvt : (v 0, v 1, v 2, v 3) = ((6300 : ℤ), (6300 : ℤ), (0 : ℤ), (6301 : ℤ)) := by
            rw [hv_eq]; rfl
          have hpr_0 := (sieve45_stage2a_s0_b4 hArith hComb m v u hmu hgp).2 _
              (by
                  rw [hvt]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.mem_cons_of_mem _ (List.mem_cons_self))))
          have hpr_1 := (sieve45_stage2a_s0_b10 hArith hComb m v u hmu hgp).2 _
              (by rw [hvt]; exact List.mem_cons_of_mem _ (List.mem_cons_self))
          have hpr_2 := (sieve45_stage2a_s0_b32 hArith hComb m v u hmu hgp).2 _
              (by rw [hvt]; exact List.mem_cons_self)
          have hpr_3 := (sieve45_stage2a_s0_b16 hArith hComb m v u hmu hgp).1 _
              (by rw [hvt]; exact List.mem_cons_self)
          have hex_4 := (sieve45_stage2a_s0_b28 hArith hComb m v u hmu hgp).2 _
              (by rw [hvt]; exact List.mem_cons_self)
          have hex_5 := (sieve45_stage2a_s0_b12 hArith hComb m v u hmu hgp).1 _
              (by rw [hvt]; exact List.mem_cons_self)
          have hres := hstep_elim 13
              (by
                  norm_num) (u 0) (u 1) (u 2) (u 3) [10] [7] [0, 3] [1, 8] ([(1, 10, 11, 3, [6,
                    9]), (1, 5, 5, 5, [1, 2, 8, 11])] : List (ℕ × ℕ × ℕ × ℕ × List ℕ)) (11, 12, 4,
                    1) (3, 3, 12, 11) (8, 11, 6, 9) (8, 4, 2,
                    6) (s0 % (13 : ℤ)).toNat (s1 % (13 : ℤ)).toNat (s2 % (13 : ℤ)).toNat (s3 % (13 :
                    ℤ)).toNat hpr_0 hpr_1 hpr_2 hpr_3 hu_mod_0 hu_mod_1 hu_mod_2 hu_mod_3
                    (by
                        intro e he; simp only [List.mem_cons, List.not_mem_nil,
                        or_false] at he; rcases he with rfl | rfl <;> assumption) ([(6, 6, 0,
                        6)] : List (ℕ × ℕ × ℕ × ℕ)) (by decide +kernel)
          simp only [List.any_cons, List.any_nil, Bool.or_false, Bool.and_eq_true] at hres
          rcases hres with ⟨⟨⟨h0z, h1z⟩, h2z⟩, h3z⟩
          have hstep_c : ∀ (j : Fin 4) (tj : ℕ) (vj wj : ℤ), v j = vj →
              wj = vj + (12600 : ℤ) * (tj : ℤ) →
              Nat.beq (u j % (13 : ℤ)).toNat tj = true → (163800 : ℤ) ∣ (m j - wj) := by
            intro j tj vj wj hvj hwj htz
            have hujm : u j % (13 : ℤ) = (tj : ℤ) := by
              have := Nat.eq_of_beq_eq_true htz; have hnn := Int.emod_nonneg (u j) hqne; omega
            have hm := Int.emod_add_mul_ediv (u j) (13 : ℤ)
            rw [hujm] at hm
            refine ⟨u j / (13 : ℤ), ?_⟩
            have hmj := hu j
            rw [hvj] at hmj
            rw [hwj]; linear_combination hmj - (12600 : ℤ) * hm
          refine ⟨![(81900 : ℤ), (81900 : ℤ), (0 : ℤ), (81901 : ℤ)],
              Finset.mem_union_right _ (Finset.mem_singleton_self _), fun i => ?_⟩
          fin_cases i
          · exact hstep_c 0 6 6300 81900 (by rw [hv_eq]; rfl) (by norm_num) h0z
          · exact hstep_c 1 6 6300 81900 (by rw [hv_eq]; rfl) (by norm_num) h1z
          · exact hstep_c 2 0 0 0 (by rw [hv_eq]; rfl) (by norm_num) h2z
          · exact hstep_c 3 6 6301 81901 (by rw [hv_eq]; rfl) (by norm_num) h3z
        · have hvt : (v 0, v 1, v 2, v 3) = ((6299 : ℤ), (6301 : ℤ), (1 : ℤ), (6299 : ℤ)) := by
            rw [hv_eq]; rfl
          have hpr_0 := (sieve45_stage2a_s0_b4 hArith hComb m v u hmu hgp).2 _
              (by
                  rw [hvt]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))))
          have hpr_1 := (sieve45_stage2a_s0_b10 hArith hComb m v u hmu hgp).2 _
              (by
                  rw [hvt]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.mem_cons_self)))
          have hpr_2 := (sieve45_stage2a_s0_b28 hArith hComb m v u hmu hgp).1 _
              (by rw [hvt]; exact List.mem_cons_self)
          have hpr_3 := (sieve45_stage2a_s0_b16 hArith hComb m v u hmu hgp).2 _
              (by rw [hvt]; exact List.mem_cons_self)
          have hex_6 := (sieve45_stage2a_s0_b6 hArith hComb m v u hmu hgp).1 _
              (by rw [hvt]; exact List.mem_cons_self)
          have hres := hstep_elim 13
              (by
                  norm_num) (u 0) (u 1) (u 2) (u 3) [10] [7] [3, 4, 6] [2, 8, 10] ([(7, 1, 8, 11,
                    [5, 12])] : List (ℕ × ℕ × ℕ × ℕ × List ℕ)) (11, 12, 4, 1) (3, 3, 12, 11) (8,
                    11, 6, 9) (8, 4, 2,
                    6) (s0 % (13 : ℤ)).toNat (s1 % (13 : ℤ)).toNat (s2 % (13 : ℤ)).toNat (s3 % (13 :
                    ℤ)).toNat hpr_0 hpr_1 hpr_2 hpr_3 hu_mod_0 hu_mod_1 hu_mod_2 hu_mod_3
                    (by
                        intro e he; simp only [List.mem_cons, List.not_mem_nil,
                        or_false] at he; rcases he with rfl; exact hex_6) ([] : List (ℕ × ℕ × ℕ ×
                        ℕ)) (by decide +kernel)
          simp at hres
    rcases Finset.mem_union.mp hv with hv_k | hv_i
    · have hv_cases := hv_k
      simp only [knownVectors45, Finset.mem_insert, Finset.mem_singleton] at hv_cases
      rcases hv_cases with h | h | h | h | h | h | h | h | h | h | h | h
      · exact hk_a v hv_k u hu (Or.inl h)
      · exact hk_a v hv_k u hu (Or.inr (Or.inl h))
      · exact hk_a v hv_k u hu (Or.inr (Or.inr (Or.inl h)))
      · exact hk_a v hv_k u hu (Or.inr (Or.inr (Or.inr h)))
      · exact hk_b v hv_k u hu (Or.inl h)
      · exact hk_b v hv_k u hu (Or.inr (Or.inl h))
      · exact hk_b v hv_k u hu (Or.inr (Or.inr (Or.inl h)))
      · exact hk_b v hv_k u hu (Or.inr (Or.inr (Or.inr h)))
      · exact hk_c v hv_k u hu (Or.inl h)
      · exact hk_c v hv_k u hu (Or.inr (Or.inl h))
      · exact hk_c v hv_k u hu (Or.inr (Or.inr (Or.inl h)))
      · exact hk_c v hv_k u hu (Or.inr (Or.inr (Or.inr h)))
    · exact hi_a v hv_i u hu
  exact h_after_0

end SingmastersConjecture
