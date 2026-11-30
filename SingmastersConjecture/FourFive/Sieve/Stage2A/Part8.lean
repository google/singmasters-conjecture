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
public import SingmastersConjecture.FourFive.Sieve.Stage2A.S15B0
public import SingmastersConjecture.FourFive.Sieve.Stage2A.S15B1
public import SingmastersConjecture.FourFive.Sieve.Stage2A.S16B0
public import SingmastersConjecture.FourFive.Sieve.Stage2A.S16B1

/-!
# Mordell–Weil Sieve Stage 2A Part8 (Pillar 6)

Proves `sieve45_stage2a_part_8` (ported from the LEMMA proof graph).
-/

@[expose] public section

namespace SingmastersConjecture

set_option maxHeartbeats 4000000 in
-- Ported certificate proof from LEMMA graph requires >200k heartbeats
/-- Stage 2A scalar-cascade certificate (`Part8`). -/
theorem sieve45_stage2a_part_8 (hArith : Sieve45AllArithSound) (hComb : Sieve45CombSound)
    (m : Fin 4 → ℤ)
    (hin : ∃ v ∈ knownVectors45, ∀ i : Fin 4, (2521412999101279483200 : ℤ) ∣ (m i - v i))
    (hgp : Sieve45ValidAtGoodPrimes m) :
    ∃ v ∈ knownVectors45, ∀ i : Fin 4, (511846838817559735089600 : ℤ) ∣ (m i - v i) :=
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
  have h_after_15 : ∃ v ∈ knownVectors45, ∀ i : Fin 4, (73120976973937105012800 : ℤ) ∣ (m i -
      v i) := by
    rcases hin with ⟨v, hv, hdvd⟩
    choose u hu using hdvd
    have hmu : ∀ i : Fin 4, m i - v i = (2521412999101279483200 : ℤ) * u i := hu
    have hk_a : ∀ (v : Fin 4 → ℤ) (hv_k : v ∈ knownVectors45) (u : Fin 4 →
        ℤ) (hu : ∀ i : Fin 4, m i - v i = (2521412999101279483200 : ℤ) * u i),
        (v = ![(1 : ℤ), (0 : ℤ), (0 : ℤ), (0 : ℤ)] ∨ v = ![(-1 : ℤ), (0 : ℤ), (0 : ℤ),
          (0 : ℤ)] ∨ v = ![(0 : ℤ), (1 : ℤ), (0 : ℤ), (0 : ℤ)] ∨ v =
          ![(0 : ℤ), (-1 : ℤ), (0 : ℤ), (0 : ℤ)]) → ∃ v ∈ knownVectors45, ∀ i : Fin 4,
          (73120976973937105012800 : ℤ) ∣ (m i - v i) := by
      as_aux_lemma =>
        intro v hv_k u hu hdisj
        have hmu : ∀ i : Fin 4, m i - v i = (2521412999101279483200 : ℤ) * u i := hu
        let s0 : ℤ := (0 : ℤ) * u 0 + (1 : ℤ) * u 1 + (1 : ℤ) * u 2 + (22 : ℤ) * u 3
        let s1 : ℤ := (1 : ℤ) * u 0 + (2 : ℤ) * u 1 + (16 : ℤ) * u 2 + (18 : ℤ) * u 3
        let s2 : ℤ := (1 : ℤ) * u 0 + (18 : ℤ) * u 1 + (24 : ℤ) * u 2 + (24 : ℤ) * u 3
        let s3 : ℤ := (1 : ℤ) * u 0 + (2 : ℤ) * u 1 + (19 : ℤ) * u 2 + (1 : ℤ) * u 3
        have hqne : (29 : ℤ) ≠ 0 := by norm_num
        have hu_mod_0 := hcinv_row 29 hqne s0 s1 s2 s3 (u 0) ((2 : ℤ) * u 0 + (20 : ℤ) * u 1 +
            (42 : ℤ) * u 2 + (46 : ℤ) * u 3) 14 19 28 12 (by dsimp only [s0, s1, s2, s3]; ring)
        have hu_mod_1 := hcinv_row 29 hqne s0 s1 s2 s3 (u 1) ((1 : ℤ) * u 0 + (7 : ℤ) * u 1 +
            (21 : ℤ) * u 2 + (21 : ℤ) * u 3) 18 0 8 21 (by dsimp only [s0, s1, s2, s3]; ring)
        have hu_mod_2 := hcinv_row 29 hqne s0 s1 s2 s3 (u 2) ((1 : ℤ) * u 0 + (5 : ℤ) * u 1 +
            (18 : ℤ) * u 2 + (22 : ℤ) * u 3) 7 20 5 4 (by dsimp only [s0, s1, s2, s3]; ring)
        have hu_mod_3 := hcinv_row 29 hqne s0 s1 s2 s3 (u 3) ((1 : ℤ) * u 0 + (6 : ℤ) * u 1 +
            (20 : ℤ) * u 2 + (25 : ℤ) * u 3) 20 7 6 16 (by dsimp only [s0, s1, s2, s3]; ring)
        rcases hdisj with hv_eq | hv_eq | hv_eq | hv_eq
        · have hvt : (v 0, v 1, v 2, v 3) = ((1 : ℤ), (0 : ℤ), (0 : ℤ), (0 : ℤ)) := by
            rw [hv_eq]; rfl
          have hpr_0 := (sieve45_stage2a_s15_b1 hArith hComb m v u hmu hgp).1 _
              (by rw [hvt]; exact List.mem_cons_self)
          have hpr_1 := (sieve45_stage2a_s15_b1 hArith hComb m v u hmu hgp).2.2 _
              (by rw [hvt]; exact List.mem_cons_self)
          have hpr_2 := (sieve45_stage2a_s15_b0 hArith hComb m v u hmu hgp).1 _
              (by rw [hvt]; exact List.mem_cons_self)
          have hpr_3 := (sieve45_stage2a_s15_b0 hArith hComb m v u hmu hgp).2.1 _
              (by rw [hvt]; exact List.mem_cons_self)
          have hex_4 := (sieve45_stage2a_s15_b0 hArith hComb m v u hmu hgp).2.2 _
              (by rw [hvt]; exact List.mem_cons_self)
          have hres := hstep_elim 29
              (by
                  norm_num) (u 0) (u 1) (u 2) (u 3) [0] [0] [0, 16] [0] ([(1, 3, 8, 18,
                    [0])] : List (ℕ × ℕ × ℕ × ℕ × List ℕ)) (14, 19, 28, 12) (18, 0, 8, 21) (7, 20,
                    5, 4) (20, 7, 6,
                    16) (s0 % (29 : ℤ)).toNat (s1 % (29 : ℤ)).toNat (s2 % (29 : ℤ)).toNat (s3 % (29
                    : ℤ)).toNat hpr_0 hpr_1 hpr_2 hpr_3 hu_mod_0 hu_mod_1 hu_mod_2 hu_mod_3
                      (by
                          intro e he; simp only [List.mem_cons, List.not_mem_nil,
                          or_false] at he; rcases he with rfl; exact hex_4) ([(0, 0, 0,
                          0)] : List (ℕ × ℕ × ℕ × ℕ)) (by decide +kernel)
          exact ⟨v, hv_k,
              hknown_finish 29 hqne (2521412999101279483200 : ℤ) (73120976973937105012800 : ℤ)
                (by norm_num) m v u hu hres⟩
        · have hvt : (v 0, v 1, v 2, v 3) = ((-1 : ℤ), (0 : ℤ), (0 : ℤ), (0 : ℤ)) := by
            rw [hv_eq]; rfl
          have hpr_0 := (sieve45_stage2a_s15_b1 hArith hComb m v u hmu hgp).1 _
              (by rw [hvt]; exact List.mem_cons_of_mem _ (List.mem_cons_self))
          have hpr_1 := (sieve45_stage2a_s15_b1 hArith hComb m v u hmu hgp).2.2 _
              (by rw [hvt]; exact List.mem_cons_of_mem _ (List.mem_cons_self))
          have hpr_2 := (sieve45_stage2a_s15_b0 hArith hComb m v u hmu hgp).1 _
              (by rw [hvt]; exact List.mem_cons_of_mem _ (List.mem_cons_self))
          have hpr_3 := (sieve45_stage2a_s15_b0 hArith hComb m v u hmu hgp).2.1 _
              (by rw [hvt]; exact List.mem_cons_of_mem _ (List.mem_cons_self))
          have hex_4 := (sieve45_stage2a_s15_b0 hArith hComb m v u hmu hgp).2.2 _
              (by rw [hvt]; exact List.mem_cons_of_mem _ (List.mem_cons_self))
          have hres := hstep_elim 29
              (by
                  norm_num) (u 0) (u 1) (u 2) (u 3) [0] [0] [0, 13] [0] ([(1, 3, 8, 18,
                    [0])] : List (ℕ × ℕ × ℕ × ℕ × List ℕ)) (14, 19, 28, 12) (18, 0, 8, 21) (7, 20,
                    5, 4) (20, 7, 6,
                    16) (s0 % (29 : ℤ)).toNat (s1 % (29 : ℤ)).toNat (s2 % (29 : ℤ)).toNat (s3 % (29
                    : ℤ)).toNat hpr_0 hpr_1 hpr_2 hpr_3 hu_mod_0 hu_mod_1 hu_mod_2 hu_mod_3
                      (by
                          intro e he; simp only [List.mem_cons, List.not_mem_nil,
                          or_false] at he; rcases he with rfl; exact hex_4) ([(0, 0, 0,
                          0)] : List (ℕ × ℕ × ℕ × ℕ)) (by decide +kernel)
          exact ⟨v, hv_k,
              hknown_finish 29 hqne (2521412999101279483200 : ℤ) (73120976973937105012800 : ℤ)
                (by norm_num) m v u hu hres⟩
        · have hvt : (v 0, v 1, v 2, v 3) = ((0 : ℤ), (1 : ℤ), (0 : ℤ), (0 : ℤ)) := by
            rw [hv_eq]; rfl
          have hpr_0 := (sieve45_stage2a_s15_b1 hArith hComb m v u hmu hgp).1 _
              (by
                  rw [hvt]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.mem_cons_self)))
          have hpr_1 := (sieve45_stage2a_s15_b1 hArith hComb m v u hmu hgp).2.2 _
              (by
                  rw [hvt]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.mem_cons_self)))
          have hpr_2 := (sieve45_stage2a_s15_b0 hArith hComb m v u hmu hgp).1 _
              (by
                  rw [hvt]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.mem_cons_self)))
          have hpr_3 := (sieve45_stage2a_s15_b0 hArith hComb m v u hmu hgp).2.1 _
              (by
                  rw [hvt]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.mem_cons_self)))
          have hex_4 := (sieve45_stage2a_s15_b0 hArith hComb m v u hmu hgp).2.2 _
              (by
                  rw [hvt]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.mem_cons_self)))
          have hres := hstep_elim 29
              (by
                  norm_num) (u 0) (u 1) (u 2) (u 3) [0] [0] [0, 23] [0] ([(1, 3, 8, 18,
                    [0])] : List (ℕ × ℕ × ℕ × ℕ × List ℕ)) (14, 19, 28, 12) (18, 0, 8, 21) (7, 20,
                    5, 4) (20, 7, 6,
                    16) (s0 % (29 : ℤ)).toNat (s1 % (29 : ℤ)).toNat (s2 % (29 : ℤ)).toNat (s3 % (29
                    : ℤ)).toNat hpr_0 hpr_1 hpr_2 hpr_3 hu_mod_0 hu_mod_1 hu_mod_2 hu_mod_3
                      (by
                          intro e he; simp only [List.mem_cons, List.not_mem_nil,
                          or_false] at he; rcases he with rfl; exact hex_4) ([(0, 0, 0,
                          0)] : List (ℕ × ℕ × ℕ × ℕ)) (by decide +kernel)
          exact ⟨v, hv_k,
              hknown_finish 29 hqne (2521412999101279483200 : ℤ) (73120976973937105012800 : ℤ)
                (by norm_num) m v u hu hres⟩
        · have hvt : (v 0, v 1, v 2, v 3) = ((0 : ℤ), (-1 : ℤ), (0 : ℤ), (0 : ℤ)) := by
            rw [hv_eq]; rfl
          have hpr_0 := (sieve45_stage2a_s15_b1 hArith hComb m v u hmu hgp).1 _
              (by
                  rw [hvt]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.mem_cons_of_mem _ (List.mem_cons_self))))
          have hpr_1 := (sieve45_stage2a_s15_b1 hArith hComb m v u hmu hgp).2.2 _
              (by
                  rw [hvt]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.mem_cons_of_mem _ (List.mem_cons_self))))
          have hpr_2 := (sieve45_stage2a_s15_b0 hArith hComb m v u hmu hgp).1 _
              (by
                  rw [hvt]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.mem_cons_of_mem _ (List.mem_cons_self))))
          have hpr_3 := (sieve45_stage2a_s15_b0 hArith hComb m v u hmu hgp).2.1 _
              (by
                  rw [hvt]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.mem_cons_of_mem _ (List.mem_cons_self))))
          have hex_4 := (sieve45_stage2a_s15_b0 hArith hComb m v u hmu hgp).2.2 _
              (by
                  rw [hvt]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.mem_cons_of_mem _ (List.mem_cons_self))))
          have hres := hstep_elim 29
              (by
                  norm_num) (u 0) (u 1) (u 2) (u 3) [0] [0] [0, 6] [0] ([(1, 3, 8, 18,
                    [0])] : List (ℕ × ℕ × ℕ × ℕ × List ℕ)) (14, 19, 28, 12) (18, 0, 8, 21) (7, 20,
                    5, 4) (20, 7, 6,
                    16) (s0 % (29 : ℤ)).toNat (s1 % (29 : ℤ)).toNat (s2 % (29 : ℤ)).toNat (s3 % (29
                    : ℤ)).toNat hpr_0 hpr_1 hpr_2 hpr_3 hu_mod_0 hu_mod_1 hu_mod_2 hu_mod_3
                      (by
                          intro e he; simp only [List.mem_cons, List.not_mem_nil,
                          or_false] at he; rcases he with rfl; exact hex_4) ([(0, 0, 0,
                          0)] : List (ℕ × ℕ × ℕ × ℕ)) (by decide +kernel)
          exact ⟨v, hv_k,
              hknown_finish 29 hqne (2521412999101279483200 : ℤ) (73120976973937105012800 : ℤ)
                (by norm_num) m v u hu hres⟩
    have hk_b : ∀ (v : Fin 4 → ℤ) (hv_k : v ∈ knownVectors45) (u : Fin 4 →
        ℤ) (hu : ∀ i : Fin 4, m i - v i = (2521412999101279483200 : ℤ) * u i),
        (v = ![(0 : ℤ), (0 : ℤ), (1 : ℤ), (0 : ℤ)] ∨ v = ![(0 : ℤ), (0 : ℤ), (-1 : ℤ),
          (0 : ℤ)] ∨ v = ![(0 : ℤ), (0 : ℤ), (0 : ℤ), (1 : ℤ)] ∨ v =
          ![(0 : ℤ), (0 : ℤ), (0 : ℤ), (-1 : ℤ)]) → ∃ v ∈ knownVectors45, ∀ i : Fin 4,
          (73120976973937105012800 : ℤ) ∣ (m i - v i) := by
      as_aux_lemma =>
        intro v hv_k u hu hdisj
        have hmu : ∀ i : Fin 4, m i - v i = (2521412999101279483200 : ℤ) * u i := hu
        let s0 : ℤ := (0 : ℤ) * u 0 + (1 : ℤ) * u 1 + (1 : ℤ) * u 2 + (22 : ℤ) * u 3
        let s1 : ℤ := (1 : ℤ) * u 0 + (2 : ℤ) * u 1 + (16 : ℤ) * u 2 + (18 : ℤ) * u 3
        let s2 : ℤ := (1 : ℤ) * u 0 + (18 : ℤ) * u 1 + (24 : ℤ) * u 2 + (24 : ℤ) * u 3
        let s3 : ℤ := (1 : ℤ) * u 0 + (2 : ℤ) * u 1 + (19 : ℤ) * u 2 + (1 : ℤ) * u 3
        have hqne : (29 : ℤ) ≠ 0 := by norm_num
        have hu_mod_0 := hcinv_row 29 hqne s0 s1 s2 s3 (u 0) ((2 : ℤ) * u 0 + (20 : ℤ) * u 1 +
            (42 : ℤ) * u 2 + (46 : ℤ) * u 3) 14 19 28 12 (by dsimp only [s0, s1, s2, s3]; ring)
        have hu_mod_1 := hcinv_row 29 hqne s0 s1 s2 s3 (u 1) ((1 : ℤ) * u 0 + (7 : ℤ) * u 1 +
            (21 : ℤ) * u 2 + (21 : ℤ) * u 3) 18 0 8 21 (by dsimp only [s0, s1, s2, s3]; ring)
        have hu_mod_2 := hcinv_row 29 hqne s0 s1 s2 s3 (u 2) ((1 : ℤ) * u 0 + (5 : ℤ) * u 1 +
            (18 : ℤ) * u 2 + (22 : ℤ) * u 3) 7 20 5 4 (by dsimp only [s0, s1, s2, s3]; ring)
        have hu_mod_3 := hcinv_row 29 hqne s0 s1 s2 s3 (u 3) ((1 : ℤ) * u 0 + (6 : ℤ) * u 1 +
            (20 : ℤ) * u 2 + (25 : ℤ) * u 3) 20 7 6 16 (by dsimp only [s0, s1, s2, s3]; ring)
        rcases hdisj with hv_eq | hv_eq | hv_eq | hv_eq
        · have hvt : (v 0, v 1, v 2, v 3) = ((0 : ℤ), (0 : ℤ), (1 : ℤ), (0 : ℤ)) := by
            rw [hv_eq]; rfl
          have hpr_0 := (sieve45_stage2a_s15_b1 hArith hComb m v u hmu hgp).1 _
              (by
                  rw [hvt]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))))
          have hpr_1 := (sieve45_stage2a_s15_b1 hArith hComb m v u hmu hgp).2.2 _
              (by
                  rw [hvt]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))))
          have hpr_2 := (sieve45_stage2a_s15_b0 hArith hComb m v u hmu hgp).1 _
              (by
                  rw [hvt]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))))
          have hpr_3 := (sieve45_stage2a_s15_b0 hArith hComb m v u hmu hgp).2.1 _
              (by
                  rw [hvt]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))))
          have hres := hstep_elim 29
              (by
                  norm_num) (u 0) (u 1) (u 2) (u 3) [0] [0] [0] [0] ([] : List (ℕ × ℕ × ℕ × ℕ × List
                    ℕ)) (14, 19, 28, 12) (18, 0, 8, 21) (7, 20, 5, 4) (20, 7, 6,
                    16) (s0 % (29 : ℤ)).toNat (s1 % (29 : ℤ)).toNat (s2 % (29 : ℤ)).toNat (s3 % (29
                    : ℤ)).toNat hpr_0 hpr_1 hpr_2 hpr_3 hu_mod_0 hu_mod_1 hu_mod_2 hu_mod_3
                      (by
                          intro e he; cases he) ([(0, 0, 0, 0)] : List (ℕ × ℕ × ℕ × ℕ))
                            (by decide +kernel)
          exact ⟨v, hv_k,
              hknown_finish 29 hqne (2521412999101279483200 : ℤ) (73120976973937105012800 : ℤ)
                (by norm_num) m v u hu hres⟩
        · have hvt : (v 0, v 1, v 2, v 3) = ((0 : ℤ), (0 : ℤ), (-1 : ℤ), (0 : ℤ)) := by
            rw [hv_eq]; rfl
          have hpr_0 := (sieve45_stage2a_s15_b1 hArith hComb m v u hmu hgp).1 _
              (by
                  rw [hvt]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.mem_cons_self))))))
          have hpr_1 := (sieve45_stage2a_s15_b1 hArith hComb m v u hmu hgp).2.2 _
              (by
                  rw [hvt]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.mem_cons_self))))))
          have hpr_2 := (sieve45_stage2a_s15_b0 hArith hComb m v u hmu hgp).1 _
              (by
                  rw [hvt]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.mem_cons_self))))))
          have hpr_3 := (sieve45_stage2a_s15_b0 hArith hComb m v u hmu hgp).2.1 _
              (by
                  rw [hvt]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.mem_cons_self))))))
          have hres := hstep_elim 29
              (by
                  norm_num) (u 0) (u 1) (u 2) (u 3) [0] [0] [0] [0] ([] : List (ℕ × ℕ × ℕ × ℕ × List
                    ℕ)) (14, 19, 28, 12) (18, 0, 8, 21) (7, 20, 5, 4) (20, 7, 6,
                    16) (s0 % (29 : ℤ)).toNat (s1 % (29 : ℤ)).toNat (s2 % (29 : ℤ)).toNat (s3 % (29
                    : ℤ)).toNat hpr_0 hpr_1 hpr_2 hpr_3 hu_mod_0 hu_mod_1 hu_mod_2 hu_mod_3
                      (by
                          intro e he; cases he) ([(0, 0, 0, 0)] : List (ℕ × ℕ × ℕ × ℕ))
                            (by decide +kernel)
          exact ⟨v, hv_k,
              hknown_finish 29 hqne (2521412999101279483200 : ℤ) (73120976973937105012800 : ℤ)
                (by norm_num) m v u hu hres⟩
        · have hvt : (v 0, v 1, v 2, v 3) = ((0 : ℤ), (0 : ℤ), (0 : ℤ), (1 : ℤ)) := by
            rw [hv_eq]; rfl
          have hpr_0 := (sieve45_stage2a_s15_b1 hArith hComb m v u hmu hgp).1 _
              (by
                  rw [hvt]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.mem_cons_of_mem _ (List.mem_cons_self)))))))
          have hpr_1 := (sieve45_stage2a_s15_b1 hArith hComb m v u hmu hgp).2.2 _
              (by
                  rw [hvt]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.mem_cons_of_mem _ (List.mem_cons_self)))))))
          have hpr_2 := (sieve45_stage2a_s15_b0 hArith hComb m v u hmu hgp).1 _
              (by
                  rw [hvt]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.mem_cons_of_mem _ (List.mem_cons_self)))))))
          have hpr_3 := (sieve45_stage2a_s15_b0 hArith hComb m v u hmu hgp).2.1 _
              (by
                  rw [hvt]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.mem_cons_of_mem _ (List.mem_cons_self)))))))
          have hex_4 := (sieve45_stage2a_s15_b0 hArith hComb m v u hmu hgp).2.2 _
              (by
                  rw [hvt]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))))
          have hres := hstep_elim 29
              (by
                  norm_num) (u 0) (u 1) (u 2) (u 3) [0] [0] [0, 6] [0] ([(1, 3, 8, 18,
                    [0])] : List (ℕ × ℕ × ℕ × ℕ × List ℕ)) (14, 19, 28, 12) (18, 0, 8, 21) (7, 20,
                    5, 4) (20, 7, 6,
                    16) (s0 % (29 : ℤ)).toNat (s1 % (29 : ℤ)).toNat (s2 % (29 : ℤ)).toNat (s3 % (29
                    : ℤ)).toNat hpr_0 hpr_1 hpr_2 hpr_3 hu_mod_0 hu_mod_1 hu_mod_2 hu_mod_3
                      (by
                          intro e he; simp only [List.mem_cons, List.not_mem_nil,
                          or_false] at he; rcases he with rfl; exact hex_4) ([(0, 0, 0,
                          0)] : List (ℕ × ℕ × ℕ × ℕ)) (by decide +kernel)
          exact ⟨v, hv_k,
              hknown_finish 29 hqne (2521412999101279483200 : ℤ) (73120976973937105012800 : ℤ)
                (by norm_num) m v u hu hres⟩
        · have hvt : (v 0, v 1, v 2, v 3) = ((0 : ℤ), (0 : ℤ), (0 : ℤ), (-1 : ℤ)) := by
            rw [hv_eq]; rfl
          have hpr_0 := (sieve45_stage2a_s15_b1 hArith hComb m v u hmu hgp).1 _
              (by
                  rw [hvt]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))))))))
          have hpr_1 := (sieve45_stage2a_s15_b1 hArith hComb m v u hmu hgp).2.2 _
              (by
                  rw [hvt]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))))))))
          have hpr_2 := (sieve45_stage2a_s15_b0 hArith hComb m v u hmu hgp).1 _
              (by
                  rw [hvt]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))))))))
          have hpr_3 := (sieve45_stage2a_s15_b0 hArith hComb m v u hmu hgp).2.1 _
              (by
                  rw [hvt]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))))))))
          have hex_4 := (sieve45_stage2a_s15_b0 hArith hComb m v u hmu hgp).2.2 _
              (by
                  rw [hvt]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.mem_cons_self))))))
          have hres := hstep_elim 29
              (by
                  norm_num) (u 0) (u 1) (u 2) (u 3) [0] [0] [0, 23] [0] ([(1, 3, 8, 18,
                    [0])] : List (ℕ × ℕ × ℕ × ℕ × List ℕ)) (14, 19, 28, 12) (18, 0, 8, 21) (7, 20,
                    5, 4) (20, 7, 6,
                    16) (s0 % (29 : ℤ)).toNat (s1 % (29 : ℤ)).toNat (s2 % (29 : ℤ)).toNat (s3 % (29
                    : ℤ)).toNat hpr_0 hpr_1 hpr_2 hpr_3 hu_mod_0 hu_mod_1 hu_mod_2 hu_mod_3
                      (by
                          intro e he; simp only [List.mem_cons, List.not_mem_nil,
                          or_false] at he; rcases he with rfl; exact hex_4) ([(0, 0, 0,
                          0)] : List (ℕ × ℕ × ℕ × ℕ)) (by decide +kernel)
          exact ⟨v, hv_k,
              hknown_finish 29 hqne (2521412999101279483200 : ℤ) (73120976973937105012800 : ℤ)
                (by norm_num) m v u hu hres⟩
    have hk_c : ∀ (v : Fin 4 → ℤ) (hv_k : v ∈ knownVectors45) (u : Fin 4 →
        ℤ) (hu : ∀ i : Fin 4, m i - v i = (2521412999101279483200 : ℤ) * u i),
        (v = ![(1 : ℤ), (1 : ℤ), (1 : ℤ), (1 : ℤ)] ∨ v = ![(-1 : ℤ), (-1 : ℤ), (-1 : ℤ),
          (-1 : ℤ)] ∨ v = ![(1 : ℤ), (0 : ℤ), (2 : ℤ), (2 : ℤ)] ∨ v =
          ![(-1 : ℤ), (1 : ℤ), (1 : ℤ), (-1 : ℤ)]) → ∃ v ∈ knownVectors45, ∀ i : Fin 4,
          (73120976973937105012800 : ℤ) ∣ (m i - v i) := by
      as_aux_lemma =>
        intro v hv_k u hu hdisj
        have hmu : ∀ i : Fin 4, m i - v i = (2521412999101279483200 : ℤ) * u i := hu
        let s0 : ℤ := (0 : ℤ) * u 0 + (1 : ℤ) * u 1 + (1 : ℤ) * u 2 + (22 : ℤ) * u 3
        let s1 : ℤ := (1 : ℤ) * u 0 + (2 : ℤ) * u 1 + (16 : ℤ) * u 2 + (18 : ℤ) * u 3
        let s2 : ℤ := (1 : ℤ) * u 0 + (18 : ℤ) * u 1 + (24 : ℤ) * u 2 + (24 : ℤ) * u 3
        let s3 : ℤ := (1 : ℤ) * u 0 + (2 : ℤ) * u 1 + (19 : ℤ) * u 2 + (1 : ℤ) * u 3
        have hqne : (29 : ℤ) ≠ 0 := by norm_num
        have hu_mod_0 := hcinv_row 29 hqne s0 s1 s2 s3 (u 0) ((2 : ℤ) * u 0 + (20 : ℤ) * u 1 +
            (42 : ℤ) * u 2 + (46 : ℤ) * u 3) 14 19 28 12 (by dsimp only [s0, s1, s2, s3]; ring)
        have hu_mod_1 := hcinv_row 29 hqne s0 s1 s2 s3 (u 1) ((1 : ℤ) * u 0 + (7 : ℤ) * u 1 +
            (21 : ℤ) * u 2 + (21 : ℤ) * u 3) 18 0 8 21 (by dsimp only [s0, s1, s2, s3]; ring)
        have hu_mod_2 := hcinv_row 29 hqne s0 s1 s2 s3 (u 2) ((1 : ℤ) * u 0 + (5 : ℤ) * u 1 +
            (18 : ℤ) * u 2 + (22 : ℤ) * u 3) 7 20 5 4 (by dsimp only [s0, s1, s2, s3]; ring)
        have hu_mod_3 := hcinv_row 29 hqne s0 s1 s2 s3 (u 3) ((1 : ℤ) * u 0 + (6 : ℤ) * u 1 +
            (20 : ℤ) * u 2 + (25 : ℤ) * u 3) 20 7 6 16 (by dsimp only [s0, s1, s2, s3]; ring)
        rcases hdisj with hv_eq | hv_eq | hv_eq | hv_eq
        · have hvt : (v 0, v 1, v 2, v 3) = ((1 : ℤ), (1 : ℤ), (1 : ℤ), (1 : ℤ)) := by
            rw [hv_eq]; rfl
          have hpr_0 := (sieve45_stage2a_s15_b1 hArith hComb m v u hmu hgp).1 _
              (by
                  rw [hvt]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.mem_cons_self)))))))))
          have hpr_1 := (sieve45_stage2a_s15_b1 hArith hComb m v u hmu hgp).2.2 _
              (by
                  rw [hvt]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.mem_cons_self)))))))))
          have hpr_2 := (sieve45_stage2a_s15_b0 hArith hComb m v u hmu hgp).1 _
              (by
                  rw [hvt]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.mem_cons_self)))))))))
          have hpr_3 := (sieve45_stage2a_s15_b0 hArith hComb m v u hmu hgp).2.1 _
              (by
                  rw [hvt]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.mem_cons_self)))))))))
          have hres := hstep_elim 29
              (by
                  norm_num) (u 0) (u 1) (u 2) (u 3) [0] [0] [0] [0] ([] : List (ℕ × ℕ × ℕ × ℕ × List
                    ℕ)) (14, 19, 28, 12) (18, 0, 8, 21) (7, 20, 5, 4) (20, 7, 6,
                    16) (s0 % (29 : ℤ)).toNat (s1 % (29 : ℤ)).toNat (s2 % (29 : ℤ)).toNat (s3 % (29
                    : ℤ)).toNat hpr_0 hpr_1 hpr_2 hpr_3 hu_mod_0 hu_mod_1 hu_mod_2 hu_mod_3
                      (by
                          intro e he; cases he) ([(0, 0, 0, 0)] : List (ℕ × ℕ × ℕ × ℕ))
                            (by decide +kernel)
          exact ⟨v, hv_k,
              hknown_finish 29 hqne (2521412999101279483200 : ℤ) (73120976973937105012800 : ℤ)
                (by norm_num) m v u hu hres⟩
        · have hvt : (v 0, v 1, v 2, v 3) = ((-1 : ℤ), (-1 : ℤ), (-1 : ℤ), (-1 : ℤ)) := by
            rw [hv_eq]; rfl
          have hpr_0 := (sieve45_stage2a_s15_b1 hArith hComb m v u hmu hgp).1 _
              (by
                  rw [hvt]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.mem_cons_of_mem _ (List.mem_cons_self))))))))))
          have hpr_1 := (sieve45_stage2a_s15_b1 hArith hComb m v u hmu hgp).2.2 _
              (by
                  rw [hvt]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.mem_cons_of_mem _ (List.mem_cons_self))))))))))
          have hpr_2 := (sieve45_stage2a_s15_b1 hArith hComb m v u hmu hgp).2.1 _
              (by rw [hvt]; exact List.mem_cons_self)
          have hpr_3 := (sieve45_stage2a_s15_b0 hArith hComb m v u hmu hgp).2.1 _
              (by
                  rw [hvt]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.mem_cons_of_mem _ (List.mem_cons_self))))))))))
          have hex_4 := (sieve45_stage2a_s15_b0 hArith hComb m v u hmu hgp).2.2 _
              (by
                  rw [hvt]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.mem_cons_of_mem _ (List.mem_cons_self)))))))
          have hres := hstep_elim 29
              (by
                  norm_num) (u 0) (u 1) (u 2) (u 3) [0] [0] [0, 27] [0] ([(1, 3, 8, 18,
                    [0])] : List (ℕ × ℕ × ℕ × ℕ × List ℕ)) (14, 19, 28, 12) (18, 0, 8, 21) (7, 20,
                    5, 4) (20, 7, 6,
                    16) (s0 % (29 : ℤ)).toNat (s1 % (29 : ℤ)).toNat (s2 % (29 : ℤ)).toNat (s3 % (29
                    : ℤ)).toNat hpr_0 hpr_1 hpr_2 hpr_3 hu_mod_0 hu_mod_1 hu_mod_2 hu_mod_3
                      (by
                          intro e he; simp only [List.mem_cons, List.not_mem_nil,
                          or_false] at he; rcases he with rfl; exact hex_4) ([(0, 0, 0,
                          0)] : List (ℕ × ℕ × ℕ × ℕ)) (by decide +kernel)
          exact ⟨v, hv_k,
              hknown_finish 29 hqne (2521412999101279483200 : ℤ) (73120976973937105012800 : ℤ)
                (by norm_num) m v u hu hres⟩
        · have hvt : (v 0, v 1, v 2, v 3) = ((1 : ℤ), (0 : ℤ), (2 : ℤ), (2 : ℤ)) := by
            rw [hv_eq]; rfl
          have hpr_0 := (sieve45_stage2a_s15_b1 hArith hComb m v u hmu hgp).1 _
              (by
                  rw [hvt]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))))))))))
          have hpr_1 := (sieve45_stage2a_s15_b1 hArith hComb m v u hmu hgp).2.2 _
              (by
                  rw [hvt]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))))))))))
          have hpr_2 := (sieve45_stage2a_s15_b1 hArith hComb m v u hmu hgp).2.1 _
              (by rw [hvt]; exact List.mem_cons_of_mem _ (List.mem_cons_self))
          have hpr_3 := (sieve45_stage2a_s15_b0 hArith hComb m v u hmu hgp).2.1 _
              (by
                  rw [hvt]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))))))))))
          have hres := hstep_elim 29
              (by
                  norm_num) (u 0) (u 1) (u 2) (u 3) [0] [0] [0] [0] ([] : List (ℕ × ℕ × ℕ × ℕ × List
                    ℕ)) (14, 19, 28, 12) (18, 0, 8, 21) (7, 20, 5, 4) (20, 7, 6,
                    16) (s0 % (29 : ℤ)).toNat (s1 % (29 : ℤ)).toNat (s2 % (29 : ℤ)).toNat (s3 % (29
                    : ℤ)).toNat hpr_0 hpr_1 hpr_2 hpr_3 hu_mod_0 hu_mod_1 hu_mod_2 hu_mod_3
                      (by
                          intro e he; cases he) ([(0, 0, 0, 0)] : List (ℕ × ℕ × ℕ × ℕ))
                            (by decide +kernel)
          exact ⟨v, hv_k,
              hknown_finish 29 hqne (2521412999101279483200 : ℤ) (73120976973937105012800 : ℤ)
                (by norm_num) m v u hu hres⟩
        · have hvt : (v 0, v 1, v 2, v 3) = ((-1 : ℤ), (1 : ℤ), (1 : ℤ), (-1 : ℤ)) := by
            rw [hv_eq]; rfl
          have hpr_0 := (sieve45_stage2a_s15_b1 hArith hComb m v u hmu hgp).1 _
              (by
                  rw [hvt]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.mem_cons_self))))))))))))
          have hpr_1 := (sieve45_stage2a_s15_b1 hArith hComb m v u hmu hgp).2.2 _
              (by
                  rw [hvt]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.mem_cons_self))))))))))))
          have hpr_2 := (sieve45_stage2a_s15_b1 hArith hComb m v u hmu hgp).2.1 _
              (by
                  rw [hvt]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.mem_cons_self)))
          have hpr_3 := (sieve45_stage2a_s15_b0 hArith hComb m v u hmu hgp).2.1 _
              (by
                  rw [hvt]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.mem_cons_self))))))))))))
          have hres := hstep_elim 29
              (by
                  norm_num) (u 0) (u 1) (u 2) (u 3) [0] [0] [0] [0] ([] : List (ℕ × ℕ × ℕ × ℕ × List
                    ℕ)) (14, 19, 28, 12) (18, 0, 8, 21) (7, 20, 5, 4) (20, 7, 6,
                    16) (s0 % (29 : ℤ)).toNat (s1 % (29 : ℤ)).toNat (s2 % (29 : ℤ)).toNat (s3 % (29
                    : ℤ)).toNat hpr_0 hpr_1 hpr_2 hpr_3 hu_mod_0 hu_mod_1 hu_mod_2 hu_mod_3
                      (by
                          intro e he; cases he) ([(0, 0, 0, 0)] : List (ℕ × ℕ × ℕ × ℕ))
                            (by decide +kernel)
          exact ⟨v, hv_k,
              hknown_finish 29 hqne (2521412999101279483200 : ℤ) (73120976973937105012800 : ℤ)
                (by norm_num) m v u hu hres⟩
    have hv_cases := hv
    simp only [knownVectors45, Finset.mem_insert, Finset.mem_singleton] at hv_cases
    rcases hv_cases with h | h | h | h | h | h | h | h | h | h | h | h
    · exact hk_a v hv u hu (Or.inl h)
    · exact hk_a v hv u hu (Or.inr (Or.inl h))
    · exact hk_a v hv u hu (Or.inr (Or.inr (Or.inl h)))
    · exact hk_a v hv u hu (Or.inr (Or.inr (Or.inr h)))
    · exact hk_b v hv u hu (Or.inl h)
    · exact hk_b v hv u hu (Or.inr (Or.inl h))
    · exact hk_b v hv u hu (Or.inr (Or.inr (Or.inl h)))
    · exact hk_b v hv u hu (Or.inr (Or.inr (Or.inr h)))
    · exact hk_c v hv u hu (Or.inl h)
    · exact hk_c v hv u hu (Or.inr (Or.inl h))
    · exact hk_c v hv u hu (Or.inr (Or.inr (Or.inl h)))
    · exact hk_c v hv u hu (Or.inr (Or.inr (Or.inr h)))
  have h_after_16 : ∃ v ∈ knownVectors45, ∀ i : Fin 4, (511846838817559735089600 : ℤ) ∣ (m i -
      v i) := by
    rcases h_after_15 with ⟨v, hv, hdvd⟩
    choose u hu using hdvd
    have hmu : ∀ i : Fin 4, m i - v i = (73120976973937105012800 : ℤ) * u i := hu
    have hk_a : ∀ (v : Fin 4 → ℤ) (hv_k : v ∈ knownVectors45) (u : Fin 4 →
        ℤ) (hu : ∀ i : Fin 4, m i - v i = (73120976973937105012800 : ℤ) * u i),
        (v = ![(1 : ℤ), (0 : ℤ), (0 : ℤ), (0 : ℤ)] ∨ v = ![(-1 : ℤ), (0 : ℤ), (0 : ℤ),
          (0 : ℤ)] ∨ v = ![(0 : ℤ), (1 : ℤ), (0 : ℤ), (0 : ℤ)] ∨ v =
          ![(0 : ℤ), (-1 : ℤ), (0 : ℤ), (0 : ℤ)]) → ∃ v ∈ knownVectors45, ∀ i : Fin 4,
          (511846838817559735089600 : ℤ) ∣ (m i - v i) := by
      as_aux_lemma =>
        intro v hv_k u hu hdisj
        have hmu : ∀ i : Fin 4, m i - v i = (73120976973937105012800 : ℤ) * u i := hu
        let s0 : ℤ := (1 : ℤ) * u 0 + (2 : ℤ) * u 1 + (5 : ℤ) * u 2 + (5 : ℤ) * u 3
        let s1 : ℤ := (1 : ℤ) * u 0 + (3 : ℤ) * u 1 + (1 : ℤ) * u 2 + (4 : ℤ) * u 3
        let s2 : ℤ := (1 : ℤ) * u 0 + (5 : ℤ) * u 1 + (4 : ℤ) * u 2 + (5 : ℤ) * u 3
        let s3 : ℤ := (1 : ℤ) * u 0 + (5 : ℤ) * u 1 + (1 : ℤ) * u 2 + (0 : ℤ) * u 3
        have hqne : (7 : ℤ) ≠ 0 := by norm_num
        have hu_mod_0 := hcinv_row 7 hqne s0 s1 s2 s3 (u 0) ((2 : ℤ) * u 0 + (9 : ℤ) * u 1 +
            (5 : ℤ) * u 2 + (6 : ℤ) * u 3) 2 3 4 6 (by dsimp only [s0, s1, s2, s3]; ring)
        have hu_mod_1 := hcinv_row 7 hqne s0 s1 s2 s3 (u 1) ((2 : ℤ) * u 0 + (7 : ℤ) * u 1 +
            (6 : ℤ) * u 2 + (8 : ℤ) * u 3) 4 4 4 2 (by dsimp only [s0, s1, s2, s3]; ring)
        have hu_mod_2 := hcinv_row 7 hqne s0 s1 s2 s3 (u 2) ((3 : ℤ) * u 0 + (11 : ℤ) * u 1 +
            (8 : ℤ) * u 2 + (10 : ℤ) * u 3) 6 5 4 6 (by dsimp only [s0, s1, s2, s3]; ring)
        have hu_mod_3 := hcinv_row 7 hqne s0 s1 s2 s3 (u 3) ((2 : ℤ) * u 0 + (8 : ℤ) * u 1 +
            (4 : ℤ) * u 2 + (5 : ℤ) * u 3) 2 4 2 6 (by dsimp only [s0, s1, s2, s3]; ring)
        rcases hdisj with hv_eq | hv_eq | hv_eq | hv_eq
        · have hvt : (v 0, v 1, v 2, v 3) = ((1 : ℤ), (0 : ℤ), (0 : ℤ), (0 : ℤ)) := by
            rw [hv_eq]; rfl
          have hpr_0 := (sieve45_stage2a_s16_b0 hArith hComb m v u hmu hgp).2.1 _
              (by rw [hvt]; exact List.mem_cons_self)
          have hpr_1 := (sieve45_stage2a_s16_b0 hArith hComb m v u hmu hgp).2.2 _
              (by rw [hvt]; exact List.mem_cons_self)
          have hpr_2 := sieve45_stage2a_s16_b1 hArith hComb m v u _
              (by rw [hvt]; exact List.mem_cons_self) hmu hgp
          have hpr_3 := (sieve45_stage2a_s16_b0 hArith hComb m v u hmu hgp).1 _
              (by rw [hvt]; exact List.mem_cons_self)
          have hres := hstep_elim 7
              (by
                  norm_num) (u 0) (u 1) (u 2) (u 3) [0] [0] [0] [0] ([] : List (ℕ × ℕ × ℕ × ℕ × List
                    ℕ)) (2, 3, 4, 6) (4, 4, 4, 2) (6, 5, 4, 6) (2, 4, 2,
                    6) (s0 % (7 : ℤ)).toNat (s1 % (7 : ℤ)).toNat (s2 % (7 : ℤ)).toNat (s3 % (7 :
                    ℤ)).toNat hpr_0 hpr_1 hpr_2 hpr_3 hu_mod_0 hu_mod_1 hu_mod_2 hu_mod_3
                    (by
                        intro e he; cases he) ([(0, 0, 0, 0)] : List (ℕ × ℕ × ℕ × ℕ))
                          (by decide +kernel)
          exact ⟨v, hv_k,
              hknown_finish 7 hqne (73120976973937105012800 : ℤ) (511846838817559735089600 : ℤ)
                (by norm_num) m v u hu hres⟩
        · have hvt : (v 0, v 1, v 2, v 3) = ((-1 : ℤ), (0 : ℤ), (0 : ℤ), (0 : ℤ)) := by
            rw [hv_eq]; rfl
          have hpr_0 := (sieve45_stage2a_s16_b0 hArith hComb m v u hmu hgp).2.1 _
              (by rw [hvt]; exact List.mem_cons_of_mem _ (List.mem_cons_self))
          have hpr_1 := (sieve45_stage2a_s16_b0 hArith hComb m v u hmu hgp).2.2 _
              (by rw [hvt]; exact List.mem_cons_of_mem _ (List.mem_cons_self))
          have hpr_2 := sieve45_stage2a_s16_b1 hArith hComb m v u _
              (by rw [hvt]; exact List.mem_cons_of_mem _ (List.mem_cons_self)) hmu hgp
          have hpr_3 := (sieve45_stage2a_s16_b0 hArith hComb m v u hmu hgp).1 _
              (by rw [hvt]; exact List.mem_cons_of_mem _ (List.mem_cons_self))
          have hres := hstep_elim 7
              (by
                  norm_num) (u 0) (u 1) (u 2) (u 3) [0] [0] [0] [0] ([] : List (ℕ × ℕ × ℕ × ℕ × List
                    ℕ)) (2, 3, 4, 6) (4, 4, 4, 2) (6, 5, 4, 6) (2, 4, 2,
                    6) (s0 % (7 : ℤ)).toNat (s1 % (7 : ℤ)).toNat (s2 % (7 : ℤ)).toNat (s3 % (7 :
                    ℤ)).toNat hpr_0 hpr_1 hpr_2 hpr_3 hu_mod_0 hu_mod_1 hu_mod_2 hu_mod_3
                    (by
                        intro e he; cases he) ([(0, 0, 0, 0)] : List (ℕ × ℕ × ℕ × ℕ))
                          (by decide +kernel)
          exact ⟨v, hv_k,
              hknown_finish 7 hqne (73120976973937105012800 : ℤ) (511846838817559735089600 : ℤ)
                (by norm_num) m v u hu hres⟩
        · have hvt : (v 0, v 1, v 2, v 3) = ((0 : ℤ), (1 : ℤ), (0 : ℤ), (0 : ℤ)) := by
            rw [hv_eq]; rfl
          have hpr_0 := (sieve45_stage2a_s16_b0 hArith hComb m v u hmu hgp).2.1 _
              (by
                  rw [hvt]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.mem_cons_self)))
          have hpr_1 := (sieve45_stage2a_s16_b0 hArith hComb m v u hmu hgp).2.2 _
              (by
                  rw [hvt]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.mem_cons_self)))
          have hpr_2 := sieve45_stage2a_s16_b1 hArith hComb m v u _
              (by
                  rw [hvt]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.mem_cons_self))) hmu hgp
          have hpr_3 := (sieve45_stage2a_s16_b0 hArith hComb m v u hmu hgp).1 _
              (by
                  rw [hvt]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.mem_cons_self)))
          have hres := hstep_elim 7
              (by
                  norm_num) (u 0) (u 1) (u 2) (u 3) [0] [0] [0] [0] ([] : List (ℕ × ℕ × ℕ × ℕ × List
                    ℕ)) (2, 3, 4, 6) (4, 4, 4, 2) (6, 5, 4, 6) (2, 4, 2,
                    6) (s0 % (7 : ℤ)).toNat (s1 % (7 : ℤ)).toNat (s2 % (7 : ℤ)).toNat (s3 % (7 :
                    ℤ)).toNat hpr_0 hpr_1 hpr_2 hpr_3 hu_mod_0 hu_mod_1 hu_mod_2 hu_mod_3
                    (by
                        intro e he; cases he) ([(0, 0, 0, 0)] : List (ℕ × ℕ × ℕ × ℕ))
                          (by decide +kernel)
          exact ⟨v, hv_k,
              hknown_finish 7 hqne (73120976973937105012800 : ℤ) (511846838817559735089600 : ℤ)
                (by norm_num) m v u hu hres⟩
        · have hvt : (v 0, v 1, v 2, v 3) = ((0 : ℤ), (-1 : ℤ), (0 : ℤ), (0 : ℤ)) := by
            rw [hv_eq]; rfl
          have hpr_0 := (sieve45_stage2a_s16_b0 hArith hComb m v u hmu hgp).2.1 _
              (by
                  rw [hvt]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.mem_cons_of_mem _ (List.mem_cons_self))))
          have hpr_1 := (sieve45_stage2a_s16_b0 hArith hComb m v u hmu hgp).2.2 _
              (by
                  rw [hvt]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.mem_cons_of_mem _ (List.mem_cons_self))))
          have hpr_2 := sieve45_stage2a_s16_b1 hArith hComb m v u _
              (by
                  rw [hvt]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.mem_cons_of_mem _ (List.mem_cons_self)))) hmu hgp
          have hpr_3 := (sieve45_stage2a_s16_b0 hArith hComb m v u hmu hgp).1 _
              (by
                  rw [hvt]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.mem_cons_of_mem _ (List.mem_cons_self))))
          have hres := hstep_elim 7
              (by
                  norm_num) (u 0) (u 1) (u 2) (u 3) [0] [0] [0] [0] ([] : List (ℕ × ℕ × ℕ × ℕ × List
                    ℕ)) (2, 3, 4, 6) (4, 4, 4, 2) (6, 5, 4, 6) (2, 4, 2,
                    6) (s0 % (7 : ℤ)).toNat (s1 % (7 : ℤ)).toNat (s2 % (7 : ℤ)).toNat (s3 % (7 :
                    ℤ)).toNat hpr_0 hpr_1 hpr_2 hpr_3 hu_mod_0 hu_mod_1 hu_mod_2 hu_mod_3
                    (by
                        intro e he; cases he) ([(0, 0, 0, 0)] : List (ℕ × ℕ × ℕ × ℕ))
                          (by decide +kernel)
          exact ⟨v, hv_k,
              hknown_finish 7 hqne (73120976973937105012800 : ℤ) (511846838817559735089600 : ℤ)
                (by norm_num) m v u hu hres⟩
    have hk_b : ∀ (v : Fin 4 → ℤ) (hv_k : v ∈ knownVectors45) (u : Fin 4 →
        ℤ) (hu : ∀ i : Fin 4, m i - v i = (73120976973937105012800 : ℤ) * u i),
        (v = ![(0 : ℤ), (0 : ℤ), (1 : ℤ), (0 : ℤ)] ∨ v = ![(0 : ℤ), (0 : ℤ), (-1 : ℤ),
          (0 : ℤ)] ∨ v = ![(0 : ℤ), (0 : ℤ), (0 : ℤ), (1 : ℤ)] ∨ v =
          ![(0 : ℤ), (0 : ℤ), (0 : ℤ), (-1 : ℤ)]) → ∃ v ∈ knownVectors45, ∀ i : Fin 4,
          (511846838817559735089600 : ℤ) ∣ (m i - v i) := by
      as_aux_lemma =>
        intro v hv_k u hu hdisj
        have hmu : ∀ i : Fin 4, m i - v i = (73120976973937105012800 : ℤ) * u i := hu
        let s0 : ℤ := (1 : ℤ) * u 0 + (2 : ℤ) * u 1 + (5 : ℤ) * u 2 + (5 : ℤ) * u 3
        let s1 : ℤ := (1 : ℤ) * u 0 + (3 : ℤ) * u 1 + (1 : ℤ) * u 2 + (4 : ℤ) * u 3
        let s2 : ℤ := (1 : ℤ) * u 0 + (5 : ℤ) * u 1 + (4 : ℤ) * u 2 + (5 : ℤ) * u 3
        let s3 : ℤ := (1 : ℤ) * u 0 + (5 : ℤ) * u 1 + (1 : ℤ) * u 2 + (0 : ℤ) * u 3
        have hqne : (7 : ℤ) ≠ 0 := by norm_num
        have hu_mod_0 := hcinv_row 7 hqne s0 s1 s2 s3 (u 0) ((2 : ℤ) * u 0 + (9 : ℤ) * u 1 +
            (5 : ℤ) * u 2 + (6 : ℤ) * u 3) 2 3 4 6 (by dsimp only [s0, s1, s2, s3]; ring)
        have hu_mod_1 := hcinv_row 7 hqne s0 s1 s2 s3 (u 1) ((2 : ℤ) * u 0 + (7 : ℤ) * u 1 +
            (6 : ℤ) * u 2 + (8 : ℤ) * u 3) 4 4 4 2 (by dsimp only [s0, s1, s2, s3]; ring)
        have hu_mod_2 := hcinv_row 7 hqne s0 s1 s2 s3 (u 2) ((3 : ℤ) * u 0 + (11 : ℤ) * u 1 +
            (8 : ℤ) * u 2 + (10 : ℤ) * u 3) 6 5 4 6 (by dsimp only [s0, s1, s2, s3]; ring)
        have hu_mod_3 := hcinv_row 7 hqne s0 s1 s2 s3 (u 3) ((2 : ℤ) * u 0 + (8 : ℤ) * u 1 +
            (4 : ℤ) * u 2 + (5 : ℤ) * u 3) 2 4 2 6 (by dsimp only [s0, s1, s2, s3]; ring)
        rcases hdisj with hv_eq | hv_eq | hv_eq | hv_eq
        · have hvt : (v 0, v 1, v 2, v 3) = ((0 : ℤ), (0 : ℤ), (1 : ℤ), (0 : ℤ)) := by
            rw [hv_eq]; rfl
          have hpr_0 := (sieve45_stage2a_s16_b0 hArith hComb m v u hmu hgp).2.1 _
              (by
                  rw [hvt]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))))
          have hpr_1 := (sieve45_stage2a_s16_b0 hArith hComb m v u hmu hgp).2.2 _
              (by
                  rw [hvt]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))))
          have hpr_2 := sieve45_stage2a_s16_b1 hArith hComb m v u _
              (by
                  rw [hvt]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))))) hmu
                      hgp
          have hpr_3 := (sieve45_stage2a_s16_b0 hArith hComb m v u hmu hgp).1 _
              (by
                  rw [hvt]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))))
          have hres := hstep_elim 7
              (by
                  norm_num) (u 0) (u 1) (u 2) (u 3) [0] [0] [0] [0] ([] : List (ℕ × ℕ × ℕ × ℕ × List
                    ℕ)) (2, 3, 4, 6) (4, 4, 4, 2) (6, 5, 4, 6) (2, 4, 2,
                    6) (s0 % (7 : ℤ)).toNat (s1 % (7 : ℤ)).toNat (s2 % (7 : ℤ)).toNat (s3 % (7 :
                    ℤ)).toNat hpr_0 hpr_1 hpr_2 hpr_3 hu_mod_0 hu_mod_1 hu_mod_2 hu_mod_3
                    (by
                        intro e he; cases he) ([(0, 0, 0, 0)] : List (ℕ × ℕ × ℕ × ℕ))
                          (by decide +kernel)
          exact ⟨v, hv_k,
              hknown_finish 7 hqne (73120976973937105012800 : ℤ) (511846838817559735089600 : ℤ)
                (by norm_num) m v u hu hres⟩
        · have hvt : (v 0, v 1, v 2, v 3) = ((0 : ℤ), (0 : ℤ), (-1 : ℤ), (0 : ℤ)) := by
            rw [hv_eq]; rfl
          have hpr_0 := (sieve45_stage2a_s16_b0 hArith hComb m v u hmu hgp).2.1 _
              (by
                  rw [hvt]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.mem_cons_self))))))
          have hpr_1 := (sieve45_stage2a_s16_b0 hArith hComb m v u hmu hgp).2.2 _
              (by
                  rw [hvt]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.mem_cons_self))))))
          have hpr_2 := sieve45_stage2a_s16_b1 hArith hComb m v u _
              (by
                  rw [hvt]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.mem_cons_self)))))) hmu hgp
          have hpr_3 := (sieve45_stage2a_s16_b0 hArith hComb m v u hmu hgp).1 _
              (by
                  rw [hvt]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.mem_cons_self))))))
          have hres := hstep_elim 7
              (by
                  norm_num) (u 0) (u 1) (u 2) (u 3) [0] [0] [0] [0] ([] : List (ℕ × ℕ × ℕ × ℕ × List
                    ℕ)) (2, 3, 4, 6) (4, 4, 4, 2) (6, 5, 4, 6) (2, 4, 2,
                    6) (s0 % (7 : ℤ)).toNat (s1 % (7 : ℤ)).toNat (s2 % (7 : ℤ)).toNat (s3 % (7 :
                    ℤ)).toNat hpr_0 hpr_1 hpr_2 hpr_3 hu_mod_0 hu_mod_1 hu_mod_2 hu_mod_3
                    (by
                        intro e he; cases he) ([(0, 0, 0, 0)] : List (ℕ × ℕ × ℕ × ℕ))
                          (by decide +kernel)
          exact ⟨v, hv_k,
              hknown_finish 7 hqne (73120976973937105012800 : ℤ) (511846838817559735089600 : ℤ)
                (by norm_num) m v u hu hres⟩
        · have hvt : (v 0, v 1, v 2, v 3) = ((0 : ℤ), (0 : ℤ), (0 : ℤ), (1 : ℤ)) := by
            rw [hv_eq]; rfl
          have hpr_0 := (sieve45_stage2a_s16_b0 hArith hComb m v u hmu hgp).2.1 _
              (by
                  rw [hvt]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.mem_cons_of_mem _ (List.mem_cons_self)))))))
          have hpr_1 := (sieve45_stage2a_s16_b0 hArith hComb m v u hmu hgp).2.2 _
              (by
                  rw [hvt]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.mem_cons_of_mem _ (List.mem_cons_self)))))))
          have hpr_2 := sieve45_stage2a_s16_b1 hArith hComb m v u _
              (by
                  rw [hvt]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.mem_cons_of_mem _ (List.mem_cons_self))))))) hmu hgp
          have hpr_3 := (sieve45_stage2a_s16_b0 hArith hComb m v u hmu hgp).1 _
              (by
                  rw [hvt]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.mem_cons_of_mem _ (List.mem_cons_self)))))))
          have hres := hstep_elim 7
              (by
                  norm_num) (u 0) (u 1) (u 2) (u 3) [0] [0] [0] [0] ([] : List (ℕ × ℕ × ℕ × ℕ × List
                    ℕ)) (2, 3, 4, 6) (4, 4, 4, 2) (6, 5, 4, 6) (2, 4, 2,
                    6) (s0 % (7 : ℤ)).toNat (s1 % (7 : ℤ)).toNat (s2 % (7 : ℤ)).toNat (s3 % (7 :
                    ℤ)).toNat hpr_0 hpr_1 hpr_2 hpr_3 hu_mod_0 hu_mod_1 hu_mod_2 hu_mod_3
                    (by
                        intro e he; cases he) ([(0, 0, 0, 0)] : List (ℕ × ℕ × ℕ × ℕ))
                          (by decide +kernel)
          exact ⟨v, hv_k,
              hknown_finish 7 hqne (73120976973937105012800 : ℤ) (511846838817559735089600 : ℤ)
                (by norm_num) m v u hu hres⟩
        · have hvt : (v 0, v 1, v 2, v 3) = ((0 : ℤ), (0 : ℤ), (0 : ℤ), (-1 : ℤ)) := by
            rw [hv_eq]; rfl
          have hpr_0 := (sieve45_stage2a_s16_b0 hArith hComb m v u hmu hgp).2.1 _
              (by
                  rw [hvt]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))))))))
          have hpr_1 := (sieve45_stage2a_s16_b0 hArith hComb m v u hmu hgp).2.2 _
              (by
                  rw [hvt]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))))))))
          have hpr_2 := sieve45_stage2a_s16_b1 hArith hComb m v u _
              (by
                  rw [hvt]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))))))))
                      hmu hgp
          have hpr_3 := (sieve45_stage2a_s16_b0 hArith hComb m v u hmu hgp).1 _
              (by
                  rw [hvt]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))))))))
          have hres := hstep_elim 7
              (by
                  norm_num) (u 0) (u 1) (u 2) (u 3) [0] [0] [0] [0] ([] : List (ℕ × ℕ × ℕ × ℕ × List
                    ℕ)) (2, 3, 4, 6) (4, 4, 4, 2) (6, 5, 4, 6) (2, 4, 2,
                    6) (s0 % (7 : ℤ)).toNat (s1 % (7 : ℤ)).toNat (s2 % (7 : ℤ)).toNat (s3 % (7 :
                    ℤ)).toNat hpr_0 hpr_1 hpr_2 hpr_3 hu_mod_0 hu_mod_1 hu_mod_2 hu_mod_3
                    (by
                        intro e he; cases he) ([(0, 0, 0, 0)] : List (ℕ × ℕ × ℕ × ℕ))
                          (by decide +kernel)
          exact ⟨v, hv_k,
              hknown_finish 7 hqne (73120976973937105012800 : ℤ) (511846838817559735089600 : ℤ)
                (by norm_num) m v u hu hres⟩
    have hk_c : ∀ (v : Fin 4 → ℤ) (hv_k : v ∈ knownVectors45) (u : Fin 4 →
        ℤ) (hu : ∀ i : Fin 4, m i - v i = (73120976973937105012800 : ℤ) * u i),
        (v = ![(1 : ℤ), (1 : ℤ), (1 : ℤ), (1 : ℤ)] ∨ v = ![(-1 : ℤ), (-1 : ℤ), (-1 : ℤ),
          (-1 : ℤ)] ∨ v = ![(1 : ℤ), (0 : ℤ), (2 : ℤ), (2 : ℤ)] ∨ v =
          ![(-1 : ℤ), (1 : ℤ), (1 : ℤ), (-1 : ℤ)]) → ∃ v ∈ knownVectors45, ∀ i : Fin 4,
          (511846838817559735089600 : ℤ) ∣ (m i - v i) := by
      as_aux_lemma =>
        intro v hv_k u hu hdisj
        have hmu : ∀ i : Fin 4, m i - v i = (73120976973937105012800 : ℤ) * u i := hu
        let s0 : ℤ := (1 : ℤ) * u 0 + (2 : ℤ) * u 1 + (5 : ℤ) * u 2 + (5 : ℤ) * u 3
        let s1 : ℤ := (1 : ℤ) * u 0 + (3 : ℤ) * u 1 + (1 : ℤ) * u 2 + (4 : ℤ) * u 3
        let s2 : ℤ := (1 : ℤ) * u 0 + (5 : ℤ) * u 1 + (4 : ℤ) * u 2 + (5 : ℤ) * u 3
        let s3 : ℤ := (1 : ℤ) * u 0 + (5 : ℤ) * u 1 + (1 : ℤ) * u 2 + (0 : ℤ) * u 3
        have hqne : (7 : ℤ) ≠ 0 := by norm_num
        have hu_mod_0 := hcinv_row 7 hqne s0 s1 s2 s3 (u 0) ((2 : ℤ) * u 0 + (9 : ℤ) * u 1 +
            (5 : ℤ) * u 2 + (6 : ℤ) * u 3) 2 3 4 6 (by dsimp only [s0, s1, s2, s3]; ring)
        have hu_mod_1 := hcinv_row 7 hqne s0 s1 s2 s3 (u 1) ((2 : ℤ) * u 0 + (7 : ℤ) * u 1 +
            (6 : ℤ) * u 2 + (8 : ℤ) * u 3) 4 4 4 2 (by dsimp only [s0, s1, s2, s3]; ring)
        have hu_mod_2 := hcinv_row 7 hqne s0 s1 s2 s3 (u 2) ((3 : ℤ) * u 0 + (11 : ℤ) * u 1 +
            (8 : ℤ) * u 2 + (10 : ℤ) * u 3) 6 5 4 6 (by dsimp only [s0, s1, s2, s3]; ring)
        have hu_mod_3 := hcinv_row 7 hqne s0 s1 s2 s3 (u 3) ((2 : ℤ) * u 0 + (8 : ℤ) * u 1 +
            (4 : ℤ) * u 2 + (5 : ℤ) * u 3) 2 4 2 6 (by dsimp only [s0, s1, s2, s3]; ring)
        rcases hdisj with hv_eq | hv_eq | hv_eq | hv_eq
        · have hvt : (v 0, v 1, v 2, v 3) = ((1 : ℤ), (1 : ℤ), (1 : ℤ), (1 : ℤ)) := by
            rw [hv_eq]; rfl
          have hpr_0 := (sieve45_stage2a_s16_b0 hArith hComb m v u hmu hgp).2.1 _
              (by
                  rw [hvt]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.mem_cons_self)))))))))
          have hpr_1 := (sieve45_stage2a_s16_b0 hArith hComb m v u hmu hgp).2.2 _
              (by
                  rw [hvt]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.mem_cons_self)))))))))
          have hpr_2 := sieve45_stage2a_s16_b1 hArith hComb m v u _
              (by
                  rw [hvt]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.mem_cons_self))))))))) hmu hgp
          have hpr_3 := (sieve45_stage2a_s16_b0 hArith hComb m v u hmu hgp).1 _
              (by
                  rw [hvt]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.mem_cons_self)))))))))
          have hres := hstep_elim 7
              (by
                  norm_num) (u 0) (u 1) (u 2) (u 3) [0] [0] [0] [0] ([] : List (ℕ × ℕ × ℕ × ℕ × List
                    ℕ)) (2, 3, 4, 6) (4, 4, 4, 2) (6, 5, 4, 6) (2, 4, 2,
                    6) (s0 % (7 : ℤ)).toNat (s1 % (7 : ℤ)).toNat (s2 % (7 : ℤ)).toNat (s3 % (7 :
                    ℤ)).toNat hpr_0 hpr_1 hpr_2 hpr_3 hu_mod_0 hu_mod_1 hu_mod_2 hu_mod_3
                    (by
                        intro e he; cases he) ([(0, 0, 0, 0)] : List (ℕ × ℕ × ℕ × ℕ))
                          (by decide +kernel)
          exact ⟨v, hv_k,
              hknown_finish 7 hqne (73120976973937105012800 : ℤ) (511846838817559735089600 : ℤ)
                (by norm_num) m v u hu hres⟩
        · have hvt : (v 0, v 1, v 2, v 3) = ((-1 : ℤ), (-1 : ℤ), (-1 : ℤ), (-1 : ℤ)) := by
            rw [hv_eq]; rfl
          have hpr_0 := (sieve45_stage2a_s16_b0 hArith hComb m v u hmu hgp).2.1 _
              (by
                  rw [hvt]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.mem_cons_of_mem _ (List.mem_cons_self))))))))))
          have hpr_1 := (sieve45_stage2a_s16_b0 hArith hComb m v u hmu hgp).2.2 _
              (by
                  rw [hvt]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.mem_cons_of_mem _ (List.mem_cons_self))))))))))
          have hpr_2 := sieve45_stage2a_s16_b1 hArith hComb m v u _
              (by
                  rw [hvt]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.mem_cons_of_mem _ (List.mem_cons_self)))))))))) hmu hgp
          have hpr_3 := (sieve45_stage2a_s16_b0 hArith hComb m v u hmu hgp).1 _
              (by
                  rw [hvt]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.mem_cons_of_mem _ (List.mem_cons_self))))))))))
          have hres := hstep_elim 7
              (by
                  norm_num) (u 0) (u 1) (u 2) (u 3) [0] [0] [0] [0] ([] : List (ℕ × ℕ × ℕ × ℕ × List
                    ℕ)) (2, 3, 4, 6) (4, 4, 4, 2) (6, 5, 4, 6) (2, 4, 2,
                    6) (s0 % (7 : ℤ)).toNat (s1 % (7 : ℤ)).toNat (s2 % (7 : ℤ)).toNat (s3 % (7 :
                    ℤ)).toNat hpr_0 hpr_1 hpr_2 hpr_3 hu_mod_0 hu_mod_1 hu_mod_2 hu_mod_3
                    (by
                        intro e he; cases he) ([(0, 0, 0, 0)] : List (ℕ × ℕ × ℕ × ℕ))
                          (by decide +kernel)
          exact ⟨v, hv_k,
              hknown_finish 7 hqne (73120976973937105012800 : ℤ) (511846838817559735089600 : ℤ)
                (by norm_num) m v u hu hres⟩
        · have hvt : (v 0, v 1, v 2, v 3) = ((1 : ℤ), (0 : ℤ), (2 : ℤ), (2 : ℤ)) := by
            rw [hv_eq]; rfl
          have hpr_0 := (sieve45_stage2a_s16_b0 hArith hComb m v u hmu hgp).2.1 _
              (by
                  rw [hvt]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))))))))))
          have hpr_1 := (sieve45_stage2a_s16_b0 hArith hComb m v u hmu hgp).2.2 _
              (by
                  rw [hvt]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))))))))))
          have hpr_2 := sieve45_stage2a_s16_b1 hArith hComb m v u _
              (by
                  rw [hvt]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))))))))))
                      hmu hgp
          have hpr_3 := (sieve45_stage2a_s16_b0 hArith hComb m v u hmu hgp).1 _
              (by
                  rw [hvt]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))))))))))
          have hres := hstep_elim 7
              (by
                  norm_num) (u 0) (u 1) (u 2) (u 3) [0] [0] [0] [0] ([] : List (ℕ × ℕ × ℕ × ℕ × List
                    ℕ)) (2, 3, 4, 6) (4, 4, 4, 2) (6, 5, 4, 6) (2, 4, 2,
                    6) (s0 % (7 : ℤ)).toNat (s1 % (7 : ℤ)).toNat (s2 % (7 : ℤ)).toNat (s3 % (7 :
                    ℤ)).toNat hpr_0 hpr_1 hpr_2 hpr_3 hu_mod_0 hu_mod_1 hu_mod_2 hu_mod_3
                    (by
                        intro e he; cases he) ([(0, 0, 0, 0)] : List (ℕ × ℕ × ℕ × ℕ))
                          (by decide +kernel)
          exact ⟨v, hv_k,
              hknown_finish 7 hqne (73120976973937105012800 : ℤ) (511846838817559735089600 : ℤ)
                (by norm_num) m v u hu hres⟩
        · have hvt : (v 0, v 1, v 2, v 3) = ((-1 : ℤ), (1 : ℤ), (1 : ℤ), (-1 : ℤ)) := by
            rw [hv_eq]; rfl
          have hpr_0 := (sieve45_stage2a_s16_b0 hArith hComb m v u hmu hgp).2.1 _
              (by
                  rw [hvt]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.mem_cons_self))))))))))))
          have hpr_1 := (sieve45_stage2a_s16_b0 hArith hComb m v u hmu hgp).2.2 _
              (by
                  rw [hvt]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.mem_cons_self))))))))))))
          have hpr_2 := sieve45_stage2a_s16_b1 hArith hComb m v u _
              (by
                  rw [hvt]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.mem_cons_self)))))))))))) hmu hgp
          have hpr_3 := (sieve45_stage2a_s16_b0 hArith hComb m v u hmu hgp).1 _
              (by
                  rw [hvt]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.mem_cons_self))))))))))))
          have hres := hstep_elim 7
              (by
                  norm_num) (u 0) (u 1) (u 2) (u 3) [0] [0] [0] [0] ([] : List (ℕ × ℕ × ℕ × ℕ × List
                    ℕ)) (2, 3, 4, 6) (4, 4, 4, 2) (6, 5, 4, 6) (2, 4, 2,
                    6) (s0 % (7 : ℤ)).toNat (s1 % (7 : ℤ)).toNat (s2 % (7 : ℤ)).toNat (s3 % (7 :
                    ℤ)).toNat hpr_0 hpr_1 hpr_2 hpr_3 hu_mod_0 hu_mod_1 hu_mod_2 hu_mod_3
                    (by
                        intro e he; cases he) ([(0, 0, 0, 0)] : List (ℕ × ℕ × ℕ × ℕ))
                          (by decide +kernel)
          exact ⟨v, hv_k,
              hknown_finish 7 hqne (73120976973937105012800 : ℤ) (511846838817559735089600 : ℤ)
                (by norm_num) m v u hu hres⟩
    have hv_cases := hv
    simp only [knownVectors45, Finset.mem_insert, Finset.mem_singleton] at hv_cases
    rcases hv_cases with h | h | h | h | h | h | h | h | h | h | h | h
    · exact hk_a v hv u hu (Or.inl h)
    · exact hk_a v hv u hu (Or.inr (Or.inl h))
    · exact hk_a v hv u hu (Or.inr (Or.inr (Or.inl h)))
    · exact hk_a v hv u hu (Or.inr (Or.inr (Or.inr h)))
    · exact hk_b v hv u hu (Or.inl h)
    · exact hk_b v hv u hu (Or.inr (Or.inl h))
    · exact hk_b v hv u hu (Or.inr (Or.inr (Or.inl h)))
    · exact hk_b v hv u hu (Or.inr (Or.inr (Or.inr h)))
    · exact hk_c v hv u hu (Or.inl h)
    · exact hk_c v hv u hu (Or.inr (Or.inl h))
    · exact hk_c v hv u hu (Or.inr (Or.inr (Or.inl h)))
    · exact hk_c v hv u hu (Or.inr (Or.inr (Or.inr h)))
  exact h_after_16

end SingmastersConjecture
