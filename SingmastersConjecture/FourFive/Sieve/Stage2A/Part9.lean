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
public import SingmastersConjecture.FourFive.Sieve.Stage2A.S17B0
public import SingmastersConjecture.FourFive.Sieve.Stage2A.S17B1
public import SingmastersConjecture.FourFive.Sieve.Stage2A.S17B2
public import SingmastersConjecture.FourFive.Sieve.Stage2A.S17M1C0
public import SingmastersConjecture.FourFive.Sieve.Stage2A.S17M1C1
public import SingmastersConjecture.FourFive.Sieve.Stage2A.S17M1C2
public import SingmastersConjecture.FourFive.Sieve.Stage2A.S17M1C3
public import SingmastersConjecture.FourFive.Sieve.Stage2A.S17M1C4
public import SingmastersConjecture.FourFive.Sieve.Stage2A.S17M1C5
public import SingmastersConjecture.FourFive.Sieve.Stage2A.S17M1C6
public import SingmastersConjecture.FourFive.Sieve.Stage2A.S17M1C7
public import SingmastersConjecture.FourFive.Sieve.Stage2A.S17M1C8
public import SingmastersConjecture.FourFive.Sieve.Stage2A.S17M1C9
public import SingmastersConjecture.FourFive.Sieve.Stage2A.S17M1C10
public import SingmastersConjecture.FourFive.Sieve.Stage2A.S17M1C11
public import SingmastersConjecture.FourFive.Sieve.Stage2A.S17M1C12
public import SingmastersConjecture.FourFive.Sieve.Stage2A.S17M1C13
public import SingmastersConjecture.FourFive.Sieve.Stage2A.S17M1C14
public import SingmastersConjecture.FourFive.Sieve.Stage2A.S17M1C15
public import SingmastersConjecture.FourFive.Sieve.Stage2A.S17M1C16
public import SingmastersConjecture.FourFive.Sieve.Stage2A.S17M1C17
public import SingmastersConjecture.FourFive.Sieve.Stage2A.S17M1C18
public import SingmastersConjecture.FourFive.Sieve.Stage2A.S17M1C19
public import SingmastersConjecture.FourFive.Sieve.Stage2A.S17M1C20
public import SingmastersConjecture.FourFive.Sieve.Stage2A.S17M1C21
public import SingmastersConjecture.FourFive.Sieve.Stage2A.S17M1C22
public import SingmastersConjecture.FourFive.Sieve.Stage2A.S17M1C23
public import SingmastersConjecture.FourFive.Sieve.Stage2A.S17M1C24
public import SingmastersConjecture.FourFive.Sieve.Stage2A.S17M1C25
public import SingmastersConjecture.FourFive.Sieve.Stage2A.S17M1C26
public import SingmastersConjecture.FourFive.Sieve.Stage2A.S17M1C27
public import SingmastersConjecture.FourFive.Sieve.Stage2A.S17M1C28
public import SingmastersConjecture.FourFive.Sieve.Stage2A.S17M1C29
public import SingmastersConjecture.FourFive.Sieve.Stage2A.S17M1C30
public import SingmastersConjecture.FourFive.Sieve.Stage2A.S17M1C31
public import SingmastersConjecture.FourFive.Sieve.Stage2A.S17M1C32
public import SingmastersConjecture.FourFive.Sieve.Stage2A.S17M1C33
public import SingmastersConjecture.FourFive.Sieve.Stage2A.S17M1C34
public import SingmastersConjecture.FourFive.Sieve.Stage2A.S17M1C35
public import SingmastersConjecture.FourFive.Sieve.Stage2A.S17M1C36
public import SingmastersConjecture.FourFive.Sieve.Stage2A.S17M1C37
public import SingmastersConjecture.FourFive.Sieve.Stage2A.S17M1C38
public import SingmastersConjecture.FourFive.Sieve.Stage2A.S17M1C39
public import SingmastersConjecture.FourFive.Sieve.Stage2A.S17M1C40
public import SingmastersConjecture.FourFive.Sieve.Stage2A.S17M1C41
public import SingmastersConjecture.FourFive.Sieve.Stage2A.S17M1C42
public import SingmastersConjecture.FourFive.Sieve.Stage2A.S17M1C43
public import SingmastersConjecture.FourFive.Sieve.Stage2A.S17M1C44
public import SingmastersConjecture.FourFive.Sieve.Stage2A.S17M1C45
public import SingmastersConjecture.FourFive.Sieve.Stage2A.S17M1C46
public import SingmastersConjecture.FourFive.Sieve.Stage2A.S17M1C47
public import SingmastersConjecture.FourFive.Sieve.Stage2A.S17M1C48
public import SingmastersConjecture.FourFive.Sieve.Stage2A.S17M1C49
public import SingmastersConjecture.FourFive.Sieve.Stage2A.S17M1C50
public import SingmastersConjecture.FourFive.Sieve.Stage2A.S17M1C51
public import SingmastersConjecture.FourFive.Sieve.Stage2A.S17M1C52
public import SingmastersConjecture.FourFive.Sieve.Stage2A.S17M1C53
public import SingmastersConjecture.FourFive.Sieve.Stage2A.S17M1C54
public import SingmastersConjecture.FourFive.Sieve.Stage2A.S17M1C55
public import SingmastersConjecture.FourFive.Sieve.Stage2A.S17M1C56
public import SingmastersConjecture.FourFive.Sieve.Stage2A.S17M1C57
public import SingmastersConjecture.FourFive.Sieve.Stage2A.S17M1C58

/-!
# Mordell–Weil Sieve Stage 2A Part9 (Pillar 6)

Proves `sieve45_stage2a_part_9` (ported from the LEMMA proof graph).
-/

@[expose] public section

namespace SingmastersConjecture

set_option maxHeartbeats 4000000 in
-- Ported certificate proof from LEMMA graph requires >200k heartbeats
/-- Stage 2A scalar-cascade certificate (`Part9`). -/
theorem sieve45_stage2a_part_9 (hArith : Sieve45AllArithSound) (hComb : Sieve45CombSound)
    (m : Fin 4 → ℤ)
    (hin : ∃ v ∈ knownVectors45, ∀ i : Fin 4, (511846838817559735089600 : ℤ) ∣ (m i - v i))
    (hgp : Sieve45ValidAtGoodPrimes m) :
    ∃ v ∈ knownVectors45, ∀ i : Fin 4, (6654008904628276556164800 : ℤ) ∣ (m i - v i) :=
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
  have h_after_17 : ∃ v ∈ knownVectors45, ∀ i : Fin 4, (6654008904628276556164800 : ℤ) ∣ (m i -
      v i) := by
    rcases hin with ⟨v, hv, hdvd⟩
    choose u hu using hdvd
    have hmu : ∀ i : Fin 4, m i - v i = (511846838817559735089600 : ℤ) * u i := hu
    have hm1_4 : ∀ (v u : Fin 4 → ℤ), (∀ i : Fin 4, m i - v i = (511846838817559735089600 : ℤ) *
        u i) →
        ∀ a : List ℕ, ((v 0, v 1, v 2, v 3), a) ∈ ([(((0 : ℤ), (0 : ℤ), (1 : ℤ), (0 : ℤ)), [0,
          12]), (((0 : ℤ), (0 : ℤ), (-1 : ℤ), (0 : ℤ)), [0, 9]), (((0 : ℤ), (0 : ℤ), (0 : ℤ),
          (1 : ℤ)), [0, 7, 9]), (((0 : ℤ), (0 : ℤ), (0 : ℤ), (-1 : ℤ)), [0, 4, 8]), (((1 : ℤ),
          (1 : ℤ), (1 : ℤ), (1 : ℤ)), [0, 5, 12]), (((-1 : ℤ), (-1 : ℤ), (-1 : ℤ), (-1 : ℤ)), [0,
          3, 8]), (((1 : ℤ), (0 : ℤ), (2 : ℤ), (2 : ℤ)), [0,
          7])] : List ((ℤ × ℤ × ℤ × ℤ) × List ℕ)) →
        a.any (Nat.beq (((1 : ℤ) * u 0 + (5 : ℤ) * u 1 + (6 : ℤ) * u 2 +
          (6 : ℤ) * u 3) % (13 : ℤ)).toNat) = true := by
      intro v u hmu a hva_m1
      have hp_m1 : Sieve45GoodPrime 3767 := ⟨by
          norm_num, by decide, by decide, by decide, by decide⟩
      have h5_m1 : (5 : ZMod 3767) ≠ 0 := by decide
      have h2_m1 : (2 : ZMod 3767) ≠ 0 := by decide
      have : Fact (Nat.Prime 3767) := ⟨hp_m1.1⟩
      have : Fact ((5 : ZMod 3767) ≠ 0) := ⟨h5_m1⟩
      rcases hgp 3767 hp_m1 h2_m1 with ⟨xm, ym, Wm, hym, hsm, hptm, hWm⟩
      have hxm := xm.val_lt
      by_cases hlt_0 : xm.val < 64
      · exact sieve45_stage2a_s17_m1_c0 hArith hComb m v u a hva_m1 hmu hp_m1 h2_m1 xm ym Wm hym hsm
          hptm hWm (by omega) hlt_0
      by_cases hlt_1 : xm.val < 128
      · exact sieve45_stage2a_s17_m1_c1 hArith hComb m v u a hva_m1 hmu hp_m1 h2_m1 xm ym Wm hym hsm
          hptm hWm (by omega) hlt_1
      by_cases hlt_2 : xm.val < 192
      · exact sieve45_stage2a_s17_m1_c2 hArith hComb m v u a hva_m1 hmu hp_m1 h2_m1 xm ym Wm hym hsm
          hptm hWm (by omega) hlt_2
      by_cases hlt_3 : xm.val < 256
      · exact sieve45_stage2a_s17_m1_c3 hArith hComb m v u a hva_m1 hmu hp_m1 h2_m1 xm ym Wm hym hsm
          hptm hWm (by omega) hlt_3
      by_cases hlt_4 : xm.val < 320
      · exact sieve45_stage2a_s17_m1_c4 hArith hComb m v u a hva_m1 hmu hp_m1 h2_m1 xm ym Wm hym hsm
          hptm hWm (by omega) hlt_4
      by_cases hlt_5 : xm.val < 384
      · exact sieve45_stage2a_s17_m1_c5 hArith hComb m v u a hva_m1 hmu hp_m1 h2_m1 xm ym Wm hym hsm
          hptm hWm (by omega) hlt_5
      by_cases hlt_6 : xm.val < 448
      · exact sieve45_stage2a_s17_m1_c6 hArith hComb m v u a hva_m1 hmu hp_m1 h2_m1 xm ym Wm hym hsm
          hptm hWm (by omega) hlt_6
      by_cases hlt_7 : xm.val < 512
      · exact sieve45_stage2a_s17_m1_c7 hArith hComb m v u a hva_m1 hmu hp_m1 h2_m1 xm ym Wm hym hsm
          hptm hWm (by omega) hlt_7
      by_cases hlt_8 : xm.val < 576
      · exact sieve45_stage2a_s17_m1_c8 hArith hComb m v u a hva_m1 hmu hp_m1 h2_m1 xm ym Wm hym hsm
          hptm hWm (by omega) hlt_8
      by_cases hlt_9 : xm.val < 640
      · exact sieve45_stage2a_s17_m1_c9 hArith hComb m v u a hva_m1 hmu hp_m1 h2_m1 xm ym Wm hym hsm
          hptm hWm (by omega) hlt_9
      by_cases hlt_10 : xm.val < 704
      · exact sieve45_stage2a_s17_m1_c10 hArith hComb m v u a hva_m1 hmu hp_m1 h2_m1 xm ym Wm hym
          hsm hptm hWm (by omega) hlt_10
      by_cases hlt_11 : xm.val < 768
      · exact sieve45_stage2a_s17_m1_c11 hArith hComb m v u a hva_m1 hmu hp_m1 h2_m1 xm ym Wm hym
          hsm hptm hWm (by omega) hlt_11
      by_cases hlt_12 : xm.val < 832
      · exact sieve45_stage2a_s17_m1_c12 hArith hComb m v u a hva_m1 hmu hp_m1 h2_m1 xm ym Wm hym
          hsm hptm hWm (by omega) hlt_12
      by_cases hlt_13 : xm.val < 896
      · exact sieve45_stage2a_s17_m1_c13 hArith hComb m v u a hva_m1 hmu hp_m1 h2_m1 xm ym Wm hym
          hsm hptm hWm (by omega) hlt_13
      by_cases hlt_14 : xm.val < 960
      · exact sieve45_stage2a_s17_m1_c14 hArith hComb m v u a hva_m1 hmu hp_m1 h2_m1 xm ym Wm hym
          hsm hptm hWm (by omega) hlt_14
      by_cases hlt_15 : xm.val < 1024
      · exact sieve45_stage2a_s17_m1_c15 hArith hComb m v u a hva_m1 hmu hp_m1 h2_m1 xm ym Wm hym
          hsm hptm hWm (by omega) hlt_15
      by_cases hlt_16 : xm.val < 1088
      · exact sieve45_stage2a_s17_m1_c16 hArith hComb m v u a hva_m1 hmu hp_m1 h2_m1 xm ym Wm hym
          hsm hptm hWm (by omega) hlt_16
      by_cases hlt_17 : xm.val < 1152
      · exact sieve45_stage2a_s17_m1_c17 hArith hComb m v u a hva_m1 hmu hp_m1 h2_m1 xm ym Wm hym
          hsm hptm hWm (by omega) hlt_17
      by_cases hlt_18 : xm.val < 1216
      · exact sieve45_stage2a_s17_m1_c18 hArith hComb m v u a hva_m1 hmu hp_m1 h2_m1 xm ym Wm hym
          hsm hptm hWm (by omega) hlt_18
      by_cases hlt_19 : xm.val < 1280
      · exact sieve45_stage2a_s17_m1_c19 hArith hComb m v u a hva_m1 hmu hp_m1 h2_m1 xm ym Wm hym
          hsm hptm hWm (by omega) hlt_19
      by_cases hlt_20 : xm.val < 1344
      · exact sieve45_stage2a_s17_m1_c20 hArith hComb m v u a hva_m1 hmu hp_m1 h2_m1 xm ym Wm hym
          hsm hptm hWm (by omega) hlt_20
      by_cases hlt_21 : xm.val < 1408
      · exact sieve45_stage2a_s17_m1_c21 hArith hComb m v u a hva_m1 hmu hp_m1 h2_m1 xm ym Wm hym
          hsm hptm hWm (by omega) hlt_21
      by_cases hlt_22 : xm.val < 1472
      · exact sieve45_stage2a_s17_m1_c22 hArith hComb m v u a hva_m1 hmu hp_m1 h2_m1 xm ym Wm hym
          hsm hptm hWm (by omega) hlt_22
      by_cases hlt_23 : xm.val < 1536
      · exact sieve45_stage2a_s17_m1_c23 hArith hComb m v u a hva_m1 hmu hp_m1 h2_m1 xm ym Wm hym
          hsm hptm hWm (by omega) hlt_23
      by_cases hlt_24 : xm.val < 1600
      · exact sieve45_stage2a_s17_m1_c24 hArith hComb m v u a hva_m1 hmu hp_m1 h2_m1 xm ym Wm hym
          hsm hptm hWm (by omega) hlt_24
      by_cases hlt_25 : xm.val < 1664
      · exact sieve45_stage2a_s17_m1_c25 hArith hComb m v u a hva_m1 hmu hp_m1 h2_m1 xm ym Wm hym
          hsm hptm hWm (by omega) hlt_25
      by_cases hlt_26 : xm.val < 1728
      · exact sieve45_stage2a_s17_m1_c26 hArith hComb m v u a hva_m1 hmu hp_m1 h2_m1 xm ym Wm hym
          hsm hptm hWm (by omega) hlt_26
      by_cases hlt_27 : xm.val < 1792
      · exact sieve45_stage2a_s17_m1_c27 hArith hComb m v u a hva_m1 hmu hp_m1 h2_m1 xm ym Wm hym
          hsm hptm hWm (by omega) hlt_27
      by_cases hlt_28 : xm.val < 1856
      · exact sieve45_stage2a_s17_m1_c28 hArith hComb m v u a hva_m1 hmu hp_m1 h2_m1 xm ym Wm hym
          hsm hptm hWm (by omega) hlt_28
      by_cases hlt_29 : xm.val < 1920
      · exact sieve45_stage2a_s17_m1_c29 hArith hComb m v u a hva_m1 hmu hp_m1 h2_m1 xm ym Wm hym
          hsm hptm hWm (by omega) hlt_29
      by_cases hlt_30 : xm.val < 1984
      · exact sieve45_stage2a_s17_m1_c30 hArith hComb m v u a hva_m1 hmu hp_m1 h2_m1 xm ym Wm hym
          hsm hptm hWm (by omega) hlt_30
      by_cases hlt_31 : xm.val < 2048
      · exact sieve45_stage2a_s17_m1_c31 hArith hComb m v u a hva_m1 hmu hp_m1 h2_m1 xm ym Wm hym
          hsm hptm hWm (by omega) hlt_31
      by_cases hlt_32 : xm.val < 2112
      · exact sieve45_stage2a_s17_m1_c32 hArith hComb m v u a hva_m1 hmu hp_m1 h2_m1 xm ym Wm hym
          hsm hptm hWm (by omega) hlt_32
      by_cases hlt_33 : xm.val < 2176
      · exact sieve45_stage2a_s17_m1_c33 hArith hComb m v u a hva_m1 hmu hp_m1 h2_m1 xm ym Wm hym
          hsm hptm hWm (by omega) hlt_33
      by_cases hlt_34 : xm.val < 2240
      · exact sieve45_stage2a_s17_m1_c34 hArith hComb m v u a hva_m1 hmu hp_m1 h2_m1 xm ym Wm hym
          hsm hptm hWm (by omega) hlt_34
      by_cases hlt_35 : xm.val < 2304
      · exact sieve45_stage2a_s17_m1_c35 hArith hComb m v u a hva_m1 hmu hp_m1 h2_m1 xm ym Wm hym
          hsm hptm hWm (by omega) hlt_35
      by_cases hlt_36 : xm.val < 2368
      · exact sieve45_stage2a_s17_m1_c36 hArith hComb m v u a hva_m1 hmu hp_m1 h2_m1 xm ym Wm hym
          hsm hptm hWm (by omega) hlt_36
      by_cases hlt_37 : xm.val < 2432
      · exact sieve45_stage2a_s17_m1_c37 hArith hComb m v u a hva_m1 hmu hp_m1 h2_m1 xm ym Wm hym
          hsm hptm hWm (by omega) hlt_37
      by_cases hlt_38 : xm.val < 2496
      · exact sieve45_stage2a_s17_m1_c38 hArith hComb m v u a hva_m1 hmu hp_m1 h2_m1 xm ym Wm hym
          hsm hptm hWm (by omega) hlt_38
      by_cases hlt_39 : xm.val < 2560
      · exact sieve45_stage2a_s17_m1_c39 hArith hComb m v u a hva_m1 hmu hp_m1 h2_m1 xm ym Wm hym
          hsm hptm hWm (by omega) hlt_39
      by_cases hlt_40 : xm.val < 2624
      · exact sieve45_stage2a_s17_m1_c40 hArith hComb m v u a hva_m1 hmu hp_m1 h2_m1 xm ym Wm hym
          hsm hptm hWm (by omega) hlt_40
      by_cases hlt_41 : xm.val < 2688
      · exact sieve45_stage2a_s17_m1_c41 hArith hComb m v u a hva_m1 hmu hp_m1 h2_m1 xm ym Wm hym
          hsm hptm hWm (by omega) hlt_41
      by_cases hlt_42 : xm.val < 2752
      · exact sieve45_stage2a_s17_m1_c42 hArith hComb m v u a hva_m1 hmu hp_m1 h2_m1 xm ym Wm hym
          hsm hptm hWm (by omega) hlt_42
      by_cases hlt_43 : xm.val < 2816
      · exact sieve45_stage2a_s17_m1_c43 hArith hComb m v u a hva_m1 hmu hp_m1 h2_m1 xm ym Wm hym
          hsm hptm hWm (by omega) hlt_43
      by_cases hlt_44 : xm.val < 2880
      · exact sieve45_stage2a_s17_m1_c44 hArith hComb m v u a hva_m1 hmu hp_m1 h2_m1 xm ym Wm hym
          hsm hptm hWm (by omega) hlt_44
      by_cases hlt_45 : xm.val < 2944
      · exact sieve45_stage2a_s17_m1_c45 hArith hComb m v u a hva_m1 hmu hp_m1 h2_m1 xm ym Wm hym
          hsm hptm hWm (by omega) hlt_45
      by_cases hlt_46 : xm.val < 3008
      · exact sieve45_stage2a_s17_m1_c46 hArith hComb m v u a hva_m1 hmu hp_m1 h2_m1 xm ym Wm hym
          hsm hptm hWm (by omega) hlt_46
      by_cases hlt_47 : xm.val < 3072
      · exact sieve45_stage2a_s17_m1_c47 hArith hComb m v u a hva_m1 hmu hp_m1 h2_m1 xm ym Wm hym
          hsm hptm hWm (by omega) hlt_47
      by_cases hlt_48 : xm.val < 3136
      · exact sieve45_stage2a_s17_m1_c48 hArith hComb m v u a hva_m1 hmu hp_m1 h2_m1 xm ym Wm hym
          hsm hptm hWm (by omega) hlt_48
      by_cases hlt_49 : xm.val < 3200
      · exact sieve45_stage2a_s17_m1_c49 hArith hComb m v u a hva_m1 hmu hp_m1 h2_m1 xm ym Wm hym
          hsm hptm hWm (by omega) hlt_49
      by_cases hlt_50 : xm.val < 3264
      · exact sieve45_stage2a_s17_m1_c50 hArith hComb m v u a hva_m1 hmu hp_m1 h2_m1 xm ym Wm hym
          hsm hptm hWm (by omega) hlt_50
      by_cases hlt_51 : xm.val < 3328
      · exact sieve45_stage2a_s17_m1_c51 hArith hComb m v u a hva_m1 hmu hp_m1 h2_m1 xm ym Wm hym
          hsm hptm hWm (by omega) hlt_51
      by_cases hlt_52 : xm.val < 3392
      · exact sieve45_stage2a_s17_m1_c52 hArith hComb m v u a hva_m1 hmu hp_m1 h2_m1 xm ym Wm hym
          hsm hptm hWm (by omega) hlt_52
      by_cases hlt_53 : xm.val < 3456
      · exact sieve45_stage2a_s17_m1_c53 hArith hComb m v u a hva_m1 hmu hp_m1 h2_m1 xm ym Wm hym
          hsm hptm hWm (by omega) hlt_53
      by_cases hlt_54 : xm.val < 3520
      · exact sieve45_stage2a_s17_m1_c54 hArith hComb m v u a hva_m1 hmu hp_m1 h2_m1 xm ym Wm hym
          hsm hptm hWm (by omega) hlt_54
      by_cases hlt_55 : xm.val < 3584
      · exact sieve45_stage2a_s17_m1_c55 hArith hComb m v u a hva_m1 hmu hp_m1 h2_m1 xm ym Wm hym
          hsm hptm hWm (by omega) hlt_55
      by_cases hlt_56 : xm.val < 3648
      · exact sieve45_stage2a_s17_m1_c56 hArith hComb m v u a hva_m1 hmu hp_m1 h2_m1 xm ym Wm hym
          hsm hptm hWm (by omega) hlt_56
      by_cases hlt_57 : xm.val < 3712
      · exact sieve45_stage2a_s17_m1_c57 hArith hComb m v u a hva_m1 hmu hp_m1 h2_m1 xm ym Wm hym
          hsm hptm hWm (by omega) hlt_57
      exact sieve45_stage2a_s17_m1_c58 hArith hComb m v u a hva_m1 hmu hp_m1 h2_m1 xm ym Wm hym hsm
          hptm hWm (by omega) hxm
    have hk_a : ∀ (v : Fin 4 → ℤ) (hv_k : v ∈ knownVectors45) (u : Fin 4 →
        ℤ) (hu : ∀ i : Fin 4, m i - v i = (511846838817559735089600 : ℤ) * u i),
        (v = ![(1 : ℤ), (0 : ℤ), (0 : ℤ), (0 : ℤ)] ∨ v = ![(-1 : ℤ), (0 : ℤ), (0 : ℤ),
          (0 : ℤ)] ∨ v = ![(0 : ℤ), (1 : ℤ), (0 : ℤ), (0 : ℤ)] ∨ v =
          ![(0 : ℤ), (-1 : ℤ), (0 : ℤ), (0 : ℤ)]) → ∃ v ∈ knownVectors45, ∀ i : Fin 4,
          (6654008904628276556164800 : ℤ) ∣ (m i - v i) := by
      as_aux_lemma =>
        intro v hv_k u hu hdisj
        have hmu : ∀ i : Fin 4, m i - v i = (511846838817559735089600 : ℤ) * u i := hu
        let s0 : ℤ := (1 : ℤ) * u 0 + (2 : ℤ) * u 1 + (1 : ℤ) * u 2 + (9 : ℤ) * u 3
        let s1 : ℤ := (1 : ℤ) * u 0 + (8 : ℤ) * u 1 + (4 : ℤ) * u 2 + (3 : ℤ) * u 3
        let s2 : ℤ := (1 : ℤ) * u 0 + (2 : ℤ) * u 1 + (5 : ℤ) * u 2 + (10 : ℤ) * u 3
        let s3 : ℤ := (1 : ℤ) * u 0 + (6 : ℤ) * u 1 + (9 : ℤ) * u 2 + (4 : ℤ) * u 3
        have hqne : (13 : ℤ) ≠ 0 := by norm_num
        have hu_mod_0 := hcinv_row 13 hqne s0 s1 s2 s3 (u 0) ((2 : ℤ) * u 0 + (10 : ℤ) * u 1 +
            (11 : ℤ) * u 2 + (13 : ℤ) * u 3) 3 8 9 7 (by dsimp only [s0, s1, s2, s3]; ring)
        have hu_mod_1 := hcinv_row 13 hqne s0 s1 s2 s3 (u 1) ((3 : ℤ) * u 0 + (13 : ℤ) * u 1 +
            (13 : ℤ) * u 2 + (20 : ℤ) * u 3) 12 10 9 8 (by dsimp only [s0, s1, s2, s3]; ring)
        have hu_mod_2 := hcinv_row 13 hqne s0 s1 s2 s3 (u 2) ((2 : ℤ) * u 0 + (8 : ℤ) * u 1 +
            (7 : ℤ) * u 2 + (14 : ℤ) * u 3) 12 6 4 4 (by dsimp only [s0, s1, s2, s3]; ring)
        have hu_mod_3 := hcinv_row 13 hqne s0 s1 s2 s3 (u 3) ((2 : ℤ) * u 0 + (8 : ℤ) * u 1 +
            (12 : ℤ) * u 2 + (14 : ℤ) * u 3) 3 2 11 10 (by dsimp only [s0, s1, s2, s3]; ring)
        rcases hdisj with hv_eq | hv_eq | hv_eq | hv_eq
        · have hvt : (v 0, v 1, v 2, v 3) = ((1 : ℤ), (0 : ℤ), (0 : ℤ), (0 : ℤ)) := by
            rw [hv_eq]; rfl
          have hpr_0 := (sieve45_stage2a_s17_b2 hArith hComb m v u hmu hgp).2.2 _
              (by rw [hvt]; exact List.mem_cons_self)
          have hpr_1 := (sieve45_stage2a_s17_b2 hArith hComb m v u hmu hgp).1 _
              (by rw [hvt]; exact List.mem_cons_self)
          have hpr_2 := (sieve45_stage2a_s17_b2 hArith hComb m v u hmu hgp).2.1 _
              (by rw [hvt]; exact List.mem_cons_self)
          have hpr_3 := (sieve45_stage2a_s17_b0 hArith hComb m v u hmu hgp).1 _
              (by rw [hvt]; exact List.mem_cons_self)
          have hres := hstep_elim 13
              (by
                  norm_num) (u 0) (u 1) (u 2) (u 3) [0] [0] [0] [0] ([] : List (ℕ × ℕ × ℕ × ℕ × List
                    ℕ)) (3, 8, 9, 7) (12, 10, 9, 8) (12, 6, 4, 4) (3, 2, 11,
                    10) (s0 % (13 : ℤ)).toNat (s1 % (13 : ℤ)).toNat (s2 % (13 : ℤ)).toNat (s3 % (13
                    : ℤ)).toNat hpr_0 hpr_1 hpr_2 hpr_3 hu_mod_0 hu_mod_1 hu_mod_2 hu_mod_3
                      (by
                          intro e he; cases he) ([(0, 0, 0, 0)] : List (ℕ × ℕ × ℕ × ℕ))
                            (by decide +kernel)
          exact ⟨v, hv_k,
              hknown_finish 13 hqne (511846838817559735089600 : ℤ) (6654008904628276556164800 : ℤ)
              (by norm_num) m v u hu hres⟩
        · have hvt : (v 0, v 1, v 2, v 3) = ((-1 : ℤ), (0 : ℤ), (0 : ℤ), (0 : ℤ)) := by
            rw [hv_eq]; rfl
          have hpr_0 := (sieve45_stage2a_s17_b2 hArith hComb m v u hmu hgp).2.2 _
              (by rw [hvt]; exact List.mem_cons_of_mem _ (List.mem_cons_self))
          have hpr_1 := (sieve45_stage2a_s17_b2 hArith hComb m v u hmu hgp).1 _
              (by rw [hvt]; exact List.mem_cons_of_mem _ (List.mem_cons_self))
          have hpr_2 := (sieve45_stage2a_s17_b2 hArith hComb m v u hmu hgp).2.1 _
              (by rw [hvt]; exact List.mem_cons_of_mem _ (List.mem_cons_self))
          have hpr_3 := (sieve45_stage2a_s17_b0 hArith hComb m v u hmu hgp).1 _
              (by rw [hvt]; exact List.mem_cons_of_mem _ (List.mem_cons_self))
          have hres := hstep_elim 13
              (by
                  norm_num) (u 0) (u 1) (u 2) (u 3) [0] [0] [0] [0] ([] : List (ℕ × ℕ × ℕ × ℕ × List
                    ℕ)) (3, 8, 9, 7) (12, 10, 9, 8) (12, 6, 4, 4) (3, 2, 11,
                    10) (s0 % (13 : ℤ)).toNat (s1 % (13 : ℤ)).toNat (s2 % (13 : ℤ)).toNat (s3 % (13
                    : ℤ)).toNat hpr_0 hpr_1 hpr_2 hpr_3 hu_mod_0 hu_mod_1 hu_mod_2 hu_mod_3
                      (by
                          intro e he; cases he) ([(0, 0, 0, 0)] : List (ℕ × ℕ × ℕ × ℕ))
                            (by decide +kernel)
          exact ⟨v, hv_k,
              hknown_finish 13 hqne (511846838817559735089600 : ℤ) (6654008904628276556164800 : ℤ)
              (by norm_num) m v u hu hres⟩
        · have hvt : (v 0, v 1, v 2, v 3) = ((0 : ℤ), (1 : ℤ), (0 : ℤ), (0 : ℤ)) := by
            rw [hv_eq]; rfl
          have hpr_0 := (sieve45_stage2a_s17_b2 hArith hComb m v u hmu hgp).2.2 _
              (by
                  rw [hvt]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.mem_cons_self)))
          have hpr_1 := (sieve45_stage2a_s17_b2 hArith hComb m v u hmu hgp).1 _
              (by
                  rw [hvt]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.mem_cons_self)))
          have hpr_2 := (sieve45_stage2a_s17_b2 hArith hComb m v u hmu hgp).2.1 _
              (by
                  rw [hvt]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.mem_cons_self)))
          have hpr_3 := (sieve45_stage2a_s17_b0 hArith hComb m v u hmu hgp).1 _
              (by
                  rw [hvt]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.mem_cons_self)))
          have hres := hstep_elim 13
              (by
                  norm_num) (u 0) (u 1) (u 2) (u 3) [0] [0] [0] [0] ([] : List (ℕ × ℕ × ℕ × ℕ × List
                    ℕ)) (3, 8, 9, 7) (12, 10, 9, 8) (12, 6, 4, 4) (3, 2, 11,
                    10) (s0 % (13 : ℤ)).toNat (s1 % (13 : ℤ)).toNat (s2 % (13 : ℤ)).toNat (s3 % (13
                    : ℤ)).toNat hpr_0 hpr_1 hpr_2 hpr_3 hu_mod_0 hu_mod_1 hu_mod_2 hu_mod_3
                      (by
                          intro e he; cases he) ([(0, 0, 0, 0)] : List (ℕ × ℕ × ℕ × ℕ))
                            (by decide +kernel)
          exact ⟨v, hv_k,
              hknown_finish 13 hqne (511846838817559735089600 : ℤ) (6654008904628276556164800 : ℤ)
              (by norm_num) m v u hu hres⟩
        · have hvt : (v 0, v 1, v 2, v 3) = ((0 : ℤ), (-1 : ℤ), (0 : ℤ), (0 : ℤ)) := by
            rw [hv_eq]; rfl
          have hpr_0 := (sieve45_stage2a_s17_b2 hArith hComb m v u hmu hgp).2.2 _
              (by
                  rw [hvt]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.mem_cons_of_mem _ (List.mem_cons_self))))
          have hpr_1 := (sieve45_stage2a_s17_b2 hArith hComb m v u hmu hgp).1 _
              (by
                  rw [hvt]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.mem_cons_of_mem _ (List.mem_cons_self))))
          have hpr_2 := (sieve45_stage2a_s17_b2 hArith hComb m v u hmu hgp).2.1 _
              (by
                  rw [hvt]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.mem_cons_of_mem _ (List.mem_cons_self))))
          have hpr_3 := (sieve45_stage2a_s17_b0 hArith hComb m v u hmu hgp).1 _
              (by
                  rw [hvt]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.mem_cons_of_mem _ (List.mem_cons_self))))
          have hres := hstep_elim 13
              (by
                  norm_num) (u 0) (u 1) (u 2) (u 3) [0] [0] [0] [0] ([] : List (ℕ × ℕ × ℕ × ℕ × List
                    ℕ)) (3, 8, 9, 7) (12, 10, 9, 8) (12, 6, 4, 4) (3, 2, 11,
                    10) (s0 % (13 : ℤ)).toNat (s1 % (13 : ℤ)).toNat (s2 % (13 : ℤ)).toNat (s3 % (13
                    : ℤ)).toNat hpr_0 hpr_1 hpr_2 hpr_3 hu_mod_0 hu_mod_1 hu_mod_2 hu_mod_3
                      (by
                          intro e he; cases he) ([(0, 0, 0, 0)] : List (ℕ × ℕ × ℕ × ℕ))
                            (by decide +kernel)
          exact ⟨v, hv_k,
              hknown_finish 13 hqne (511846838817559735089600 : ℤ) (6654008904628276556164800 : ℤ)
              (by norm_num) m v u hu hres⟩
    have hk_b : ∀ (v : Fin 4 → ℤ) (hv_k : v ∈ knownVectors45) (u : Fin 4 →
        ℤ) (hu : ∀ i : Fin 4, m i - v i = (511846838817559735089600 : ℤ) * u i),
        (v = ![(0 : ℤ), (0 : ℤ), (1 : ℤ), (0 : ℤ)] ∨ v = ![(0 : ℤ), (0 : ℤ), (-1 : ℤ),
          (0 : ℤ)] ∨ v = ![(0 : ℤ), (0 : ℤ), (0 : ℤ), (1 : ℤ)] ∨ v =
          ![(0 : ℤ), (0 : ℤ), (0 : ℤ), (-1 : ℤ)]) → ∃ v ∈ knownVectors45, ∀ i : Fin 4,
          (6654008904628276556164800 : ℤ) ∣ (m i - v i) := by
      as_aux_lemma =>
        intro v hv_k u hu hdisj
        have hmu : ∀ i : Fin 4, m i - v i = (511846838817559735089600 : ℤ) * u i := hu
        let s0 : ℤ := (1 : ℤ) * u 0 + (2 : ℤ) * u 1 + (1 : ℤ) * u 2 + (9 : ℤ) * u 3
        let s1 : ℤ := (1 : ℤ) * u 0 + (8 : ℤ) * u 1 + (4 : ℤ) * u 2 + (3 : ℤ) * u 3
        let s2 : ℤ := (1 : ℤ) * u 0 + (2 : ℤ) * u 1 + (5 : ℤ) * u 2 + (10 : ℤ) * u 3
        let s3 : ℤ := (1 : ℤ) * u 0 + (6 : ℤ) * u 1 + (9 : ℤ) * u 2 + (4 : ℤ) * u 3
        have hqne : (13 : ℤ) ≠ 0 := by norm_num
        have hu_mod_0 := hcinv_row 13 hqne s0 s1 s2 s3 (u 0) ((2 : ℤ) * u 0 + (10 : ℤ) * u 1 +
            (11 : ℤ) * u 2 + (13 : ℤ) * u 3) 3 8 9 7 (by dsimp only [s0, s1, s2, s3]; ring)
        have hu_mod_1 := hcinv_row 13 hqne s0 s1 s2 s3 (u 1) ((3 : ℤ) * u 0 + (13 : ℤ) * u 1 +
            (13 : ℤ) * u 2 + (20 : ℤ) * u 3) 12 10 9 8 (by dsimp only [s0, s1, s2, s3]; ring)
        have hu_mod_2 := hcinv_row 13 hqne s0 s1 s2 s3 (u 2) ((2 : ℤ) * u 0 + (8 : ℤ) * u 1 +
            (7 : ℤ) * u 2 + (14 : ℤ) * u 3) 12 6 4 4 (by dsimp only [s0, s1, s2, s3]; ring)
        have hu_mod_3 := hcinv_row 13 hqne s0 s1 s2 s3 (u 3) ((2 : ℤ) * u 0 + (8 : ℤ) * u 1 +
            (12 : ℤ) * u 2 + (14 : ℤ) * u 3) 3 2 11 10 (by dsimp only [s0, s1, s2, s3]; ring)
        rcases hdisj with hv_eq | hv_eq | hv_eq | hv_eq
        · have hvt : (v 0, v 1, v 2, v 3) = ((0 : ℤ), (0 : ℤ), (1 : ℤ), (0 : ℤ)) := by
            rw [hv_eq]; rfl
          have hpr_0 := (sieve45_stage2a_s17_b2 hArith hComb m v u hmu hgp).2.2 _
              (by
                  rw [hvt]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))))
          have hpr_1 := (sieve45_stage2a_s17_b2 hArith hComb m v u hmu hgp).1 _
              (by
                  rw [hvt]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))))
          have hpr_2 := (sieve45_stage2a_s17_b2 hArith hComb m v u hmu hgp).2.1 _
              (by
                  rw [hvt]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))))
          have hpr_3 := (sieve45_stage2a_s17_b1 hArith hComb m v u hmu hgp).1 _
              (by rw [hvt]; exact List.mem_cons_self)
          have hex_4 := hm1_4 v u hmu _ (by rw [hvt]; exact List.mem_cons_self)
          have hres := hstep_elim 13
              (by
                  norm_num) (u 0) (u 1) (u 2) (u 3) [0] [0] [0] [0, 8] ([(1, 5, 6, 6, [0,
                    12])] : List (ℕ × ℕ × ℕ × ℕ × List ℕ)) (3, 8, 9, 7) (12, 10, 9, 8) (12, 6, 4,
                    4) (3, 2, 11,
                    10) (s0 % (13 : ℤ)).toNat (s1 % (13 : ℤ)).toNat (s2 % (13 : ℤ)).toNat (s3 % (13
                    : ℤ)).toNat hpr_0 hpr_1 hpr_2 hpr_3 hu_mod_0 hu_mod_1 hu_mod_2 hu_mod_3
                      (by
                          intro e he; simp only [List.mem_cons, List.not_mem_nil,
                          or_false] at he; rcases he with rfl; exact hex_4) ([(0, 0, 0,
                          0)] : List (ℕ × ℕ × ℕ × ℕ)) (by decide +kernel)
          exact ⟨v, hv_k,
              hknown_finish 13 hqne (511846838817559735089600 : ℤ) (6654008904628276556164800 : ℤ)
              (by norm_num) m v u hu hres⟩
        · have hvt : (v 0, v 1, v 2, v 3) = ((0 : ℤ), (0 : ℤ), (-1 : ℤ), (0 : ℤ)) := by
            rw [hv_eq]; rfl
          have hpr_0 := (sieve45_stage2a_s17_b2 hArith hComb m v u hmu hgp).2.2 _
              (by
                  rw [hvt]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.mem_cons_self))))))
          have hpr_1 := (sieve45_stage2a_s17_b2 hArith hComb m v u hmu hgp).1 _
              (by
                  rw [hvt]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.mem_cons_self))))))
          have hpr_2 := (sieve45_stage2a_s17_b2 hArith hComb m v u hmu hgp).2.1 _
              (by
                  rw [hvt]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.mem_cons_self))))))
          have hpr_3 := (sieve45_stage2a_s17_b1 hArith hComb m v u hmu hgp).1 _
              (by rw [hvt]; exact List.mem_cons_of_mem _ (List.mem_cons_self))
          have hex_4 := hm1_4 v u hmu _
              (by rw [hvt]; exact List.mem_cons_of_mem _ (List.mem_cons_self))
          have hres := hstep_elim 13
              (by
                  norm_num) (u 0) (u 1) (u 2) (u 3) [0] [0] [0] [0, 5] ([(1, 5, 6, 6, [0,
                    9])] : List (ℕ × ℕ × ℕ × ℕ × List ℕ)) (3, 8, 9, 7) (12, 10, 9, 8) (12, 6, 4,
                    4) (3, 2, 11,
                    10) (s0 % (13 : ℤ)).toNat (s1 % (13 : ℤ)).toNat (s2 % (13 : ℤ)).toNat (s3 % (13
                    : ℤ)).toNat hpr_0 hpr_1 hpr_2 hpr_3 hu_mod_0 hu_mod_1 hu_mod_2 hu_mod_3
                      (by
                          intro e he; simp only [List.mem_cons, List.not_mem_nil,
                          or_false] at he; rcases he with rfl; exact hex_4) ([(0, 0, 0,
                          0)] : List (ℕ × ℕ × ℕ × ℕ)) (by decide +kernel)
          exact ⟨v, hv_k,
              hknown_finish 13 hqne (511846838817559735089600 : ℤ) (6654008904628276556164800 : ℤ)
              (by norm_num) m v u hu hres⟩
        · have hvt : (v 0, v 1, v 2, v 3) = ((0 : ℤ), (0 : ℤ), (0 : ℤ), (1 : ℤ)) := by
            rw [hv_eq]; rfl
          have hpr_0 := (sieve45_stage2a_s17_b2 hArith hComb m v u hmu hgp).2.2 _
              (by
                  rw [hvt]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.mem_cons_of_mem _ (List.mem_cons_self)))))))
          have hpr_1 := (sieve45_stage2a_s17_b2 hArith hComb m v u hmu hgp).1 _
              (by
                  rw [hvt]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.mem_cons_of_mem _ (List.mem_cons_self)))))))
          have hpr_2 := (sieve45_stage2a_s17_b2 hArith hComb m v u hmu hgp).2.1 _
              (by
                  rw [hvt]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.mem_cons_of_mem _ (List.mem_cons_self)))))))
          have hpr_3 := (sieve45_stage2a_s17_b1 hArith hComb m v u hmu hgp).1 _
              (by
                  rw [hvt]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.mem_cons_self)))
          have hex_4 := hm1_4 v u hmu _
              (by
                  rw [hvt]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.mem_cons_self)))
          have hres := hstep_elim 13
              (by
                  norm_num) (u 0) (u 1) (u 2) (u 3) [0] [0, 12] [0] [0] ([(1, 5, 6, 6, [0, 7,
                    9])] : List (ℕ × ℕ × ℕ × ℕ × List ℕ)) (3, 8, 9, 7) (12, 10, 9, 8) (12, 6, 4,
                    4) (3, 2, 11,
                    10) (s0 % (13 : ℤ)).toNat (s1 % (13 : ℤ)).toNat (s2 % (13 : ℤ)).toNat (s3 % (13
                    : ℤ)).toNat hpr_0 hpr_1 hpr_2 hpr_3 hu_mod_0 hu_mod_1 hu_mod_2 hu_mod_3
                      (by
                          intro e he; simp only [List.mem_cons, List.not_mem_nil,
                          or_false] at he; rcases he with rfl; exact hex_4) ([(0, 0, 0,
                          0)] : List (ℕ × ℕ × ℕ × ℕ)) (by decide +kernel)
          exact ⟨v, hv_k,
              hknown_finish 13 hqne (511846838817559735089600 : ℤ) (6654008904628276556164800 : ℤ)
              (by norm_num) m v u hu hres⟩
        · have hvt : (v 0, v 1, v 2, v 3) = ((0 : ℤ), (0 : ℤ), (0 : ℤ), (-1 : ℤ)) := by
            rw [hv_eq]; rfl
          have hpr_0 := (sieve45_stage2a_s17_b2 hArith hComb m v u hmu hgp).2.2 _
              (by
                  rw [hvt]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))))))))
          have hpr_1 := (sieve45_stage2a_s17_b2 hArith hComb m v u hmu hgp).1 _
              (by
                  rw [hvt]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))))))))
          have hpr_2 := (sieve45_stage2a_s17_b2 hArith hComb m v u hmu hgp).2.1 _
              (by
                  rw [hvt]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))))))))
          have hpr_3 := (sieve45_stage2a_s17_b0 hArith hComb m v u hmu hgp).2 _
              (by rw [hvt]; exact List.mem_cons_self)
          have hex_4 := hm1_4 v u hmu _
              (by
                  rw [hvt]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.mem_cons_of_mem _ (List.mem_cons_self))))
          have hres := hstep_elim 13
              (by
                  norm_num) (u 0) (u 1) (u 2) (u 3) [0] [0, 1] [0] [0] ([(1, 5, 6, 6, [0, 4,
                    8])] : List (ℕ × ℕ × ℕ × ℕ × List ℕ)) (3, 8, 9, 7) (12, 10, 9, 8) (12, 6, 4,
                    4) (3, 2, 11,
                    10) (s0 % (13 : ℤ)).toNat (s1 % (13 : ℤ)).toNat (s2 % (13 : ℤ)).toNat (s3 % (13
                    : ℤ)).toNat hpr_0 hpr_1 hpr_2 hpr_3 hu_mod_0 hu_mod_1 hu_mod_2 hu_mod_3
                      (by
                          intro e he; simp only [List.mem_cons, List.not_mem_nil,
                          or_false] at he; rcases he with rfl; exact hex_4) ([(0, 0, 0,
                          0)] : List (ℕ × ℕ × ℕ × ℕ)) (by decide +kernel)
          exact ⟨v, hv_k,
              hknown_finish 13 hqne (511846838817559735089600 : ℤ) (6654008904628276556164800 : ℤ)
              (by norm_num) m v u hu hres⟩
    have hk_c : ∀ (v : Fin 4 → ℤ) (hv_k : v ∈ knownVectors45) (u : Fin 4 →
        ℤ) (hu : ∀ i : Fin 4, m i - v i = (511846838817559735089600 : ℤ) * u i),
        (v = ![(1 : ℤ), (1 : ℤ), (1 : ℤ), (1 : ℤ)] ∨ v = ![(-1 : ℤ), (-1 : ℤ), (-1 : ℤ),
          (-1 : ℤ)] ∨ v = ![(1 : ℤ), (0 : ℤ), (2 : ℤ), (2 : ℤ)] ∨ v =
          ![(-1 : ℤ), (1 : ℤ), (1 : ℤ), (-1 : ℤ)]) → ∃ v ∈ knownVectors45, ∀ i : Fin 4,
          (6654008904628276556164800 : ℤ) ∣ (m i - v i) := by
      as_aux_lemma =>
        intro v hv_k u hu hdisj
        have hmu : ∀ i : Fin 4, m i - v i = (511846838817559735089600 : ℤ) * u i := hu
        let s0 : ℤ := (1 : ℤ) * u 0 + (2 : ℤ) * u 1 + (1 : ℤ) * u 2 + (9 : ℤ) * u 3
        let s1 : ℤ := (1 : ℤ) * u 0 + (8 : ℤ) * u 1 + (4 : ℤ) * u 2 + (3 : ℤ) * u 3
        let s2 : ℤ := (1 : ℤ) * u 0 + (2 : ℤ) * u 1 + (5 : ℤ) * u 2 + (10 : ℤ) * u 3
        let s3 : ℤ := (1 : ℤ) * u 0 + (6 : ℤ) * u 1 + (9 : ℤ) * u 2 + (4 : ℤ) * u 3
        have hqne : (13 : ℤ) ≠ 0 := by norm_num
        have hu_mod_0 := hcinv_row 13 hqne s0 s1 s2 s3 (u 0) ((2 : ℤ) * u 0 + (10 : ℤ) * u 1 +
            (11 : ℤ) * u 2 + (13 : ℤ) * u 3) 3 8 9 7 (by dsimp only [s0, s1, s2, s3]; ring)
        have hu_mod_1 := hcinv_row 13 hqne s0 s1 s2 s3 (u 1) ((3 : ℤ) * u 0 + (13 : ℤ) * u 1 +
            (13 : ℤ) * u 2 + (20 : ℤ) * u 3) 12 10 9 8 (by dsimp only [s0, s1, s2, s3]; ring)
        have hu_mod_2 := hcinv_row 13 hqne s0 s1 s2 s3 (u 2) ((2 : ℤ) * u 0 + (8 : ℤ) * u 1 +
            (7 : ℤ) * u 2 + (14 : ℤ) * u 3) 12 6 4 4 (by dsimp only [s0, s1, s2, s3]; ring)
        have hu_mod_3 := hcinv_row 13 hqne s0 s1 s2 s3 (u 3) ((2 : ℤ) * u 0 + (8 : ℤ) * u 1 +
            (12 : ℤ) * u 2 + (14 : ℤ) * u 3) 3 2 11 10 (by dsimp only [s0, s1, s2, s3]; ring)
        rcases hdisj with hv_eq | hv_eq | hv_eq | hv_eq
        · have hvt : (v 0, v 1, v 2, v 3) = ((1 : ℤ), (1 : ℤ), (1 : ℤ), (1 : ℤ)) := by
            rw [hv_eq]; rfl
          have hpr_0 := (sieve45_stage2a_s17_b2 hArith hComb m v u hmu hgp).2.2 _
              (by
                  rw [hvt]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.mem_cons_self)))))))))
          have hpr_1 := (sieve45_stage2a_s17_b2 hArith hComb m v u hmu hgp).1 _
              (by
                  rw [hvt]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.mem_cons_self)))))))))
          have hpr_2 := (sieve45_stage2a_s17_b2 hArith hComb m v u hmu hgp).2.1 _
              (by
                  rw [hvt]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.mem_cons_self)))))))))
          have hpr_3 := (sieve45_stage2a_s17_b0 hArith hComb m v u hmu hgp).2 _
              (by rw [hvt]; exact List.mem_cons_of_mem _ (List.mem_cons_self))
          have hex_4 := hm1_4 v u hmu _
              (by
                  rw [hvt]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))))
          have hres := hstep_elim 13
              (by
                  norm_num) (u 0) (u 1) (u 2) (u 3) [0] [0, 1] [0, 1] [0] ([(1, 5, 6, 6, [0, 5,
                    12])] : List (ℕ × ℕ × ℕ × ℕ × List ℕ)) (3, 8, 9, 7) (12, 10, 9, 8) (12, 6, 4,
                    4) (3, 2, 11,
                    10) (s0 % (13 : ℤ)).toNat (s1 % (13 : ℤ)).toNat (s2 % (13 : ℤ)).toNat (s3 % (13
                    : ℤ)).toNat hpr_0 hpr_1 hpr_2 hpr_3 hu_mod_0 hu_mod_1 hu_mod_2 hu_mod_3
                      (by
                          intro e he; simp only [List.mem_cons, List.not_mem_nil,
                          or_false] at he; rcases he with rfl; exact hex_4) ([(0, 0, 0,
                          0)] : List (ℕ × ℕ × ℕ × ℕ)) (by decide +kernel)
          exact ⟨v, hv_k,
              hknown_finish 13 hqne (511846838817559735089600 : ℤ) (6654008904628276556164800 : ℤ)
              (by norm_num) m v u hu hres⟩
        · have hvt : (v 0, v 1, v 2, v 3) = ((-1 : ℤ), (-1 : ℤ), (-1 : ℤ), (-1 : ℤ)) := by
            rw [hv_eq]; rfl
          have hpr_0 := (sieve45_stage2a_s17_b2 hArith hComb m v u hmu hgp).2.2 _
              (by
                  rw [hvt]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.mem_cons_of_mem _ (List.mem_cons_self))))))))))
          have hpr_1 := (sieve45_stage2a_s17_b2 hArith hComb m v u hmu hgp).1 _
              (by
                  rw [hvt]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.mem_cons_of_mem _ (List.mem_cons_self))))))))))
          have hpr_2 := (sieve45_stage2a_s17_b2 hArith hComb m v u hmu hgp).2.1 _
              (by
                  rw [hvt]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.mem_cons_of_mem _ (List.mem_cons_self))))))))))
          have hpr_3 := (sieve45_stage2a_s17_b0 hArith hComb m v u hmu hgp).2 _
              (by
                  rw [hvt]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.mem_cons_self)))
          have hex_4 := hm1_4 v u hmu _
              (by
                  rw [hvt]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.mem_cons_self))))))
          have hres := hstep_elim 13
              (by
                  norm_num) (u 0) (u 1) (u 2) (u 3) [0] [0, 12] [0, 12] [0] ([(1, 5, 6, 6, [0, 3,
                    8])] : List (ℕ × ℕ × ℕ × ℕ × List ℕ)) (3, 8, 9, 7) (12, 10, 9, 8) (12, 6, 4,
                    4) (3, 2, 11,
                    10) (s0 % (13 : ℤ)).toNat (s1 % (13 : ℤ)).toNat (s2 % (13 : ℤ)).toNat (s3 % (13
                    : ℤ)).toNat hpr_0 hpr_1 hpr_2 hpr_3 hu_mod_0 hu_mod_1 hu_mod_2 hu_mod_3
                      (by
                          intro e he; simp only [List.mem_cons, List.not_mem_nil,
                          or_false] at he; rcases he with rfl; exact hex_4) ([(0, 0, 0,
                          0)] : List (ℕ × ℕ × ℕ × ℕ)) (by decide +kernel)
          exact ⟨v, hv_k,
              hknown_finish 13 hqne (511846838817559735089600 : ℤ) (6654008904628276556164800 : ℤ)
              (by norm_num) m v u hu hres⟩
        · have hvt : (v 0, v 1, v 2, v 3) = ((1 : ℤ), (0 : ℤ), (2 : ℤ), (2 : ℤ)) := by
            rw [hv_eq]; rfl
          have hpr_0 := (sieve45_stage2a_s17_b2 hArith hComb m v u hmu hgp).2.2 _
              (by
                  rw [hvt]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))))))))))
          have hpr_1 := (sieve45_stage2a_s17_b2 hArith hComb m v u hmu hgp).1 _
              (by
                  rw [hvt]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))))))))))
          have hpr_2 := (sieve45_stage2a_s17_b2 hArith hComb m v u hmu hgp).2.1 _
              (by
                  rw [hvt]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))))))))))
          have hpr_3 := (sieve45_stage2a_s17_b1 hArith hComb m v u hmu hgp).2 _
              (by rw [hvt]; exact List.mem_cons_self)
          have hex_4 := hm1_4 v u hmu _
              (by
                  rw [hvt]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.mem_cons_of_mem _ (List.mem_cons_self)))))))
          have hres := hstep_elim 13
              (by
                  norm_num) (u 0) (u 1) (u 2) (u 3) [0] [0] [0] [0, 2] ([(1, 5, 6, 6, [0,
                    7])] : List (ℕ × ℕ × ℕ × ℕ × List ℕ)) (3, 8, 9, 7) (12, 10, 9, 8) (12, 6, 4,
                    4) (3, 2, 11,
                    10) (s0 % (13 : ℤ)).toNat (s1 % (13 : ℤ)).toNat (s2 % (13 : ℤ)).toNat (s3 % (13
                    : ℤ)).toNat hpr_0 hpr_1 hpr_2 hpr_3 hu_mod_0 hu_mod_1 hu_mod_2 hu_mod_3
                      (by
                          intro e he; simp only [List.mem_cons, List.not_mem_nil,
                          or_false] at he; rcases he with rfl; exact hex_4) ([(0, 0, 0,
                          0)] : List (ℕ × ℕ × ℕ × ℕ)) (by decide +kernel)
          exact ⟨v, hv_k,
              hknown_finish 13 hqne (511846838817559735089600 : ℤ) (6654008904628276556164800 : ℤ)
              (by norm_num) m v u hu hres⟩
        · have hvt : (v 0, v 1, v 2, v 3) = ((-1 : ℤ), (1 : ℤ), (1 : ℤ), (-1 : ℤ)) := by
            rw [hv_eq]; rfl
          have hpr_0 := (sieve45_stage2a_s17_b2 hArith hComb m v u hmu hgp).2.2 _
              (by
                  rw [hvt]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.mem_cons_self))))))))))))
          have hpr_1 := (sieve45_stage2a_s17_b2 hArith hComb m v u hmu hgp).1 _
              (by
                  rw [hvt]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.mem_cons_self))))))))))))
          have hpr_2 := (sieve45_stage2a_s17_b2 hArith hComb m v u hmu hgp).2.1 _
              (by
                  rw [hvt]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.mem_cons_self))))))))))))
          have hpr_3 := (sieve45_stage2a_s17_b1 hArith hComb m v u hmu hgp).2 _
              (by rw [hvt]; exact List.mem_cons_of_mem _ (List.mem_cons_self))
          have hres := hstep_elim 13
              (by
                  norm_num) (u 0) (u 1) (u 2) (u 3) [0] [0] [0] [0] ([] : List (ℕ × ℕ × ℕ × ℕ × List
                    ℕ)) (3, 8, 9, 7) (12, 10, 9, 8) (12, 6, 4, 4) (3, 2, 11,
                    10) (s0 % (13 : ℤ)).toNat (s1 % (13 : ℤ)).toNat (s2 % (13 : ℤ)).toNat (s3 % (13
                    : ℤ)).toNat hpr_0 hpr_1 hpr_2 hpr_3 hu_mod_0 hu_mod_1 hu_mod_2 hu_mod_3
                      (by
                          intro e he; cases he) ([(0, 0, 0, 0)] : List (ℕ × ℕ × ℕ × ℕ))
                            (by decide +kernel)
          exact ⟨v, hv_k,
              hknown_finish 13 hqne (511846838817559735089600 : ℤ) (6654008904628276556164800 : ℤ)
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
  exact h_after_17

end SingmastersConjecture
