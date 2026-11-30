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

/-!
# Mordell–Weil Sieve Stage 1 Batch40 (Pillar 6)

Proves `sieve45_stage1_batch_40` (ported from the LEMMA proof graph).
-/

@[expose] public section

namespace SingmastersConjecture

set_option linter.style.longLine false in
set_option maxHeartbeats 4000000 in
-- Ported certificate proof from LEMMA graph requires >200k heartbeats
/-- Stage 1 bootstrap certificate (`Batch40`). -/
theorem sieve45_stage1_batch_40 (hArith : Sieve45AllArithSound) (hComb : Sieve45CombSound)
    (m : Fin 4 → ℤ)
    (hp : Sieve45GoodPrime 1187) [Fact (Nat.Prime 1187)] [Fact ((5 : ZMod 1187) ≠ 0)]
    (h2 : (2 : ZMod 1187) ≠ 0)
    (x y W : ZMod 1187)
    (hy : y ^ 2 = (curvePoly45 (ZMod 1187)).eval x)
    (hs : 2 * y ≠ 0 ∨ (curvePoly45 (ZMod 1187)).derivative.eval x ≠ 0)
    (hpt : j45Point x y hy hs =
      m 0 • sieve45BasisModP 1187 h2 0 + m 1 • sieve45BasisModP 1187 h2 1 +
      m 2 • sieve45BasisModP 1187 h2 2 + m 3 • sieve45BasisModP 1187 h2 3)
    (hW : W ^ 2 = 4 * (5 : ZMod 1187)⁻¹ * y + 5)
    (hlo : 0 ≤ x.val) (hhi : x.val < 396) :
    Nat.testBit
      0x4400008020022088848000000000200010404800801000144208001400000040030010000220801020000400200200000020c009800004800004028041100000c0014020400021000000104140414e00080221000000000800200000000080198010004020080008002020000002200000000084000000000000000000400850082028880010088000120100028000000024008400082000000020004220600100a000a2020050000081000081810a000000010280421000001001000040080084000409034011108000000020000000002462080000000000010041080a008020000024002000000502021040000400810180001029000c422881100004000011800000000400000900000000004000400000000010140041200000000000004010000000000000004020100024001400200804008040002200000040001081000000000014002040000000000000002a081028911000001000080000810004110100242001440001000080000240000022200500004048020100510008010000000820200808006000802002008002000040100041014010080240400014008880000204000020000021845000048090110000002000004000000001012281030a0000800000000000008200000000000010210000400000000003002004020d0000000000010280401000000001010040400020000040009000142800040400204002400000200010008000100000003020004422010000c02200120000001010000400004000000000000000000000000020820200000001000000000388c4000000020480000103211101000220000420068040000401000003e0402800342200080810100010200001404820a004119000008c4000020000408000002000200000102900540800012201010202000201402a400020100000a60000040000000000a80000000000000002008040000013000200000000080a00000800188802200e10015003800000000000000040002000001840200404002041003a00608000000910800400008100210008000018004000000420082044000100200041410088120040000004020084008020000400 ((((3909 : ℤ) * m 0 + (3766 : ℤ) * m 1 + (5667 : ℤ) * m 2 + (5700 : ℤ) * m 3) % (6300 : ℤ)).toNat) = true :=
  by
  rcases hArith 1187 hp h2 with ⟨valid, toJ, hM⟩
  set P0 := sieve45BasisModP 1187 h2 0
  set P1 := sieve45BasisModP 1187 h2 1
  set P2 := sieve45BasisModP 1187 h2 2
  set P3 := sieve45BasisModP 1187 h2 3
  have hkr_0 : sieve45LinComb 1187 (221) (0) (16133) (663) = s45Zero := by decide +kernel
  have hk0 : (221 : ℤ) • P0 + (0 : ℤ) • P1 + (16133 : ℤ) • P2 + (663 : ℤ) • P3 = 0 := by
    have h := hComb.2.2.2.2.1 1187 h2 valid toJ hM (221) (0) (16133) (663)
        (by decide) (by decide) (by decide) (by decide) (by rw [hkr_0]; decide)
    rw [hkr_0, hM.2.1] at h; exact h.2.symm
  have hkr_1 : sieve45LinComb 1187 (0) (663) (1326) (442) = s45Zero := by decide +kernel
  have hk1 : (0 : ℤ) • P0 + (663 : ℤ) • P1 + (1326 : ℤ) • P2 + (442 : ℤ) • P3 = 0 := by
    have h := hComb.2.2.2.2.1 1187 h2 valid toJ hM (0) (663) (1326) (442)
        (by decide) (by decide) (by decide) (by decide) (by rw [hkr_1]; decide)
    rw [hkr_1, hM.2.1] at h; exact h.2.symm
  have hkr_2 : sieve45LinComb 1187 (0) (0) (22100) (2210) = s45Zero := by decide +kernel
  have hk2 : (0 : ℤ) • P0 + (0 : ℤ) • P1 + (22100 : ℤ) • P2 + (2210 : ℤ) • P3 = 0 := by
    have h := hComb.2.2.2.2.1 1187 h2 valid toJ hM (0) (0) (22100) (2210)
        (by decide) (by decide) (by decide) (by decide) (by rw [hkr_2]; decide)
    rw [hkr_2, hM.2.1] at h; exact h.2.symm
  have hkr_3 : sieve45LinComb 1187 (0) (0) (0) (4641) = s45Zero := by decide +kernel
  have hk3 : (0 : ℤ) • P0 + (0 : ℤ) • P1 + (0 : ℤ) • P2 + (4641 : ℤ) • P3 = 0 := by
    have h := hComb.2.2.2.2.1 1187 h2 valid toJ hM (0) (0) (0) (4641)
        (by decide) (by decide) (by decide) (by decide) (by rw [hkr_3]; decide)
    rw [hkr_3, hM.2.1] at h; exact h.2.symm
  have hdge_0 : sieve45LinComb 1187 (0) (221) (1105) (221) = s45Deg2 120 1103 1104 220 := by
    decide +kernel
  have hdg_0 := hComb.2.2.2.2.1 1187 h2 valid toJ hM (0) (221) (1105) (221)
      (by decide) (by decide) (by decide) (by decide) (by rw [hdge_0]; decide)
  rw [hdge_0] at hdg_0
  have hvg0 : valid (s45Deg2 120 1103 1104 220) := hdg_0.1
  set g0 : J45 (ZMod 1187) := toJ (s45Deg2 120 1103 1104 220)
  have hg0_eq : g0 = (0 : ℤ) • P0 + (221 : ℤ) • P1 + (1105 : ℤ) • P2 + (221 : ℤ) • P3 := hdg_0.2
  have hord0 : (6300 : ℤ) • g0 = 0 := by
    have hlin : (6300 : ℤ) • g0 = (0 : ℤ) • ((221 : ℤ) • P0 + (0 : ℤ) • P1 + (16133 : ℤ) • P2 +
        (663 : ℤ) • P3) + (2100 : ℤ) • ((0 : ℤ) • P0 + (663 : ℤ) • P1 + (1326 : ℤ) • P2 +
        (442 : ℤ) • P3) + (189 : ℤ) • ((0 : ℤ) • P0 + (0 : ℤ) • P1 + (22100 : ℤ) • P2 +
        (2210 : ℤ) • P3) + (10 : ℤ) • ((0 : ℤ) • P0 + (0 : ℤ) • P1 + (0 : ℤ) • P2 +
        (4641 : ℤ) • P3) := by rw [hg0_eq]; module
    rw [hlin, hk0, hk1, hk2, hk3]; simp only [smul_zero, add_zero]
  set a0 : ℕ := (((3909 : ℤ) * m 0 + (3766 : ℤ) * m 1 + (5667 : ℤ) * m 2 +
      (5700 : ℤ) * m 3) % (6300 : ℤ)).toNat
  have ha0_lt : a0 < 6300 := by
    have hnn : 0 ≤ ((3909 : ℤ) * m 0 + (3766 : ℤ) * m 1 + (5667 : ℤ) * m 2 +
        (5700 : ℤ) * m 3) % (6300 : ℤ) := Int.emod_nonneg _ (by omega)
    have hlt : ((3909 : ℤ) * m 0 + (3766 : ℤ) * m 1 + (5667 : ℤ) * m 2 +
        (5700 : ℤ) * m 3) % (6300 : ℤ) < (6300 : ℤ) := Int.emod_lt_of_pos _ (by omega)
    omega
  have ha0_smul : ((3909 : ℤ) * m 0 + (3766 : ℤ) * m 1 + (5667 : ℤ) * m 2 +
      (5700 : ℤ) * m 3) • g0 = (a0 : ℤ) • g0 := by
    have hnn : 0 ≤ ((3909 : ℤ) * m 0 + (3766 : ℤ) * m 1 + (5667 : ℤ) * m 2 +
        (5700 : ℤ) * m 3) % (6300 : ℤ) := Int.emod_nonneg _ (by omega)
    have hca : (a0 : ℤ) = ((3909 : ℤ) * m 0 + (3766 : ℤ) * m 1 + (5667 : ℤ) * m 2 +
        (5700 : ℤ) * m 3) % (6300 : ℤ) := Int.toNat_of_nonneg hnn
    have hdiv := Int.mul_ediv_add_emod ((3909 : ℤ) * m 0 + (3766 : ℤ) * m 1 + (5667 : ℤ) * m 2 +
        (5700 : ℤ) * m 3) (6300 : ℤ)
    rw [← hdiv, add_zsmul, mul_comm (6300 : ℤ), mul_zsmul, hord0, smul_zero, zero_add, hca]
  have hphi_m : (221 : ℕ) • j45Point x y hy hs = (a0 : ℤ) • g0 := by
    have h1 : (221 : ℕ) • (m 0 • P0 + m 1 • P1 + m 2 • P2 + m 3 • P3) =
        (((3909 : ℤ) * m 0 + (3766 : ℤ) * m 1 + (5667 : ℤ) * m 2 + (5700 : ℤ) * m 3) • g0) +
        ((m 0) • ((221 : ℤ) • P0 + (0 : ℤ) • P1 + (16133 : ℤ) • P2 + (663 : ℤ) • P3) +
        ((-1303 : ℤ) * m 0 + (-1255 : ℤ) * m 1 + (-1889 : ℤ) * m 2 +
        (-1900 : ℤ) * m 3) • ((0 : ℤ) • P0 + (663 : ℤ) • P1 + (1326 : ℤ) • P2 + (442 : ℤ) • P3) +
        ((-118 : ℤ) * m 0 + (-113 : ℤ) * m 1 + (-170 : ℤ) * m 2 +
        (-171 : ℤ) * m 3) • ((0 : ℤ) • P0 + (0 : ℤ) • P1 + (22100 : ℤ) • P2 + (2210 : ℤ) • P3) +
        ((-6 : ℤ) * m 0 + (-6 : ℤ) * m 1 + (-9 : ℤ) * m 2 + (-9 : ℤ) * m 3) • ((0 : ℤ) • P0 +
        (0 : ℤ) • P1 + (0 : ℤ) • P2 + (4641 : ℤ) • P3)) := by
      rw [hg0_eq, ← natCast_zsmul]; module
    rw [hpt, h1, hk0, hk1, hk2, hk3, ha0_smul]; simp only [smul_zero, add_zero]
  have hnz_q2_chk : (sieve45DivCanonical 1187 (sieve45Nsmul 1187 3150 (s45Deg2 120 1103 1104 220))
      && !(sieve45DivEq (sieve45Nsmul 1187 3150 (s45Deg2 120 1103 1104 220)) s45Zero)) = true := by
        decide +kernel
  have hnz_q2 : (3150 : ℤ) • g0 ≠ 0 := by
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hnz_q2_chk
    have hne := hComb.2.1 1187 (sieve45Nsmul 1187 3150 (s45Deg2 120 1103 1104 220)) hnz_q2_chk.1
    rcases hComb.2.2.1 1187 h2 valid toJ hM 3150
        (by decide) (s45Deg2 120 1103 1104 220) hvg0 hne with ⟨hv, hj⟩
    intro h0; have hj0 : toJ (sieve45Nsmul 1187 3150 (s45Deg2 120 1103 1104 220)) = toJ s45Zero :=
      by rw [hj, hM.2.1, ← natCast_zsmul]; exact h0
    have heq := hM.2.2.2.2.2.1 _ s45Zero hv hM.1 hj0
    have h1 : sieve45DivEq (sieve45Nsmul 1187 3150 (s45Deg2 120 1103 1104 220)) s45Zero = true := by
      rw [heq]; rfl
    rw [h1] at hnz_q2_chk; cases hnz_q2_chk.2
  have hnz_q3_chk : (sieve45DivCanonical 1187 (sieve45Nsmul 1187 2100 (s45Deg2 120 1103 1104 220))
      && !(sieve45DivEq (sieve45Nsmul 1187 2100 (s45Deg2 120 1103 1104 220)) s45Zero)) = true := by
        decide +kernel
  have hnz_q3 : (2100 : ℤ) • g0 ≠ 0 := by
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hnz_q3_chk
    have hne := hComb.2.1 1187 (sieve45Nsmul 1187 2100 (s45Deg2 120 1103 1104 220)) hnz_q3_chk.1
    rcases hComb.2.2.1 1187 h2 valid toJ hM 2100
        (by decide) (s45Deg2 120 1103 1104 220) hvg0 hne with ⟨hv, hj⟩
    intro h0; have hj0 : toJ (sieve45Nsmul 1187 2100 (s45Deg2 120 1103 1104 220)) = toJ s45Zero :=
      by rw [hj, hM.2.1, ← natCast_zsmul]; exact h0
    have heq := hM.2.2.2.2.2.1 _ s45Zero hv hM.1 hj0
    have h1 : sieve45DivEq (sieve45Nsmul 1187 2100 (s45Deg2 120 1103 1104 220)) s45Zero = true := by
      rw [heq]; rfl
    rw [h1] at hnz_q3_chk; cases hnz_q3_chk.2
  have hnz_q5_chk : (sieve45DivCanonical 1187 (sieve45Nsmul 1187 1260 (s45Deg2 120 1103 1104 220))
      && !(sieve45DivEq (sieve45Nsmul 1187 1260 (s45Deg2 120 1103 1104 220)) s45Zero)) = true := by
        decide +kernel
  have hnz_q5 : (1260 : ℤ) • g0 ≠ 0 := by
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hnz_q5_chk
    have hne := hComb.2.1 1187 (sieve45Nsmul 1187 1260 (s45Deg2 120 1103 1104 220)) hnz_q5_chk.1
    rcases hComb.2.2.1 1187 h2 valid toJ hM 1260
        (by decide) (s45Deg2 120 1103 1104 220) hvg0 hne with ⟨hv, hj⟩
    intro h0; have hj0 : toJ (sieve45Nsmul 1187 1260 (s45Deg2 120 1103 1104 220)) = toJ s45Zero :=
      by rw [hj, hM.2.1, ← natCast_zsmul]; exact h0
    have heq := hM.2.2.2.2.2.1 _ s45Zero hv hM.1 hj0
    have h1 : sieve45DivEq (sieve45Nsmul 1187 1260 (s45Deg2 120 1103 1104 220)) s45Zero = true := by
      rw [heq]; rfl
    rw [h1] at hnz_q5_chk; cases hnz_q5_chk.2
  have hnz_q7_chk : (sieve45DivCanonical 1187 (sieve45Nsmul 1187 900 (s45Deg2 120 1103 1104 220)) &&
      !(sieve45DivEq (sieve45Nsmul 1187 900 (s45Deg2 120 1103 1104 220)) s45Zero)) = true := by
        decide +kernel
  have hnz_q7 : (900 : ℤ) • g0 ≠ 0 := by
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hnz_q7_chk
    have hne := hComb.2.1 1187 (sieve45Nsmul 1187 900 (s45Deg2 120 1103 1104 220)) hnz_q7_chk.1
    rcases hComb.2.2.1 1187 h2 valid toJ hM 900
        (by decide) (s45Deg2 120 1103 1104 220) hvg0 hne with ⟨hv, hj⟩
    intro h0; have hj0 : toJ (sieve45Nsmul 1187 900 (s45Deg2 120 1103 1104 220)) = toJ s45Zero := by
      rw [hj, hM.2.1, ← natCast_zsmul]; exact h0
    have heq := hM.2.2.2.2.2.1 _ s45Zero hv hM.1 hj0
    have h1 : sieve45DivEq (sieve45Nsmul 1187 900 (s45Deg2 120 1103 1104 220)) s45Zero = true := by
      rw [heq]; rfl
    rw [h1] at hnz_q7_chk; cases hnz_q7_chk.2
  have hq_fac : ∀ q : ℕ, q.Prime → q ∣ 6300 → q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 := by
    intro q hqp hqd
    have hle : q ≤ 6300 := Nat.le_of_dvd (by omega) hqd
    have hprod : 6300 = 2 * 2 * 3 * 3 * 5 * 5 * 7 := by decide
    rw [hprod] at hqd
    simp only [hqp.dvd_mul] at hqd
    rcases hqd with ((((((h0 | h1) | h2) | h3) | h4) | h5) | h6)
    · have hqeq : q = 2 := (Nat.prime_dvd_prime_iff_eq hqp (by norm_num)).mp h0
      omega
    · have hqeq : q = 2 := (Nat.prime_dvd_prime_iff_eq hqp (by norm_num)).mp h1
      omega
    · have hqeq : q = 3 := (Nat.prime_dvd_prime_iff_eq hqp (by norm_num)).mp h2
      omega
    · have hqeq : q = 3 := (Nat.prime_dvd_prime_iff_eq hqp (by norm_num)).mp h3
      omega
    · have hqeq : q = 5 := (Nat.prime_dvd_prime_iff_eq hqp (by norm_num)).mp h4
      omega
    · have hqeq : q = 5 := (Nat.prime_dvd_prime_iff_eq hqp (by norm_num)).mp h5
      omega
    · have hqeq : q = 7 := (Nat.prime_dvd_prime_iff_eq hqp (by norm_num)).mp h6
      omega
  have hker : ∀ d0 : ℕ, d0 < 6300 → (d0 : ℤ) • g0 = 0 → d0 = 0 := by
    intro d0 hd0 h0; by_contra hne
    set o0 := 6300 / Nat.gcd d0 6300
    have hg_dvd : Nat.gcd d0 6300 ∣ 6300 := Nat.gcd_dvd_right d0 6300
    have hg_lt : Nat.gcd d0 6300 < 6300 := lt_of_le_of_ne (Nat.le_of_dvd
        (by
            omega) hg_dvd) (fun heq => hne (Nat.eq_zero_of_dvd_of_lt (heq ▸ Nat.gcd_dvd_left d0
              6300) hd0))
    have ho_mul : o0 * Nat.gcd d0 6300 = 6300 := Nat.div_mul_cancel hg_dvd
    have ho_gt1 : 1 < o0 := by nlinarith
    obtain ⟨q, hqp, hqd⟩ := Nat.exists_prime_and_dvd (by omega : o0 ≠ 1)
    have hqs : q ∣ 6300 := dvd_trans hqd ⟨Nat.gcd d0 6300, ho_mul.symm⟩
    set t := o0 / q
    have hqt : q * t = o0 := Nat.mul_div_cancel' hqd
    have hsdvd : 6300 ∣ q * (t * d0) := by
      rcases Nat.gcd_dvd_left d0 6300 with ⟨k, hk⟩
      exact ⟨k, by
          calc q * (t * d0) = (q * t) * (Nat.gcd d0 6300 * k) := by (conv_lhs => rw [hk]); ring
        _ = (o0 * Nat.gcd d0 6300) * k := by rw [hqt]; ring
        _ = 6300 * k := by rw [ho_mul]⟩
    have hndvd : ¬ (6300 ∣ t * d0) := by
      intro ⟨k, hk⟩
      have hdvd_o : o0 ∣ t := by
        have hcop : Nat.Coprime (d0 / Nat.gcd d0 6300) o0 := by
          have hpos : 0 < Nat.gcd d0 6300 := Nat.gcd_pos_of_pos_right d0 (by omega)
          simpa [o0] using Nat.coprime_div_gcd_div_gcd hpos
        have hm : o0 ∣ t * (d0 / Nat.gcd d0 6300) := by
          have hpos : 0 < Nat.gcd d0 6300 := Nat.gcd_pos_of_pos_right d0 (by omega)
          refine ⟨k, ?_⟩
          have h1 : Nat.gcd d0 6300 * (t * (d0 / Nat.gcd d0 6300)) = Nat.gcd d0 6300 * (o0 * k) :=
              by
            calc Nat.gcd d0 6300 * (t * (d0 / Nat.gcd d0 6300)) =
                t * (Nat.gcd d0 6300 * (d0 / Nat.gcd d0 6300)) := by ring
              _ = t * d0 := by rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left d0 6300)]
              _ = 6300 * k := hk
              _ = (o0 * Nat.gcd d0 6300) * k := by rw [ho_mul]
              _ = Nat.gcd d0 6300 * (o0 * k) := by ring
          exact Nat.eq_of_mul_eq_mul_left hpos h1
        exact hcop.symm.dvd_of_dvd_mul_right hm
      have hle := Nat.le_of_dvd (by have := hqp.two_le; nlinarith) hdvd_o
      have := hqp.two_le; nlinarith
    set r0 := (t * d0) % 6300
    have hr0_lt : r0 < 6300 := Nat.mod_lt _ (by omega)
    have hr0_ne : r0 ≠ 0 := fun hz => hndvd (Nat.dvd_of_mod_eq_zero hz)
    have hr0_zero : (r0 : ℤ) • g0 = 0 := by
      have hdiv := Nat.div_add_mod (t * d0) 6300
      have htd : ((t * d0 : ℕ) : ℤ) • g0 = 0 := by push_cast; rw [mul_zsmul, h0, smul_zero]
      have hsp : ((t * d0 : ℕ) : ℤ) • g0 = ((6300 * ((t * d0) / 6300) : ℕ) : ℤ) • g0 +
          (r0 : ℤ) • g0 := by
        have hcast : ((t * d0 : ℕ) : ℤ) = ((6300 * ((t * d0) / 6300) : ℕ) : ℤ) + (r0 : ℤ) := by
          exact_mod_cast hdiv.symm
        rw [hcast, add_zsmul]
      rw [hsp] at htd; push_cast at htd; rw [mul_comm (6300 : ℤ), mul_zsmul, hord0, smul_zero,
          zero_add] at htd; exact htd
    have hqr0 : 6300 ∣ q * r0 := by
      have hdiv := Nat.div_add_mod (t * d0) 6300
      have h1 : q * (t * d0) = 6300 * (q * ((t * d0) / 6300)) + q * r0 := by
        calc q * (t * d0) = q * (6300 * ((t * d0) / 6300) + r0) := by conv_lhs => rw [← hdiv]
          _ = 6300 * (q * ((t * d0) / 6300)) + q * r0 := by ring
      exact (Nat.dvd_add_right ⟨q * ((t * d0) / 6300), rfl⟩).mp (h1 ▸ hsdvd)
    rcases hq_fac q hqp hqs with rfl | rfl | rfl | rfl
    · have hdvd_sq : 3150 ∣ r0 := Nat.dvd_of_mul_dvd_mul_left
        (by omega : 0 < 2) (by rw [show 2 * 3150 = 6300 by decide]; exact hqr0)
      rcases hdvd_sq with ⟨c, hc⟩
      have hc_pos : 0 < c := by omega
      have hc_lt : c < 2 := by omega
      have hinv : ∀ u < 2, 0 < u → ∃ k < 2, (k * u) % 2 = 1 := by decide
      rcases hinv c hc_lt hc_pos with ⟨k, _, hk⟩
      have h1 : (3150 : ℤ) • g0 = 0 := by
        have hkm : k * c = 2 * ((k * c) / 2) + 1 := by linarith [Nat.div_add_mod (k * c) 2]
        have h2 : (k : ℤ) • ((r0 : ℤ) • g0) = (((k * c) / 2 : ℕ) : ℤ) • ((6300 : ℤ) • g0) +
            (3150 : ℤ) • g0 := by
          have hrc : (r0 : ℤ) = (c : ℤ) * (3150 : ℤ) := by
            exact_mod_cast (by linarith : r0 = c * 3150)
          have hkmz : (k : ℤ) * (c : ℤ) = (2 : ℤ) * (((k * c) / 2 : ℕ) : ℤ) + 1 := by
            exact_mod_cast hkm
          have hqs_eq : (2 : ℤ) * (3150 : ℤ) = (6300 : ℤ) := by decide
          have hsc : (k : ℤ) * (r0 : ℤ) = (((k * c) / 2 : ℕ) : ℤ) * (6300 : ℤ) + (3150 : ℤ) := by
            calc (k : ℤ) * (r0 : ℤ) = ((k : ℤ) * (c : ℤ)) * (3150 : ℤ) := by rw [hrc]; ring
              _ = ((2 : ℤ) * (((k * c) / 2 : ℕ) : ℤ) + 1) * (3150 : ℤ) := by rw [hkmz]
              _ = (((k * c) / 2 : ℕ) : ℤ) * ((2 : ℤ) * (3150 : ℤ)) + (3150 : ℤ) := by ring
              _ = (((k * c) / 2 : ℕ) : ℤ) * (6300 : ℤ) + (3150 : ℤ) := by rw [hqs_eq]
          rw [← mul_zsmul, hsc, add_zsmul, mul_zsmul]
        rw [hr0_zero, smul_zero, hord0, smul_zero, zero_add] at h2; exact h2.symm
      exact hnz_q2 h1
    · have hdvd_sq : 2100 ∣ r0 := Nat.dvd_of_mul_dvd_mul_left
        (by omega : 0 < 3) (by rw [show 3 * 2100 = 6300 by decide]; exact hqr0)
      rcases hdvd_sq with ⟨c, hc⟩
      have hc_pos : 0 < c := by omega
      have hc_lt : c < 3 := by omega
      have hinv : ∀ u < 3, 0 < u → ∃ k < 3, (k * u) % 3 = 1 := by decide
      rcases hinv c hc_lt hc_pos with ⟨k, _, hk⟩
      have h1 : (2100 : ℤ) • g0 = 0 := by
        have hkm : k * c = 3 * ((k * c) / 3) + 1 := by linarith [Nat.div_add_mod (k * c) 3]
        have h2 : (k : ℤ) • ((r0 : ℤ) • g0) = (((k * c) / 3 : ℕ) : ℤ) • ((6300 : ℤ) • g0) +
            (2100 : ℤ) • g0 := by
          have hrc : (r0 : ℤ) = (c : ℤ) * (2100 : ℤ) := by
            exact_mod_cast (by linarith : r0 = c * 2100)
          have hkmz : (k : ℤ) * (c : ℤ) = (3 : ℤ) * (((k * c) / 3 : ℕ) : ℤ) + 1 := by
            exact_mod_cast hkm
          have hqs_eq : (3 : ℤ) * (2100 : ℤ) = (6300 : ℤ) := by decide
          have hsc : (k : ℤ) * (r0 : ℤ) = (((k * c) / 3 : ℕ) : ℤ) * (6300 : ℤ) + (2100 : ℤ) := by
            calc (k : ℤ) * (r0 : ℤ) = ((k : ℤ) * (c : ℤ)) * (2100 : ℤ) := by rw [hrc]; ring
              _ = ((3 : ℤ) * (((k * c) / 3 : ℕ) : ℤ) + 1) * (2100 : ℤ) := by rw [hkmz]
              _ = (((k * c) / 3 : ℕ) : ℤ) * ((3 : ℤ) * (2100 : ℤ)) + (2100 : ℤ) := by ring
              _ = (((k * c) / 3 : ℕ) : ℤ) * (6300 : ℤ) + (2100 : ℤ) := by rw [hqs_eq]
          rw [← mul_zsmul, hsc, add_zsmul, mul_zsmul]
        rw [hr0_zero, smul_zero, hord0, smul_zero, zero_add] at h2; exact h2.symm
      exact hnz_q3 h1
    · have hdvd_sq : 1260 ∣ r0 := Nat.dvd_of_mul_dvd_mul_left
        (by omega : 0 < 5) (by rw [show 5 * 1260 = 6300 by decide]; exact hqr0)
      rcases hdvd_sq with ⟨c, hc⟩
      have hc_pos : 0 < c := by omega
      have hc_lt : c < 5 := by omega
      have hinv : ∀ u < 5, 0 < u → ∃ k < 5, (k * u) % 5 = 1 := by decide
      rcases hinv c hc_lt hc_pos with ⟨k, _, hk⟩
      have h1 : (1260 : ℤ) • g0 = 0 := by
        have hkm : k * c = 5 * ((k * c) / 5) + 1 := by linarith [Nat.div_add_mod (k * c) 5]
        have h2 : (k : ℤ) • ((r0 : ℤ) • g0) = (((k * c) / 5 : ℕ) : ℤ) • ((6300 : ℤ) • g0) +
            (1260 : ℤ) • g0 := by
          have hrc : (r0 : ℤ) = (c : ℤ) * (1260 : ℤ) := by
            exact_mod_cast (by linarith : r0 = c * 1260)
          have hkmz : (k : ℤ) * (c : ℤ) = (5 : ℤ) * (((k * c) / 5 : ℕ) : ℤ) + 1 := by
            exact_mod_cast hkm
          have hqs_eq : (5 : ℤ) * (1260 : ℤ) = (6300 : ℤ) := by decide
          have hsc : (k : ℤ) * (r0 : ℤ) = (((k * c) / 5 : ℕ) : ℤ) * (6300 : ℤ) + (1260 : ℤ) := by
            calc (k : ℤ) * (r0 : ℤ) = ((k : ℤ) * (c : ℤ)) * (1260 : ℤ) := by rw [hrc]; ring
              _ = ((5 : ℤ) * (((k * c) / 5 : ℕ) : ℤ) + 1) * (1260 : ℤ) := by rw [hkmz]
              _ = (((k * c) / 5 : ℕ) : ℤ) * ((5 : ℤ) * (1260 : ℤ)) + (1260 : ℤ) := by ring
              _ = (((k * c) / 5 : ℕ) : ℤ) * (6300 : ℤ) + (1260 : ℤ) := by rw [hqs_eq]
          rw [← mul_zsmul, hsc, add_zsmul, mul_zsmul]
        rw [hr0_zero, smul_zero, hord0, smul_zero, zero_add] at h2; exact h2.symm
      exact hnz_q5 h1
    · have hdvd_sq : 900 ∣ r0 := Nat.dvd_of_mul_dvd_mul_left
        (by omega : 0 < 7) (by rw [show 7 * 900 = 6300 by decide]; exact hqr0)
      rcases hdvd_sq with ⟨c, hc⟩
      have hc_pos : 0 < c := by omega
      have hc_lt : c < 7 := by omega
      have hinv : ∀ u < 7, 0 < u → ∃ k < 7, (k * u) % 7 = 1 := by decide
      rcases hinv c hc_lt hc_pos with ⟨k, _, hk⟩
      have h1 : (900 : ℤ) • g0 = 0 := by
        have hkm : k * c = 7 * ((k * c) / 7) + 1 := by linarith [Nat.div_add_mod (k * c) 7]
        have h2 : (k : ℤ) • ((r0 : ℤ) • g0) = (((k * c) / 7 : ℕ) : ℤ) • ((6300 : ℤ) • g0) +
            (900 : ℤ) • g0 := by
          have hrc : (r0 : ℤ) = (c : ℤ) * (900 : ℤ) := by
            exact_mod_cast (by linarith : r0 = c * 900)
          have hkmz : (k : ℤ) * (c : ℤ) = (7 : ℤ) * (((k * c) / 7 : ℕ) : ℤ) + 1 := by
            exact_mod_cast hkm
          have hqs_eq : (7 : ℤ) * (900 : ℤ) = (6300 : ℤ) := by decide
          have hsc : (k : ℤ) * (r0 : ℤ) = (((k * c) / 7 : ℕ) : ℤ) * (6300 : ℤ) + (900 : ℤ) := by
            calc (k : ℤ) * (r0 : ℤ) = ((k : ℤ) * (c : ℤ)) * (900 : ℤ) := by rw [hrc]; ring
              _ = ((7 : ℤ) * (((k * c) / 7 : ℕ) : ℤ) + 1) * (900 : ℤ) := by rw [hkmz]
              _ = (((k * c) / 7 : ℕ) : ℤ) * ((7 : ℤ) * (900 : ℤ)) + (900 : ℤ) := by ring
              _ = (((k * c) / 7 : ℕ) : ℤ) * (6300 : ℤ) + (900 : ℤ) := by rw [hqs_eq]
          rw [← mul_zsmul, hsc, add_zsmul, mul_zsmul]
        rw [hr0_zero, smul_zero, hord0, smul_zero, zero_add] at h2; exact h2.symm
      exact hnz_q7 h1
  have hinj : ∀ u0 v0 : ℕ, u0 < 6300 → v0 < 6300 → (u0 : ℤ) • g0 = (v0 : ℤ) • g0 → u0 = v0 := by
    intro u0 v0 hu hv heq
    set d0 := (((u0 : ℤ) - (v0 : ℤ)) % (6300 : ℤ)).toNat
    have hnn : 0 ≤ ((u0 : ℤ) - (v0 : ℤ)) % (6300 : ℤ) := Int.emod_nonneg _ (by omega)
    have hlt : ((u0 : ℤ) - (v0 : ℤ)) % (6300 : ℤ) < (6300 : ℤ) := Int.emod_lt_of_pos _ (by omega)
    have hd0_lt : d0 < 6300 := by omega
    have hd0_z : (d0 : ℤ) • g0 = 0 := by
      have hca : (d0 : ℤ) = ((u0 : ℤ) - (v0 : ℤ)) % (6300 : ℤ) := Int.toNat_of_nonneg hnn
      have hdiv := Int.mul_ediv_add_emod ((u0 : ℤ) - (v0 : ℤ)) (6300 : ℤ)
      have hsub : ((u0 : ℤ) - (v0 : ℤ)) • g0 = 0 := by rw [sub_zsmul, heq, add_neg_cancel]
      rw [← hdiv, add_zsmul, mul_comm (6300 : ℤ), mul_zsmul, hord0, smul_zero, zero_add,
          ← hca] at hsub; exact hsub
    have hd0_eq := hker d0 hd0_lt hd0_z
    have hmod0 : ((u0 : ℤ) - (v0 : ℤ)) % (6300 : ℤ) = 0 := by omega
    have hdvd := Int.dvd_of_emod_eq_zero hmod0
    rcases hdvd with ⟨k, hk⟩; omega
  let stepAdd (a b : Sieve45Div) (w : Nat) : Sieve45Div :=
    match Nat.beq w 0 with
    | true => sieve45Add 1187 a b
    | false =>
      match a, b with
      | some (some (Sum.inr a2)), some (some (Sum.inr b2)) =>
        let r := sieve45HarleyWit 1187 a2 b2 w
        match Nat.beq r.1 1187 with | true => s45Invalid | false => s45Div2ToDiv r
      | _, _ => s45Invalid
  have hstepAdd : ∀ a b w, valid a → valid b → stepAdd a b w ≠ s45Invalid →
      valid (stepAdd a b w) ∧ toJ (stepAdd a b w) = toJ a + toJ b := by
    intro a b w hva hvb hne
    dsimp only [stepAdd] at hne ⊢
    cases hw0 : Nat.beq w 0 with
    | true => simp only [hw0] at hne ⊢; exact hM.2.2.2.2.2.2.2.2.1 a b hva hvb hne
    | false =>
      simp only [hw0] at hne ⊢
      cases a with | none => cases hne rfl | some a1 =>
      cases a1 with | none => cases hne rfl | some a2 =>
      cases a2 with | inl _ => cases hne rfl | inr a2 =>
      cases b with | none => cases hne rfl | some b1 =>
      cases b1 with | none => cases hne rfl | some b2 =>
      cases b2 with | inl _ => cases hne rfl | inr b2 =>
      dsimp only at hne ⊢
      cases hrp : Nat.beq (sieve45HarleyWit 1187 a2 b2 w).1 1187 with
      | true => simp only [hrp] at hne; exact absurd rfl hne
      | false =>
        simp only [hrp] at hne ⊢
        have hnep : (sieve45HarleyWit 1187 a2 b2 w).1 ≠ 1187 := fun heq => by
            rw [heq, Nat.beq_refl] at hrp; cases hrp
        exact hM.2.2.2.2.2.2.2.2.2.1 a2 b2 w hva hvb hnep
  let chkChain (step : Sieve45Div) : List (Sieve45Div × Nat) → Sieve45Div → Bool := fun l =>
    List.rec (fun _ => true) (fun hd _ ih cur =>
      let nxt := stepAdd cur step hd.2
      sieve45DivCanonical 1187 hd.1 && sieve45DivEq nxt hd.1 && ih hd.1) l
  have hchkChain : ∀ (step : Sieve45Div) (g : J45 (ZMod 1187)), valid step → toJ step = g →
      ∀ (l : List (Sieve45Div × Nat)) (cur : Sieve45Div) (k : ℕ),
        chkChain step l cur = true → valid cur → toJ cur = (k : ℤ) • g →
        ∀ i : ℕ, i < l.length → valid (l.getD i (s45Zero, 0)).1 ∧ toJ (l.getD i (s45Zero, 0)).1 =
          ((k + i + 1 : ℕ) : ℤ) • g := by
    intro step g hvs hjs l; induction l with
    | nil => intro _ _ _ _ _ i hi; simp at hi
    | cons hd tl ih =>
      intro cur k hchk hvc hjc i hi
      simp only [chkChain, Bool.and_eq_true] at hchk
      have heq : stepAdd cur step hd.2 = hd.1 := hComb.1 _ _ hchk.1.2
      have hne : stepAdd cur step hd.2 ≠ s45Invalid := by rw [heq]; exact hComb.2.1 1187 _ hchk.1.1
      rcases hstepAdd cur step hd.2 hvc hvs hne with ⟨hvn, hjn⟩
      rw [heq] at hvn hjn
      have hjn' : toJ hd.1 = ((k + 1 : ℕ) : ℤ) • g := by
        rw [hjn, hjc, hjs]; push_cast; rw [add_zsmul, one_zsmul]
      cases i with
      | zero => simpa using And.intro hvn hjn'
      | succ i' =>
        have hrec := ih hd.1 (k + 1) hchk.2 hvn hjn' i' (by simpa using hi)
        simpa [Nat.add_assoc, Nat.add_comm 1 i'] using hrec
  let babyTail : List (Sieve45Div × Nat) := [(s45Deg2 120 1103 1104 220, 0),
      (s45Deg2 291 363 998 764, 0), (s45Deg2 40 599 701 232, 735), (s45Deg2 891 639 420 890, 1000),
      (s45Deg2 899 661 58 1152, 334), (s45Deg2 388 710 81 950, 862), (s45Deg2 792 736 742 430,
      148), (s45Deg2 918 913 786 546, 492), (s45Deg2 349 494 44 1055, 303),
      (s45Deg2 656 680 381 199, 331), (s45Deg2 847 51 980 631, 74), (s45Deg2 201 48 710 153, 1109),
      (s45Deg2 245 872 989 857, 1069), (s45Deg2 642 1147 1178 561, 1161),
      (s45Deg2 511 1118 521 1019, 234), (s45Deg2 660 945 63 282, 992), (s45Deg2 977 250 747 216,
      1172), (s45Deg2 255 1180 55 347, 374), (s45Deg2 711 888 561 170, 517),
      (s45Deg2 1183 1139 213 1015, 299), (s45Deg2 346 134 112 950, 309), (s45Deg2 232 124 961 217,
      877), (s45Deg2 957 292 937 87, 184), (s45Deg2 435 124 1059 844, 204),
      (s45Deg2 435 682 357 605, 804), (s45Deg2 273 704 952 471, 433), (s45Deg2 921 151 1151 744,
      32), (s45Deg2 2 768 210 724, 631), (s45Deg2 541 716 178 738, 351), (s45Deg2 652 740 18 84,
      792), (s45Deg2 102 198 1043 1125, 449), (s45Deg2 169 51 134 396, 81),
      (s45Deg2 968 426 933 352, 818), (s45Deg2 347 531 479 465, 806), (s45Deg2 1015 734 829 1130,
      858), (s45Deg2 794 176 422 141, 732), (s45Deg2 316 265 1065 159, 948),
      (s45Deg2 346 370 989 940, 817), (s45Deg2 845 74 198 29, 376), (s45Deg2 814 42 899 714, 461),
      (s45Deg2 1116 588 137 734, 771), (s45Deg2 958 334 1143 714, 783), (s45Deg2 347 45 1036 126,
      132), (s45Deg2 525 1106 882 980, 82), (s45Deg2 1131 778 627 944, 223),
      (s45Deg2 1098 886 108 919, 190), (s45Deg2 107 810 35 525, 594), (s45Deg2 913 955 922 276,
      121), (s45Deg2 645 562 922 1067, 964), (s45Deg2 823 306 28 799, 310),
      (s45Deg2 386 866 368 1076, 268), (s45Deg2 306 478 111 996, 57), (s45Deg2 144 585 738 318,
      902), (s45Deg2 637 507 313 94, 663), (s45Deg2 1164 359 130 848, 18),
      (s45Deg2 609 813 501 521, 759), (s45Deg2 245 64 296 874, 613), (s45Deg2 1151 219 504 923,
      879), (s45Deg2 136 696 390 17, 814), (s45Deg2 579 219 612 620, 227),
      (s45Deg2 565 893 616 201, 1079), (s45Deg2 373 52 580 231, 308), (s45Deg2 633 432 118 552,
      1183), (s45Deg2 155 79 889 839, 351), (s45Deg2 949 430 910 1027, 383),
      (s45Deg2 1061 809 524 537, 835), (s45Deg2 621 239 391 650, 924), (s45Deg2 465 256 1080 370,
      9), (s45Deg2 607 689 310 111, 565), (s45Deg2 923 619 1180 956, 226), (s45Deg2 182 714 222 61,
      763), (s45Deg2 211 1048 1093 136, 823), (s45Deg2 725 926 852 903, 318),
      (s45Deg2 942 532 478 592, 32), (s45Deg2 588 112 351 608, 779), (s45Deg2 294 748 781 1042,
      834), (s45Deg2 980 624 1109 845, 1039), (s45Deg2 614 218 1043 1063, 417),
      (s45Deg2 272 899 258 1045, 593)]
  have hbaby_chk : chkChain (s45Deg2 120 1103 1104 220) babyTail s45Zero = true := by decide +kernel
  let getBaby (i : Nat) : Sieve45Div := match i with
  | 0 => s45Zero | j + 1 => (babyTail.getD j (s45Zero, 0)).1
  have hgetBaby : ∀ i : ℕ, i < 80 → valid (getBaby i) ∧ toJ (getBaby i) = (i : ℤ) • g0 := by
    intro i hi; cases i with
    | zero => exact ⟨hM.1, by simp only [getBaby, hM.2.1, Nat.cast_zero, zero_zsmul]⟩
    | succ j =>
      have h0z : toJ s45Zero = ((0 : ℕ) : ℤ) • g0 := by rw [hM.2.1, Nat.cast_zero, zero_zsmul]
      have :=
          hchkChain (s45Deg2 120 1103 1104 220) g0 hvg0 rfl babyTail s45Zero 0 hbaby_chk hM.1 h0z j
          (by simp only [babyTail, List.length_cons, List.length_nil]; omega)
      simpa only [getBaby, Nat.zero_add] using this
  have hstepB_chk : (sieve45DivCanonical 1187 (s45Deg2 316 802 72 903) && sieve45DivEq (stepAdd
      (getBaby 79) (s45Deg2 120 1103 1104 220) 83) (s45Deg2 316 802 72 903)) = true := by
        decide +kernel
  have hstepB_ok : valid (s45Deg2 316 802 72 903) ∧ toJ (s45Deg2 316 802 72 903) = (80 : ℤ) • g0 :=
      by
    simp only [Bool.and_eq_true] at hstepB_chk
    have heq := hComb.1 _ _ hstepB_chk.2
    have hne : stepAdd (getBaby 79) (s45Deg2 120 1103 1104 220) 83 ≠ s45Invalid := by
      rw [heq]; exact hComb.2.1 1187 _ hstepB_chk.1
    rcases hgetBaby 79 (by omega) with ⟨hvb, hjb⟩
    rcases hstepAdd (getBaby 79) (s45Deg2 120 1103 1104 220) 83 hvb hvg0 hne with ⟨hv, hj⟩
    rw [heq] at hv hj; refine ⟨hv, ?_⟩; rw [hj, hjb]; module
  let giantTail : List (Sieve45Div × Nat) := [(s45Deg2 316 802 72 903, 0),
      (s45Deg2 722 429 1135 614, 0), (s45Deg2 63 857 125 143, 190), (s45Deg2 873 872 200 195, 386),
      (s45Deg2 8 696 566 37, 406), (s45Deg2 756 887 938 169, 324), (s45Deg2 370 96 992 842, 582),
      (s45Deg2 860 479 443 982, 590), (s45Deg2 633 855 843 233, 861), (s45Deg2 967 1149 727 1155,
      661), (s45Deg2 184 823 273 851, 140), (s45Deg2 442 172 828 535, 59),
      (s45Deg2 441 922 464 985, 1055), (s45Deg2 974 76 990 813, 867), (s45Deg2 687 55 58 357, 734),
      (s45Deg2 1176 681 744 430, 431), (s45Deg2 734 761 752 1038, 901), (s45Deg2 91 386 571 955,
      59), (s45Deg2 931 970 301 669, 253), (s45Deg2 506 642 661 167, 1036),
      (s45Deg2 988 419 794 533, 1056), (s45Deg2 161 76 610 304, 996), (s45Deg2 669 207 135 1030,
      736), (s45Deg2 1124 931 284 1100, 661), (s45Deg2 797 898 524 0, 67),
      (s45Deg2 604 143 148 576, 465), (s45Deg2 1075 392 572 455, 972), (s45Deg2 531 233 22 336,
      1044), (s45Deg2 428 1152 335 868, 422), (s45Deg2 920 919 635 630, 955),
      (s45Deg2 792 249 880 1052, 701), (s45Deg2 1060 631 1007 212, 342), (s45Deg2 141 502 454 903,
      131), (s45Deg2 107 562 620 755, 584), (s45Deg2 91 172 65 474, 467), (s45Deg2 342 539 103 319,
      159), (s45Deg2 959 841 213 974, 19), (s45Deg2 831 321 375 787, 806),
      (s45Deg2 1082 792 359 1091, 878), (s45Deg2 145 850 241 377, 940), (s45Deg2 322 601 97 15,
      166), (s45Deg2 1020 849 596 0, 430), (s45Deg2 861 180 308 1097, 915),
      (s45Deg2 660 351 618 458, 251), (s45Deg2 441 336 499 239, 989), (s45Deg2 319 915 228 770,
      357), (s45Deg2 443 529 1059 731, 1168), (s45Deg2 843 89 486 241, 63),
      (s45Deg2 923 1157 10 514, 993), (s45Deg2 732 586 910 603, 1066), (s45Deg2 253 984 753 1075,
      1041), (s45Deg2 1079 1083 927 559, 465), (s45Deg2 943 394 948 839, 1180),
      (s45Deg2 934 290 1023 452, 633), (s45Deg2 339 50 567 80, 22), (s45Deg2 844 410 1047 706,
      467), (s45Deg2 515 469 1166 827, 173), (s45Deg2 1172 433 726 630, 1031),
      (s45Deg2 932 763 576 646, 659), (s45Deg2 233 39 168 127, 402), (s45Deg2 85 544 19 42, 806),
      (s45Deg2 476 758 971 1140, 296), (s45Deg2 1122 1160 620 931, 509), (s45Deg2 255 64 1072 644,
      259), (s45Deg2 797 911 829 1115, 1085), (s45Deg2 946 30 502 639, 876),
      (s45Deg2 76 581 782 398, 464), (s45Deg2 152 878 257 1070, 1016), (s45Deg2 390 1014 392 16,
      1008), (s45Deg2 524 1141 926 420, 647), (s45Deg2 571 637 425 121, 194),
      (s45Deg2 212 12 429 298, 220), (s45Deg2 327 1005 831 1163, 1129), (s45Deg2 653 1118 280 9,
      578), (s45Deg2 485 1117 1060 584, 340), (s45Deg2 811 1068 544 790, 55),
      (s45Deg2 301 115 978 140, 194), (s45Deg2 579 219 575 567, 622)]
  have hgiant_chk : chkChain (s45Deg2 316 802 72 903) giantTail s45Zero = true := by decide +kernel
  let getGiant (j : Nat) : Sieve45Div := match j with
  | 0 => s45Zero | k + 1 => (giantTail.getD k (s45Zero, 0)).1
  have hgetGiant : ∀ j : ℕ, j < 79 → valid (getGiant j) ∧ toJ (getGiant j) =
      ((80 * j : ℕ) : ℤ) • g0 := by
    intro j hj; cases j with
    | zero => exact ⟨hM.1, by simp only [getGiant, hM.2.1, mul_zero, Nat.cast_zero, zero_zsmul]⟩
    | succ k =>
      have h0z : toJ s45Zero = ((0 : ℕ) : ℤ) • ((80 : ℤ) • g0) := by
        rw [hM.2.1, Nat.cast_zero, zero_zsmul]
      have h1 :=
          hchkChain (s45Deg2 316 802 72 903) ((80 : ℤ) • g0) hstepB_ok.1 hstepB_ok.2 giantTail
          s45Zero 0 hgiant_chk hM.1 h0z k
          (by simp only [giantTail, List.length_cons, List.length_nil]; omega)
      refine ⟨h1.1, ?_⟩; simp only [getGiant]; rw [h1.2]; push_cast; module
  let bst : Sieve45NatBST :=
      BinaryTree.node 1062778764397 (BinaryTree.node 529641548179 (BinaryTree.node 271806035940
      (BinaryTree.node 173076505723 (BinaryTree.node 94104195649 (BinaryTree.node 48781413402
      (BinaryTree.node 33442521030 (BinaryTree.node 14348589571 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.node 43848394321 (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node 72066152632
      (BinaryTree.node 59693326701 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)))
      (BinaryTree.node 145200522030 (BinaryTree.node 140172366910 (BinaryTree.node 139822716175
      (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 158570372834
      (BinaryTree.node 155402759618 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))))
      (BinaryTree.node 215381105835 (BinaryTree.node 197912773421 (BinaryTree.node 190681584766
      (BinaryTree.node 178182912899 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))
      (BinaryTree.node 214100933795 (BinaryTree.node 213937573242 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.nil))) (BinaryTree.node 257022047663 (BinaryTree.node 233556371718
      (BinaryTree.node 222348957618 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))
      (BinaryTree.node 271481810294 (BinaryTree.node 267983597222 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.nil))))) (BinaryTree.node 383812239721 (BinaryTree.node 313737662714
      (BinaryTree.node 290820980567 (BinaryTree.node 280232015940 (BinaryTree.node 279590212547
      (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node 287839877054 (BinaryTree.nil)
      (BinaryTree.nil))) (BinaryTree.node 309763214280 (BinaryTree.node 291706368276
      (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node 347877868927
      (BinaryTree.node 336260858533 (BinaryTree.node 328772527307 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.nil)) (BinaryTree.node 373733230507 (BinaryTree.node 369401357845 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.nil)))) (BinaryTree.node 471571744336 (BinaryTree.node
      430167327334 (BinaryTree.node 397930321953 (BinaryTree.node 389640713094 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 458707733836 (BinaryTree.node
      442432974176 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node
      491331851310 (BinaryTree.node 489420446227 (BinaryTree.node 482406710877 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 529373992435 (BinaryTree.node
      520257313364 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)))))) (BinaryTree.node
      760021210912 (BinaryTree.node 632131573130 (BinaryTree.node 598166282545 (BinaryTree.node
      574436077816 (BinaryTree.node 534713557167 (BinaryTree.node 533657511669 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.node 543565756884 (BinaryTree.nil) (BinaryTree.nil)))
      (BinaryTree.node 585210844441 (BinaryTree.node 579439433593 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.nil))) (BinaryTree.node 621824797601 (BinaryTree.node 616713833713
      (BinaryTree.node 613971861145 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))
      (BinaryTree.node 623940610198 (BinaryTree.node 621922091779 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.nil)))) (BinaryTree.node 716322350935 (BinaryTree.node 698583715084
      (BinaryTree.node 690387379823 (BinaryTree.node 647908506959 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.nil)) (BinaryTree.node 701539185431 (BinaryTree.node 699695575263 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node 741247074791 (BinaryTree.node
      740314045279 (BinaryTree.node 733474277332 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.nil)) (BinaryTree.node 756793094305 (BinaryTree.node 742803914713 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.nil))))) (BinaryTree.node 863602237178 (BinaryTree.node
      809463035050 (BinaryTree.node 794839288538 (BinaryTree.node 793352953794 (BinaryTree.node
      790199361144 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node
      808473048424 (BinaryTree.node 795960790458 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.nil))) (BinaryTree.node 837010491075 (BinaryTree.node 811747941249
      (BinaryTree.node 811177775674 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))
      (BinaryTree.node 841898756321 (BinaryTree.node 841698814036 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.nil)))) (BinaryTree.node 949486737763 (BinaryTree.node 906072202891
      (BinaryTree.node 896016933776 (BinaryTree.node 882724606939 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.nil)) (BinaryTree.node 947478045673 (BinaryTree.node 909015118439 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node 974529139891 (BinaryTree.node
      954466875551 (BinaryTree.node 952940616001 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.nil)) (BinaryTree.node 1050132900669 (BinaryTree.node 1033930972059
      (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))))))) (BinaryTree.node 1497450409649
      (BinaryTree.node 1252628667813 (BinaryTree.node 1175692145664 (BinaryTree.node 1144970806159
      (BinaryTree.node 1077854691647 (BinaryTree.node 1071074029808 (BinaryTree.node 1070472901319
      (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node 1072636572559 (BinaryTree.nil)
      (BinaryTree.nil))) (BinaryTree.node 1110039559727 (BinaryTree.node 1090851985034
      (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node 1149860785773
      (BinaryTree.node 1148440515694 (BinaryTree.node 1145171011070 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 1173950501568 (BinaryTree.node
      1163285703367 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)))) (BinaryTree.node
      1211140058548 (BinaryTree.node 1190908890848 (BinaryTree.node 1178397859374 (BinaryTree.node
      1177406835586 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node
      1196670010016 (BinaryTree.node 1192030467576 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.nil))) (BinaryTree.node 1244067179967 (BinaryTree.node 1239985714071
      (BinaryTree.node 1230077053157 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))
      (BinaryTree.node 1246556606979 (BinaryTree.node 1245624161535 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.nil))))) (BinaryTree.node 1365044673349 (BinaryTree.node
      1327169649374 (BinaryTree.node 1301841282262 (BinaryTree.node 1287173653627 (BinaryTree.node
      1253395110084 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node 1296483574553
      (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node 1325334679954 (BinaryTree.node
      1302144976705 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node
      1350621684576 (BinaryTree.node 1350295192327 (BinaryTree.node 1336325740344 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 1364947529805 (BinaryTree.node
      1351997841780 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)))) (BinaryTree.node
      1412434480256 (BinaryTree.node 1378186538251 (BinaryTree.node 1372898923305 (BinaryTree.node
      1365169675310 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node
      1401660474995 (BinaryTree.node 1388704973189 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.nil))) (BinaryTree.node 1456044633926 (BinaryTree.node 1443151881767
      (BinaryTree.node 1441041779725 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))
      (BinaryTree.node 1457495687991 (BinaryTree.node 1457227835515 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.nil)))))) (BinaryTree.node 1772770072107 (BinaryTree.node
      1696050576841 (BinaryTree.node 1632135858731 (BinaryTree.node 1556702855408 (BinaryTree.node
      1510961982363 (BinaryTree.node 1504464369663 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.node 1528163109782 (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node
      1620338625247 (BinaryTree.node 1585753981532 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.nil))) (BinaryTree.node 1677108452082 (BinaryTree.node 1673978364643
      (BinaryTree.node 1658098145613 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))
      (BinaryTree.node 1695163481548 (BinaryTree.node 1680083487685 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.nil)))) (BinaryTree.node 1715387605618 (BinaryTree.node
      1707278774681 (BinaryTree.node 1706638416284 (BinaryTree.node 1699029412198 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 1715063705524 (BinaryTree.node
      1709609186451 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node
      1727475235748 (BinaryTree.node 1719355892042 (BinaryTree.node 1718886332600 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 1753312604188 (BinaryTree.node
      1729848340681 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))))) (BinaryTree.node
      1828300083602 (BinaryTree.node 1793136261369 (BinaryTree.node 1788957201415 (BinaryTree.node
      1784374242813 (BinaryTree.node 1772933592362 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.nil)) (BinaryTree.node 1792445388791 (BinaryTree.node 1789987583316
      (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node 1808686926707
      (BinaryTree.node 1800790007661 (BinaryTree.node 1794250669584 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 1820649355811 (BinaryTree.node
      1813792726843 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)))) (BinaryTree.node
      1914803166910 (BinaryTree.node 1847047909971 (BinaryTree.node 1841669646480 (BinaryTree.node
      1831467195010 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node
      1914224967268 (BinaryTree.node 1892765841669 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.nil))) (BinaryTree.node 1938087671068 (BinaryTree.node 1928408713473
      (BinaryTree.node 1927177472495 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))
      (BinaryTree.node 1972674452958 (BinaryTree.node 1971211607691 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.nil)))))))
  let bstW : BinaryTree (Nat × Nat × Nat) := BinaryTree.node (1062778764397, 5516,
      333) (BinaryTree.node (529641548179, 5651, 502) (BinaryTree.node (271806035940, 1443,
      159) (BinaryTree.node (173076505723, 2457, 292) (BinaryTree.node (94104195649, 5215,
      466) (BinaryTree.node (48781413402, 39, 0) (BinaryTree.node (33442521030, 127,
      325) (BinaryTree.node (14348589571, 4738,
      282) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node (43848394321, 1989,
      636) (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node (72066152632, 3320,
      444) (BinaryTree.node (59693326701, 600,
      185) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node (145200522030,
      5883, 772) (BinaryTree.node (140172366910, 2227, 1145) (BinaryTree.node (139822716175, 2623,
      192) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (158570372834,
      3918, 1130) (BinaryTree.node (155402759618, 1454,
      726) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)))) (BinaryTree.node (215381105835,
      2111, 381) (BinaryTree.node (197912773421, 3603, 1044) (BinaryTree.node (190681584766, 5228,
      1152) (BinaryTree.node (178182912899, 2477,
      655) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (214100933795,
      1691, 835) (BinaryTree.node (213937573242, 1033,
      214) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node (257022047663,
      6164, 20) (BinaryTree.node (233556371718, 3038, 1132) (BinaryTree.node (222348957618, 4841,
      278) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (271481810294,
      1131, 837) (BinaryTree.node (267983597222, 6235,
      737) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))))) (BinaryTree.node (383812239721,
      2372, 921) (BinaryTree.node (313737662714, 3496, 187) (BinaryTree.node (290820980567, 4048,
      425) (BinaryTree.node (280232015940, 1600, 0) (BinaryTree.node (279590212547, 2998,
      1063) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node (287839877054, 635,
      752) (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node (309763214280, 1207,
      785) (BinaryTree.node (291706368276, 492,
      503) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node (347877868927,
      3797, 130) (BinaryTree.node (336260858533, 3670, 930) (BinaryTree.node (328772527307, 486,
      468) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (373733230507,
      1608, 1127) (BinaryTree.node (369401357845, 1428,
      776) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)))) (BinaryTree.node (471571744336,
      6181, 865) (BinaryTree.node (430167327334, 5667, 281) (BinaryTree.node (397930321953, 6294,
      823) (BinaryTree.node (389640713094, 4425,
      66) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (458707733836,
      3834, 341) (BinaryTree.node (442432974176, 3133,
      597) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node (491331851310,
      5728, 625) (BinaryTree.node (489420446227, 371, 1020) (BinaryTree.node (482406710877, 3464,
      627) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (529373992435,
      5686, 1123) (BinaryTree.node (520257313364, 4718,
      354) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)))))) (BinaryTree.node (760021210912,
      5029, 742) (BinaryTree.node (632131573130, 5750, 178) (BinaryTree.node (598166282545, 3097,
      20) (BinaryTree.node (574436077816, 6158, 250) (BinaryTree.node (534713557167, 3980,
      936) (BinaryTree.node (533657511669, 2880,
      0) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node (543565756884, 3445,
      236) (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node (585210844441, 930,
      789) (BinaryTree.node (579439433593, 1323,
      66) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node (621824797601,
      3430, 751) (BinaryTree.node (616713833713, 5283, 376) (BinaryTree.node (613971861145, 1006,
      1146) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (623940610198,
      5782, 1186) (BinaryTree.node (621922091779, 1940,
      1043) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)))) (BinaryTree.node (716322350935,
      1165, 930) (BinaryTree.node (698583715084, 4412, 742) (BinaryTree.node (690387379823, 3121,
      1168) (BinaryTree.node (647908506959, 3006,
      96) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (701539185431,
      4368, 543) (BinaryTree.node (699695575263, 3341,
      826) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node (741247074791,
      6135, 58) (BinaryTree.node (740314045279, 2721, 600) (BinaryTree.node (733474277332, 628,
      393) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (756793094305,
      1445, 872) (BinaryTree.node (742803914713, 4176,
      1152) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))))) (BinaryTree.node (863602237178,
      1565, 803) (BinaryTree.node (809463035050, 1488, 376) (BinaryTree.node (794839288538, 359,
      430) (BinaryTree.node (793352953794, 327, 742) (BinaryTree.node (790199361144, 4328,
      143) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (808473048424,
      887, 653) (BinaryTree.node (795960790458, 1777,
      680) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node (837010491075,
      4239, 850) (BinaryTree.node (811747941249, 5445, 504) (BinaryTree.node (811177775674, 176,
      715) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (841898756321,
      3028, 525) (BinaryTree.node (841698814036, 5219,
      321) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)))) (BinaryTree.node (949486737763,
      5768, 181) (BinaryTree.node (906072202891, 2617, 581) (BinaryTree.node (896016933776, 2978,
      983) (BinaryTree.node (882724606939, 885,
      119) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (947478045673,
      1114, 127) (BinaryTree.node (909015118439, 1639,
      1183) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node (974529139891,
      102, 13) (BinaryTree.node (954466875551, 5099, 890) (BinaryTree.node (952940616001, 4966,
      421) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (1050132900669,
      3366, 747) (BinaryTree.node (1033930972059, 1334,
      155) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))))))) (BinaryTree.node
      (1497450409649, 5929, 549) (BinaryTree.node (1252628667813, 4333,
      453) (BinaryTree.node (1175692145664, 6124, 728) (BinaryTree.node (1144970806159, 3272,
      1095) (BinaryTree.node (1077854691647, 4661, 1102) (BinaryTree.node (1071074029808, 3882,
      2) (BinaryTree.node (1070472901319, 5467,
      1057) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node (1072636572559, 2448,
      589) (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node (1110039559727, 205,
      558) (BinaryTree.node (1090851985034, 3322,
      598) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node (1149860785773,
      2061, 424) (BinaryTree.node (1148440515694, 1642, 1030) (BinaryTree.node (1145171011070,
      1081,
      660) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (1173950501568,
      1429, 204) (BinaryTree.node (1163285703367, 1462,
      208) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)))) (BinaryTree.node (1211140058548,
      1527, 229) (BinaryTree.node (1190908890848, 4523, 30) (BinaryTree.node (1178397859374, 5413,
      255) (BinaryTree.node (1177406835586, 4812,
      606) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (1196670010016,
      1972, 956) (BinaryTree.node (1192030467576, 5941,
      92) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node (1244067179967,
      2124, 655) (BinaryTree.node (1239985714071, 5527, 152) (BinaryTree.node (1230077053157, 4855,
      630) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (1246556606979,
      3579, 834) (BinaryTree.node (1245624161535, 165,
      367) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))))) (BinaryTree.node (1365044673349,
      2870, 856) (BinaryTree.node (1327169649374, 3588, 399) (BinaryTree.node (1301841282262, 1088,
      1001) (BinaryTree.node (1287173653627, 2959, 936) (BinaryTree.node (1253395110084, 5672,
      234) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node (1296483574553, 3179,
      236) (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node (1325334679954, 4305,
      272) (BinaryTree.node (1302144976705, 2450,
      550) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node (1350621684576,
      4899, 849) (BinaryTree.node (1350295192327, 6001, 422) (BinaryTree.node (1336325740344, 50,
      0) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (1364947529805,
      4360, 994) (BinaryTree.node (1351997841780, 368,
      354) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)))) (BinaryTree.node (1412434480256,
      142, 582) (BinaryTree.node (1378186538251, 1417, 289) (BinaryTree.node (1372898923305, 5294,
      632) (BinaryTree.node (1365169675310, 5247,
      319) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (1401660474995,
      5370, 3) (BinaryTree.node (1388704973189, 3203,
      198) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node (1456044633926,
      6074, 1004) (BinaryTree.node (1443151881767, 707, 97) (BinaryTree.node (1441041779725, 116,
      420) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (1457495687991,
      614, 3) (BinaryTree.node (1457227835515, 649,
      650) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)))))) (BinaryTree.node (1772770072107,
      4609, 700) (BinaryTree.node (1696050576841, 2252, 58) (BinaryTree.node (1632135858731, 2038,
      1031) (BinaryTree.node (1556702855408, 633, 381) (BinaryTree.node (1510961982363, 616,
      1092) (BinaryTree.node (1504464369663, 2836,
      1115) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node (1528163109782, 2466,
      568) (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node (1620338625247, 4904,
      397) (BinaryTree.node (1585753981532, 5005,
      211) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node (1677108452082,
      5093, 21) (BinaryTree.node (1673978364643, 1616, 571) (BinaryTree.node (1658098145613, 5814,
      102) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (1695163481548,
      5808, 825) (BinaryTree.node (1680083487685, 1380,
      721) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)))) (BinaryTree.node (1715387605618,
      5169, 1118) (BinaryTree.node (1707278774681, 3302, 871) (BinaryTree.node (1706638416284,
      4700, 594) (BinaryTree.node (1699029412198, 5665,
      424) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (1715063705524,
      4857, 441) (BinaryTree.node (1709609186451, 3078,
      865) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node (1727475235748,
      2937, 724) (BinaryTree.node (1719355892042, 3540, 656) (BinaryTree.node (1718886332600, 65,
      0) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (1753312604188,
      3262, 1050) (BinaryTree.node (1729848340681, 136,
      1078) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))))) (BinaryTree.node (1828300083602,
      2382, 63) (BinaryTree.node (1793136261369, 1649, 129) (BinaryTree.node (1788957201415, 2697,
      373) (BinaryTree.node (1784374242813, 601, 760) (BinaryTree.node (1772933592362, 5267,
      20) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (1792445388791,
      4542, 547) (BinaryTree.node (1789987583316, 1783,
      438) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node (1808686926707,
      3823, 300) (BinaryTree.node (1800790007661, 6231, 879) (BinaryTree.node (1794250669584, 1584,
      659) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (1820649355811,
      4288, 565) (BinaryTree.node (1813792726843, 3843,
      928) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)))) (BinaryTree.node (1914803166910,
      2980, 999) (BinaryTree.node (1847047909971, 3677, 578) (BinaryTree.node (1841669646480, 417,
      878) (BinaryTree.node (1831467195010, 4846,
      293) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (1914224967268,
      4359, 904) (BinaryTree.node (1892765841669, 1085,
      157) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node (1938087671068,
      6261, 805) (BinaryTree.node (1928408713473, 5997, 808) (BinaryTree.node (1927177472495, 5700,
      892) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (1972674452958,
      5061, 628) (BinaryTree.node (1971211607691, 2293,
      384) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)))))))
  let chkBST : BinaryTree Nat → BinaryTree (Nat × Nat × Nat) → Bool := fun t =>
    @BinaryTree.rec Nat (fun _ => BinaryTree (Nat × Nat × Nat) → Bool)
      (fun tw => match tw with | BinaryTree.nil => true | _ => false)
      (fun pk _ _ ihl ihr tw => match tw with
        | BinaryTree.node (pk', c0, w0) lw rw =>
          let dc := stepAdd (getGiant (c0 / 80)) (getBaby (c0 % 80)) w0
          Nat.beq pk pk' && Nat.blt c0 6300 && Nat.testBit
            0x4400008020022088848000000000200010404800801000144208001400000040030010000220801020000400200200000020c009800004800004028041100000c0014020400021000000104140414e00080221000000000800200000000080198010004020080008002020000002200000000084000000000000000000400850082028880010088000120100028000000024008400082000000020004220600100a000a2020050000081000081810a000000010280421000001001000040080084000409034011108000000020000000002462080000000000010041080a008020000024002000000502021040000400810180001029000c422881100004000011800000000400000900000000004000400000000010140041200000000000004010000000000000004020100024001400200804008040002200000040001081000000000014002040000000000000002a081028911000001000080000810004110100242001440001000080000240000022200500004048020100510008010000000820200808006000802002008002000040100041014010080240400014008880000204000020000021845000048090110000002000004000000001012281030a0000800000000000008200000000000010210000400000000003002004020d0000000000010280401000000001010040400020000040009000142800040400204002400000200010008000100000003020004422010000c02200120000001010000400004000000000000000000000000020820200000001000000000388c4000000020480000103211101000220000420068040000401000003e0402800342200080810100010200001404820a004119000008c4000020000408000002000200000102900540800012201010202000201402a400020100000a60000040000000000a80000000000000002008040000013000200000000080a00000800188802200e10015003800000000000000040002000001840200404002041003a00608000000910800400008100210008000018004000000420082044000100200041410088120040000004020084008020000400 c0 &&
            sieve45DivCanonical 1187 dc && Nat.beq (sieve45DivPack 1187 dc) pk && ihl lw && ihr rw
        | BinaryTree.nil => false) t
  have hbstW_ok : chkBST bst bstW = true := by decide +kernel
  have hbst_map : ∀ t tw, chkBST t tw = true → ∀ pk, sieve45BSTMem t pk = true →
      ∃ c0 : ℕ, c0 <
        6300 ∧ Nat.testBit
        0x4400008020022088848000000000200010404800801000144208001400000040030010000220801020000400200200000020c009800004800004028041100000c0014020400021000000104140414e00080221000000000800200000000080198010004020080008002020000002200000000084000000000000000000400850082028880010088000120100028000000024008400082000000020004220600100a000a2020050000081000081810a000000010280421000001001000040080084000409034011108000000020000000002462080000000000010041080a008020000024002000000502021040000400810180001029000c422881100004000011800000000400000900000000004000400000000010140041200000000000004010000000000000004020100024001400200804008040002200000040001081000000000014002040000000000000002a081028911000001000080000810004110100242001440001000080000240000022200500004048020100510008010000000820200808006000802002008002000040100041014010080240400014008880000204000020000021845000048090110000002000004000000001012281030a0000800000000000008200000000000010210000400000000003002004020d0000000000010280401000000001010040400020000040009000142800040400204002400000200010008000100000003020004422010000c02200120000001010000400004000000000000000000000000020820200000001000000000388c4000000020480000103211101000220000420068040000401000003e0402800342200080810100010200001404820a004119000008c4000020000408000002000200000102900540800012201010202000201402a400020100000a60000040000000000a80000000000000002008040000013000200000000080a00000800188802200e10015003800000000000000040002000001840200404002041003a00608000000910800400008100210008000018004000000420082044000100200041410088120040000004020084008020000400 c0 = true ∧
        ∃ dc : Sieve45Div, valid dc ∧ toJ dc = (c0 : ℤ) • g0 ∧ sieve45DivPack 1187 dc = pk := by
    intro t; induction t with
    | nil => intro _ _ pk hmem; cases hmem
    | node v l r ihl ihr =>
      intro tw hchk pk hmem; cases tw with
      | nil => cases hchk
      | node wv lw rw =>
        rcases wv with ⟨pk', c0, w0⟩
        simp only [chkBST, Bool.and_eq_true] at hchk
        simp only [sieve45BSTMem] at hmem
        cases hbeq : Nat.beq pk v with
        | true =>
          have hpkv : pk = v := Nat.eq_of_beq_eq_true hbeq
          have hc0_lt : c0 < 6300 := Nat.blt_eq.mp hchk.1.1.1.1.1.2
          have hg_lt : c0 / 80 < 79 := by omega
          have hb_lt : c0 % 80 < 80 := Nat.mod_lt _ (by omega)
          rcases hgetGiant (c0 / 80) hg_lt with ⟨hvg, hjg⟩
          rcases hgetBaby (c0 % 80) hb_lt with ⟨hvb, hjb⟩
          have hne := hComb.2.1 1187 _ hchk.1.1.1.2
          rcases hstepAdd _ _ w0 hvg hvb hne with ⟨hvd, hjd⟩
          refine ⟨c0, hc0_lt, hchk.1.1.1.1.2, _, hvd, ?_,
              (Nat.eq_of_beq_eq_true hchk.1.1.2).trans hpkv.symm⟩
          have hcast : ((80 * (c0 / 80) : ℕ) : ℤ) + ((c0 % 80 : ℕ) : ℤ) = (c0 : ℤ) := by
            exact_mod_cast Nat.div_add_mod c0 80
          rw [hjd, hjg, hjb, ← add_zsmul, hcast]
        | false =>
          rw [hbeq] at hmem; cases hblt : Nat.blt pk v with
          | true => rw [hblt] at hmem; exact ihl lw hchk.1.2 pk hmem
          | false => rw [hblt] at hmem; exact ihr rw hchk.2 pk hmem
  have hyt_0 : sieve45CheckM1Tree 1187 221 475 true bst 0 ([(true,
      0x1ff00f50000000001330113012d000000080019000500050005), (true,
      0xd9000001b100000000015e0000022101360000002e018001b1000000000219), (true,
      0xcf000000000000002f000001a2000000cb00000000000001de000000000000), (true,
      0xa0227002900000000000000000038000001df000000000236000001e90000)]) = true := by decide +kernel
  have hytlen_0 : sieve45YTreeLen ([(true, 0x1ff00f50000000001330113012d000000080019000500050005),
      (true, 0xd9000001b100000000015e0000022101360000002e018001b1000000000219), (true,
      0xcf000000000000002f000001a2000000cb00000000000001de000000000000), (true,
      0xa0227002900000000000000000038000001df000000000236000001e90000)]) = 64 := by decide
  have hyt_1 : sieve45CheckM1Tree 1187 221 475 true bst 64 ([(true,
      0xb6000000000000010b000001e90000020200e300020000000000000037), (true,
      0xa8000000000000000000000000018e0000022a022b0000000001db0000), (true,
      0x18d005001d1001e01b1000b00fa0000000d0122000000c40141000000c30180), (true,
      0x12800000222000000000000016902180000008702450000000e0000015a0000)]) = true := by
        decide +kernel
  have hytlen_1 : sieve45YTreeLen ([(true,
      0xb6000000000000010b000001e90000020200e300020000000000000037), (true,
      0xa8000000000000000000000000018e0000022a022b0000000001db0000), (true,
      0x18d005001d1001e01b1000b00fa0000000d0122000000c40141000000c30180), (true,
      0x12800000222000000000000016902180000008702450000000e0000015a0000)]) = 64 := by decide
  have hyt_2 : sieve45CheckM1Tree 1187 221 475 true bst 128 ([(true,
      0x97000001d6001b008700da0101000001260178000001c70000000000f40000), (true,
      0x7401d800000000023e00000000000000ec0176000000000000000000000000), (true,
      0x4a023000cc0000000001aa00ab0000020101850000016101c40000023a0000), (true,
      0x1fc0145008d005e00140000022d0000000000a20094000000000000)]) = true := by decide +kernel
  have hytlen_2 : sieve45YTreeLen ([(true,
      0x97000001d6001b008700da0101000001260178000001c70000000000f40000), (true,
      0x7401d800000000023e00000000000000ec0176000000000000000000000000), (true,
      0x4a023000cc0000000001aa00ab0000020101850000016101c40000023a0000), (true,
      0x1fc0145008d005e00140000022d0000000000a20094000000000000)]) = 64 := by decide
  have hyt_3 : sieve45CheckM1Tree 1187 221 475 true bst 192 ([(true,
      0x1cb01eb00000000000000000000000001860000000000000000020100000000), (true,
      0x1b8001f012d01930183000000000149000000000070000001400000000000e4), (true,
      0xd400000000025100000000000000000031024a006300330000001600000047), (true,
      0xe20000000000ff000000b1002d01d20000005501a0000000000172)]) = true := by decide +kernel
  have hytlen_3 : sieve45YTreeLen ([(true,
      0x1cb01eb00000000000000000000000001860000000000000000020100000000), (true,
      0x1b8001f012d01930183000000000149000000000070000001400000000000e4), (true,
      0xd400000000025100000000000000000031024a006300330000001600000047), (true,
      0xe20000000000ff000000b1002d01d20000005501a0000000000172)]) = 64 := by decide
  have hyt_4 : sieve45CheckM1Tree 1187 221 475 true bst 256 ([(true,
      0xaf006c0076013c017000000000023d020401d50000013e0085007a010b), (true,
      0x9001c80000014200f0000000000142000201bf019100000000000000000000), (true,
      0x1170000000000f4001900000000000000cc014500000000006a01030000), (true,
      0x9500e70000006a011c00690000000000ca017c000000000000020900000000)]) = true := by
        decide +kernel
  have hytlen_4 : sieve45YTreeLen ([(true,
      0xaf006c0076013c017000000000023d020401d50000013e0085007a010b), (true,
      0x9001c80000014200f0000000000142000201bf019100000000000000000000), (true,
      0x1170000000000f4001900000000000000cc014500000000006a01030000), (true,
      0x9500e70000006a011c00690000000000ca017c000000000000020900000000)]) = 64 := by decide
  have hyt_5 : sieve45CheckM1Tree 1187 221 475 true bst 320 ([(true,
      0xfe0032000001f601d100a4003c000000000000011c000001a200e70000), (true,
      0x60000001e201df0000015b000000000158000000fa01270000000000dc000e), (true,
      0x19f01900000000001be011a00000000000000000212000000000211005e0195), (true,
      0xd800000235000001400013000000000000000000000058002300ec0000)]) = true := by decide +kernel
  have hytlen_5 : sieve45YTreeLen ([(true,
      0xfe0032000001f601d100a4003c000000000000011c000001a200e70000), (true,
      0x60000001e201df0000015b000000000158000000fa01270000000000dc000e), (true,
      0x19f01900000000001be011a00000000000000000212000000000211005e0195), (true,
      0xd800000235000001400013000000000000000000000058002300ec0000)]) = 64 := by decide
  have hyt_6 : sieve45CheckM1Tree 1187 221 475 true bst 384 ([(false, 548), (false, 0), (false,
      475), (false, 0), (false, 0), (false, 0), (false, 0), (false, 48), (false, 0), (false, 0),
      (false, 0), (false, 151)]) = true := by decide +kernel
  have hytlen_6 : sieve45YTreeLen ([(false, 548), (false, 0), (false, 475), (false, 0), (false, 0),
      (false, 0), (false, 0), (false, 48), (false, 0), (false, 0), (false, 0), (false, 151)]) =
      12 := by decide
  have hx_res : ∃ d : Sieve45Div, valid d ∧ toJ d =
      (221 : ℕ) • j45Point x y hy hs ∧ sieve45BSTMem bst (sieve45DivPack 1187 d) = true := by
    by_cases hxc_0 : x.val < 64
    · exact hComb.2.2.2.2.2.2.2.2.2 1187 221 475 h2 valid toJ hM
        (by
            decide)
              (by
                  decide) true bst 0 ([(true,
                    0x1ff00f50000000001330113012d000000080019000500050005), (true,
                    0xd9000001b100000000015e0000022101360000002e018001b1000000000219), (true,
                    0xcf000000000000002f000001a2000000cb00000000000001de000000000000), (true,
                    0xa0227002900000000000000000038000001df000000000236000001e90000)]) hyt_0 x y W
                    hy hs (by omega) (by rw [hytlen_0]; omega) hW
    by_cases hxc_1 : x.val < 128
    · exact hComb.2.2.2.2.2.2.2.2.2 1187 221 475 h2 valid toJ hM
        (by
            decide)
              (by
                  decide) true bst 64 ([(true,
                    0xb6000000000000010b000001e90000020200e300020000000000000037), (true,
                    0xa8000000000000000000000000018e0000022a022b0000000001db0000), (true,
                    0x18d005001d1001e01b1000b00fa0000000d0122000000c40141000000c30180), (true,
                    0x12800000222000000000000016902180000008702450000000e0000015a0000)]) hyt_1 x y W
                    hy hs (by omega) (by rw [hytlen_1]; omega) hW
    by_cases hxc_2 : x.val < 192
    · exact hComb.2.2.2.2.2.2.2.2.2 1187 221 475 h2 valid toJ hM
        (by
            decide)
              (by
                  decide) true bst 128 ([(true,
                    0x97000001d6001b008700da0101000001260178000001c70000000000f40000), (true,
                    0x7401d800000000023e00000000000000ec0176000000000000000000000000), (true,
                    0x4a023000cc0000000001aa00ab0000020101850000016101c40000023a0000), (true,
                    0x1fc0145008d005e00140000022d0000000000a20094000000000000)]) hyt_2 x y W hy hs
                    (by omega) (by rw [hytlen_2]; omega) hW
    by_cases hxc_3 : x.val < 256
    · exact hComb.2.2.2.2.2.2.2.2.2 1187 221 475 h2 valid toJ hM
        (by
            decide)
              (by
                  decide) true bst 192 ([(true,
                    0x1cb01eb00000000000000000000000001860000000000000000020100000000), (true,
                    0x1b8001f012d01930183000000000149000000000070000001400000000000e4), (true,
                    0xd400000000025100000000000000000031024a006300330000001600000047), (true,
                    0xe20000000000ff000000b1002d01d20000005501a0000000000172)]) hyt_3 x y W hy hs
                    (by omega) (by rw [hytlen_3]; omega) hW
    by_cases hxc_4 : x.val < 320
    · exact hComb.2.2.2.2.2.2.2.2.2 1187 221 475 h2 valid toJ hM
        (by
            decide)
              (by
                  decide) true bst 256 ([(true,
                    0xaf006c0076013c017000000000023d020401d50000013e0085007a010b), (true,
                    0x9001c80000014200f0000000000142000201bf019100000000000000000000), (true,
                    0x1170000000000f4001900000000000000cc014500000000006a01030000), (true,
                    0x9500e70000006a011c00690000000000ca017c000000000000020900000000)]) hyt_4 x y W
                    hy hs (by omega) (by rw [hytlen_4]; omega) hW
    by_cases hxc_5 : x.val < 384
    · exact hComb.2.2.2.2.2.2.2.2.2 1187 221 475 h2 valid toJ hM
        (by
            decide)
              (by
                  decide) true bst 320 ([(true,
                    0xfe0032000001f601d100a4003c000000000000011c000001a200e70000), (true,
                    0x60000001e201df0000015b000000000158000000fa01270000000000dc000e), (true,
                    0x19f01900000000001be011a00000000000000000212000000000211005e0195), (true,
                    0xd800000235000001400013000000000000000000000058002300ec0000)]) hyt_5 x y W hy
                    hs (by omega) (by rw [hytlen_5]; omega) hW
    exact hComb.2.2.2.2.2.2.2.2.2 1187 221 475 h2 valid toJ hM
        (by
            decide)
              (by
                  decide) true bst 384 ([(false, 548), (false, 0), (false, 475), (false, 0),
                    (false, 0), (false, 0), (false, 0), (false, 48), (false, 0), (false, 0),
                    (false, 0), (false, 151)]) hyt_6 x y W hy hs
                      (by omega) (by rw [hytlen_6]; omega) hW
  rcases hx_res with ⟨d, hvd, hjd, hmem⟩
  rcases hbst_map bst bstW hbstW_ok (sieve45DivPack 1187 d) hmem with ⟨c0, hc0, hbit, dc, hvdc,
      hjdc, hpk⟩
  have hd_eq : dc = d :=
      hComb.2.2.2.2.2.2.2.2.1 1187 dc d (hM.2.2.2.2.2.2.1 dc hvdc) (hM.2.2.2.2.2.2.1 d hvd) hpk
  have hj_eq : (a0 : ℤ) • g0 = (c0 : ℤ) • g0 := by rw [← hphi_m, ← hjd, ← hd_eq, hjdc]
  have ha0_eq : a0 = c0 := hinj a0 c0 ha0_lt hc0 hj_eq
  simpa [a0, ha0_eq] using hbit

end SingmastersConjecture
