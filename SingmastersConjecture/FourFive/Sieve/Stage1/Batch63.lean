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
# Mordell–Weil Sieve Stage 1 Batch63 (Pillar 6)

Proves `sieve45_stage1_batch_63` (ported from the LEMMA proof graph).
-/

@[expose] public section

namespace SingmastersConjecture

set_option linter.style.longLine false in
set_option maxHeartbeats 4000000 in
-- Ported certificate proof from LEMMA graph requires >200k heartbeats
/-- Stage 1 bootstrap certificate (`Batch63`). -/
theorem sieve45_stage1_batch_63 (hArith : Sieve45AllArithSound) (hComb : Sieve45CombSound)
    (m : Fin 4 → ℤ)
    (hp : Sieve45GoodPrime 2467) [Fact (Nat.Prime 2467)] [Fact ((5 : ZMod 2467) ≠ 0)]
    (h2 : (2 : ZMod 2467) ≠ 0)
    (x y W : ZMod 2467)
    (hy : y ^ 2 = (curvePoly45 (ZMod 2467)).eval x)
    (hs : 2 * y ≠ 0 ∨ (curvePoly45 (ZMod 2467)).derivative.eval x ≠ 0)
    (hpt : j45Point x y hy hs =
      m 0 • sieve45BasisModP 2467 h2 0 + m 1 • sieve45BasisModP 2467 h2 1 +
      m 2 • sieve45BasisModP 2467 h2 2 + m 3 • sieve45BasisModP 2467 h2 3)
    (hW : W ^ 2 = 4 * (5 : ZMod 2467)⁻¹ * y + 5)
    (hlo : 1648 ≤ x.val) (hhi : x.val < 2060) :
    Nat.testBit
      0x2014d200900ab0a2018904423005470a1883c78130404a78202043202510a88000020010800400c02500870000b0068400889ac023808200c00b2004a1014108090104100a82400c110b01820010925042200c852710a190100040000340594081384020010280014a722f1000048400420000024c00d124060013c00292080000121000404019c006e0021404218050024044110004082101a21a440000000480822a882040011204000054090142108246a00070044000000200142200010300028149950a540c0000000150100019e818290002d406882623804534058100200710030a100842404c861c80140005811090500402a0004100d26101010a1020000aa15240a830022200004018400102056825000000000000803302014808242e2804a52018738602682144481000d180050881801200140000a08600200424a0a060008091420000a41000b200019248da801c08c0c021a08402580c402038906a08a11140081282288002248140400540003d44204000408841e30381509000024010b240010010000d020c822000205140108004228f445040022144149510012480c06982a001200044024825410000000880960000a8100ef6180c4022000060400102022480b4a28002820ca3404d2402c0010001002088240962509a00890022c24e43008210002404424808266131cb6420a0000089028992208101e82480040e18000ca12c020048001043400100080614a542c9480210241400144080508102400000a1001a1020c408141102e12d0c600400041c0570401440048000429002a282902004202a33b04214120c603c80220b808406007102252483881803a000080000802843000c020840080103c71e ((((m 0) % (2 : ℤ)) * (2520 : ℤ) + (((1725 : ℤ) * m 0 + (1714 : ℤ) * m 1 + (1370 : ℤ) * m 2 + m 3) % (2520 : ℤ))).toNat) = true :=
  by
  rcases hArith 2467 hp h2 with ⟨valid, toJ, hM⟩
  set P0 := sieve45BasisModP 2467 h2 0
  set P1 := sieve45BasisModP 2467 h2 1
  set P2 := sieve45BasisModP 2467 h2 2
  set P3 := sieve45BasisModP 2467 h2 3
  have hkr_0 : sieve45LinComb 2467 (2378) (0) (0) (1890510) = s45Zero := by decide +kernel
  have hk0 : (2378 : ℤ) • P0 + (0 : ℤ) • P1 + (0 : ℤ) • P2 + (1890510 : ℤ) • P3 = 0 := by
    have h := hComb.2.2.2.2.1 2467 h2 valid toJ hM (2378) (0) (0) (1890510)
        (by decide) (by decide) (by decide) (by decide) (by rw [hkr_0]; decide)
    rw [hkr_0, hM.2.1] at h; exact h.2.symm
  have hkr_1 : sieve45LinComb 2467 (0) (1189) (0) (958334) = s45Zero := by decide +kernel
  have hk1 : (0 : ℤ) • P0 + (1189 : ℤ) • P1 + (0 : ℤ) • P2 + (958334 : ℤ) • P3 = 0 := by
    have h := hComb.2.2.2.2.1 2467 h2 valid toJ hM (0) (1189) (0) (958334)
        (by decide) (by decide) (by decide) (by decide) (by rw [hkr_1]; decide)
    rw [hkr_1, hM.2.1] at h; exact h.2.symm
  have hkr_2 : sieve45LinComb 2467 (0) (0) (1189) (1367350) = s45Zero := by decide +kernel
  have hk2 : (0 : ℤ) • P0 + (0 : ℤ) • P1 + (1189 : ℤ) • P2 + (1367350 : ℤ) • P3 = 0 := by
    have h := hComb.2.2.2.2.1 2467 h2 valid toJ hM (0) (0) (1189) (1367350)
        (by decide) (by decide) (by decide) (by decide) (by rw [hkr_2]; decide)
    rw [hkr_2, hM.2.1] at h; exact h.2.symm
  have hkr_3 : sieve45LinComb 2467 (0) (0) (0) (2996280) = s45Zero := by decide +kernel
  have hk3 : (0 : ℤ) • P0 + (0 : ℤ) • P1 + (0 : ℤ) • P2 + (2996280 : ℤ) • P3 = 0 := by
    have h := hComb.2.2.2.2.1 2467 h2 valid toJ hM (0) (0) (0) (2996280)
        (by decide) (by decide) (by decide) (by decide) (by rw [hkr_3]; decide)
    rw [hkr_3, hM.2.1] at h; exact h.2.symm
  have hdge_0 : sieve45LinComb 2467 (1189) (0) (0) (945255) = s45Deg1 2263 0 := by decide +kernel
  have hdg_0 := hComb.2.2.2.2.1 2467 h2 valid toJ hM (1189) (0) (0) (945255)
      (by decide) (by decide) (by decide) (by decide) (by rw [hdge_0]; decide)
  rw [hdge_0] at hdg_0
  have hvg0 : valid (s45Deg1 2263 0) := hdg_0.1
  set g0 : J45 (ZMod 2467) := toJ (s45Deg1 2263 0)
  have hg0_eq : g0 = (1189 : ℤ) • P0 + (0 : ℤ) • P1 + (0 : ℤ) • P2 + (945255 : ℤ) • P3 := hdg_0.2
  have hord0 : (2 : ℤ) • g0 = 0 := by
    have hlin : (2 : ℤ) • g0 = (1 : ℤ) • ((2378 : ℤ) • P0 + (0 : ℤ) • P1 + (0 : ℤ) • P2 +
        (1890510 : ℤ) • P3) + (0 : ℤ) • ((0 : ℤ) • P0 + (1189 : ℤ) • P1 + (0 : ℤ) • P2 +
        (958334 : ℤ) • P3) + (0 : ℤ) • ((0 : ℤ) • P0 + (0 : ℤ) • P1 + (1189 : ℤ) • P2 +
        (1367350 : ℤ) • P3) + (0 : ℤ) • ((0 : ℤ) • P0 + (0 : ℤ) • P1 + (0 : ℤ) • P2 +
        (2996280 : ℤ) • P3) := by rw [hg0_eq]; module
    rw [hlin, hk0, hk1, hk2, hk3]; simp only [smul_zero, add_zero]
  have hdge_1 : sieve45LinComb 2467 (0) (0) (0) (1189) = s45Deg2 2272 941 2172 1410 := by
    decide +kernel
  have hdg_1 := hComb.2.2.2.2.1 2467 h2 valid toJ hM (0) (0) (0) (1189)
      (by decide) (by decide) (by decide) (by decide) (by rw [hdge_1]; decide)
  rw [hdge_1] at hdg_1
  have hvg1 : valid (s45Deg2 2272 941 2172 1410) := hdg_1.1
  set g1 : J45 (ZMod 2467) := toJ (s45Deg2 2272 941 2172 1410)
  have hg1_eq : g1 = (0 : ℤ) • P0 + (0 : ℤ) • P1 + (0 : ℤ) • P2 + (1189 : ℤ) • P3 := hdg_1.2
  have hord1 : (2520 : ℤ) • g1 = 0 := by
    have hlin : (2520 : ℤ) • g1 = (0 : ℤ) • ((2378 : ℤ) • P0 + (0 : ℤ) • P1 + (0 : ℤ) • P2 +
        (1890510 : ℤ) • P3) + (0 : ℤ) • ((0 : ℤ) • P0 + (1189 : ℤ) • P1 + (0 : ℤ) • P2 +
        (958334 : ℤ) • P3) + (0 : ℤ) • ((0 : ℤ) • P0 + (0 : ℤ) • P1 + (1189 : ℤ) • P2 +
        (1367350 : ℤ) • P3) + (1 : ℤ) • ((0 : ℤ) • P0 + (0 : ℤ) • P1 + (0 : ℤ) • P2 +
        (2996280 : ℤ) • P3) := by rw [hg1_eq]; module
    rw [hlin, hk0, hk1, hk2, hk3]; simp only [smul_zero, add_zero]
  set a0 : ℕ := ((m 0) % (2 : ℤ)).toNat
  have ha0_lt : a0 < 2 := by
    have hnn : 0 ≤ (m 0) % (2 : ℤ) := Int.emod_nonneg _ (by omega)
    have hlt : (m 0) % (2 : ℤ) < (2 : ℤ) := Int.emod_lt_of_pos _ (by omega)
    omega
  have ha0_smul : (m 0) • g0 = (a0 : ℤ) • g0 := by
    have hnn : 0 ≤ (m 0) % (2 : ℤ) := Int.emod_nonneg _ (by omega)
    have hca : (a0 : ℤ) = (m 0) % (2 : ℤ) := Int.toNat_of_nonneg hnn
    have hdiv := Int.mul_ediv_add_emod (m 0) (2 : ℤ)
    rw [← hdiv, add_zsmul, mul_comm (2 : ℤ), mul_zsmul, hord0, smul_zero, zero_add, hca]
  set a1 : ℕ := (((1725 : ℤ) * m 0 + (1714 : ℤ) * m 1 + (1370 : ℤ) * m 2 + m 3) % (2520 : ℤ)).toNat
  have ha1_lt : a1 < 2520 := by
    have hnn : 0 ≤ ((1725 : ℤ) * m 0 + (1714 : ℤ) * m 1 + (1370 : ℤ) * m 2 + m 3) % (2520 : ℤ) :=
        Int.emod_nonneg _ (by omega)
    have hlt : ((1725 : ℤ) * m 0 + (1714 : ℤ) * m 1 + (1370 : ℤ) * m 2 + m 3) % (2520 : ℤ) <
        (2520 : ℤ) := Int.emod_lt_of_pos _ (by omega)
    omega
  have ha1_smul : ((1725 : ℤ) * m 0 + (1714 : ℤ) * m 1 + (1370 : ℤ) * m 2 + m 3) • g1 =
      (a1 : ℤ) • g1 := by
    have hnn : 0 ≤ ((1725 : ℤ) * m 0 + (1714 : ℤ) * m 1 + (1370 : ℤ) * m 2 + m 3) % (2520 : ℤ) :=
        Int.emod_nonneg _ (by omega)
    have hca : (a1 : ℤ) = ((1725 : ℤ) * m 0 + (1714 : ℤ) * m 1 + (1370 : ℤ) * m 2 +
        m 3) % (2520 : ℤ) := Int.toNat_of_nonneg hnn
    have hdiv := Int.mul_ediv_add_emod ((1725 : ℤ) * m 0 + (1714 : ℤ) * m 1 + (1370 : ℤ) * m 2 +
        m 3) (2520 : ℤ)
    rw [← hdiv, add_zsmul, mul_comm (2520 : ℤ), mul_zsmul, hord1, smul_zero, zero_add, hca]
  have hphi_m : (1189 : ℕ) • j45Point x y hy hs = (a0 : ℤ) • g0 + (a1 : ℤ) • g1 := by
    have h1 : (1189 : ℕ) • (m 0 • P0 + m 1 • P1 + m 2 • P2 + m 3 • P3) =
        ((m 0) • g0 + ((1725 : ℤ) * m 0 + (1714 : ℤ) * m 1 + (1370 : ℤ) * m 2 + m 3) • g1) +
        (((0 : ℤ)) • ((2378 : ℤ) • P0 + (0 : ℤ) • P1 + (0 : ℤ) • P2 + (1890510 : ℤ) • P3) +
        (m 1) • ((0 : ℤ) • P0 + (1189 : ℤ) • P1 + (0 : ℤ) • P2 + (958334 : ℤ) • P3) +
        (m 2) • ((0 : ℤ) • P0 + (0 : ℤ) • P1 + (1189 : ℤ) • P2 + (1367350 : ℤ) • P3) + (-m 0 +
        -m 1 + -m 2) • ((0 : ℤ) • P0 + (0 : ℤ) • P1 + (0 : ℤ) • P2 + (2996280 : ℤ) • P3)) := by
      rw [hg0_eq, hg1_eq, ← natCast_zsmul]; module
    rw [hpt, h1, hk0, hk1, hk2, hk3, ha0_smul, ha1_smul]; simp only [smul_zero, add_zero]
  have hnz_q2_0_1_chk : (sieve45DivCanonical 2467 (sieve45Nsmul 2467 1260 (s45Deg2 2272 941 2172
      1410)) && !(sieve45DivEq (sieve45Nsmul 2467 1260 (s45Deg2 2272 941 2172 1410)) s45Zero)) =
      true := by decide +kernel
  have hnz_q2_0_1 : (1260 : ℤ) • g1 ≠ 0 := by
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hnz_q2_0_1_chk
    have hne :=
        hComb.2.1 2467 (sieve45Nsmul 2467 1260 (s45Deg2 2272 941 2172 1410)) hnz_q2_0_1_chk.1
    rcases hComb.2.2.1 2467 h2 valid toJ hM 1260
        (by decide) (s45Deg2 2272 941 2172 1410) hvg1 hne with ⟨hv, hj⟩
    intro h0; have hj0 : toJ (sieve45Nsmul 2467 1260 (s45Deg2 2272 941 2172 1410)) = toJ s45Zero :=
      by rw [hj, hM.2.1, ← natCast_zsmul]; exact h0
    have heq := hM.2.2.2.2.2.1 _ s45Zero hv hM.1 hj0
    have h1 : sieve45DivEq (sieve45Nsmul 2467 1260 (s45Deg2 2272 941 2172 1410)) s45Zero = true :=
        by rw [heq]; rfl
    rw [h1] at hnz_q2_0_1_chk; cases hnz_q2_0_1_chk.2
  have hnz_q2_1_0_chk : (sieve45DivCanonical 2467 (s45Deg1 2263 0) && !(sieve45DivEq (s45Deg1 2263
      0) s45Zero)) = true := by decide +kernel
  have hnz_q2_1_0 : (1 : ℤ) • g0 ≠ 0 := by
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hnz_q2_1_0_chk
    intro h0; have heq := hM.2.2.2.2.2.1 _ s45Zero hvg0 hM.1
      (by rw [hM.2.1]; exact (one_zsmul g0).symm.trans h0)
    have h1 : sieve45DivEq (s45Deg1 2263 0) s45Zero = true := by rw [heq]; rfl
    rw [h1] at hnz_q2_1_0_chk; cases hnz_q2_1_0_chk.2
  have hv_q2_1_1_p0 : valid (s45Deg1 2263 0) := hvg0
  have hj_q2_1_1_p0 : toJ (s45Deg1 2263 0) = (1 : ℤ) • g0 := by rw [one_zsmul]
  have hc_q2_1_1_p1 : sieve45DivCanonical 2467 (sieve45Nsmul 2467 1260 (s45Deg2 2272 941 2172 1410))
      = true := by decide +kernel
  have h_q2_1_1_p1 := hComb.2.2.1 2467 h2 valid toJ hM 1260
      (by decide) (s45Deg2 2272 941 2172 1410) hvg1 (hComb.2.1 2467 _ hc_q2_1_1_p1)
  have hv_q2_1_1_p1 : valid (sieve45Nsmul 2467 1260 (s45Deg2 2272 941 2172 1410)) := h_q2_1_1_p1.1
  have hj_q2_1_1_p1 : toJ (sieve45Nsmul 2467 1260 (s45Deg2 2272 941 2172 1410)) =
      (1260 : ℤ) • g1 := by rw [h_q2_1_1_p1.2]; exact (natCast_zsmul g1 1260).symm
  have hc_q2_1_1_c1 : sieve45DivCanonical 2467 (sieve45Add 2467 (s45Deg1 2263 0) (sieve45Nsmul 2467
      1260 (s45Deg2 2272 941 2172 1410))) = true := by decide +kernel
  have h_q2_1_1_c1 :=
      hM.2.2.2.2.2.2.2.2.1 _ _ hv_q2_1_1_p0 hv_q2_1_1_p1 (hComb.2.1 2467 _ hc_q2_1_1_c1)
  have hj_q2_1_1_c1 : toJ (sieve45Add 2467 (s45Deg1 2263 0) (sieve45Nsmul 2467 1260 (s45Deg2 2272
      941 2172 1410))) = (1 : ℤ) • g0 + (1260 : ℤ) • g1 := by
        rw [h_q2_1_1_c1.2, hj_q2_1_1_p0, hj_q2_1_1_p1]
  have hnz_q2_1_1_eq : sieve45DivEq (sieve45Add 2467 (s45Deg1 2263 0) (sieve45Nsmul 2467 1260
      (s45Deg2 2272 941 2172 1410))) s45Zero = false := by decide +kernel
  have hnz_q2_1_1 : (1 : ℤ) • g0 + (1260 : ℤ) • g1 ≠ 0 := by
    intro h0; have heq := hM.2.2.2.2.2.1 _ s45Zero h_q2_1_1_c1.1 hM.1
      (by rw [hj_q2_1_1_c1, hM.2.1]; exact h0)
    have h1 : sieve45DivEq (sieve45Add 2467 (s45Deg1 2263 0) (sieve45Nsmul 2467 1260 (s45Deg2 2272
        941 2172 1410))) s45Zero = true := by rw [heq]; rfl
    rw [h1] at hnz_q2_1_1_eq; cases hnz_q2_1_1_eq
  have hnz_q3_chk : (sieve45DivCanonical 2467 (sieve45Nsmul 2467 840 (s45Deg2 2272 941 2172 1410))
      && !(sieve45DivEq (sieve45Nsmul 2467 840 (s45Deg2 2272 941 2172 1410)) s45Zero)) = true := by
        decide +kernel
  have hnz_q3 : (840 : ℤ) • g1 ≠ 0 := by
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hnz_q3_chk
    have hne := hComb.2.1 2467 (sieve45Nsmul 2467 840 (s45Deg2 2272 941 2172 1410)) hnz_q3_chk.1
    rcases hComb.2.2.1 2467 h2 valid toJ hM 840
        (by decide) (s45Deg2 2272 941 2172 1410) hvg1 hne with ⟨hv, hj⟩
    intro h0; have hj0 : toJ (sieve45Nsmul 2467 840 (s45Deg2 2272 941 2172 1410)) = toJ s45Zero :=
      by rw [hj, hM.2.1, ← natCast_zsmul]; exact h0
    have heq := hM.2.2.2.2.2.1 _ s45Zero hv hM.1 hj0
    have h1 : sieve45DivEq (sieve45Nsmul 2467 840 (s45Deg2 2272 941 2172 1410)) s45Zero = true := by
      rw [heq]; rfl
    rw [h1] at hnz_q3_chk; cases hnz_q3_chk.2
  have hnz_q5_chk : (sieve45DivCanonical 2467 (sieve45Nsmul 2467 504 (s45Deg2 2272 941 2172 1410))
      && !(sieve45DivEq (sieve45Nsmul 2467 504 (s45Deg2 2272 941 2172 1410)) s45Zero)) = true := by
        decide +kernel
  have hnz_q5 : (504 : ℤ) • g1 ≠ 0 := by
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hnz_q5_chk
    have hne := hComb.2.1 2467 (sieve45Nsmul 2467 504 (s45Deg2 2272 941 2172 1410)) hnz_q5_chk.1
    rcases hComb.2.2.1 2467 h2 valid toJ hM 504
        (by decide) (s45Deg2 2272 941 2172 1410) hvg1 hne with ⟨hv, hj⟩
    intro h0; have hj0 : toJ (sieve45Nsmul 2467 504 (s45Deg2 2272 941 2172 1410)) = toJ s45Zero :=
      by rw [hj, hM.2.1, ← natCast_zsmul]; exact h0
    have heq := hM.2.2.2.2.2.1 _ s45Zero hv hM.1 hj0
    have h1 : sieve45DivEq (sieve45Nsmul 2467 504 (s45Deg2 2272 941 2172 1410)) s45Zero = true := by
      rw [heq]; rfl
    rw [h1] at hnz_q5_chk; cases hnz_q5_chk.2
  have hnz_q7_chk : (sieve45DivCanonical 2467 (sieve45Nsmul 2467 360 (s45Deg2 2272 941 2172 1410))
      && !(sieve45DivEq (sieve45Nsmul 2467 360 (s45Deg2 2272 941 2172 1410)) s45Zero)) = true := by
        decide +kernel
  have hnz_q7 : (360 : ℤ) • g1 ≠ 0 := by
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hnz_q7_chk
    have hne := hComb.2.1 2467 (sieve45Nsmul 2467 360 (s45Deg2 2272 941 2172 1410)) hnz_q7_chk.1
    rcases hComb.2.2.1 2467 h2 valid toJ hM 360
        (by decide) (s45Deg2 2272 941 2172 1410) hvg1 hne with ⟨hv, hj⟩
    intro h0; have hj0 : toJ (sieve45Nsmul 2467 360 (s45Deg2 2272 941 2172 1410)) = toJ s45Zero :=
      by rw [hj, hM.2.1, ← natCast_zsmul]; exact h0
    have heq := hM.2.2.2.2.2.1 _ s45Zero hv hM.1 hj0
    have h1 : sieve45DivEq (sieve45Nsmul 2467 360 (s45Deg2 2272 941 2172 1410)) s45Zero = true := by
      rw [heq]; rfl
    rw [h1] at hnz_q7_chk; cases hnz_q7_chk.2
  have hq_fac : ∀ q : ℕ, q.Prime → q ∣ 2520 → q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 := by
    intro q hqp hqd
    have hle : q ≤ 2520 := Nat.le_of_dvd (by omega) hqd
    have hprod : 2520 = 2 * 2 * 2 * 3 * 3 * 5 * 7 := by decide
    rw [hprod] at hqd
    simp only [hqp.dvd_mul] at hqd
    rcases hqd with ((((((h0 | h1) | h2) | h3) | h4) | h5) | h6)
    · have hqeq : q = 2 := (Nat.prime_dvd_prime_iff_eq hqp (by norm_num)).mp h0
      omega
    · have hqeq : q = 2 := (Nat.prime_dvd_prime_iff_eq hqp (by norm_num)).mp h1
      omega
    · have hqeq : q = 2 := (Nat.prime_dvd_prime_iff_eq hqp (by norm_num)).mp h2
      omega
    · have hqeq : q = 3 := (Nat.prime_dvd_prime_iff_eq hqp (by norm_num)).mp h3
      omega
    · have hqeq : q = 3 := (Nat.prime_dvd_prime_iff_eq hqp (by norm_num)).mp h4
      omega
    · have hqeq : q = 5 := (Nat.prime_dvd_prime_iff_eq hqp (by norm_num)).mp h5
      omega
    · have hqeq : q = 7 := (Nat.prime_dvd_prime_iff_eq hqp (by norm_num)).mp h6
      omega
  have hker : ∀ d0 d1 : ℕ, d0 < 2 → d1 < 2520 → (d0 : ℤ) • g0 + (d1 : ℤ) • g1 = 0 →
      d0 = 0 ∧ d1 = 0 := by
    intro d0 d1 hd0 hd1 h0; by_contra hne
    set o0 := 2 / Nat.gcd d0 2
    have ho0_mul : o0 * Nat.gcd d0 2 = 2 := Nat.div_mul_cancel (Nat.gcd_dvd_right d0 2)
    have ho0_dvd_s : o0 ∣ 2520 := dvd_trans ⟨Nat.gcd d0 2, ho0_mul.symm⟩ (by decide : 2 ∣ 2520)
    set o1 := 2520 / Nat.gcd d1 2520
    have ho1_mul : o1 * Nat.gcd d1 2520 = 2520 := Nat.div_mul_cancel (Nat.gcd_dvd_right d1 2520)
    have ho1_dvd_s : o1 ∣ 2520 := dvd_trans ⟨Nat.gcd d1 2520, ho1_mul.symm⟩
        (by decide : 2520 ∣ 2520)
    set L := Nat.lcm o0 o1
    have hL_dvd : L ∣ 2520 := Nat.lcm_dvd ho0_dvd_s ho1_dvd_s
    have ho0_dvd_L : o0 ∣ L := Nat.dvd_lcm_left o0 o1
    have ho1_dvd_L : o1 ∣ L := Nat.dvd_lcm_right o0 o1
    have hL_pos : 0 < L := Nat.pos_of_dvd_of_pos hL_dvd (by omega)
    have hL_ne1 : L ≠ 1 := by
      intro hL1; apply hne
      refine ⟨?_, ?_⟩
      · have ho1 : o0 = 1 := Nat.eq_one_of_dvd_one (hL1 ▸ ho0_dvd_L)
        have hgeq : Nat.gcd d0 2 = 2 := by rw [ho1, one_mul] at ho0_mul; exact ho0_mul
        exact Nat.eq_zero_of_dvd_of_lt (hgeq ▸ Nat.gcd_dvd_left d0 2) hd0
      · have ho1 : o1 = 1 := Nat.eq_one_of_dvd_one (hL1 ▸ ho1_dvd_L)
        have hgeq : Nat.gcd d1 2520 = 2520 := by rw [ho1, one_mul] at ho1_mul; exact ho1_mul
        exact Nat.eq_zero_of_dvd_of_lt (hgeq ▸ Nat.gcd_dvd_left d1 2520) hd1
    obtain ⟨q, hqp, hqd⟩ := Nat.exists_prime_and_dvd hL_ne1
    have hqs : q ∣ 2520 := dvd_trans hqd hL_dvd
    set t := L / q
    have hqt : q * t = L := Nat.mul_div_cancel' hqd
    set r0 := (t * d0) % 2
    have hr0_lt : r0 < 2 := Nat.mod_lt _ (by omega)
    have hsdvd0 : 2 ∣ q * (t * d0) := by
      rcases ho0_dvd_L with ⟨u, hu⟩
      rcases Nat.gcd_dvd_left d0 2 with ⟨k, hk⟩
      exact ⟨u * k, by
          calc q * (t * d0) = L * (Nat.gcd d0 2 * k) := by (conv_lhs => rw [← mul_assoc, hqt, hk])
        _ = (o0 * Nat.gcd d0 2) * (u * k) := by rw [hu]; ring
        _ = 2 * (u * k) := by rw [ho0_mul]⟩
    have hqr0 : 2 ∣ q * r0 := by
      have hdiv := Nat.div_add_mod (t * d0) 2
      have h1 : q * (t * d0) = 2 * (q * ((t * d0) / 2)) + q * r0 := by
        calc q * (t * d0) = q * (2 * ((t * d0) / 2) + r0) := by conv_lhs => rw [← hdiv]
          _ = 2 * (q * ((t * d0) / 2)) + q * r0 := by ring
      exact (Nat.dvd_add_right ⟨q * ((t * d0) / 2), rfl⟩).mp (h1 ▸ hsdvd0)
    have hr0_smul : (t : ℤ) • ((d0 : ℤ) • g0) = (r0 : ℤ) • g0 := by
      have hdiv := Nat.div_add_mod (t * d0) 2
      have h1 : (t : ℤ) • ((d0 : ℤ) • g0) = ((t * d0 : ℕ) : ℤ) • g0 := by push_cast; rw [mul_zsmul]
      have hcast : ((t * d0 : ℕ) : ℤ) = ((2 * ((t * d0) / 2) : ℕ) : ℤ) + (r0 : ℤ) := by
        exact_mod_cast hdiv.symm
      rw [h1, hcast, add_zsmul]; push_cast; rw [mul_comm (2 : ℤ), mul_zsmul, hord0, smul_zero,
          zero_add]
    set r1 := (t * d1) % 2520
    have hr1_lt : r1 < 2520 := Nat.mod_lt _ (by omega)
    have hsdvd1 : 2520 ∣ q * (t * d1) := by
      rcases ho1_dvd_L with ⟨u, hu⟩
      rcases Nat.gcd_dvd_left d1 2520 with ⟨k, hk⟩
      exact ⟨u * k, by
          calc q * (t * d1) = L * (Nat.gcd d1 2520 * k) := by
                (conv_lhs => rw [← mul_assoc, hqt, hk])
        _ = (o1 * Nat.gcd d1 2520) * (u * k) := by rw [hu]; ring
        _ = 2520 * (u * k) := by rw [ho1_mul]⟩
    have hqr1 : 2520 ∣ q * r1 := by
      have hdiv := Nat.div_add_mod (t * d1) 2520
      have h1 : q * (t * d1) = 2520 * (q * ((t * d1) / 2520)) + q * r1 := by
        calc q * (t * d1) = q * (2520 * ((t * d1) / 2520) + r1) := by conv_lhs => rw [← hdiv]
          _ = 2520 * (q * ((t * d1) / 2520)) + q * r1 := by ring
      exact (Nat.dvd_add_right ⟨q * ((t * d1) / 2520), rfl⟩).mp (h1 ▸ hsdvd1)
    have hr1_smul : (t : ℤ) • ((d1 : ℤ) • g1) = (r1 : ℤ) • g1 := by
      have hdiv := Nat.div_add_mod (t * d1) 2520
      have h1 : (t : ℤ) • ((d1 : ℤ) • g1) = ((t * d1 : ℕ) : ℤ) • g1 := by push_cast; rw [mul_zsmul]
      have hcast : ((t * d1 : ℕ) : ℤ) = ((2520 * ((t * d1) / 2520) : ℕ) : ℤ) + (r1 : ℤ) := by
        exact_mod_cast hdiv.symm
      rw [h1, hcast, add_zsmul]; push_cast; rw [mul_comm (2520 : ℤ), mul_zsmul, hord1, smul_zero,
          zero_add]
    have hr_sum0 : (r0 : ℤ) • g0 + (r1 : ℤ) • g1 = 0 := by
      have ht0 : (t : ℤ) • ((d0 : ℤ) • g0 + (d1 : ℤ) • g1) = 0 := by rw [h0, smul_zero]
      simp only [smul_add, hr0_smul, hr1_smul] at ht0; exact ht0
    have hr_not_all0 : ¬ (r0 = 0 ∧ r1 = 0) := by
      rintro ⟨hz0, hz1⟩
      have ho0_t : o0 ∣ t := by
        rcases Nat.dvd_of_mod_eq_zero hz0 with ⟨k, hk⟩
        have hpos : 0 < Nat.gcd d0 2 := Nat.gcd_pos_of_pos_right d0 (by omega)
        have hcop : Nat.Coprime (d0 / Nat.gcd d0 2) o0 := by
          simpa [o0] using Nat.coprime_div_gcd_div_gcd hpos
        have hm : o0 ∣ t * (d0 / Nat.gcd d0 2) := ⟨k, Nat.eq_of_mul_eq_mul_left hpos (by
          calc Nat.gcd d0 2 * (t * (d0 / Nat.gcd d0 2)) = t * (Nat.gcd d0 2 *
              (d0 / Nat.gcd d0 2)) := by ring
            _ = t * d0 := by rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left d0 2)]
            _ = 2 * k := hk
            _ = (o0 * Nat.gcd d0 2) * k := by rw [ho0_mul]
            _ = Nat.gcd d0 2 * (o0 * k) := by ring)⟩
        exact hcop.symm.dvd_of_dvd_mul_right hm
      have ho1_t : o1 ∣ t := by
        rcases Nat.dvd_of_mod_eq_zero hz1 with ⟨k, hk⟩
        have hpos : 0 < Nat.gcd d1 2520 := Nat.gcd_pos_of_pos_right d1 (by omega)
        have hcop : Nat.Coprime (d1 / Nat.gcd d1 2520) o1 := by
          simpa [o1] using Nat.coprime_div_gcd_div_gcd hpos
        have hm : o1 ∣ t * (d1 / Nat.gcd d1 2520) := ⟨k, Nat.eq_of_mul_eq_mul_left hpos (by
          calc Nat.gcd d1 2520 * (t * (d1 / Nat.gcd d1 2520)) = t * (Nat.gcd d1 2520 *
              (d1 / Nat.gcd d1 2520)) := by ring
            _ = t * d1 := by rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left d1 2520)]
            _ = 2520 * k := hk
            _ = (o1 * Nat.gcd d1 2520) * k := by rw [ho1_mul]
            _ = Nat.gcd d1 2520 * (o1 * k) := by ring)⟩
        exact hcop.symm.dvd_of_dvd_mul_right hm
      have hLt : L ∣ t := Nat.lcm_dvd ho0_t ho1_t
      have hle := Nat.le_of_dvd (by have := hqp.two_le; nlinarith) hLt
      have := hqp.two_le; nlinarith
    rcases hq_fac q hqp hqs with rfl | rfl | rfl | rfl
    · have hdvd_0 : 1 ∣ r0 := Nat.dvd_of_mul_dvd_mul_left
        (by omega : 0 < 2) (by rw [show 2 * 1 = 2 by decide]; exact hqr0)
      rcases hdvd_0 with ⟨c0, hc0⟩
      have hc0_lt : c0 < 2 := by omega
      have hdvd_1 : 1260 ∣ r1 := Nat.dvd_of_mul_dvd_mul_left
          (by omega : 0 < 2) (by rw [show 2 * 1260 = 2520 by decide]; exact hqr1)
      rcases hdvd_1 with ⟨c1, hc1⟩
      have hc1_lt : c1 < 2 := by omega
      have hc0_cases : c0 = 0 ∨ c0 = 1 := by omega
      have hc1_cases : c1 = 0 ∨ c1 = 1 := by omega
      rcases hc0_cases with rfl | rfl
      · rcases hc1_cases with rfl | rfl
        · exact hr_not_all0 ⟨(by omega : r0 = 0), (by omega : r1 = 0)⟩
        · have hrv_0 : r0 = 0 := by omega
          have hrv_1 : r1 = 1260 := by omega
          simp only [hrv_0, hrv_1, Nat.cast_zero, zero_zsmul, zero_add, Nat.cast_ofNat] at hr_sum0
          exact hnz_q2_0_1 hr_sum0
      · rcases hc1_cases with rfl | rfl
        · have hrv_0 : r0 = 1 := by omega
          have hrv_1 : r1 = 0 := by omega
          simp only [hrv_0, hrv_1, Nat.cast_zero, zero_zsmul, add_zero, Nat.cast_one] at hr_sum0
          exact hnz_q2_1_0 hr_sum0
        · have hrv_0 : r0 = 1 := by omega
          have hrv_1 : r1 = 1260 := by omega
          simp only [hrv_0, hrv_1, Nat.cast_one, Nat.cast_ofNat] at hr_sum0
          exact hnz_q2_1_1 hr_sum0
    · have hr0_z : r0 = 0 := by
        have hcop : Nat.Coprime 2 3 := by decide
        exact Nat.eq_zero_of_dvd_of_lt (hcop.dvd_of_dvd_mul_left hqr0) hr0_lt
      have hdvd_1 : 840 ∣ r1 := Nat.dvd_of_mul_dvd_mul_left
          (by omega : 0 < 3) (by rw [show 3 * 840 = 2520 by decide]; exact hqr1)
      rcases hdvd_1 with ⟨c1, hc1⟩
      have hc1_lt : c1 < 3 := by omega
      have hc_pos : 0 < c1 := by
        by_contra h0c; apply hr_not_all0; exact ⟨hr0_z, by omega⟩
      have hr_last0 : (r1 : ℤ) • g1 = 0 := by
        simp only [hr0_z, Nat.cast_zero, zero_zsmul, zero_add] at hr_sum0; exact hr_sum0
      have hinv : ∀ u < 3, 0 < u → ∃ k < 3, (k * u) % 3 = 1 := by decide
      rcases hinv c1 hc1_lt hc_pos with ⟨k, _, hk⟩
      have h1 : (840 : ℤ) • g1 = 0 := by
        have hkm : k * c1 = 3 * ((k * c1) / 3) + 1 := by linarith [Nat.div_add_mod (k * c1) 3]
        have h2 : (k : ℤ) • ((r1 : ℤ) • g1) = (((k * c1) / 3 : ℕ) : ℤ) • ((2520 : ℤ) • g1) +
            (840 : ℤ) • g1 := by
          have hrc : (r1 : ℤ) = (c1 : ℤ) * (840 : ℤ) := by
            exact_mod_cast (by linarith : r1 = c1 * 840)
          have hkmz : (k : ℤ) * (c1 : ℤ) = (3 : ℤ) * (((k * c1) / 3 : ℕ) : ℤ) + 1 := by
            exact_mod_cast hkm
          have hqs_eq : (3 : ℤ) * (840 : ℤ) = (2520 : ℤ) := by decide
          have hsc : (k : ℤ) * (r1 : ℤ) = (((k * c1) / 3 : ℕ) : ℤ) * (2520 : ℤ) + (840 : ℤ) := by
            calc (k : ℤ) * (r1 : ℤ) = ((k : ℤ) * (c1 : ℤ)) * (840 : ℤ) := by rw [hrc]; ring
              _ = ((3 : ℤ) * (((k * c1) / 3 : ℕ) : ℤ) + 1) * (840 : ℤ) := by rw [hkmz]
              _ = (((k * c1) / 3 : ℕ) : ℤ) * ((3 : ℤ) * (840 : ℤ)) + (840 : ℤ) := by ring
              _ = (((k * c1) / 3 : ℕ) : ℤ) * (2520 : ℤ) + (840 : ℤ) := by rw [hqs_eq]
          rw [← mul_zsmul, hsc, add_zsmul, mul_zsmul]
        rw [hr_last0, smul_zero, hord1, smul_zero, zero_add] at h2; exact h2.symm
      exact hnz_q3 h1
    · have hr0_z : r0 = 0 := by
        have hcop : Nat.Coprime 2 5 := by decide
        exact Nat.eq_zero_of_dvd_of_lt (hcop.dvd_of_dvd_mul_left hqr0) hr0_lt
      have hdvd_1 : 504 ∣ r1 := Nat.dvd_of_mul_dvd_mul_left
          (by omega : 0 < 5) (by rw [show 5 * 504 = 2520 by decide]; exact hqr1)
      rcases hdvd_1 with ⟨c1, hc1⟩
      have hc1_lt : c1 < 5 := by omega
      have hc_pos : 0 < c1 := by
        by_contra h0c; apply hr_not_all0; exact ⟨hr0_z, by omega⟩
      have hr_last0 : (r1 : ℤ) • g1 = 0 := by
        simp only [hr0_z, Nat.cast_zero, zero_zsmul, zero_add] at hr_sum0; exact hr_sum0
      have hinv : ∀ u < 5, 0 < u → ∃ k < 5, (k * u) % 5 = 1 := by decide
      rcases hinv c1 hc1_lt hc_pos with ⟨k, _, hk⟩
      have h1 : (504 : ℤ) • g1 = 0 := by
        have hkm : k * c1 = 5 * ((k * c1) / 5) + 1 := by linarith [Nat.div_add_mod (k * c1) 5]
        have h2 : (k : ℤ) • ((r1 : ℤ) • g1) = (((k * c1) / 5 : ℕ) : ℤ) • ((2520 : ℤ) • g1) +
            (504 : ℤ) • g1 := by
          have hrc : (r1 : ℤ) = (c1 : ℤ) * (504 : ℤ) := by
            exact_mod_cast (by linarith : r1 = c1 * 504)
          have hkmz : (k : ℤ) * (c1 : ℤ) = (5 : ℤ) * (((k * c1) / 5 : ℕ) : ℤ) + 1 := by
            exact_mod_cast hkm
          have hqs_eq : (5 : ℤ) * (504 : ℤ) = (2520 : ℤ) := by decide
          have hsc : (k : ℤ) * (r1 : ℤ) = (((k * c1) / 5 : ℕ) : ℤ) * (2520 : ℤ) + (504 : ℤ) := by
            calc (k : ℤ) * (r1 : ℤ) = ((k : ℤ) * (c1 : ℤ)) * (504 : ℤ) := by rw [hrc]; ring
              _ = ((5 : ℤ) * (((k * c1) / 5 : ℕ) : ℤ) + 1) * (504 : ℤ) := by rw [hkmz]
              _ = (((k * c1) / 5 : ℕ) : ℤ) * ((5 : ℤ) * (504 : ℤ)) + (504 : ℤ) := by ring
              _ = (((k * c1) / 5 : ℕ) : ℤ) * (2520 : ℤ) + (504 : ℤ) := by rw [hqs_eq]
          rw [← mul_zsmul, hsc, add_zsmul, mul_zsmul]
        rw [hr_last0, smul_zero, hord1, smul_zero, zero_add] at h2; exact h2.symm
      exact hnz_q5 h1
    · have hr0_z : r0 = 0 := by
        have hcop : Nat.Coprime 2 7 := by decide
        exact Nat.eq_zero_of_dvd_of_lt (hcop.dvd_of_dvd_mul_left hqr0) hr0_lt
      have hdvd_1 : 360 ∣ r1 := Nat.dvd_of_mul_dvd_mul_left
          (by omega : 0 < 7) (by rw [show 7 * 360 = 2520 by decide]; exact hqr1)
      rcases hdvd_1 with ⟨c1, hc1⟩
      have hc1_lt : c1 < 7 := by omega
      have hc_pos : 0 < c1 := by
        by_contra h0c; apply hr_not_all0; exact ⟨hr0_z, by omega⟩
      have hr_last0 : (r1 : ℤ) • g1 = 0 := by
        simp only [hr0_z, Nat.cast_zero, zero_zsmul, zero_add] at hr_sum0; exact hr_sum0
      have hinv : ∀ u < 7, 0 < u → ∃ k < 7, (k * u) % 7 = 1 := by decide
      rcases hinv c1 hc1_lt hc_pos with ⟨k, _, hk⟩
      have h1 : (360 : ℤ) • g1 = 0 := by
        have hkm : k * c1 = 7 * ((k * c1) / 7) + 1 := by linarith [Nat.div_add_mod (k * c1) 7]
        have h2 : (k : ℤ) • ((r1 : ℤ) • g1) = (((k * c1) / 7 : ℕ) : ℤ) • ((2520 : ℤ) • g1) +
            (360 : ℤ) • g1 := by
          have hrc : (r1 : ℤ) = (c1 : ℤ) * (360 : ℤ) := by
            exact_mod_cast (by linarith : r1 = c1 * 360)
          have hkmz : (k : ℤ) * (c1 : ℤ) = (7 : ℤ) * (((k * c1) / 7 : ℕ) : ℤ) + 1 := by
            exact_mod_cast hkm
          have hqs_eq : (7 : ℤ) * (360 : ℤ) = (2520 : ℤ) := by decide
          have hsc : (k : ℤ) * (r1 : ℤ) = (((k * c1) / 7 : ℕ) : ℤ) * (2520 : ℤ) + (360 : ℤ) := by
            calc (k : ℤ) * (r1 : ℤ) = ((k : ℤ) * (c1 : ℤ)) * (360 : ℤ) := by rw [hrc]; ring
              _ = ((7 : ℤ) * (((k * c1) / 7 : ℕ) : ℤ) + 1) * (360 : ℤ) := by rw [hkmz]
              _ = (((k * c1) / 7 : ℕ) : ℤ) * ((7 : ℤ) * (360 : ℤ)) + (360 : ℤ) := by ring
              _ = (((k * c1) / 7 : ℕ) : ℤ) * (2520 : ℤ) + (360 : ℤ) := by rw [hqs_eq]
          rw [← mul_zsmul, hsc, add_zsmul, mul_zsmul]
        rw [hr_last0, smul_zero, hord1, smul_zero, zero_add] at h2; exact h2.symm
      exact hnz_q7 h1
  have hinj : ∀ u0 u1 v0 v1 : ℕ, u0 < 2 → u1 < 2520 → v0 < 2 → v1 < 2520 →
      (u0 : ℤ) • g0 + (u1 : ℤ) • g1 = (v0 : ℤ) • g0 + (v1 : ℤ) • g1 → u0 = v0 ∧ u1 = v1 := by
    intro u0 u1 v0 v1 hu0 hu1 hv0 hv1 heq
    set d0 := (((u0 : ℤ) - (v0 : ℤ)) % (2 : ℤ)).toNat
    have hd0_lt : d0 < 2 := by
      have := Int.emod_nonneg ((u0 : ℤ) - (v0 : ℤ)) (by omega : (2 : ℤ) ≠ 0)
      have := Int.emod_lt_of_pos ((u0 : ℤ) - (v0 : ℤ)) (by omega : (0 : ℤ) < 2); omega
    have hd0_smul : ((u0 : ℤ) - (v0 : ℤ)) • g0 = (d0 : ℤ) • g0 := by
      have hnn := Int.emod_nonneg ((u0 : ℤ) - (v0 : ℤ)) (by omega : (2 : ℤ) ≠ 0)
      have hca : (d0 : ℤ) = ((u0 : ℤ) - (v0 : ℤ)) % (2 : ℤ) := Int.toNat_of_nonneg hnn
      have hdiv := Int.mul_ediv_add_emod ((u0 : ℤ) - (v0 : ℤ)) (2 : ℤ)
      rw [← hdiv, add_zsmul, mul_comm (2 : ℤ), mul_zsmul, hord0, smul_zero, zero_add, hca]
    set d1 := (((u1 : ℤ) - (v1 : ℤ)) % (2520 : ℤ)).toNat
    have hd1_lt : d1 < 2520 := by
      have := Int.emod_nonneg ((u1 : ℤ) - (v1 : ℤ)) (by omega : (2520 : ℤ) ≠ 0)
      have := Int.emod_lt_of_pos ((u1 : ℤ) - (v1 : ℤ)) (by omega : (0 : ℤ) < 2520); omega
    have hd1_smul : ((u1 : ℤ) - (v1 : ℤ)) • g1 = (d1 : ℤ) • g1 := by
      have hnn := Int.emod_nonneg ((u1 : ℤ) - (v1 : ℤ)) (by omega : (2520 : ℤ) ≠ 0)
      have hca : (d1 : ℤ) = ((u1 : ℤ) - (v1 : ℤ)) % (2520 : ℤ) := Int.toNat_of_nonneg hnn
      have hdiv := Int.mul_ediv_add_emod ((u1 : ℤ) - (v1 : ℤ)) (2520 : ℤ)
      rw [← hdiv, add_zsmul, mul_comm (2520 : ℤ), mul_zsmul, hord1, smul_zero, zero_add, hca]
    have hd_sum0 : (d0 : ℤ) • g0 + (d1 : ℤ) • g1 = 0 := by
      have hsub : ((u0 : ℤ) • g0 + (u1 : ℤ) • g1) - ((v0 : ℤ) • g0 + (v1 : ℤ) • g1) = 0 :=
          sub_eq_zero.mpr heq
      have hlin : ((u0 : ℤ) • g0 + (u1 : ℤ) • g1) - ((v0 : ℤ) • g0 + (v1 : ℤ) • g1) =
          ((u0 : ℤ) - (v0 : ℤ)) • g0 + ((u1 : ℤ) - (v1 : ℤ)) • g1 := by module
      rw [hlin, hd0_smul, hd1_smul] at hsub; exact hsub
    rcases hker d0 d1 hd0_lt hd1_lt hd_sum0 with ⟨hdz0, hdz1⟩
    refine ⟨?_, ?_⟩
    · have hnn := Int.emod_nonneg ((u0 : ℤ) - (v0 : ℤ)) (by omega : (2 : ℤ) ≠ 0)
      have hmod0 : ((u0 : ℤ) - (v0 : ℤ)) % (2 : ℤ) = 0 := by omega
      rcases Int.dvd_of_emod_eq_zero hmod0 with ⟨k, hk⟩; omega
    · have hnn := Int.emod_nonneg ((u1 : ℤ) - (v1 : ℤ)) (by omega : (2520 : ℤ) ≠ 0)
      have hmod0 : ((u1 : ℤ) - (v1 : ℤ)) % (2520 : ℤ) = 0 := by omega
      rcases Int.dvd_of_emod_eq_zero hmod0 with ⟨k, hk⟩; omega
  let stepAdd (a b : Sieve45Div) (w : Nat) : Sieve45Div :=
    match Nat.beq w 0 with
    | true => sieve45Add 2467 a b
    | false =>
      match a, b with
      | some (some (Sum.inr a2)), some (some (Sum.inr b2)) =>
        let r := sieve45HarleyWit 2467 a2 b2 w
        match Nat.beq r.1 2467 with | true => s45Invalid | false => s45Div2ToDiv r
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
      cases hrp : Nat.beq (sieve45HarleyWit 2467 a2 b2 w).1 2467 with
      | true => simp only [hrp] at hne; exact absurd rfl hne
      | false =>
        simp only [hrp] at hne ⊢
        have hnep : (sieve45HarleyWit 2467 a2 b2 w).1 ≠ 2467 := fun heq => by
            rw [heq, Nat.beq_refl] at hrp; cases hrp
        exact hM.2.2.2.2.2.2.2.2.2.1 a2 b2 w hva hvb hnep
  let chkChain (step : Sieve45Div) : List (Sieve45Div × Nat) → Sieve45Div → Bool := fun l =>
    List.rec (fun _ => true) (fun hd _ ih cur =>
      let nxt := stepAdd cur step hd.2
      sieve45DivCanonical 2467 hd.1 && sieve45DivEq nxt hd.1 && ih hd.1) l
  have hchkChain : ∀ (step : Sieve45Div) (g : J45 (ZMod 2467)), valid step → toJ step = g →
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
      have hne : stepAdd cur step hd.2 ≠ s45Invalid := by rw [heq]; exact hComb.2.1 2467 _ hchk.1.1
      rcases hstepAdd cur step hd.2 hvc hvs hne with ⟨hvn, hjn⟩
      rw [heq] at hvn hjn
      have hjn' : toJ hd.1 = ((k + 1 : ℕ) : ℤ) • g := by
        rw [hjn, hjc, hjs]; push_cast; rw [add_zsmul, one_zsmul]
      cases i with
      | zero => simpa using And.intro hvn hjn'
      | succ i' =>
        have hrec := ih hd.1 (k + 1) hchk.2 hvn hjn' i' (by simpa using hi)
        simpa [Nat.add_assoc, Nat.add_comm 1 i'] using hrec
  let babyTail : List (Sieve45Div × Nat) := [(s45Deg2 2272 941 2172 1410, 0),
      (s45Deg2 1079 2430 804 1183, 0), (s45Deg2 585 1521 1388 1675, 1001),
      (s45Deg2 29 1459 1108 2026, 1112), (s45Deg2 172 2306 1912 738, 2010),
      (s45Deg2 259 2089 596 91, 1033), (s45Deg2 2166 625 2112 550, 1515),
      (s45Deg2 1293 1513 159 346, 2280), (s45Deg2 160 1415 329 2147, 404),
      (s45Deg2 1441 66 2386 984, 2239), (s45Deg2 2184 2362 494 16, 1250),
      (s45Deg2 1531 143 1208 1274, 2279), (s45Deg2 29 352 1154 2401, 1115),
      (s45Deg2 1666 828 1121 157, 155), (s45Deg2 320 383 2059 266, 1773),
      (s45Deg2 391 373 2205 1161, 1063), (s45Deg2 1755 2206 1325 2345, 2352),
      (s45Deg2 2428 1966 1088 798, 489), (s45Deg2 90 207 2208 302, 1145),
      (s45Deg2 250 1286 1831 1839, 2308), (s45Deg2 2312 2331 528 2305, 2278),
      (s45Deg2 1163 2324 2203 352, 835), (s45Deg2 2144 47 1860 839, 1106),
      (s45Deg2 1165 276 110 820, 139), (s45Deg2 1364 1367 1563 144, 1463),
      (s45Deg2 1518 2381 869 147, 11), (s45Deg2 1566 715 1888 734, 1184),
      (s45Deg2 857 425 2037 1093, 2299), (s45Deg2 300 625 1590 1235, 2366),
      (s45Deg2 784 1200 1607 705, 87), (s45Deg2 1029 1905 1283 225, 2169),
      (s45Deg2 1402 898 1446 265, 2427), (s45Deg2 2365 1664 2098 2464, 2280),
      (s45Deg2 1858 1280 995 454, 2053), (s45Deg2 547 2329 297 2281, 2125),
      (s45Deg2 1812 1773 2266 1125, 438), (s45Deg2 1210 665 404 1192, 1645),
      (s45Deg2 565 1584 232 792, 1973), (s45Deg2 1265 846 453 1201, 1161),
      (s45Deg2 2456 430 1705 372, 1599), (s45Deg2 1249 4 825 2277, 2361),
      (s45Deg2 1754 1714 1689 1294, 1459), (s45Deg2 902 791 961 492, 2440),
      (s45Deg2 2218 2454 802 1455, 2078), (s45Deg2 1600 533 1321 773, 328),
      (s45Deg2 1066 916 2244 1088, 1123), (s45Deg2 84 690 1784 1680, 663),
      (s45Deg2 2047 850 314 1807, 258), (s45Deg2 926 36 134 821, 2437), (s45Deg2 2443 495 234 1697,
      489)]
  have hbaby_chk : chkChain (s45Deg2 2272 941 2172 1410) babyTail s45Zero = true := by
    decide +kernel
  let getBaby (i : Nat) : Sieve45Div := match i with
  | 0 => s45Zero | j + 1 => (babyTail.getD j (s45Zero, 0)).1
  have hgetBaby : ∀ i : ℕ, i < 51 → valid (getBaby i) ∧ toJ (getBaby i) = (i : ℤ) • g1 := by
    intro i hi; cases i with
    | zero => exact ⟨hM.1, by simp only [getBaby, hM.2.1, Nat.cast_zero, zero_zsmul]⟩
    | succ j =>
      have h0z : toJ s45Zero = ((0 : ℕ) : ℤ) • g1 := by rw [hM.2.1, Nat.cast_zero, zero_zsmul]
      have :=
          hchkChain (s45Deg2 2272 941 2172 1410) g1 hvg1 rfl babyTail s45Zero 0 hbaby_chk hM.1 h0z j
          (by simp only [babyTail, List.length_cons, List.length_nil]; omega)
      simpa only [getBaby, Nat.zero_add] using this
  have hstepB_chk : (sieve45DivCanonical 2467 (s45Deg2 566 2421 169 81) && sieve45DivEq (stepAdd
      (getBaby 50) (s45Deg2 2272 941 2172 1410) 2296) (s45Deg2 566 2421 169 81)) = true := by
        decide +kernel
  have hstepB_ok : valid (s45Deg2 566 2421 169 81) ∧ toJ (s45Deg2 566 2421 169 81) =
      (51 : ℤ) • g1 := by
    simp only [Bool.and_eq_true] at hstepB_chk
    have heq := hComb.1 _ _ hstepB_chk.2
    have hne : stepAdd (getBaby 50) (s45Deg2 2272 941 2172 1410) 2296 ≠ s45Invalid := by
      rw [heq]; exact hComb.2.1 2467 _ hstepB_chk.1
    rcases hgetBaby 50 (by omega) with ⟨hvb, hjb⟩
    rcases hstepAdd (getBaby 50) (s45Deg2 2272 941 2172 1410) 2296 hvb hvg1 hne with ⟨hv, hj⟩
    rw [heq] at hv hj; refine ⟨hv, ?_⟩; rw [hj, hjb]; module
  let giantTail : List (Sieve45Div × Nat) := [(s45Deg2 566 2421 169 81, 0),
      (s45Deg2 1160 390 1699 1745, 0), (s45Deg2 2175 1438 1973 255, 774),
      (s45Deg2 1070 640 384 1362, 484), (s45Deg2 833 1595 312 1307, 498),
      (s45Deg2 772 308 1411 1141, 861), (s45Deg2 1286 893 1452 915, 2266),
      (s45Deg2 1742 1225 1679 1057, 1410), (s45Deg2 326 609 1759 26, 2013),
      (s45Deg2 68 2018 2225 867, 896), (s45Deg2 1774 2080 1687 2241, 2448),
      (s45Deg2 1445 289 1555 160, 1333), (s45Deg2 1693 646 224 1142, 1260),
      (s45Deg2 153 282 891 1105, 1863), (s45Deg2 355 420 2037 1253, 2404),
      (s45Deg2 2052 1645 1186 345, 980), (s45Deg2 567 348 423 413, 1473),
      (s45Deg2 1551 1656 882 27, 1792), (s45Deg2 1855 155 1622 744, 2053),
      (s45Deg2 1431 2255 120 114, 2077), (s45Deg2 2023 227 1210 2179, 1607),
      (s45Deg2 1622 2167 428 2044, 451), (s45Deg2 1504 865 1869 2169, 2326),
      (s45Deg2 910 352 1697 1955, 2167), (s45Deg2 1546 419 1434 238, 1564),
      (s45Deg2 1818 2179 1457 2351, 2286), (s45Deg2 1360 790 276 197, 800),
      (s45Deg2 1573 2387 1672 1097, 698), (s45Deg2 1906 1484 1255 1205, 290),
      (s45Deg2 2048 2092 722 190, 1487), (s45Deg2 1711 1682 961 587, 1503),
      (s45Deg2 1696 526 1937 2326, 1376), (s45Deg2 2363 884 2059 1549, 1714),
      (s45Deg2 1612 847 2315 220, 2115), (s45Deg2 1340 2331 1347 1291, 2221),
      (s45Deg2 2276 2431 279 1962, 1027), (s45Deg2 681 829 1425 1101, 1805),
      (s45Deg2 522 1027 272 1570, 2269), (s45Deg2 467 936 2120 574, 462),
      (s45Deg2 1323 2297 390 715, 1374), (s45Deg2 837 1019 395 1605, 760),
      (s45Deg2 2115 1737 52 528, 21), (s45Deg2 1052 52 90 1673, 2186),
      (s45Deg2 1935 2279 1178 1314, 680), (s45Deg2 1488 1963 2236 1083, 668),
      (s45Deg2 173 1132 187 961, 1215), (s45Deg2 1474 477 259 523, 1221),
      (s45Deg2 2287 1098 884 68, 100), (s45Deg2 2312 2331 1939 162, 2115)]
  have hgiant_chk : chkChain (s45Deg2 566 2421 169 81) giantTail s45Zero = true := by decide +kernel
  let getGiant (j : Nat) : Sieve45Div := match j with
  | 0 => s45Zero | k + 1 => (giantTail.getD k (s45Zero, 0)).1
  have hgetGiant : ∀ j : ℕ, j < 50 → valid (getGiant j) ∧ toJ (getGiant j) =
      ((51 * j : ℕ) : ℤ) • g1 := by
    intro j hj; cases j with
    | zero => exact ⟨hM.1, by simp only [getGiant, hM.2.1, mul_zero, Nat.cast_zero, zero_zsmul]⟩
    | succ k =>
      have h0z : toJ s45Zero = ((0 : ℕ) : ℤ) • ((51 : ℤ) • g1) := by
        rw [hM.2.1, Nat.cast_zero, zero_zsmul]
      have h1 :=
          hchkChain (s45Deg2 566 2421 169 81) ((51 : ℤ) • g1) hstepB_ok.1 hstepB_ok.2 giantTail
          s45Zero 0 hgiant_chk hM.1 h0z k
          (by simp only [giantTail, List.length_cons, List.length_nil]; omega)
      refine ⟨h1.1, ?_⟩; simp only [getGiant]; rw [h1.2]; push_cast; module
  let extTail0 : List (Sieve45Div × Nat) := [(s45Deg1 2263 0, 0)]
  have hext_chk0 : chkChain (s45Deg1 2263 0) extTail0 s45Zero = true := by decide +kernel
  let getExt0 (i : Nat) : Sieve45Div := match i with
  | 0 => s45Zero | k + 1 => (extTail0.getD k (s45Zero, 0)).1
  have hgetExt0 : ∀ i : ℕ, i < 2 → valid (getExt0 i) ∧ toJ (getExt0 i) = (i : ℤ) • g0 := by
    intro i hi; cases i with
    | zero => exact ⟨hM.1, by simp only [getExt0, hM.2.1, Nat.cast_zero, zero_zsmul]⟩
    | succ k =>
      have h0z : toJ s45Zero = ((0 : ℕ) : ℤ) • g0 := by rw [hM.2.1, Nat.cast_zero, zero_zsmul]
      have := hchkChain (s45Deg1 2263 0) g0 hvg0 rfl extTail0 s45Zero 0 hext_chk0 hM.1 h0z k
          (by simp only [extTail0, List.length_cons, List.length_nil]; omega)
      simpa only [getExt0, Nat.zero_add] using this
  let bst : Sieve45NatBST :=
      BinaryTree.node 19506341870560 (BinaryTree.node 10337922245058 (BinaryTree.node 4988644027663
      (BinaryTree.node 2079012495931 (BinaryTree.node 1259978947548 (BinaryTree.node 696311196908
      (BinaryTree.node 70470024297 (BinaryTree.node 6036643 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.node 611317206859 (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node
      1123759196463 (BinaryTree.node 703930437524 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.nil))) (BinaryTree.node 1677330307907 (BinaryTree.node 1418763007737
      (BinaryTree.node 1355710201324 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node
      1479994312868 (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node 1824972788589
      (BinaryTree.node 1765127876564 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))))
      (BinaryTree.node 3730397797085 (BinaryTree.node 3027613562293 (BinaryTree.node 2816797772737
      (BinaryTree.node 2526916807916 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node
      3016266939493 (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node 3686010184034
      (BinaryTree.node 3592563204626 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)))
      (BinaryTree.node 4441931737296 (BinaryTree.node 4173699368538 (BinaryTree.node 4170093561514
      (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node 4220458900931 (BinaryTree.nil)
      (BinaryTree.nil))) (BinaryTree.node 4847854730991 (BinaryTree.node 4797641496979
      (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))))) (BinaryTree.node 7076833615239
      (BinaryTree.node 6229186640354 (BinaryTree.node 6002295323537 (BinaryTree.node 5195953528903
      (BinaryTree.node 5141519101526 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node
      5203938640470 (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node 6117932827473
      (BinaryTree.node 6095883877528 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)))
      (BinaryTree.node 6827382009933 (BinaryTree.node 6367103343103 (BinaryTree.node 6283427810492
      (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node 6491911918508 (BinaryTree.nil)
      (BinaryTree.nil))) (BinaryTree.node 6899565442670 (BinaryTree.node 6879546480463
      (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)))) (BinaryTree.node 9008789378173
      (BinaryTree.node 8592282089611 (BinaryTree.node 7658328362535 (BinaryTree.node 7078185681296
      (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node 7668605401898 (BinaryTree.nil)
      (BinaryTree.nil))) (BinaryTree.node 8818837924243 (BinaryTree.node 8702301891664
      (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node 9836980943977
      (BinaryTree.node 9513763315388 (BinaryTree.node 9271819638410 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.node 9748169230886 (BinaryTree.nil) (BinaryTree.nil)))
      (BinaryTree.node 10237661006586 (BinaryTree.node 9933583176590 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.nil)))))) (BinaryTree.node 16167361005206 (BinaryTree.node
      13059844957209 (BinaryTree.node 11897966926909 (BinaryTree.node 11258143080036
      (BinaryTree.node 10768553483159 (BinaryTree.node 10408137894766 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.node 11004643860081 (BinaryTree.nil) (BinaryTree.nil)))
      (BinaryTree.node 11798806786855 (BinaryTree.node 11498542137243 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node 12631236837779 (BinaryTree.node
      12324362542647 (BinaryTree.node 12217132094768 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.node 12493152899128 (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node
      13035711283375 (BinaryTree.node 12979273746540 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.nil)))) (BinaryTree.node 14202001726412 (BinaryTree.node 13849180601128
      (BinaryTree.node 13380454997957 (BinaryTree.node 13164740848824 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.node 13762163145218 (BinaryTree.nil) (BinaryTree.nil)))
      (BinaryTree.node 14027600063033 (BinaryTree.node 13939448045029 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node 15359505517835 (BinaryTree.node
      14665702252221 (BinaryTree.node 14640215692409 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.node 14878453068546 (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node
      15835815833092 (BinaryTree.node 15492113046116 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.nil))))) (BinaryTree.node 17723418720537 (BinaryTree.node 17293677730388
      (BinaryTree.node 16775915743930 (BinaryTree.node 16420905794079 (BinaryTree.node
      16327188217306 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node 16734305337387
      (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node 17272749186080 (BinaryTree.node
      17036048353454 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node
      17650715943000 (BinaryTree.node 17442141069380 (BinaryTree.node 17361884118365
      (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node 17627613947776 (BinaryTree.nil)
      (BinaryTree.nil))) (BinaryTree.node 17687462422482 (BinaryTree.node 17673861069946
      (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)))) (BinaryTree.node 18537289985392
      (BinaryTree.node 18410035602519 (BinaryTree.node 18293195106134 (BinaryTree.node
      17919531111382 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node 18389172250590
      (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node 18530500475634 (BinaryTree.node
      18525010823356 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node
      19094087166891 (BinaryTree.node 18666344915828 (BinaryTree.node 18645482041573
      (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node 18762310846254 (BinaryTree.nil)
      (BinaryTree.nil))) (BinaryTree.node 19404799825868 (BinaryTree.node 19381654159880
      (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))))))) (BinaryTree.node 29279008894186
      (BinaryTree.node 24076234575088 (BinaryTree.node 21696000563651 (BinaryTree.node
      20634609513229 (BinaryTree.node 20146939884498 (BinaryTree.node 20019461353432
      (BinaryTree.node 19693623052579 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node
      20078181218502 (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node 20515633942583
      (BinaryTree.node 20497467652075 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)))
      (BinaryTree.node 21075659483272 (BinaryTree.node 20888145487658 (BinaryTree.node
      20671744145883 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node 20950106462519
      (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node 21563400677668 (BinaryTree.node
      21219691884272 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)))) (BinaryTree.node
      23334327257736 (BinaryTree.node 23116065211407 (BinaryTree.node 22389813417859
      (BinaryTree.node 22291033003898 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node
      22415291767333 (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node 23206335511602
      (BinaryTree.node 23182273924539 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)))
      (BinaryTree.node 23995670493393 (BinaryTree.node 23675062369279 (BinaryTree.node
      23342642384961 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node 23944253053469
      (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node 24073480727887 (BinaryTree.node
      24019799505329 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))))) (BinaryTree.node
      26655016408998 (BinaryTree.node 25157546448539 (BinaryTree.node 24838378257722
      (BinaryTree.node 24727877074163 (BinaryTree.node 24424275837435 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.node 24731147101419 (BinaryTree.nil) (BinaryTree.nil)))
      (BinaryTree.node 25026666559354 (BinaryTree.node 24953307601490 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node 25797371502628 (BinaryTree.node
      25556969528835 (BinaryTree.node 25239859159199 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.node 25574434998876 (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node
      26549602292578 (BinaryTree.node 26050867840729 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.nil)))) (BinaryTree.node 27798814392382 (BinaryTree.node 27356354854706
      (BinaryTree.node 27126747593587 (BinaryTree.node 27121927902568 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.node 27218534651349 (BinaryTree.nil) (BinaryTree.nil)))
      (BinaryTree.node 27567610487353 (BinaryTree.node 27541744879806 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node 28463228780653 (BinaryTree.node
      28262692255415 (BinaryTree.node 28236675289235 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.node 28353212121000 (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node
      29130568020494 (BinaryTree.node 28977707869643 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.nil)))))) (BinaryTree.node 32835058386891 (BinaryTree.node 30826322260880
      (BinaryTree.node 30228126427017 (BinaryTree.node 29978676972637 (BinaryTree.node
      29628171568598 (BinaryTree.node 29397180972923 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.node 29663284999650 (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node
      30155947828674 (BinaryTree.node 30127573780124 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.nil))) (BinaryTree.node 30688405237971 (BinaryTree.node 30563598959130
      (BinaryTree.node 30282939706693 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node
      30661701230144 (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node 30772084980682
      (BinaryTree.node 30733687796111 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))))
      (BinaryTree.node 31913993341144 (BinaryTree.node 31318917701753 (BinaryTree.node
      30959626712788 (BinaryTree.node 30937575861839 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.node 31053221912081 (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node
      31868324103052 (BinaryTree.node 31851575022520 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.nil))) (BinaryTree.node 32456770631192 (BinaryTree.node 32098116047977
      (BinaryTree.node 32066871206463 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node
      32310162977247 (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node 32759546021175
      (BinaryTree.node 32502413532055 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)))))
      (BinaryTree.node 35024183503806 (BinaryTree.node 34027899075363 (BinaryTree.node
      33462954122668 (BinaryTree.node 32885417820424 (BinaryTree.node 32881817698072
      (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node 33311850844536 (BinaryTree.nil)
      (BinaryTree.nil))) (BinaryTree.node 33667899211600 (BinaryTree.node 33644916261114
      (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node 34528595232868
      (BinaryTree.node 34238715359549 (BinaryTree.node 34039241392355 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.node 34473826477950 (BinaryTree.nil) (BinaryTree.nil)))
      (BinaryTree.node 34935247655359 (BinaryTree.node 34639060606943 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.nil)))) (BinaryTree.node 35575518625202 (BinaryTree.node
      35481367364027 (BinaryTree.node 35378183920769 (BinaryTree.node 35290385649598
      (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node 35466398731481 (BinaryTree.nil)
      (BinaryTree.nil))) (BinaryTree.node 35553468005570 (BinaryTree.node 35487754301324
      (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node 36444200829489
      (BinaryTree.node 36351577855350 (BinaryTree.node 35965845390312 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 36934797933921 (BinaryTree.node
      36737833774274 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)))))))
  let bstW : BinaryTree (Nat × Nat × Nat × Nat × Nat) := BinaryTree.node (19506341870560, 1, 1020,
      0, 0) (BinaryTree.node (10337922245058, 0, 968, 0, 1220) (BinaryTree.node (4988644027663, 0,
      537, 0, 2317) (BinaryTree.node (2079012495931, 1, 2110, 0,
      813) (BinaryTree.node (1259978947548, 1, 2039, 0, 872) (BinaryTree.node (696311196908, 0,
      957, 0, 1173) (BinaryTree.node (70470024297, 0, 401, 0, 2200) (BinaryTree.node (6036643, 0,
      1688, 0, 0) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node (611317206859, 0, 2022, 0,
      757) (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node (1123759196463, 0, 2302, 0,
      1514) (BinaryTree.node (703930437524, 0, 1849, 0,
      1627) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node (1677330307907,
      1, 1111, 0, 1095) (BinaryTree.node (1418763007737, 1, 844, 0,
      1121) (BinaryTree.node (1355710201324, 0, 613, 0,
      120) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node (1479994312868, 0, 1090, 0,
      1096) (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node (1824972788589, 1, 252, 0,
      896) (BinaryTree.node (1765127876564, 0, 891, 0,
      868) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)))) (BinaryTree.node (3730397797085,
      0, 515, 0, 2263) (BinaryTree.node (3027613562293, 0, 206, 0,
      1267) (BinaryTree.node (2816797772737, 0, 1601, 0, 636) (BinaryTree.node (2526916807916, 0,
      1306, 0, 1653) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node (3016266939493, 0, 1161,
      0, 2095) (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node (3686010184034, 0, 1532, 0,
      733) (BinaryTree.node (3592563204626, 1, 2367, 0,
      1994) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node (4441931737296,
      1, 1741, 0, 1863) (BinaryTree.node (4173699368538, 1, 2279, 0,
      2233) (BinaryTree.node (4170093561514, 1, 1878, 0,
      427) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node (4220458900931, 1, 743, 0,
      800) (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node (4847854730991, 0, 743, 0,
      800) (BinaryTree.node (4797641496979, 0, 167, 0,
      1659) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))))) (BinaryTree.node (7076833615239,
      1, 562, 0, 2316) (BinaryTree.node (6229186640354, 0, 528, 0,
      2171) (BinaryTree.node (6002295323537, 1, 756, 0, 763) (BinaryTree.node (5195953528903, 0, 8,
      0, 0) (BinaryTree.node (5141519101526, 0, 875, 0,
      1266) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node (5203938640470, 0, 1053, 0,
      301) (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node (6117932827473, 0, 1770, 0,
      2025) (BinaryTree.node (6095883877528, 0, 1997, 0,
      1688) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node (6827382009933,
      0, 1865, 0, 1441) (BinaryTree.node (6367103343103, 1, 1703, 0,
      326) (BinaryTree.node (6283427810492, 0, 1820, 0,
      2258) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node (6491911918508, 0, 277, 0,
      356) (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node (6899565442670, 1, 80, 0,
      872) (BinaryTree.node (6879546480463, 0, 1967, 0,
      2179) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)))) (BinaryTree.node (9008789378173,
      0, 1737, 0, 186) (BinaryTree.node (8592282089611, 0, 575, 0,
      1531) (BinaryTree.node (7658328362535, 1, 449, 0, 1389) (BinaryTree.node (7078185681296, 1,
      1971, 0, 1157) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node (7668605401898, 0, 2394,
      0, 1612) (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node (8818837924243, 0, 1199, 0,
      1703) (BinaryTree.node (8702301891664, 0, 1481, 0,
      1230) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node (9836980943977,
      0, 762, 0, 789) (BinaryTree.node (9513763315388, 0, 2151, 0,
      797) (BinaryTree.node (9271819638410, 1, 1284, 0,
      1428) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node (9748169230886, 1, 1389, 0,
      802) (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node (10237661006586, 1, 2388, 0,
      2079) (BinaryTree.node (9933583176590, 1, 786, 0,
      1437) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)))))) (BinaryTree.node
      (16167361005206, 1, 853, 0, 2405) (BinaryTree.node (13059844957209, 0, 1589, 0,
      249) (BinaryTree.node (11897966926909, 0, 2517, 0, 1452) (BinaryTree.node (11258143080036, 0,
      2056, 0, 2341) (BinaryTree.node (10768553483159, 0, 1226, 0,
      1756) (BinaryTree.node (10408137894766, 1, 1617, 0,
      470) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node (11004643860081, 1, 2357, 0,
      2174) (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node (11798806786855, 0, 1733, 0,
      2104) (BinaryTree.node (11498542137243, 0, 721, 0,
      633) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node (12631236837779,
      1, 2342, 0, 991) (BinaryTree.node (12324362542647, 1, 1077, 0,
      1257) (BinaryTree.node (12217132094768, 1, 1095, 0,
      100) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node (12493152899128, 0, 1373, 0,
      931) (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node (13035711283375, 1, 423, 0,
      1664) (BinaryTree.node (12979273746540, 1, 952, 0,
      12) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)))) (BinaryTree.node (14202001726412,
      0, 638, 0, 884) (BinaryTree.node (13849180601128, 0, 2331, 0,
      1365) (BinaryTree.node (13380454997957, 0, 317, 0, 1041) (BinaryTree.node (13164740848824, 1,
      1673, 0, 2237) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node (13762163145218, 1, 186,
      0, 1129) (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node (14027600063033, 1, 2406, 0,
      105) (BinaryTree.node (13939448045029, 0, 300, 0,
      1986) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node (15359505517835,
      0, 381, 0, 849) (BinaryTree.node (14665702252221, 0, 922, 0,
      1551) (BinaryTree.node (14640215692409, 1, 1295, 0,
      1915) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node (14878453068546, 1, 107, 0,
      1326) (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node (15835815833092, 1, 1536, 0,
      1597) (BinaryTree.node (15492113046116, 0, 2201, 0,
      956) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))))) (BinaryTree.node (17723418720537,
      1, 151, 0, 943) (BinaryTree.node (17293677730388, 1, 2457, 0,
      903) (BinaryTree.node (16775915743930, 1, 939, 0, 204) (BinaryTree.node (16420905794079, 1,
      2194, 0, 675) (BinaryTree.node (16327188217306, 0, 231, 0,
      1517) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node (16734305337387, 0, 757, 0,
      1018) (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node (17272749186080, 1, 2095, 0,
      2098) (BinaryTree.node (17036048353454, 1, 1231, 0,
      2349) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node (17650715943000,
      0, 1038, 0, 1703) (BinaryTree.node (17442141069380, 0, 563, 0,
      485) (BinaryTree.node (17361884118365, 1, 2288, 0,
      2430) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node (17627613947776, 1, 859, 0,
      511) (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node (17687462422482, 1, 2000, 0,
      401) (BinaryTree.node (17673861069946, 0, 2156, 0,
      784) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)))) (BinaryTree.node (18537289985392,
      1, 810, 0, 1480) (BinaryTree.node (18410035602519, 0, 2174, 0,
      1373) (BinaryTree.node (18293195106134, 1, 1774, 0, 25) (BinaryTree.node (17919531111382, 0,
      2285, 0, 645) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node (18389172250590, 0, 509, 0,
      1995) (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node (18530500475634, 1, 2032, 0,
      285) (BinaryTree.node (18525010823356, 1, 488, 0,
      476) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node (19094087166891,
      1, 944, 0, 1204) (BinaryTree.node (18666344915828, 0, 2011, 0,
      1175) (BinaryTree.node (18645482041573, 0, 346, 0,
      496) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node (18762310846254, 1, 746, 0,
      649) (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node (19404799825868, 0, 1482, 0,
      2150) (BinaryTree.node (19381654159880, 0, 364, 0,
      122) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))))))) (BinaryTree.node
      (29279008894186, 1, 156, 0, 512) (BinaryTree.node (24076234575088, 1, 1568, 0,
      2391) (BinaryTree.node (21696000563651, 0, 2139, 0, 1122) (BinaryTree.node (20634609513229,
      1, 326, 0, 2197) (BinaryTree.node (20146939884498, 0, 991, 0,
      274) (BinaryTree.node (20019461353432, 1, 1289, 0, 125) (BinaryTree.node (19693623052579, 1,
      232, 0, 557) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node (20078181218502, 0, 1762, 0,
      2304) (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node (20515633942583, 1, 766, 0,
      2134) (BinaryTree.node (20497467652075, 1, 665, 0,
      171) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node (21075659483272,
      0, 1196, 0, 2305) (BinaryTree.node (20888145487658, 1, 1667, 0,
      477) (BinaryTree.node (20671744145883, 0, 944, 0,
      1204) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node (20950106462519, 1, 2469, 0,
      1323) (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node (21563400677668, 0, 319, 0,
      2199) (BinaryTree.node (21219691884272, 1, 984, 0,
      2029) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)))) (BinaryTree.node (23334327257736,
      1, 2421, 0, 1665) (BinaryTree.node (23116065211407, 0, 2220, 0,
      2348) (BinaryTree.node (22389813417859, 0, 1598, 0, 1837) (BinaryTree.node (22291033003898,
      1, 1402, 0, 100) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node (22415291767333, 1,
      1225, 0, 677) (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node (23206335511602, 0, 189,
      0, 811) (BinaryTree.node (23182273924539, 1, 1462, 0,
      231) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node (23995670493393,
      0, 931, 0, 648) (BinaryTree.node (23675062369279, 0, 2203, 0,
      661) (BinaryTree.node (23342642384961, 1, 2468, 0,
      744) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node (23944253053469, 1, 476, 0,
      2103) (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node (24073480727887, 0, 1165, 0,
      1764) (BinaryTree.node (24019799505329, 1, 2097, 0,
      2280) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))))) (BinaryTree.node
      (26655016408998, 0, 2219, 0, 1205) (BinaryTree.node (25157546448539, 0, 3, 0,
      0) (BinaryTree.node (24838378257722, 1, 1425, 0, 365) (BinaryTree.node (24727877074163, 0,
      2471, 0, 1992) (BinaryTree.node (24424275837435, 1, 178, 0,
      788) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node (24731147101419, 1, 1443, 0,
      420) (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node (25026666559354, 0, 1136, 0,
      141) (BinaryTree.node (24953307601490, 1, 1513, 0,
      1272) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node (25797371502628,
      0, 464, 0, 897) (BinaryTree.node (25556969528835, 0, 1799, 0,
      919) (BinaryTree.node (25239859159199, 1, 430, 0,
      617) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node (25574434998876, 1, 2284, 0,
      550) (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node (26549602292578, 1, 1678, 0,
      2172) (BinaryTree.node (26050867840729, 1, 163, 0,
      331) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)))) (BinaryTree.node (27798814392382,
      1, 436, 0, 1053) (BinaryTree.node (27356354854706, 1, 618, 0,
      867) (BinaryTree.node (27126747593587, 1, 2503, 0, 1940) (BinaryTree.node (27121927902568, 1,
      1734, 0, 0) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node (27218534651349, 0, 1758, 0,
      1174) (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node (27567610487353, 1, 513, 0,
      1899) (BinaryTree.node (27541744879806, 0, 369, 0,
      1845) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node (28463228780653,
      0, 1945, 0, 622) (BinaryTree.node (28262692255415, 1, 173, 0,
      2061) (BinaryTree.node (28236675289235, 0, 1321, 0,
      530) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node (28353212121000, 0, 1039, 0,
      595) (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node (29130568020494, 1, 79, 0,
      1807) (BinaryTree.node (28977707869643, 1, 799, 0,
      953) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)))))) (BinaryTree.node
      (32835058386891, 1, 1777, 0, 1098) (BinaryTree.node (30826322260880, 0, 1992, 0,
      126) (BinaryTree.node (30228126427017, 0, 655, 0, 2294) (BinaryTree.node (29978676972637, 1,
      1958, 0, 1371) (BinaryTree.node (29628171568598, 1, 654, 0,
      1644) (BinaryTree.node (29397180972923, 1, 2071, 0,
      1493) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node (29663284999650, 0, 240, 0,
      612) (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node (30155947828674, 1, 2440, 0,
      2135) (BinaryTree.node (30127573780124, 0, 1179, 0,
      1171) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node (30688405237971,
      1, 817, 0, 768) (BinaryTree.node (30563598959130, 0, 2243, 0,
      1023) (BinaryTree.node (30282939706693, 1, 572, 0,
      1687) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node (30661701230144, 0, 289, 0,
      2299) (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node (30772084980682, 0, 700, 0,
      2096) (BinaryTree.node (30733687796111, 0, 1061, 0,
      678) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)))) (BinaryTree.node (31913993341144,
      0, 1645, 0, 804) (BinaryTree.node (31318917701753, 1, 884, 0,
      1262) (BinaryTree.node (30959626712788, 0, 523, 0, 1178) (BinaryTree.node (30937575861839, 0,
      750, 0, 454) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node (31053221912081, 1, 1764, 0,
      1121) (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node (31868324103052, 0, 1704, 0,
      1725) (BinaryTree.node (31851575022520, 0, 1467, 0,
      396) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node (32456770631192,
      1, 1840, 0, 319) (BinaryTree.node (32098116047977, 1, 2207, 0,
      1414) (BinaryTree.node (32066871206463, 0, 1983, 0,
      1500) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node (32310162977247, 1, 1593, 0,
      1483) (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node (32759546021175, 1, 2042, 0,
      985) (BinaryTree.node (32502413532055, 0, 1075, 0,
      986) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))))) (BinaryTree.node (35024183503806,
      0, 1647, 0, 1297) (BinaryTree.node (34027899075363, 0, 2314, 0,
      241) (BinaryTree.node (33462954122668, 1, 153, 0, 0) (BinaryTree.node (32885417820424, 1,
      642, 0, 758) (BinaryTree.node (32881817698072, 1, 241, 0,
      662) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node (33311850844536, 1, 2377, 0,
      1327) (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node (33667899211600, 1, 412, 0,
      133) (BinaryTree.node (33644916261114, 1, 358, 0,
      1970) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node (34528595232868,
      0, 1214, 0, 2168) (BinaryTree.node (34238715359549, 0, 919, 0,
      1307) (BinaryTree.node (34039241392355, 0, 1359, 0,
      2342) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node (34473826477950, 1, 438, 0,
      1509) (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node (34935247655359, 0, 1632, 0,
      0) (BinaryTree.node (34639060606943, 1, 1383, 0,
      1459) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)))) (BinaryTree.node (35575518625202,
      0, 1430, 0, 1330) (BinaryTree.node (35481367364027, 1, 2356, 0,
      961) (BinaryTree.node (35378183920769, 1, 1409, 0, 1364) (BinaryTree.node (35290385649598, 0,
      1629, 0, 29) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node (35466398731481, 1, 48, 0,
      0) (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node (35553468005570, 1, 447, 0,
      1258) (BinaryTree.node (35487754301324, 0, 80, 0,
      872) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node (36444200829489,
      0, 498, 0, 2122) (BinaryTree.node (36351577855350, 0, 671, 0,
      27) (BinaryTree.node (35965845390312, 0, 682, 0,
      2326) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (36934797933921,
      0, 1032, 0, 436) (BinaryTree.node (36737833774274, 1, 1304, 0,
      221) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)))))))
  let chkBST : BinaryTree Nat → BinaryTree (Nat × Nat × Nat × Nat × Nat) → Bool := fun t =>
    @BinaryTree.rec Nat (fun _ => BinaryTree (Nat × Nat × Nat × Nat × Nat) → Bool)
      (fun tw => match tw with | BinaryTree.nil => true | _ => false)
      (fun pk _ _ ihl ihr tw => match tw with
        | BinaryTree.node (pk', c0, c1, w0, w1) lw rw =>
          let d1 := stepAdd (getGiant (c1 / 51)) (getBaby (c1 % 51)) w1
          let dc := stepAdd (getExt0 c0) d1 w0
          Nat.beq pk pk' && Nat.blt c0 2 && Nat.blt c1 2520 && Nat.testBit
            0x2014d200900ab0a2018904423005470a1883c78130404a78202043202510a88000020010800400c02500870000b0068400889ac023808200c00b2004a1014108090104100a82400c110b01820010925042200c852710a190100040000340594081384020010280014a722f1000048400420000024c00d124060013c00292080000121000404019c006e0021404218050024044110004082101a21a440000000480822a882040011204000054090142108246a00070044000000200142200010300028149950a540c0000000150100019e818290002d406882623804534058100200710030a100842404c861c80140005811090500402a0004100d26101010a1020000aa15240a830022200004018400102056825000000000000803302014808242e2804a52018738602682144481000d180050881801200140000a08600200424a0a060008091420000a41000b200019248da801c08c0c021a08402580c402038906a08a11140081282288002248140400540003d44204000408841e30381509000024010b240010010000d020c822000205140108004228f445040022144149510012480c06982a001200044024825410000000880960000a8100ef6180c4022000060400102022480b4a28002820ca3404d2402c0010001002088240962509a00890022c24e43008210002404424808266131cb6420a0000089028992208101e82480040e18000ca12c020048001043400100080614a542c9480210241400144080508102400000a1001a1020c408141102e12d0c600400041c0570401440048000429002a282902004202a33b04214120c603c80220b808406007102252483881803a000080000802843000c020840080103c71e (c0 * 2520 + c1) &&
            sieve45DivCanonical 2467 d1 && sieve45DivCanonical 2467 dc && Nat.beq (sieve45DivPack
              2467 dc) pk && ihl lw && ihr rw
        | BinaryTree.nil => false) t
  have hbstW_ok : chkBST bst bstW = true := by decide +kernel
  have hbst_map : ∀ t tw, chkBST t tw = true → ∀ pk, sieve45BSTMem t pk = true →
      ∃ c0 c1 : ℕ, c0 < 2 ∧ c1 <
        2520 ∧ Nat.testBit
        0x2014d200900ab0a2018904423005470a1883c78130404a78202043202510a88000020010800400c02500870000b0068400889ac023808200c00b2004a1014108090104100a82400c110b01820010925042200c852710a190100040000340594081384020010280014a722f1000048400420000024c00d124060013c00292080000121000404019c006e0021404218050024044110004082101a21a440000000480822a882040011204000054090142108246a00070044000000200142200010300028149950a540c0000000150100019e818290002d406882623804534058100200710030a100842404c861c80140005811090500402a0004100d26101010a1020000aa15240a830022200004018400102056825000000000000803302014808242e2804a52018738602682144481000d180050881801200140000a08600200424a0a060008091420000a41000b200019248da801c08c0c021a08402580c402038906a08a11140081282288002248140400540003d44204000408841e30381509000024010b240010010000d020c822000205140108004228f445040022144149510012480c06982a001200044024825410000000880960000a8100ef6180c4022000060400102022480b4a28002820ca3404d2402c0010001002088240962509a00890022c24e43008210002404424808266131cb6420a0000089028992208101e82480040e18000ca12c020048001043400100080614a542c9480210241400144080508102400000a1001a1020c408141102e12d0c600400041c0570401440048000429002a282902004202a33b04214120c603c80220b808406007102252483881803a000080000802843000c020840080103c71e (c0 * 2520 + c1) = true ∧
        ∃ dc : Sieve45Div, valid dc ∧ toJ dc = (c0 : ℤ) • g0 +
          (c1 : ℤ) • g1 ∧ sieve45DivPack 2467 dc = pk := by
    intro t; induction t with
    | nil => intro _ _ pk hmem; cases hmem
    | node v l r ihl ihr =>
      intro tw hchk pk hmem; cases tw with
      | nil => cases hchk
      | node wv lw rw =>
        rcases wv with ⟨pk', c0, c1, w0, w1⟩
        simp only [chkBST, Bool.and_eq_true] at hchk
        simp only [sieve45BSTMem] at hmem
        cases hbeq : Nat.beq pk v with
        | true =>
          have hpkv : pk = v := Nat.eq_of_beq_eq_true hbeq
          have hc0_lt : c0 < 2 := Nat.blt_eq.mp hchk.1.1.1.1.1.1.1.2
          have hc1_lt : c1 < 2520 := Nat.blt_eq.mp hchk.1.1.1.1.1.1.2
          rcases hgetGiant (c1 / 51) (by omega) with ⟨hvg, hjg⟩
          rcases hgetBaby (c1 % 51) (Nat.mod_lt _ (by omega)) with ⟨hvb, hjb⟩
          rcases hstepAdd _ _ w1 hvg hvb (hComb.2.1 2467 _ hchk.1.1.1.1.2) with ⟨hvd1, hjd1⟩
          rcases hgetExt0 c0 hc0_lt with ⟨hve0, hje0⟩
          rcases hstepAdd _ _ w0 hve0 hvd1 (hComb.2.1 2467 _ hchk.1.1.1.2) with ⟨hvd, hjd⟩
          refine ⟨c0, c1, hc0_lt, hc1_lt, hchk.1.1.1.1.1.2, _, hvd, ?_,
              (Nat.eq_of_beq_eq_true hchk.1.1.2).trans hpkv.symm⟩
          have hcast : ((51 * (c1 / 51) : ℕ) : ℤ) + ((c1 % 51 : ℕ) : ℤ) = (c1 : ℤ) := by
            exact_mod_cast Nat.div_add_mod c1 51
          rw [hjd, hje0, hjd1, hjg, hjb, ← add_zsmul, hcast]
        | false =>
          rw [hbeq] at hmem; cases hblt : Nat.blt pk v with
          | true => rw [hblt] at hmem; exact ihl lw hchk.1.2 pk hmem
          | false => rw [hblt] at hmem; exact ihr rw hchk.2 pk hmem
  have hyt_0 : sieve45CheckM1Tree 2467 1189 987 true bst 1648 ([(true,
      0x2cc027d0000029a03350000000000000000046a000001d20000000003b10000), (true,
      0x1dd01b600bd02030000028f00000000000001ea02a50000043a033502f8), (true,
      0x158000001ae0000000000a200000000000000000000000000000334002c0000), (true,
      0x370000001eb000000ee0373000002090000026a007200660000000002fe0170)]) = true := by
        decide +kernel
  have hytlen_0 : sieve45YTreeLen ([(true,
      0x2cc027d0000029a03350000000000000000046a000001d20000000003b10000), (true,
      0x1dd01b600bd02030000028f00000000000001ea02a50000043a033502f8), (true,
      0x158000001ae0000000000a200000000000000000000000000000334002c0000), (true,
      0x370000001eb000000ee0373000002090000026a007200660000000002fe0170)]) = 64 := by decide
  have hyt_1 : sieve45CheckM1Tree 2467 1189 987 true bst 1712 ([(true,
      0x24a0000010c000000000000027600000335009300000000000004c400000042), (true,
      0x185000000000000027603e7001104c2000000d2042e0000), (true,
      0x32f000002a502a600000000000001df0000000003120000001b000004ca0000), (true,
      0x20d0000000002dd031b000001440000000001590476000001c20099)]) = true := by decide +kernel
  have hytlen_1 : sieve45YTreeLen ([(true,
      0x24a0000010c000000000000027600000335009300000000000004c400000042), (true,
      0x185000000000000027603e7001104c2000000d2042e0000), (true,
      0x32f000002a502a600000000000001df0000000003120000001b000004ca0000), (true,
      0x20d0000000002dd031b000001440000000001590476000001c20099)]) = 64 := by decide
  have hyt_2 : sieve45CheckM1Tree 2467 1189 987 true bst 1776 ([(true,
      0xd700000000046f021300000157000000000071031b0000000002bd), (true,
      0x10104890000028f00fa00e700000000000004ce000000000482001200000000), (true,
      0x459000000000000009300000104030e019d03b0010c0478003d0000), (true,
      0x4c2000003e403660067000001e2000003740000023d047f000002700000)]) = true := by decide +kernel
  have hytlen_2 : sieve45YTreeLen ([(true,
      0xd700000000046f021300000157000000000071031b0000000002bd), (true,
      0x10104890000028f00fa00e700000000000004ce000000000482001200000000), (true,
      0x459000000000000009300000104030e019d03b0010c0478003d0000), (true,
      0x4c2000003e403660067000001e2000003740000023d047f000002700000)]) = 64 := by decide
  have hyt_3 : sieve45CheckM1Tree 2467 1189 987 true bst 1840 ([(true,
      0x1c1000000000198000004d002ac000002f900000000001a002400fb0000), (true,
      0x258029304280000000000000000035700bf0000000000ac005c), (true,
      0x352046400a603350000010700db0000000003aa038d002200d7035004b904c7), (true,
      0x4cc00d60000000003f3004c02dd049b00000000000004aa010b01ec00000241)]) = true := by
        decide +kernel
  have hytlen_3 : sieve45YTreeLen ([(true,
      0x1c1000000000198000004d002ac000002f900000000001a002400fb0000), (true,
      0x258029304280000000000000000035700bf0000000000ac005c), (true,
      0x352046400a603350000010700db0000000003aa038d002200d7035004b904c7), (true,
      0x4cc00d60000000003f3004c02dd049b00000000000004aa010b01ec00000241)]) = 64 := by decide
  have hyt_4 : sieve45CheckM1Tree 2467 1189 987 true bst 1904 ([(true,
      0x299000000000000000000000000024c005c00d40273004a036e01dc000001a4), (true,
      0x640000019101b501c302a8010b0000033c03440000000000e4014d0000), (true,
      0x45503d9000003c70000000003f4042500000000000003f7000000a800000013), (true,
      0x1c400000000000000b70063000001bf01770019000000000000000002f10000)]) = true := by
        decide +kernel
  have hytlen_4 : sieve45YTreeLen ([(true,
      0x299000000000000000000000000024c005c00d40273004a036e01dc000001a4), (true,
      0x640000019101b501c302a8010b0000033c03440000000000e4014d0000), (true,
      0x45503d9000003c70000000003f4042500000000000003f7000000a800000013), (true,
      0x1c400000000000000b70063000001bf01770019000000000000000002f10000)]) = 64 := by decide
  have hyt_5 : sieve45CheckM1Tree 2467 1189 987 true bst 1968 ([(true,
      0x4ac00000000038400000000000003a40000016e0000000000000000024b0000), (true,
      0x26b0000000000000000035c000000ec0000000000000000000003d6049d), (true,
      0x3980289000002920000000000f901640000000004c9016b011d03c2000003fe), (true,
      0x8f0000008200000373027100900000000000000377000002a90483027d0000)]) = true := by
        decide +kernel
  have hytlen_5 : sieve45YTreeLen ([(true,
      0x4ac00000000038400000000000003a40000016e0000000000000000024b0000), (true,
      0x26b0000000000000000035c000000ec0000000000000000000003d6049d), (true,
      0x3980289000002920000000000f901640000000004c9016b011d03c2000003fe), (true,
      0x8f0000008200000373027100900000000000000377000002a90483027d0000)]) = 64 := by decide
  have hyt_6 : sieve45CheckM1Tree 2467 1189 987 true bst 2032 ([(true,
      0x12f000002b10000000000b70297022901d90000000003fa000000000279001c), (false, 0), (false, 0),
      (false, 953), (false, 839), (false, 0), (false, 661), (false, 1059), (false, 33), (false,
      420), (false, 0), (false, 0), (false, 977)]) = true := by decide +kernel
  have hytlen_6 : sieve45YTreeLen ([(true,
      0x12f000002b10000000000b70297022901d90000000003fa000000000279001c), (false, 0), (false, 0),
      (false, 953), (false, 839), (false, 0), (false, 661), (false, 1059), (false, 33), (false,
      420), (false, 0), (false, 0), (false, 977)]) = 28 := by decide
  have hx_res : ∃ d : Sieve45Div, valid d ∧ toJ d =
      (1189 : ℕ) • j45Point x y hy hs ∧ sieve45BSTMem bst (sieve45DivPack 2467 d) = true := by
    by_cases hxc_0 : x.val < 1712
    · exact hComb.2.2.2.2.2.2.2.2.2 2467 1189 987 h2 valid toJ hM
        (by
            decide)
              (by
                  decide) true bst 1648 ([(true,
                    0x2cc027d0000029a03350000000000000000046a000001d20000000003b10000), (true,
                    0x1dd01b600bd02030000028f00000000000001ea02a50000043a033502f8), (true,
                    0x158000001ae0000000000a200000000000000000000000000000334002c0000), (true,
                    0x370000001eb000000ee0373000002090000026a007200660000000002fe0170)]) hyt_0 x y W
                    hy hs (by omega) (by rw [hytlen_0]; omega) hW
    by_cases hxc_1 : x.val < 1776
    · exact hComb.2.2.2.2.2.2.2.2.2 2467 1189 987 h2 valid toJ hM
        (by
            decide)
              (by
                  decide) true bst 1712 ([(true,
                    0x24a0000010c000000000000027600000335009300000000000004c400000042), (true,
                    0x185000000000000027603e7001104c2000000d2042e0000), (true,
                    0x32f000002a502a600000000000001df0000000003120000001b000004ca0000), (true,
                    0x20d0000000002dd031b000001440000000001590476000001c20099)]) hyt_1 x y W hy hs
                    (by omega) (by rw [hytlen_1]; omega) hW
    by_cases hxc_2 : x.val < 1840
    · exact hComb.2.2.2.2.2.2.2.2.2 2467 1189 987 h2 valid toJ hM
        (by
            decide)
              (by
                  decide) true bst 1776 ([(true,
                    0xd700000000046f021300000157000000000071031b0000000002bd), (true,
                    0x10104890000028f00fa00e700000000000004ce000000000482001200000000), (true,
                    0x459000000000000009300000104030e019d03b0010c0478003d0000), (true,
                    0x4c2000003e403660067000001e2000003740000023d047f000002700000)]) hyt_2 x y W hy
                    hs (by omega) (by rw [hytlen_2]; omega) hW
    by_cases hxc_3 : x.val < 1904
    · exact hComb.2.2.2.2.2.2.2.2.2 2467 1189 987 h2 valid toJ hM
        (by
            decide)
              (by
                  decide) true bst 1840 ([(true,
                    0x1c1000000000198000004d002ac000002f900000000001a002400fb0000), (true,
                    0x258029304280000000000000000035700bf0000000000ac005c), (true,
                    0x352046400a603350000010700db0000000003aa038d002200d7035004b904c7), (true,
                    0x4cc00d60000000003f3004c02dd049b00000000000004aa010b01ec00000241)]) hyt_3 x y W
                    hy hs (by omega) (by rw [hytlen_3]; omega) hW
    by_cases hxc_4 : x.val < 1968
    · exact hComb.2.2.2.2.2.2.2.2.2 2467 1189 987 h2 valid toJ hM
        (by
            decide)
              (by
                  decide) true bst 1904 ([(true,
                    0x299000000000000000000000000024c005c00d40273004a036e01dc000001a4), (true,
                    0x640000019101b501c302a8010b0000033c03440000000000e4014d0000), (true,
                    0x45503d9000003c70000000003f4042500000000000003f7000000a800000013), (true,
                    0x1c400000000000000b70063000001bf01770019000000000000000002f10000)]) hyt_4 x y W
                    hy hs (by omega) (by rw [hytlen_4]; omega) hW
    by_cases hxc_5 : x.val < 2032
    · exact hComb.2.2.2.2.2.2.2.2.2 2467 1189 987 h2 valid toJ hM
        (by
            decide)
              (by
                  decide) true bst 1968 ([(true,
                    0x4ac00000000038400000000000003a40000016e0000000000000000024b0000), (true,
                    0x26b0000000000000000035c000000ec0000000000000000000003d6049d), (true,
                    0x3980289000002920000000000f901640000000004c9016b011d03c2000003fe), (true,
                    0x8f0000008200000373027100900000000000000377000002a90483027d0000)]) hyt_5 x y W
                    hy hs (by omega) (by rw [hytlen_5]; omega) hW
    exact hComb.2.2.2.2.2.2.2.2.2 2467 1189 987 h2 valid toJ hM
        (by
            decide)
              (by
                  decide) true bst 2032 ([(true,
                    0x12f000002b10000000000b70297022901d90000000003fa000000000279001c), (false, 0),
                    (false, 0), (false, 953), (false, 839), (false, 0), (false, 661), (false,
                    1059), (false, 33), (false, 420), (false, 0), (false, 0), (false,
                    977)]) hyt_6 x y W hy hs (by omega) (by rw [hytlen_6]; omega) hW
  rcases hx_res with ⟨d, hvd, hjd, hmem⟩
  rcases hbst_map bst bstW hbstW_ok (sieve45DivPack 2467 d) hmem with ⟨c0, c1, hc0, hc1, hbit, dc,
      hvdc, hjdc, hpk⟩
  have hd_eq : dc = d :=
      hComb.2.2.2.2.2.2.2.2.1 2467 dc d (hM.2.2.2.2.2.2.1 dc hvdc) (hM.2.2.2.2.2.2.1 d hvd) hpk
  have hj_eq : (a0 : ℤ) • g0 + (a1 : ℤ) • g1 = (c0 : ℤ) • g0 + (c1 : ℤ) • g1 := by
    rw [← hphi_m, ← hjd, ← hd_eq, hjdc]
  rcases hinj a0 a1 c0 c1 ha0_lt ha1_lt hc0 hc1 hj_eq with ⟨heq0, heq1⟩
  have hcode : ((((m 0) % (2 : ℤ)) * (2520 : ℤ) + (((1725 : ℤ) * m 0 + (1714 : ℤ) * m 1 +
      (1370 : ℤ) * m 2 + m 3) % (2520 : ℤ))).toNat) = c0 * 2520 + c1 := by
    have hnn0 := Int.emod_nonneg (m 0) (by omega : (2 : ℤ) ≠ 0)
    have hnn1 := Int.emod_nonneg ((1725 : ℤ) * m 0 + (1714 : ℤ) * m 1 + (1370 : ℤ) * m 2 + m 3)
        (by omega : (2520 : ℤ) ≠ 0)
    have h0 : (m 0) % (2 : ℤ) = (c0 : ℤ) := by rw [← heq0]; exact (Int.toNat_of_nonneg hnn0).symm
    have h1 : ((1725 : ℤ) * m 0 + (1714 : ℤ) * m 1 + (1370 : ℤ) * m 2 + m 3) % (2520 : ℤ) =
        (c1 : ℤ) := by rw [← heq1]; exact (Int.toNat_of_nonneg hnn1).symm
    rw [h0, h1]; exact_mod_cast (rfl : ((c0 * 2520 + c1 : ℕ) : ℤ).toNat = c0 * 2520 + c1)
  rw [hcode]; exact hbit

end SingmastersConjecture
