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
# Mordell–Weil Sieve Stage 1 Batch62 (Pillar 6)

Proves `sieve45_stage1_batch_62` (ported from the LEMMA proof graph).
-/

@[expose] public section

namespace SingmastersConjecture

set_option linter.style.longLine false in
set_option maxHeartbeats 4000000 in
-- Ported certificate proof from LEMMA graph requires >200k heartbeats
/-- Stage 1 bootstrap certificate (`Batch62`). -/
theorem sieve45_stage1_batch_62 (hArith : Sieve45AllArithSound) (hComb : Sieve45CombSound)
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
    (hlo : 1236 ≤ x.val) (hhi : x.val < 1648) :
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
      BinaryTree.node 18786992694072 (BinaryTree.node 9644000496461 (BinaryTree.node 3923211787289
      (BinaryTree.node 1860182660415 (BinaryTree.node 1073076270078 (BinaryTree.node 433656311472
      (BinaryTree.node 243374036048 (BinaryTree.node 193844795348 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.nil)) (BinaryTree.node 1067179343519 (BinaryTree.node 905098777116
      (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node 1422955072300
      (BinaryTree.node 1259978947548 (BinaryTree.node 1253788183988 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 1765127876564 (BinaryTree.node
      1591935650592 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)))) (BinaryTree.node
      2857137902330 (BinaryTree.node 2300299240487 (BinaryTree.node 2189950574264 (BinaryTree.node
      2130394385109 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node
      2402077722995 (BinaryTree.node 2329761840206 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.nil))) (BinaryTree.node 3415267407049 (BinaryTree.node 3338524720213
      (BinaryTree.node 3283627760726 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))
      (BinaryTree.node 3834760029864 (BinaryTree.nil) (BinaryTree.nil))))) (BinaryTree.node
      6512310724773 (BinaryTree.node 4770065661262 (BinaryTree.node 4467851813335 (BinaryTree.node
      4028076610495 (BinaryTree.node 3993179212150 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.nil)) (BinaryTree.node 4615469397294 (BinaryTree.node 4537231777513
      (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node 5672061689326
      (BinaryTree.node 5597042720917 (BinaryTree.node 4877011840973 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 6502776466332 (BinaryTree.node
      6312327001296 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)))) (BinaryTree.node
      7696390225928 (BinaryTree.node 7083429177353 (BinaryTree.node 6707569589787 (BinaryTree.node
      6669989652547 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node
      7464487037110 (BinaryTree.node 7392228250568 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.nil))) (BinaryTree.node 7926306287024 (BinaryTree.node 7872253835109
      (BinaryTree.node 7761438412139 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))
      (BinaryTree.node 8883524398581 (BinaryTree.nil) (BinaryTree.nil)))))) (BinaryTree.node
      13808172771131 (BinaryTree.node 12312469119597 (BinaryTree.node 10645923100462
      (BinaryTree.node 9881174632087 (BinaryTree.node 9861209306569 (BinaryTree.node 9687868328984
      (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 10536085715065
      (BinaryTree.node 10231918282005 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)))
      (BinaryTree.node 11199940769615 (BinaryTree.node 11170435846127 (BinaryTree.node
      10973391780626 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node
      11796761840046 (BinaryTree.node 11353524338139 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.nil)))) (BinaryTree.node 13180544133692 (BinaryTree.node 12595305191683
      (BinaryTree.node 12362970840971 (BinaryTree.node 12346373981354 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 13123022367147 (BinaryTree.node
      13031021427710 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node
      13747004421780 (BinaryTree.node 13626335921388 (BinaryTree.node 13488373453126
      (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 13807572612998
      (BinaryTree.nil) (BinaryTree.nil))))) (BinaryTree.node 16327188217306 (BinaryTree.node
      15403834067034 (BinaryTree.node 14311406333564 (BinaryTree.node 13889157958025
      (BinaryTree.node 13833927794975 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))
      (BinaryTree.node 15309861945019 (BinaryTree.node 14727736642931 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node 15901304115090 (BinaryTree.node
      15583744886478 (BinaryTree.node 15410800495840 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.nil)) (BinaryTree.node 16196796934577 (BinaryTree.node 16158294787010
      (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)))) (BinaryTree.node 17566064397783
      (BinaryTree.node 17036048353454 (BinaryTree.node 16603576616542 (BinaryTree.node
      16383765796577 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node
      17519314155495 (BinaryTree.node 17136141999705 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.nil))) (BinaryTree.node 18268518772162 (BinaryTree.node 17969284752110
      (BinaryTree.node 17897196706328 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))
      (BinaryTree.node 18780947864260 (BinaryTree.nil) (BinaryTree.nil))))))) (BinaryTree.node
      27501660776086 (BinaryTree.node 23429175129332 (BinaryTree.node 21471768206062
      (BinaryTree.node 20800129705667 (BinaryTree.node 19875118657394 (BinaryTree.node
      19250077300544 (BinaryTree.node 19200563167512 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.nil)) (BinaryTree.node 20451932413022 (BinaryTree.node 19994360659566
      (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node 21112210222178
      (BinaryTree.node 20897215814682 (BinaryTree.node 20858716764221 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 21154207530990 (BinaryTree.node
      21135033344845 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)))) (BinaryTree.node
      22735221480674 (BinaryTree.node 21926294873705 (BinaryTree.node 21745645446781
      (BinaryTree.node 21644708425472 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))
      (BinaryTree.node 22327776798215 (BinaryTree.node 22154449027291 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node 23247936532280 (BinaryTree.node
      23247343816969 (BinaryTree.node 23002192278436 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.nil)) (BinaryTree.node 23308505856518 (BinaryTree.nil) (BinaryTree.nil)))))
      (BinaryTree.node 25835934269401 (BinaryTree.node 24318121478787 (BinaryTree.node
      23959931910341 (BinaryTree.node 23932488523513 (BinaryTree.node 23567143764152
      (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 24272468478760
      (BinaryTree.node 24226269202331 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)))
      (BinaryTree.node 25039049448134 (BinaryTree.node 24692535102511 (BinaryTree.node
      24460208730251 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node
      25701990387115 (BinaryTree.node 25258752509638 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.nil)))) (BinaryTree.node 26906733587393 (BinaryTree.node 26108295430147
      (BinaryTree.node 25885077525877 (BinaryTree.node 25855571730421 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 26694129815257 (BinaryTree.node
      26114838347278 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node
      27367640397356 (BinaryTree.node 27194305573323 (BinaryTree.node 27174333982823
      (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 27411509623857
      (BinaryTree.nil) (BinaryTree.nil)))))) (BinaryTree.node 32178501108649 (BinaryTree.node
      29949021832104 (BinaryTree.node 28896365973356 (BinaryTree.node 28035472325288
      (BinaryTree.node 27695827623322 (BinaryTree.node 27664097655093 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 28535844806110 (BinaryTree.node
      28389287385496 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node
      29359118035104 (BinaryTree.node 29294069982851 (BinaryTree.node 28897603711264
      (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 29663284999650
      (BinaryTree.node 29453532315602 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))))
      (BinaryTree.node 30552736169224 (BinaryTree.node 30178714923519 (BinaryTree.node
      30057466588876 (BinaryTree.node 29972077893799 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.nil)) (BinaryTree.node 30543196624739 (BinaryTree.node 30425890118722
      (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node 31296777300004
      (BinaryTree.node 30743190670342 (BinaryTree.node 30633140750537 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 31895924092356 (BinaryTree.nil)
      (BinaryTree.nil))))) (BinaryTree.node 34337889025312 (BinaryTree.node 33062336513342
      (BinaryTree.node 32587664435773 (BinaryTree.node 32518281570751 (BinaryTree.node
      32285444440754 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node
      33027438643035 (BinaryTree.node 32781986082904 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.nil))) (BinaryTree.node 33771878434048 (BinaryTree.node 33735033868081
      (BinaryTree.node 33132300446769 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))
      (BinaryTree.node 34136955054443 (BinaryTree.nil) (BinaryTree.nil)))) (BinaryTree.node
      35931757603671 (BinaryTree.node 35290385649598 (BinaryTree.node 34865565978542
      (BinaryTree.node 34859198339416 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))
      (BinaryTree.node 35801728008226 (BinaryTree.node 35795527494582 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node 35992999510628 (BinaryTree.node
      35988330317415 (BinaryTree.node 35937802472776 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.nil)) (BinaryTree.node 36620690836345 (BinaryTree.nil) (BinaryTree.nil)))))))
  let bstW : BinaryTree (Nat × Nat × Nat × Nat × Nat) := BinaryTree.node (18786992694072, 0, 648,
      0, 724) (BinaryTree.node (9644000496461, 0, 2294, 0, 1619) (BinaryTree.node (3923211787289,
      1, 328, 0, 1685) (BinaryTree.node (1860182660415, 0, 1716, 0,
      1290) (BinaryTree.node (1073076270078, 0, 1708, 0, 2315) (BinaryTree.node (433656311472, 1,
      2119, 0, 65) (BinaryTree.node (243374036048, 1, 213, 0, 1025) (BinaryTree.node (193844795348,
      1, 1438, 0,
      447) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (1067179343519, 0,
      1662, 0, 2230) (BinaryTree.node (905098777116, 0, 1372, 0,
      325) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node (1422955072300,
      0, 385, 0, 666) (BinaryTree.node (1259978947548, 1, 2039, 0,
      872) (BinaryTree.node (1253788183988, 1, 1688, 0,
      0) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (1765127876564, 0,
      891, 0, 868) (BinaryTree.node (1591935650592, 1, 2218, 0,
      834) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)))) (BinaryTree.node (2857137902330,
      0, 1530, 0, 0) (BinaryTree.node (2300299240487, 0, 2329, 0,
      1768) (BinaryTree.node (2189950574264, 0, 1925, 0, 973) (BinaryTree.node (2130394385109, 1,
      55, 0,
      278) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (2402077722995, 0,
      1081, 0, 1626) (BinaryTree.node (2329761840206, 1, 1575, 0,
      154) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node (3415267407049,
      1, 985, 0, 648) (BinaryTree.node (3338524720213, 0, 163, 0,
      331) (BinaryTree.node (3283627760726, 1, 1340, 0,
      648) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (3834760029864, 1,
      2178, 0, 391) (BinaryTree.nil) (BinaryTree.nil))))) (BinaryTree.node (6512310724773, 0, 1976,
      0, 333) (BinaryTree.node (4770065661262, 0, 934, 0, 396) (BinaryTree.node (4467851813335, 1,
      934, 0, 396) (BinaryTree.node (4028076610495, 0, 754, 0, 93) (BinaryTree.node (3993179212150,
      1, 1198, 0,
      565) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (4615469397294, 0,
      1942, 0, 784) (BinaryTree.node (4537231777513, 0, 1153, 0,
      1560) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node (5672061689326,
      1, 1078, 0, 1357) (BinaryTree.node (5597042720917, 0, 1158, 0,
      1657) (BinaryTree.node (4877011840973, 1, 1013, 0,
      2065) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (6502776466332,
      1, 946, 0, 2340) (BinaryTree.node (6312327001296, 0, 1213, 0,
      340) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)))) (BinaryTree.node (7696390225928,
      0, 325, 0, 605) (BinaryTree.node (7083429177353, 1, 860, 0,
      2284) (BinaryTree.node (6707569589787, 1, 1725, 0, 1376) (BinaryTree.node (6669989652547, 0,
      2054, 0,
      1973) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (7464487037110,
      0, 298, 0, 1401) (BinaryTree.node (7392228250568, 0, 2280, 0,
      1563) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node (7926306287024,
      0, 892, 0, 1858) (BinaryTree.node (7872253835109, 0, 731, 0,
      1181) (BinaryTree.node (7761438412139, 0, 548, 0,
      878) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (8883524398581, 1,
      66, 0, 2159) (BinaryTree.nil) (BinaryTree.nil)))))) (BinaryTree.node (13808172771131, 1, 689,
      0, 2102) (BinaryTree.node (12312469119597, 0, 24, 0, 0) (BinaryTree.node (10645923100462, 1,
      2497, 0, 2392) (BinaryTree.node (9881174632087, 1, 181, 0,
      1577) (BinaryTree.node (9861209306569, 0, 249, 0, 137) (BinaryTree.node (9687868328984, 0,
      745, 0,
      62) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (10536085715065, 0,
      1655, 0, 813) (BinaryTree.node (10231918282005, 0, 1048, 0,
      825) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node (11199940769615,
      0, 2315, 0, 1811) (BinaryTree.node (11170435846127, 1, 691, 0,
      964) (BinaryTree.node (10973391780626, 0, 1610, 0,
      508) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (11796761840046,
      0, 2215, 0, 2247) (BinaryTree.node (11353524338139, 1, 419, 0,
      1289) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)))) (BinaryTree.node (13180544133692,
      1, 314, 0, 977) (BinaryTree.node (12595305191683, 1, 574, 0,
      1496) (BinaryTree.node (12362970840971, 1, 227, 0, 2340) (BinaryTree.node (12346373981354, 0,
      951, 0,
      750) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (13123022367147,
      0, 1422, 0, 2287) (BinaryTree.node (13031021427710, 0, 510, 0,
      0) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node (13747004421780, 0,
      357, 0, 0) (BinaryTree.node (13626335921388, 1, 1454, 0,
      1398) (BinaryTree.node (13488373453126, 1, 1992, 0,
      126) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (13807572612998,
      0, 2058, 0, 2032) (BinaryTree.nil) (BinaryTree.nil))))) (BinaryTree.node (16327188217306, 0,
      231, 0, 1517) (BinaryTree.node (15403834067034, 0, 278, 0,
      361) (BinaryTree.node (14311406333564, 0, 742, 0, 1864) (BinaryTree.node (13889157958025, 0,
      283, 0, 1831) (BinaryTree.node (13833927794975, 0, 1086, 0,
      571) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (15309861945019,
      0, 2238, 0, 700) (BinaryTree.node (14727736642931, 0, 2006, 0,
      359) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node (15901304115090,
      0, 1728, 0, 784) (BinaryTree.node (15583744886478, 1, 2395, 0,
      2384) (BinaryTree.node (15410800495840, 1, 636, 0,
      73) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (16196796934577, 0,
      2191, 0, 1871) (BinaryTree.node (16158294787010, 0, 1685, 0,
      95) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)))) (BinaryTree.node (17566064397783,
      0, 2111, 0, 2275) (BinaryTree.node (17036048353454, 1, 1231, 0,
      2349) (BinaryTree.node (16603576616542, 0, 2316, 0, 342) (BinaryTree.node (16383765796577, 0,
      1576, 0,
      530) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (17519314155495,
      1, 496, 0, 448) (BinaryTree.node (17136141999705, 1, 2448, 0,
      0) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node (18268518772162, 0,
      1872, 0, 1766) (BinaryTree.node (17969284752110, 0, 1401, 0,
      627) (BinaryTree.node (17897196706328, 0, 525, 0,
      1520) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (18780947864260,
      0, 1964, 0, 2350) (BinaryTree.nil) (BinaryTree.nil))))))) (BinaryTree.node (27501660776086,
      1, 2116, 0, 659) (BinaryTree.node (23429175129332, 1, 1066, 0,
      1109) (BinaryTree.node (21471768206062, 1, 125, 0, 254) (BinaryTree.node (20800129705667, 1,
      777, 0, 186) (BinaryTree.node (19875118657394, 1, 876, 0,
      1965) (BinaryTree.node (19250077300544, 0, 2221, 0, 1289) (BinaryTree.node (19200563167512,
      0, 1121, 0,
      724) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (20451932413022,
      0, 204, 0, 0) (BinaryTree.node (19994360659566, 0, 570, 0,
      1500) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node (21112210222178,
      0, 341, 0, 1241) (BinaryTree.node (20897215814682, 0, 835, 0,
      1570) (BinaryTree.node (20858716764221, 0, 329, 0,
      1403) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (21154207530990,
      0, 792, 0, 235) (BinaryTree.node (21135033344845, 0, 1904, 0,
      1812) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)))) (BinaryTree.node (22735221480674,
      0, 1327, 0, 367) (BinaryTree.node (21926294873705, 1, 451, 0,
      2431) (BinaryTree.node (21745645446781, 0, 282, 0, 724) (BinaryTree.node (21644708425472, 1,
      1884, 0,
      1735) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (22327776798215,
      0, 514, 0, 432) (BinaryTree.node (22154449027291, 0, 310, 0,
      354) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node (23247936532280,
      0, 462, 0, 1197) (BinaryTree.node (23247343816969, 1, 1831, 0,
      1045) (BinaryTree.node (23002192278436, 1, 923, 0,
      2005) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (23308505856518,
      0, 2163, 0, 546) (BinaryTree.nil) (BinaryTree.nil))))) (BinaryTree.node (25835934269401, 0,
      86, 0, 471) (BinaryTree.node (24318121478787, 0, 961, 0,
      122) (BinaryTree.node (23959931910341, 0, 596, 0, 2076) (BinaryTree.node (23932488523513, 0,
      1098, 0, 2146) (BinaryTree.node (23567143764152, 1, 528, 0,
      2171) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (24272468478760,
      0, 184, 0, 981) (BinaryTree.node (24226269202331, 0, 156, 0,
      512) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node (25039049448134,
      0, 2117, 0, 1290) (BinaryTree.node (24692535102511, 1, 2293, 0,
      2098) (BinaryTree.node (24460208730251, 1, 1946, 0,
      66) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (25701990387115, 1,
      2101, 0, 1994) (BinaryTree.node (25258752509638, 0, 305, 0,
      1629) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)))) (BinaryTree.node (26906733587393,
      1, 421, 0, 2363) (BinaryTree.node (26108295430147, 0, 144, 0,
      2089) (BinaryTree.node (25885077525877, 1, 1829, 0, 2194) (BinaryTree.node (25855571730421,
      0, 205, 0,
      1258) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (26694129815257,
      1, 1296, 0, 873) (BinaryTree.node (26114838347278, 0, 1389, 0,
      802) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node (27367640397356,
      0, 1775, 0, 966) (BinaryTree.node (27194305573323, 0, 2271, 0,
      2228) (BinaryTree.node (27174333982823, 1, 2339, 0,
      1745) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (27411509623857,
      0, 226, 0, 2191) (BinaryTree.nil) (BinaryTree.nil)))))) (BinaryTree.node (32178501108649, 1,
      1507, 0, 415) (BinaryTree.node (29949021832104, 1, 146, 0,
      1665) (BinaryTree.node (28896365973356, 1, 2159, 0, 974) (BinaryTree.node (28035472325288, 1,
      152, 0, 2113) (BinaryTree.node (27695827623322, 1, 775, 0,
      270) (BinaryTree.node (27664097655093, 1, 801, 0,
      392) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (28535844806110,
      1, 2111, 0, 2275) (BinaryTree.node (28389287385496, 0, 779, 0,
      446) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node (29359118035104,
      0, 2195, 0, 693) (BinaryTree.node (29294069982851, 0, 1972, 0,
      1137) (BinaryTree.node (28897603711264, 0, 267, 0,
      771) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (29663284999650,
      0, 240, 0, 612) (BinaryTree.node (29453532315602, 1, 1374, 0,
      1852) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)))) (BinaryTree.node (30552736169224,
      1, 1574, 0, 126) (BinaryTree.node (30178714923519, 0, 377, 0,
      1742) (BinaryTree.node (30057466588876, 0, 186, 0, 1129) (BinaryTree.node (29972077893799, 1,
      1660, 0,
      1495) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (30543196624739,
      0, 544, 0, 1669) (BinaryTree.node (30425890118722, 0, 4, 0,
      0) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node (31296777300004, 1,
      1361, 0, 818) (BinaryTree.node (30743190670342, 0, 1307, 0,
      36) (BinaryTree.node (30633140750537, 1, 785, 0,
      139) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (31895924092356,
      1, 413, 0, 417) (BinaryTree.nil) (BinaryTree.nil))))) (BinaryTree.node (34337889025312, 0,
      1040, 0, 265) (BinaryTree.node (33062336513342, 1, 1322, 0,
      873) (BinaryTree.node (32587664435773, 1, 1586, 0, 1562) (BinaryTree.node (32518281570751, 0,
      1367, 0, 1247) (BinaryTree.node (32285444440754, 0, 1586, 0,
      1562) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (33027438643035,
      0, 1766, 0, 301) (BinaryTree.node (32781986082904, 0, 2045, 0,
      705) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node (33771878434048,
      1, 1180, 0, 2310) (BinaryTree.node (33735033868081, 0, 1921, 0,
      300) (BinaryTree.node (33132300446769, 1, 2192, 0,
      1497) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (34136955054443,
      1, 1980, 0, 745) (BinaryTree.nil) (BinaryTree.nil)))) (BinaryTree.node (35931757603671, 0,
      218, 0, 383) (BinaryTree.node (35290385649598, 0, 1629, 0,
      29) (BinaryTree.node (34865565978542, 0, 595, 0, 1847) (BinaryTree.node (34859198339416, 0,
      1298, 0,
      672) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (35801728008226,
      1, 832, 0, 0) (BinaryTree.node (35795527494582, 1, 481, 0,
      1022) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node (35992999510628,
      0, 2266, 0, 795) (BinaryTree.node (35988330317415, 0, 858, 0,
      1287) (BinaryTree.node (35937802472776, 1, 1537, 0,
      1046) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (36620690836345,
      1, 2425, 0, 1943) (BinaryTree.nil) (BinaryTree.nil)))))))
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
  have hyt_0 : sieve45CheckM1Tree 2467 1189 987 true bst 1236 ([(true,
      0x2f10000000000000288000004bc028c00000000000000000188010f04cc0000), (true,
      0x352002800000000009a02060000000002a60000000000000000002b), (true,
      0x29700d30395041d00c200000000000002d7022a00000280000000000000042b), (true,
      0x3640251023300420000000004c9000000000000000000000000)]) = true := by decide +kernel
  have hytlen_0 : sieve45YTreeLen ([(true,
      0x2f10000000000000288000004bc028c00000000000000000188010f04cc0000), (true,
      0x352002800000000009a02060000000002a60000000000000000002b), (true,
      0x29700d30395041d00c200000000000002d7022a00000280000000000000042b), (true,
      0x3640251023300420000000004c9000000000000000000000000)]) = 64 := by decide
  have hyt_1 : sieve45CheckM1Tree 2467 1189 987 true bst 1300 ([(true,
      0x2ca000000a8000002d60000010b031900000000036503450000000004860000), (true,
      0x1850000000004330000000000000000044d0000037f022604bd000002ee0017), (true,
      0x4104c6000003440000034700000000016b005a000000000000), (true,
      0x2c50000010a000002d4000000000421008802b90000003003ed01df03da0000)]) = true := by
        decide +kernel
  have hytlen_1 : sieve45YTreeLen ([(true,
      0x2ca000000a8000002d60000010b031900000000036503450000000004860000), (true,
      0x1850000000004330000000000000000044d0000037f022604bd000002ee0017), (true,
      0x4104c6000003440000034700000000016b005a000000000000), (true,
      0x2c50000010a000002d4000000000421008802b90000003003ed01df03da0000)]) = 64 := by decide
  have hyt_2 : sieve45CheckM1Tree 2467 1189 987 true bst 1364 ([(true,
      0x47802b001ec000003950000000000000000027e040f00000285000001190000), (true,
      0x1e20000011a00e60000000002d202c7000000000000002000000476008a), (true,
      0x1bd00000000039100000472000000000322046c000002b80000), (true,
      0x12f000001cf00000388001c00490449027401ef04cb00000000046a00000217)]) = true := by
        decide +kernel
  have hytlen_2 : sieve45YTreeLen ([(true,
      0x47802b001ec000003950000000000000000027e040f00000285000001190000), (true,
      0x1e20000011a00e60000000002d202c7000000000000002000000476008a), (true,
      0x1bd00000000039100000472000000000322046c000002b80000), (true,
      0x12f000001cf00000388001c00490449027401ef04cb00000000046a00000217)]) = 64 := by decide
  have hyt_3 : sieve45CheckM1Tree 2467 1189 987 true bst 1428 ([(true,
      0x46903ad03a2000000000000015401500000012c0000036800000000045f0377), (true,
      0x48200000000000000000000005901e303b5000000d602ed00b00000), (true,
      0x1790000029300000000000000000000037c00000000000002e5012901a9), (true,
      0x33300000035000001030000000003e1000001c30000033300000000010a0000)]) = true := by
        decide +kernel
  have hytlen_3 : sieve45YTreeLen ([(true,
      0x46903ad03a2000000000000015401500000012c0000036800000000045f0377), (true,
      0x48200000000000000000000005901e303b5000000d602ed00b00000), (true,
      0x1790000029300000000000000000000037c00000000000002e5012901a9), (true,
      0x33300000035000001030000000003e1000001c30000033300000000010a0000)]) = 64 := by decide
  have hyt_4 : sieve45CheckM1Tree 2467 1189 987 true bst 1492 ([(true,
      0x40000f7000000000000000001c80000000002f8000000000000000003230164), (true,
      0x1600330000013e00000000000000b704a701df00000000017a), (true,
      0x1d803bf000000000000000003e300000000022a), (true,
      0x3de00f902e30000000003fd00000000008d0000000003400014044f)]) = true := by decide +kernel
  have hytlen_4 : sieve45YTreeLen ([(true,
      0x40000f7000000000000000001c80000000002f8000000000000000003230164), (true,
      0x1600330000013e00000000000000b704a701df00000000017a), (true,
      0x1d803bf000000000000000003e300000000022a), (true,
      0x3de00f902e30000000003fd00000000008d0000000003400014044f)]) = 64 := by decide
  have hyt_5 : sieve45CheckM1Tree 2467 1189 987 true bst 1556 ([(true,
      0x19c0350034d000004670000000f02df013a04ca000004180000000000000137), (true,
      0x30700000000000000b40000045b0000000000f103a300000000021800000369), (true,
      0x35802a30000000003a603c50213025a01e8000000eb00000000000000a50000), (true,
      0x1f800000000000004000000000004a80000004802e50340043a00000000)]) = true := by decide +kernel
  have hytlen_5 : sieve45YTreeLen ([(true,
      0x19c0350034d000004670000000f02df013a04ca000004180000000000000137), (true,
      0x30700000000000000b40000045b0000000000f103a300000000021800000369), (true,
      0x35802a30000000003a603c50213025a01e8000000eb00000000000000a50000), (true,
      0x1f800000000000004000000000004a80000004802e50340043a00000000)]) = 64 := by decide
  have hyt_6 : sieve45CheckM1Tree 2467 1189 987 true bst 1620 ([(true,
      0x3cf01c600000000000001d1003f0000020c01e701f900cb00090167045102a4), (false, 732), (false,
      807), (false, 0), (false, 775), (false, 431), (false, 0), (false, 616), (false, 0), (false,
      0), (false, 172), (false, 211), (false, 257)]) = true := by decide +kernel
  have hytlen_6 : sieve45YTreeLen ([(true,
      0x3cf01c600000000000001d1003f0000020c01e701f900cb00090167045102a4), (false, 732), (false,
      807), (false, 0), (false, 775), (false, 431), (false, 0), (false, 616), (false, 0), (false,
      0), (false, 172), (false, 211), (false, 257)]) = 28 := by decide
  have hx_res : ∃ d : Sieve45Div, valid d ∧ toJ d =
      (1189 : ℕ) • j45Point x y hy hs ∧ sieve45BSTMem bst (sieve45DivPack 2467 d) = true := by
    by_cases hxc_0 : x.val < 1300
    · exact hComb.2.2.2.2.2.2.2.2.2 2467 1189 987 h2 valid toJ hM
        (by
            decide)
              (by
                  decide) true bst 1236 ([(true,
                    0x2f10000000000000288000004bc028c00000000000000000188010f04cc0000), (true,
                    0x352002800000000009a02060000000002a60000000000000000002b), (true,
                    0x29700d30395041d00c200000000000002d7022a00000280000000000000042b), (true,
                    0x3640251023300420000000004c9000000000000000000000000)]) hyt_0 x y W hy hs
                      (by omega) (by rw [hytlen_0]; omega) hW
    by_cases hxc_1 : x.val < 1364
    · exact hComb.2.2.2.2.2.2.2.2.2 2467 1189 987 h2 valid toJ hM
        (by
            decide)
              (by
                  decide) true bst 1300 ([(true,
                    0x2ca000000a8000002d60000010b031900000000036503450000000004860000), (true,
                    0x1850000000004330000000000000000044d0000037f022604bd000002ee0017), (true,
                    0x4104c6000003440000034700000000016b005a000000000000), (true,
                    0x2c50000010a000002d4000000000421008802b90000003003ed01df03da0000)]) hyt_1 x y W
                    hy hs (by omega) (by rw [hytlen_1]; omega) hW
    by_cases hxc_2 : x.val < 1428
    · exact hComb.2.2.2.2.2.2.2.2.2 2467 1189 987 h2 valid toJ hM
        (by
            decide)
              (by
                  decide) true bst 1364 ([(true,
                    0x47802b001ec000003950000000000000000027e040f00000285000001190000), (true,
                    0x1e20000011a00e60000000002d202c7000000000000002000000476008a), (true,
                    0x1bd00000000039100000472000000000322046c000002b80000), (true,
                    0x12f000001cf00000388001c00490449027401ef04cb00000000046a00000217)]) hyt_2 x y W
                    hy hs (by omega) (by rw [hytlen_2]; omega) hW
    by_cases hxc_3 : x.val < 1492
    · exact hComb.2.2.2.2.2.2.2.2.2 2467 1189 987 h2 valid toJ hM
        (by
            decide)
              (by
                  decide) true bst 1428 ([(true,
                    0x46903ad03a2000000000000015401500000012c0000036800000000045f0377), (true,
                    0x48200000000000000000000005901e303b5000000d602ed00b00000), (true,
                    0x1790000029300000000000000000000037c00000000000002e5012901a9), (true,
                    0x33300000035000001030000000003e1000001c30000033300000000010a0000)]) hyt_3 x y W
                    hy hs (by omega) (by rw [hytlen_3]; omega) hW
    by_cases hxc_4 : x.val < 1556
    · exact hComb.2.2.2.2.2.2.2.2.2 2467 1189 987 h2 valid toJ hM
        (by
            decide)
              (by
                  decide) true bst 1492 ([(true,
                    0x40000f7000000000000000001c80000000002f8000000000000000003230164), (true,
                    0x1600330000013e00000000000000b704a701df00000000017a), (true,
                    0x1d803bf000000000000000003e300000000022a), (true,
                    0x3de00f902e30000000003fd00000000008d0000000003400014044f)]) hyt_4 x y W hy hs
                    (by omega) (by rw [hytlen_4]; omega) hW
    by_cases hxc_5 : x.val < 1620
    · exact hComb.2.2.2.2.2.2.2.2.2 2467 1189 987 h2 valid toJ hM
        (by
            decide)
              (by
                  decide) true bst 1556 ([(true,
                    0x19c0350034d000004670000000f02df013a04ca000004180000000000000137), (true,
                    0x30700000000000000b40000045b0000000000f103a300000000021800000369), (true,
                    0x35802a30000000003a603c50213025a01e8000000eb00000000000000a50000), (true,
                    0x1f800000000000004000000000004a80000004802e50340043a00000000)]) hyt_5 x y W hy
                    hs (by omega) (by rw [hytlen_5]; omega) hW
    exact hComb.2.2.2.2.2.2.2.2.2 2467 1189 987 h2 valid toJ hM
        (by
            decide)
              (by
                  decide) true bst 1620 ([(true,
                    0x3cf01c600000000000001d1003f0000020c01e701f900cb00090167045102a4), (false,
                    732), (false, 807), (false, 0), (false, 775), (false, 431), (false, 0), (false,
                    616), (false, 0), (false, 0), (false, 172), (false, 211), (false,
                    257)]) hyt_6 x y W hy hs (by omega) (by rw [hytlen_6]; omega) hW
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
