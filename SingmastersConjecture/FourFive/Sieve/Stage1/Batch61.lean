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
# Mordell–Weil Sieve Stage 1 Batch61 (Pillar 6)

Proves `sieve45_stage1_batch_61` (ported from the LEMMA proof graph).
-/

@[expose] public section

namespace SingmastersConjecture

set_option linter.style.longLine false in
set_option maxHeartbeats 4000000 in
-- Ported certificate proof from LEMMA graph requires >200k heartbeats
/-- Stage 1 bootstrap certificate (`Batch61`). -/
theorem sieve45_stage1_batch_61 (hArith : Sieve45AllArithSound) (hComb : Sieve45CombSound)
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
    (hlo : 824 ≤ x.val) (hhi : x.val < 1236) :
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
      BinaryTree.node 18265700449515 (BinaryTree.node 10061554894053 (BinaryTree.node 4344054429584
      (BinaryTree.node 2463857755376 (BinaryTree.node 1540215573444 (BinaryTree.node 310138412634
      (BinaryTree.node 46373840383 (BinaryTree.node 6036643 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.nil)) (BinaryTree.node 1328164321672 (BinaryTree.node 582488694311
      (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node 1860152326065
      (BinaryTree.node 1748106391979 (BinaryTree.node 1677330307907 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 2062397847334 (BinaryTree.node
      2033524801216 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)))) (BinaryTree.node
      3382450983866 (BinaryTree.node 2911490712449 (BinaryTree.node 2892601021434 (BinaryTree.node
      2652722137822 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node
      3278695348529 (BinaryTree.node 2979202241751 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.nil))) (BinaryTree.node 3474261603762 (BinaryTree.node 3470276142263
      (BinaryTree.node 3430733830730 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))
      (BinaryTree.node 3923211787289 (BinaryTree.node 3673667582800 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.nil))))) (BinaryTree.node 6358223695538 (BinaryTree.node
      5369978357184 (BinaryTree.node 4626015636256 (BinaryTree.node 4492025132673 (BinaryTree.node
      4385283948900 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node
      4969435836135 (BinaryTree.node 4817623735497 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.nil))) (BinaryTree.node 5662142225297 (BinaryTree.node 5595965624166
      (BinaryTree.node 5493519142441 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))
      (BinaryTree.node 6038877748458 (BinaryTree.node 5776157430884 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.nil)))) (BinaryTree.node 7601977509112 (BinaryTree.node
      6658681906002 (BinaryTree.node 6502563332780 (BinaryTree.node 6423348271588 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 7563007080153 (BinaryTree.node
      7218917932000 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node
      9251912886190 (BinaryTree.node 9188460872547 (BinaryTree.node 8483929364092 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 9803786371286 (BinaryTree.node
      9523053314196 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)))))) (BinaryTree.node
      14948015445252 (BinaryTree.node 13059844957209 (BinaryTree.node 12324362542647
      (BinaryTree.node 11572229165130 (BinaryTree.node 10645923100462 (BinaryTree.node
      10234445605314 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node
      12209703912822 (BinaryTree.node 11594784656267 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.nil))) (BinaryTree.node 12610463185388 (BinaryTree.node 12604103345950
      (BinaryTree.node 12514009957208 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))
      (BinaryTree.node 12954156915454 (BinaryTree.node 12671498483857 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.nil)))) (BinaryTree.node 14272784592980 (BinaryTree.node
      14022081968291 (BinaryTree.node 14009154326830 (BinaryTree.node 13798564959045
      (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 14164290244764
      (BinaryTree.node 14152004885863 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)))
      (BinaryTree.node 14788679116699 (BinaryTree.node 14643026347025 (BinaryTree.node
      14520287275419 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node
      14858739892010 (BinaryTree.node 14815027559375 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.nil))))) (BinaryTree.node 16788368900417 (BinaryTree.node 16041160988079
      (BinaryTree.node 15488464928361 (BinaryTree.node 15357059673120 (BinaryTree.node
      15286351161018 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node
      15793096612597 (BinaryTree.node 15620122472864 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.nil))) (BinaryTree.node 16274194658032 (BinaryTree.node 16166653926492
      (BinaryTree.node 16124402833310 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))
      (BinaryTree.node 16725437510419 (BinaryTree.node 16349312671188 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.nil)))) (BinaryTree.node 17721429079450 (BinaryTree.node
      17390159592294 (BinaryTree.node 17326298911167 (BinaryTree.node 16806503258616
      (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 17446313920499
      (BinaryTree.node 17442141069380 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)))
      (BinaryTree.node 17934736853052 (BinaryTree.node 17747922765635 (BinaryTree.node
      17727785616602 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node
      17969881019072 (BinaryTree.nil) (BinaryTree.nil))))))) (BinaryTree.node 26536534087053
      (BinaryTree.node 22903508735591 (BinaryTree.node 20931110720264 (BinaryTree.node
      19729208570147 (BinaryTree.node 19120769533016 (BinaryTree.node 19085631543264
      (BinaryTree.node 18789810089839 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))
      (BinaryTree.node 19224261598707 (BinaryTree.node 19216562715932 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node 20330069786805 (BinaryTree.node
      20249014296220 (BinaryTree.node 19853361732414 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.nil)) (BinaryTree.node 20888862553770 (BinaryTree.node 20706197720152
      (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)))) (BinaryTree.node 21651679140476
      (BinaryTree.node 21272316919177 (BinaryTree.node 21017211349283 (BinaryTree.node
      21014347753539 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node
      21399500103533 (BinaryTree.node 21351479212305 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.nil))) (BinaryTree.node 22196773915844 (BinaryTree.node 22107495790004
      (BinaryTree.node 21999840256167 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))
      (BinaryTree.node 22891218467110 (BinaryTree.node 22842669638486 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.nil))))) (BinaryTree.node 24878928551654 (BinaryTree.node
      24353841465106 (BinaryTree.node 23256943701767 (BinaryTree.node 23033425301785
      (BinaryTree.node 23027915403259 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))
      (BinaryTree.node 24101352322608 (BinaryTree.node 23524216529186 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node 24539570253744 (BinaryTree.node
      24451405915130 (BinaryTree.node 24445045828558 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.nil)) (BinaryTree.node 24731147101419 (BinaryTree.node 24541497277322
      (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)))) (BinaryTree.node 25483287997676
      (BinaryTree.node 25273642480302 (BinaryTree.node 25199020576131 (BinaryTree.node
      24983114311001 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node
      25460721224967 (BinaryTree.node 25321439681981 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.nil))) (BinaryTree.node 25767203213578 (BinaryTree.node 25595873343968
      (BinaryTree.node 25582913136891 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))
      (BinaryTree.node 26023454945771 (BinaryTree.nil) (BinaryTree.nil)))))) (BinaryTree.node
      32728569434978 (BinaryTree.node 30402652714768 (BinaryTree.node 27804981073408
      (BinaryTree.node 27262289230323 (BinaryTree.node 27251727137470 (BinaryTree.node
      26624686382576 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node
      27664097655093 (BinaryTree.node 27532460134986 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.nil))) (BinaryTree.node 29128991629944 (BinaryTree.node 28969142778852
      (BinaryTree.node 28484922464314 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))
      (BinaryTree.node 30396826925068 (BinaryTree.node 29453532315602 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.nil)))) (BinaryTree.node 31635154715327 (BinaryTree.node
      30697284798108 (BinaryTree.node 30552949061902 (BinaryTree.node 30474984061131
      (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 31561991123073
      (BinaryTree.node 31393371842261 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)))
      (BinaryTree.node 32237889116097 (BinaryTree.node 32086078408703 (BinaryTree.node
      31685533379038 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node
      32720823736079 (BinaryTree.node 32711461324720 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.nil))))) (BinaryTree.node 34387507784522 (BinaryTree.node 33673062003002
      (BinaryTree.node 33581255317768 (BinaryTree.node 33000439796512 (BinaryTree.node
      32887686428082 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node
      33640246042409 (BinaryTree.node 33585230460681 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.nil))) (BinaryTree.node 34144021381759 (BinaryTree.node 34076305258633
      (BinaryTree.node 33721611840546 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))
      (BinaryTree.node 34346783337623 (BinaryTree.node 34162914131256 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.nil)))) (BinaryTree.node 35588283447863 (BinaryTree.node
      35021989524450 (BinaryTree.node 35014840874773 (BinaryTree.node 34993117758136
      (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 35307409746879
      (BinaryTree.node 35216800363207 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)))
      (BinaryTree.node 36802416445667 (BinaryTree.node 36736581804141 (BinaryTree.node
      36650081892766 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node
      37009139885863 (BinaryTree.nil) (BinaryTree.nil)))))))
  let bstW : BinaryTree (Nat × Nat × Nat × Nat × Nat) := BinaryTree.node (18265700449515, 1, 1634,
      0, 1282) (BinaryTree.node (10061554894053, 1, 1274, 0, 1431) (BinaryTree.node (4344054429584,
      1, 1098, 0, 2146) (BinaryTree.node (2463857755376, 0, 1286, 0,
      1608) (BinaryTree.node (1540215573444, 1, 1009, 0, 364) (BinaryTree.node (310138412634, 0,
      874, 0, 2338) (BinaryTree.node (46373840383, 1, 120, 0, 2352) (BinaryTree.node (6036643, 0,
      1688, 0,
      0) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (1328164321672, 0,
      1429, 0, 634) (BinaryTree.node (582488694311, 0, 2141, 0,
      243) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node (1860152326065,
      1, 588, 0, 300) (BinaryTree.node (1748106391979, 0, 375, 0,
      173) (BinaryTree.node (1677330307907, 1, 1111, 0,
      1095) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (2062397847334,
      0, 1067, 0, 1630) (BinaryTree.node (2033524801216, 1, 2016, 0,
      436) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)))) (BinaryTree.node (3382450983866,
      0, 1507, 0, 415) (BinaryTree.node (2911490712449, 0, 175, 0,
      1681) (BinaryTree.node (2892601021434, 1, 86, 0, 471) (BinaryTree.node (2652722137822, 1,
      1842, 0,
      591) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (3278695348529, 0,
      2176, 0, 1821) (BinaryTree.node (2979202241751, 1, 393, 0,
      1771) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node (3474261603762,
      0, 1649, 0, 70) (BinaryTree.node (3470276142263, 0, 1656, 0,
      2122) (BinaryTree.node (3430733830730, 0, 266, 0,
      2013) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (3923211787289,
      1, 328, 0, 1685) (BinaryTree.node (3673667582800, 1, 1221, 0,
      477) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))))) (BinaryTree.node (6358223695538,
      1, 1148, 0, 1180) (BinaryTree.node (5369978357184, 0, 716, 0,
      372) (BinaryTree.node (4626015636256, 1, 1712, 0, 2299) (BinaryTree.node (4492025132673, 1,
      325, 0, 605) (BinaryTree.node (4385283948900, 1, 1476, 0,
      1896) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (4969435836135,
      0, 57, 0, 553) (BinaryTree.node (4817623735497, 0, 2511, 0,
      151) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node (5662142225297,
      0, 734, 0, 999) (BinaryTree.node (5595965624166, 1, 2408, 0,
      628) (BinaryTree.node (5493519142441, 1, 2500, 0,
      1903) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (6038877748458,
      0, 935, 0, 601) (BinaryTree.node (5776157430884, 1, 312, 0,
      1833) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)))) (BinaryTree.node (7601977509112,
      1, 1146, 0, 1465) (BinaryTree.node (6658681906002, 0, 2351, 0,
      668) (BinaryTree.node (6502563332780, 1, 955, 0, 1596) (BinaryTree.node (6423348271588, 1,
      2138, 0,
      1725) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (7563007080153,
      1, 789, 0, 762) (BinaryTree.node (7218917932000, 1, 2003, 0,
      2107) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node (9251912886190,
      1, 2145, 0, 717) (BinaryTree.node (9188460872547, 1, 2376, 0,
      1703) (BinaryTree.node (8483929364092, 0, 2348, 0,
      2085) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (9803786371286,
      1, 2157, 0, 1216) (BinaryTree.node (9523053314196, 1, 697, 0,
      1134) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)))))) (BinaryTree.node
      (14948015445252, 0, 1661, 0, 317) (BinaryTree.node (13059844957209, 0, 1589, 0,
      249) (BinaryTree.node (12324362542647, 1, 1077, 0, 1257) (BinaryTree.node (11572229165130, 0,
      438, 0, 1509) (BinaryTree.node (10645923100462, 1, 2497, 0,
      2392) (BinaryTree.node (10234445605314, 1, 2113, 0,
      1723) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (12209703912822,
      0, 2104, 0, 2383) (BinaryTree.node (11594784656267, 0, 925, 0,
      2031) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node (12610463185388,
      1, 509, 0, 1995) (BinaryTree.node (12604103345950, 1, 930, 0,
      75) (BinaryTree.node (12514009957208, 1, 1669, 0,
      319) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (12954156915454,
      1, 1242, 0, 2046) (BinaryTree.node (12671498483857, 0, 1204, 0,
      323) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)))) (BinaryTree.node (14272784592980,
      0, 1535, 0, 1882) (BinaryTree.node (14022081968291, 0, 1985, 0,
      926) (BinaryTree.node (14009154326830, 0, 1239, 0, 1648) (BinaryTree.node (13798564959045, 0,
      1858, 0,
      342) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (14164290244764,
      0, 1030, 0, 1403) (BinaryTree.node (14152004885863, 1, 600, 0,
      1372) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node (14788679116699,
      0, 10, 0, 0) (BinaryTree.node (14643026347025, 1, 1170, 0,
      2043) (BinaryTree.node (14520287275419, 1, 2331, 0,
      1365) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (14858739892010,
      0, 2417, 0, 1360) (BinaryTree.node (14815027559375, 1, 812, 0,
      2369) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))))) (BinaryTree.node
      (16788368900417, 1, 641, 0, 1354) (BinaryTree.node (16041160988079, 1, 2502, 0,
      1948) (BinaryTree.node (15488464928361, 1, 1440, 0, 554) (BinaryTree.node (15357059673120, 0,
      2015, 0, 1659) (BinaryTree.node (15286351161018, 0, 423, 0,
      1664) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (15793096612597,
      1, 1093, 0, 455) (BinaryTree.node (15620122472864, 0, 333, 0,
      1939) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node (16274194658032,
      0, 2295, 0, 0) (BinaryTree.node (16166653926492, 1, 708, 0,
      196) (BinaryTree.node (16124402833310, 1, 592, 0,
      982) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (16725437510419,
      1, 2387, 0, 1826) (BinaryTree.node (16349312671188, 0, 46, 0,
      0) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)))) (BinaryTree.node (17721429079450,
      1, 1484, 0, 1331) (BinaryTree.node (17390159592294, 0, 608, 0,
      322) (BinaryTree.node (17326298911167, 1, 1665, 0, 787) (BinaryTree.node (16806503258616, 1,
      323, 0,
      1919) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (17446313920499,
      0, 2307, 0, 1209) (BinaryTree.node (17442141069380, 0, 563, 0,
      485) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node (17934736853052,
      1, 1423, 0, 2024) (BinaryTree.node (17747922765635, 0, 574, 0,
      1496) (BinaryTree.node (17727785616602, 0, 1116, 0,
      2435) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (17969881019072,
      1, 118, 0, 1981) (BinaryTree.nil) (BinaryTree.nil))))))) (BinaryTree.node (26536534087053, 1,
      469, 0, 42) (BinaryTree.node (22903508735591, 1, 1920, 0,
      1600) (BinaryTree.node (20931110720264, 1, 1928, 0, 1085) (BinaryTree.node (19729208570147,
      1, 855, 0, 2323) (BinaryTree.node (19120769533016, 1, 1097, 0,
      1829) (BinaryTree.node (19085631543264, 1, 2402, 0, 1921) (BinaryTree.node (18789810089839,
      1, 886, 0,
      2392) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (19224261598707,
      1, 1217, 0, 58) (BinaryTree.node (19216562715932, 0, 581, 0,
      1495) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node (20330069786805,
      1, 133, 0, 735) (BinaryTree.node (20249014296220, 1, 2197, 0,
      1796) (BinaryTree.node (19853361732414, 0, 1918, 0,
      77) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (20888862553770, 1,
      1812, 0, 148) (BinaryTree.node (20706197720152, 0, 2474, 0,
      47) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)))) (BinaryTree.node (21651679140476,
      0, 2242, 0, 1216) (BinaryTree.node (21272316919177, 1, 1929, 0,
      1260) (BinaryTree.node (21017211349283, 0, 1015, 0, 531) (BinaryTree.node (21014347753539, 1,
      18, 0,
      0) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (21399500103533, 1,
      736, 0, 1580) (BinaryTree.node (21351479212305, 1, 1841, 0,
      937) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node (22196773915844,
      0, 103, 0, 937) (BinaryTree.node (22107495790004, 0, 859, 0,
      511) (BinaryTree.node (21999840256167, 0, 474, 0,
      1007) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (22891218467110,
      0, 1490, 0, 1955) (BinaryTree.node (22842669638486, 1, 2506, 0,
      1791) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))))) (BinaryTree.node
      (24878928551654, 1, 2401, 0, 281) (BinaryTree.node (24353841465106, 1, 757, 0,
      1018) (BinaryTree.node (23256943701767, 0, 662, 0, 604) (BinaryTree.node (23033425301785, 0,
      535, 0, 2047) (BinaryTree.node (23027915403259, 1, 114, 0,
      1279) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (24101352322608,
      1, 1278, 0, 805) (BinaryTree.node (23524216529186, 1, 1139, 0,
      1113) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node (24539570253744,
      1, 725, 0, 195) (BinaryTree.node (24451405915130, 1, 1590, 0,
      1078) (BinaryTree.node (24445045828558, 1, 2011, 0,
      1175) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (24731147101419,
      1, 1443, 0, 420) (BinaryTree.node (24541497277322, 1, 851, 0,
      2267) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)))) (BinaryTree.node (25483287997676,
      0, 2082, 0, 108) (BinaryTree.node (25273642480302, 1, 157, 0,
      2097) (BinaryTree.node (25199020576131, 0, 987, 0, 861) (BinaryTree.node (24983114311001, 0,
      2388, 0,
      2079) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (25460721224967,
      0, 1595, 0, 2003) (BinaryTree.node (25321439681981, 1, 1309, 0,
      1777) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node (25767203213578,
      0, 320, 0, 1280) (BinaryTree.node (25595873343968, 1, 1439, 0,
      1455) (BinaryTree.node (25582913136891, 0, 1386, 0,
      1240) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (26023454945771,
      0, 2493, 0, 1813) (BinaryTree.nil) (BinaryTree.nil)))))) (BinaryTree.node (32728569434978, 0,
      1892, 0, 1234) (BinaryTree.node (30402652714768, 0, 1375, 0,
      2308) (BinaryTree.node (27804981073408, 1, 1315, 0, 1631) (BinaryTree.node (27262289230323,
      0, 1679, 0, 1018) (BinaryTree.node (27251727137470, 1, 363, 0,
      2110) (BinaryTree.node (26624686382576, 1, 1642, 0,
      1698) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (27664097655093,
      1, 801, 0, 392) (BinaryTree.node (27532460134986, 1, 1823, 0,
      2405) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node (29128991629944,
      0, 964, 0, 1776) (BinaryTree.node (28969142778852, 1, 201, 0,
      1227) (BinaryTree.node (28484922464314, 1, 776, 0,
      2384) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (30396826925068,
      0, 169, 0, 1314) (BinaryTree.node (29453532315602, 1, 1374, 0,
      1852) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)))) (BinaryTree.node (31635154715327,
      1, 1062, 0, 399) (BinaryTree.node (30697284798108, 1, 1372, 0,
      325) (BinaryTree.node (30552949061902, 1, 1565, 0, 271) (BinaryTree.node (30474984061131, 1,
      158, 0,
      1246) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (31561991123073,
      1, 20, 0, 0) (BinaryTree.node (31393371842261, 0, 1786, 0,
      2029) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node (32237889116097,
      0, 9, 0, 0) (BinaryTree.node (32086078408703, 0, 2463, 0,
      1316) (BinaryTree.node (31685533379038, 0, 1804, 0,
      648) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (32720823736079,
      1, 1919, 0, 819) (BinaryTree.node (32711461324720, 1, 1422, 0,
      2287) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))))) (BinaryTree.node
      (34387507784522, 1, 2471, 0, 1992) (BinaryTree.node (33673062003002, 0, 1013, 0,
      2065) (BinaryTree.node (33581255317768, 0, 871, 0, 1977) (BinaryTree.node (33000439796512, 0,
      1287, 0, 1679) (BinaryTree.node (32887686428082, 1, 253, 0,
      1390) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (33640246042409,
      1, 1535, 0, 1882) (BinaryTree.node (33585230460681, 0, 864, 0,
      1069) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node (34144021381759,
      0, 2345, 0, 1562) (BinaryTree.node (34076305258633, 1, 2127, 0,
      878) (BinaryTree.node (33721611840546, 1, 951, 0,
      750) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (34346783337623,
      0, 2372, 0, 1639) (BinaryTree.node (34162914131256, 1, 2434, 0,
      533) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)))) (BinaryTree.node (35588283447863,
      1, 87, 0, 2330) (BinaryTree.node (35021989524450, 1, 504, 0,
      1746) (BinaryTree.node (35014840874773, 1, 2517, 0, 1452) (BinaryTree.node (34993117758136,
      0, 1453, 0,
      153) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (35307409746879,
      0, 2145, 0, 717) (BinaryTree.node (35216800363207, 0, 17, 0,
      0) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node (36802416445667, 0,
      2206, 0, 254) (BinaryTree.node (36736581804141, 1, 2053, 0,
      169) (BinaryTree.node (36650081892766, 1, 2475, 0,
      395) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (37009139885863,
      1, 2400, 0, 2064) (BinaryTree.nil) (BinaryTree.nil)))))))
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
  have hyt_0 : sieve45CheckM1Tree 2467 1189 987 true bst 824 ([(true,
      0x8701560275022f0000000000000000026e0293000004b6030900000000011d), (true,
      0x4460000031604030329000002bb0000002c0000000002b2028c02ac02760000), (true,
      0x1b70000031a049c000000000302021004d10000000000b6000003d101550000), (true,
      0x42d037a0000018d04bf006d026504b6017f00000000000003d50000021102ba)]) = true := by
        decide +kernel
  have hytlen_0 : sieve45YTreeLen ([(true,
      0x8701560275022f0000000000000000026e0293000004b6030900000000011d), (true,
      0x4460000031604030329000002bb0000002c0000000002b2028c02ac02760000), (true,
      0x1b70000031a049c000000000302021004d10000000000b6000003d101550000), (true,
      0x42d037a0000018d04bf006d026504b6017f00000000000003d50000021102ba)]) = 64 := by decide
  have hyt_1 : sieve45CheckM1Tree 2467 1189 987 true bst 888 ([(true,
      0x1e200000000000000170000000000000000000004b100000000), (true,
      0x4e0000000000000000000000000006000001b8000004060000000000000033), (true,
      0xaa000000000000000002bc00000000022b00b6000004770000039c0000), (true,
      0x2ea013a000003b800580000000004740000000000000000004a0000)]) = true := by decide +kernel
  have hytlen_1 : sieve45YTreeLen ([(true, 0x1e200000000000000170000000000000000000004b100000000),
      (true, 0x4e0000000000000000000000000006000001b8000004060000000000000033), (true,
      0xaa000000000000000002bc00000000022b00b6000004770000039c0000), (true,
      0x2ea013a000003b800580000000004740000000000000000004a0000)]) = 64 := by decide
  have hyt_2 : sieve45CheckM1Tree 2467 1189 987 true bst 952 ([(true,
      0x13d000000000000000003b4031601150000000003be0000000002210181), (true,
      0x1ea000004ca03b60128030e024f00000000000000000000000001ee00000000), (true,
      0x2730000000003c9032700de0000000000000315000004490000004700000000), (true,
      0x2a500000377019a00000288012000000000048b00000352000004c600880000)]) = true := by
        decide +kernel
  have hytlen_2 : sieve45YTreeLen ([(true,
      0x13d000000000000000003b4031601150000000003be0000000002210181), (true,
      0x1ea000004ca03b60128030e024f00000000000000000000000001ee00000000), (true,
      0x2730000000003c9032700de0000000000000315000004490000004700000000), (true,
      0x2a500000377019a00000288012000000000048b00000352000004c600880000)]) = 64 := by decide
  have hyt_3 : sieve45CheckM1Tree 2467 1189 987 true bst 1016 ([(true,
      0x3e904a9000000000456012201470000011b02ef0000006e0000041d0000), (true,
      0x5401b30000048c0000000002cc00000000002e00000000017900000364), (true,
      0x2ff007b00000000041b00fd0000000001b1037b0000006e0000000000b10000), (true,
      0x2980000000000a9000003d404670000000000000000005000000000048a0321)]) = true := by
        decide +kernel
  have hytlen_3 : sieve45YTreeLen ([(true,
      0x3e904a9000000000456012201470000011b02ef0000006e0000041d0000), (true,
      0x5401b30000048c0000000002cc00000000002e00000000017900000364), (true,
      0x2ff007b00000000041b00fd0000000001b1037b0000006e0000000000b10000), (true,
      0x2980000000000a9000003d404670000000000000000005000000000048a0321)]) = 64 := by decide
  have hyt_4 : sieve45CheckM1Tree 2467 1189 987 true bst 1080 ([(true,
      0x2e50164041f036b000001f60000000000c9000600000380000000000000), (true,
      0x14a0348000004090489031503a004cd00720032005f0068024c000004710000), (true,
      0x1eb0072000000000028019b00000000000003be0189000000e503a4037c), (true,
      0x45f000000000000000001ec000001e0000002fe0000032b000002f90000)]) = true := by decide +kernel
  have hytlen_4 : sieve45YTreeLen ([(true,
      0x2e50164041f036b000001f60000000000c9000600000380000000000000), (true,
      0x14a0348000004090489031503a004cd00720032005f0068024c000004710000), (true,
      0x1eb0072000000000028019b00000000000003be0189000000e503a4037c), (true,
      0x45f000000000000000001ec000001e0000002fe0000032b000002f90000)]) = 64 := by decide
  have hyt_5 : sieve45CheckM1Tree 2467 1189 987 true bst 1144 ([(true,
      0x34e0000016503930000000002b804c0019c0000000003ec0104000000000186), (true,
      0xfb0105000000000000000000000000000002e5021d), (true,
      0x13600000064000001e3041f03ea00000000000001ee02df000003980000035e), (true,
      0x4ce00000000000000000000000003dc04550000027b00030000039900000000)]) = true := by
        decide +kernel
  have hytlen_5 : sieve45YTreeLen ([(true,
      0x34e0000016503930000000002b804c0019c0000000003ec0104000000000186), (true,
      0xfb0105000000000000000000000000000002e5021d), (true,
      0x13600000064000001e3041f03ea00000000000001ee02df000003980000035e), (true,
      0x4ce00000000000000000000000003dc04550000027b00030000039900000000)]) = 64 := by decide
  have hyt_6 : sieve45CheckM1Tree 2467 1189 987 true bst 1208 ([(true,
      0xcb044b00000482000000000313046f041101e400cf02c00000000000000347), (false, 0), (false, 986),
      (false, 0), (false, 369), (false, 1199), (false, 1232), (false, 0), (false, 0), (false, 0),
      (false, 607), (false, 693), (false, 411)]) = true := by decide +kernel
  have hytlen_6 : sieve45YTreeLen ([(true,
      0xcb044b00000482000000000313046f041101e400cf02c00000000000000347), (false, 0), (false, 986),
      (false, 0), (false, 369), (false, 1199), (false, 1232), (false, 0), (false, 0), (false, 0),
      (false, 607), (false, 693), (false, 411)]) = 28 := by decide
  have hx_res : ∃ d : Sieve45Div, valid d ∧ toJ d =
      (1189 : ℕ) • j45Point x y hy hs ∧ sieve45BSTMem bst (sieve45DivPack 2467 d) = true := by
    by_cases hxc_0 : x.val < 888
    · exact hComb.2.2.2.2.2.2.2.2.2 2467 1189 987 h2 valid toJ hM
        (by
            decide)
              (by
                  decide) true bst 824 ([(true,
                    0x8701560275022f0000000000000000026e0293000004b6030900000000011d), (true,
                    0x4460000031604030329000002bb0000002c0000000002b2028c02ac02760000), (true,
                    0x1b70000031a049c000000000302021004d10000000000b6000003d101550000), (true,
                    0x42d037a0000018d04bf006d026504b6017f00000000000003d50000021102ba)]) hyt_0 x y W
                    hy hs (by omega) (by rw [hytlen_0]; omega) hW
    by_cases hxc_1 : x.val < 952
    · exact hComb.2.2.2.2.2.2.2.2.2 2467 1189 987 h2 valid toJ hM
        (by
            decide)
              (by
                  decide) true bst 888 ([(true,
                    0x1e200000000000000170000000000000000000004b100000000), (true,
                    0x4e0000000000000000000000000006000001b8000004060000000000000033), (true,
                    0xaa000000000000000002bc00000000022b00b6000004770000039c0000), (true,
                    0x2ea013a000003b800580000000004740000000000000000004a0000)]) hyt_1 x y W hy hs
                    (by omega) (by rw [hytlen_1]; omega) hW
    by_cases hxc_2 : x.val < 1016
    · exact hComb.2.2.2.2.2.2.2.2.2 2467 1189 987 h2 valid toJ hM
        (by
            decide)
              (by
                  decide) true bst 952 ([(true,
                    0x13d000000000000000003b4031601150000000003be0000000002210181), (true,
                    0x1ea000004ca03b60128030e024f00000000000000000000000001ee00000000), (true,
                    0x2730000000003c9032700de0000000000000315000004490000004700000000), (true,
                    0x2a500000377019a00000288012000000000048b00000352000004c600880000)]) hyt_2 x y W
                    hy hs (by omega) (by rw [hytlen_2]; omega) hW
    by_cases hxc_3 : x.val < 1080
    · exact hComb.2.2.2.2.2.2.2.2.2 2467 1189 987 h2 valid toJ hM
        (by
            decide)
              (by
                  decide) true bst 1016 ([(true,
                    0x3e904a9000000000456012201470000011b02ef0000006e0000041d0000), (true,
                    0x5401b30000048c0000000002cc00000000002e00000000017900000364), (true,
                    0x2ff007b00000000041b00fd0000000001b1037b0000006e0000000000b10000), (true,
                    0x2980000000000a9000003d404670000000000000000005000000000048a0321)]) hyt_3 x y W
                    hy hs (by omega) (by rw [hytlen_3]; omega) hW
    by_cases hxc_4 : x.val < 1144
    · exact hComb.2.2.2.2.2.2.2.2.2 2467 1189 987 h2 valid toJ hM
        (by
            decide)
              (by
                  decide) true bst 1080 ([(true,
                    0x2e50164041f036b000001f60000000000c9000600000380000000000000), (true,
                    0x14a0348000004090489031503a004cd00720032005f0068024c000004710000), (true,
                    0x1eb0072000000000028019b00000000000003be0189000000e503a4037c), (true,
                    0x45f000000000000000001ec000001e0000002fe0000032b000002f90000)]) hyt_4 x y W hy
                    hs (by omega) (by rw [hytlen_4]; omega) hW
    by_cases hxc_5 : x.val < 1208
    · exact hComb.2.2.2.2.2.2.2.2.2 2467 1189 987 h2 valid toJ hM
        (by
            decide)
              (by
                  decide) true bst 1144 ([(true,
                    0x34e0000016503930000000002b804c0019c0000000003ec0104000000000186), (true,
                    0xfb0105000000000000000000000000000002e5021d), (true,
                    0x13600000064000001e3041f03ea00000000000001ee02df000003980000035e), (true,
                    0x4ce00000000000000000000000003dc04550000027b00030000039900000000)]) hyt_5 x y W
                    hy hs (by omega) (by rw [hytlen_5]; omega) hW
    exact hComb.2.2.2.2.2.2.2.2.2 2467 1189 987 h2 valid toJ hM
        (by
            decide)
              (by
                  decide) true bst 1208 ([(true,
                    0xcb044b00000482000000000313046f041101e400cf02c00000000000000347), (false, 0),
                    (false, 986), (false, 0), (false, 369), (false, 1199), (false, 1232), (false,
                    0), (false, 0), (false, 0), (false, 607), (false, 693), (false,
                    411)]) hyt_6 x y W hy hs (by omega) (by rw [hytlen_6]; omega) hW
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
