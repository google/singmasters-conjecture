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
# Mordell–Weil Sieve Stage 1 Batch60 (Pillar 6)

Proves `sieve45_stage1_batch_60` (ported from the LEMMA proof graph).
-/

@[expose] public section

namespace SingmastersConjecture

set_option linter.style.longLine false in
set_option maxHeartbeats 4000000 in
-- Ported certificate proof from LEMMA graph requires >200k heartbeats
/-- Stage 1 bootstrap certificate (`Batch60`). -/
theorem sieve45_stage1_batch_60 (hArith : Sieve45AllArithSound) (hComb : Sieve45CombSound)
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
    (hlo : 412 ≤ x.val) (hhi : x.val < 824) :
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
      BinaryTree.node 18060018900781 (BinaryTree.node 8702301891664 (BinaryTree.node 4750966663640
      (BinaryTree.node 2182260558210 (BinaryTree.node 1015440952327 (BinaryTree.node 688316674660
      (BinaryTree.node 570994823170 (BinaryTree.node 536947858545 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.nil)) (BinaryTree.node 863404085821 (BinaryTree.node 818071947279 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node 1422955072300 (BinaryTree.node
      1237086874736 (BinaryTree.node 1067179343519 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.nil)) (BinaryTree.node 1854446072189 (BinaryTree.node 1765127876564
      (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)))) (BinaryTree.node 4308780008487
      (BinaryTree.node 3019221306563 (BinaryTree.node 2416170564777 (BinaryTree.node 2392378504643
      (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 3686010184034
      (BinaryTree.node 3522080305449 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)))
      (BinaryTree.node 4448518878306 (BinaryTree.node 4420776465337 (BinaryTree.node 4389685289703
      (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 4620798652475
      (BinaryTree.node 4557263651711 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)))))
      (BinaryTree.node 7078185681296 (BinaryTree.node 6326132739388 (BinaryTree.node 5018591975061
      (BinaryTree.node 4942457502528 (BinaryTree.node 4813128867072 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 6165831589319 (BinaryTree.node
      5563275746690 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node
      6655651088619 (BinaryTree.node 6508588821254 (BinaryTree.node 6330093637655 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 6998042215090 (BinaryTree.node
      6913227456553 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)))) (BinaryTree.node
      8079471783728 (BinaryTree.node 7698030199198 (BinaryTree.node 7504436042826 (BinaryTree.node
      7139889900287 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node
      7963175309692 (BinaryTree.node 7872253835109 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.nil))) (BinaryTree.node 8361929844704 (BinaryTree.node 8151175532812
      (BinaryTree.node 8130742728024 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))
      (BinaryTree.node 8674258972856 (BinaryTree.nil) (BinaryTree.nil)))))) (BinaryTree.node
      14049852385191 (BinaryTree.node 11847836422509 (BinaryTree.node 9644000496461 (BinaryTree.node
      9142434042490 (BinaryTree.node 8739512577171 (BinaryTree.node 8709044472457 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 9250528466134 (BinaryTree.node
      9200021324204 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node
      11173329855280 (BinaryTree.node 10234941398071 (BinaryTree.node 9843427352331 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 11594682146694 (BinaryTree.node
      11220223699490 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)))) (BinaryTree.node
      12829521339214 (BinaryTree.node 12344552619304 (BinaryTree.node 12084979315457
      (BinaryTree.node 11902589394839 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))
      (BinaryTree.node 12790207158873 (BinaryTree.node 12541470414098 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node 13472586783881 (BinaryTree.node
      13218332772197 (BinaryTree.node 13095581403373 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.nil)) (BinaryTree.node 13912845767806 (BinaryTree.node 13546399393107
      (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))))) (BinaryTree.node 16179147920869
      (BinaryTree.node 15659516108440 (BinaryTree.node 14870612728371 (BinaryTree.node
      14320290524824 (BinaryTree.node 14156841048849 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.nil)) (BinaryTree.node 15427493310753 (BinaryTree.node 15206400309298
      (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node 16034147071520
      (BinaryTree.node 15944006218631 (BinaryTree.node 15731278457924 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 16165454399477 (BinaryTree.node
      16042440286465 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)))) (BinaryTree.node
      17367048400279 (BinaryTree.node 16908568444132 (BinaryTree.node 16761481742887
      (BinaryTree.node 16667347984549 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))
      (BinaryTree.node 17304045531228 (BinaryTree.node 17272250889840 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node 17655416769533 (BinaryTree.node
      17569196820583 (BinaryTree.node 17445123827560 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.nil)) (BinaryTree.node 17744483501067 (BinaryTree.nil) (BinaryTree.nil)))))))
      (BinaryTree.node 27333031700124 (BinaryTree.node 21665675677193 (BinaryTree.node
      19311030637489 (BinaryTree.node 18565255134727 (BinaryTree.node 18490262346069
      (BinaryTree.node 18347138086135 (BinaryTree.node 18123592151048 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 18530500475634 (BinaryTree.node
      18525010823356 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node
      18798684653459 (BinaryTree.node 18780947864260 (BinaryTree.node 18720096097864
      (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 19024577870437
      (BinaryTree.node 18995487296615 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))))
      (BinaryTree.node 20388163699945 (BinaryTree.node 19596024845111 (BinaryTree.node
      19536195361383 (BinaryTree.node 19331116771771 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.nil)) (BinaryTree.node 20294030381157 (BinaryTree.node 19729208570147
      (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node 21127785447167
      (BinaryTree.node 20963635860047 (BinaryTree.node 20890060945821 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 21395995811924 (BinaryTree.node
      21219691884272 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))))) (BinaryTree.node
      24692535102511 (BinaryTree.node 23820338812637 (BinaryTree.node 22723055034626
      (BinaryTree.node 22184898832927 (BinaryTree.node 21849110837060 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 23005654070471 (BinaryTree.node
      22898668017067 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node
      24489462168172 (BinaryTree.node 24225990779630 (BinaryTree.node 24014475526677
      (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 24514036867076
      (BinaryTree.node 24511391251881 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))))
      (BinaryTree.node 25664461153698 (BinaryTree.node 25207678174325 (BinaryTree.node
      25152918061189 (BinaryTree.node 24970532151503 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.nil)) (BinaryTree.node 25460825642420 (BinaryTree.node 25269064162119
      (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node 26685462237528
      (BinaryTree.node 26546308804880 (BinaryTree.node 25835284791022 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 26699558084392 (BinaryTree.nil)
      (BinaryTree.nil)))))) (BinaryTree.node 33533437216909 (BinaryTree.node 30546924094156
      (BinaryTree.node 29092335696238 (BinaryTree.node 28381258598416 (BinaryTree.node
      28353212121000 (BinaryTree.node 27917991018527 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.nil)) (BinaryTree.node 28693581300868 (BinaryTree.node 28680183105488
      (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node 29818912928319
      (BinaryTree.node 29450886236356 (BinaryTree.node 29248181002160 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 30378758747301 (BinaryTree.node
      29977326815178 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)))) (BinaryTree.node
      32267810566871 (BinaryTree.node 32036919865923 (BinaryTree.node 31156591326219
      (BinaryTree.node 30729377736552 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))
      (BinaryTree.node 32242377315036 (BinaryTree.node 32207660903465 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node 32606990338072 (BinaryTree.node
      32319323978722 (BinaryTree.node 32304541737696 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.nil)) (BinaryTree.node 32665825194195 (BinaryTree.node 32634740884605
      (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))))) (BinaryTree.node 35542645520170
      (BinaryTree.node 34921929631859 (BinaryTree.node 34644873034975 (BinaryTree.node
      33956417503187 (BinaryTree.node 33624782961792 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.nil)) (BinaryTree.node 34873057928824 (BinaryTree.node 34854319550603
      (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node 35201064960895
      (BinaryTree.node 35074660210099 (BinaryTree.node 34930142614185 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 35307409746879 (BinaryTree.node
      35290385649598 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)))) (BinaryTree.node
      35988330317415 (BinaryTree.node 35636751602929 (BinaryTree.node 35632557036850
      (BinaryTree.node 35575445176077 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))
      (BinaryTree.node 35693625359920 (BinaryTree.node 35658361654473 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node 36797599898014 (BinaryTree.node
      36654421935114 (BinaryTree.node 36484519125050 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.nil)) (BinaryTree.node 36968467313938 (BinaryTree.nil) (BinaryTree.nil)))))))
  let bstW : BinaryTree (Nat × Nat × Nat × Nat × Nat) := BinaryTree.node (18060018900781, 0, 2279,
      0, 2233) (BinaryTree.node (8702301891664, 0, 1481, 0, 1230) (BinaryTree.node (4750966663640,
      0, 906, 0, 1769) (BinaryTree.node (2182260558210, 1, 2231, 0,
      2286) (BinaryTree.node (1015440952327, 1, 2143, 0, 574) (BinaryTree.node (688316674660, 1,
      248, 0, 895) (BinaryTree.node (570994823170, 0, 1671, 0, 336) (BinaryTree.node (536947858545,
      0, 1021, 0,
      396) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (863404085821, 1,
      84, 0, 1451) (BinaryTree.node (818071947279, 0, 1582, 0,
      896) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node (1422955072300,
      0, 385, 0, 666) (BinaryTree.node (1237086874736, 1, 1121, 0,
      724) (BinaryTree.node (1067179343519, 0, 1662, 0,
      2230) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (1854446072189,
      0, 1750, 0, 1620) (BinaryTree.node (1765127876564, 0, 891, 0,
      868) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)))) (BinaryTree.node (4308780008487,
      1, 2096, 0, 725) (BinaryTree.node (3019221306563, 0, 91, 0,
      1363) (BinaryTree.node (2416170564777, 0, 1057, 0, 1859) (BinaryTree.node (2392378504643, 1,
      1554, 0,
      1851) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (3686010184034,
      0, 1532, 0, 733) (BinaryTree.node (3522080305449, 0, 1058, 0,
      1984) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node (4448518878306,
      1, 1666, 0, 1674) (BinaryTree.node (4420776465337, 0, 1216, 0,
      880) (BinaryTree.node (4389685289703, 1, 2420, 0,
      2119) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (4620798652475,
      0, 1859, 0, 2413) (BinaryTree.node (4557263651711, 1, 2249, 0,
      975) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))))) (BinaryTree.node (7078185681296,
      1, 1971, 0, 1157) (BinaryTree.node (6326132739388, 0, 1822, 0,
      2021) (BinaryTree.node (5018591975061, 1, 662, 0, 604) (BinaryTree.node (4942457502528, 0,
      2373, 0, 1394) (BinaryTree.node (4813128867072, 1, 620, 0,
      1246) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (6165831589319,
      0, 1026, 0, 2025) (BinaryTree.node (5563275746690, 1, 1534, 0,
      88) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node (6655651088619, 0,
      1272, 0, 326) (BinaryTree.node (6508588821254, 0, 2094, 0,
      433) (BinaryTree.node (6330093637655, 0, 200, 0,
      1642) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (6998042215090,
      0, 2334, 0, 1316) (BinaryTree.node (6913227456553, 0, 933, 0,
      415) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)))) (BinaryTree.node (8079471783728,
      0, 1974, 0, 246) (BinaryTree.node (7698030199198, 0, 2454, 0,
      266) (BinaryTree.node (7504436042826, 0, 899, 0, 2191) (BinaryTree.node (7139889900287, 1,
      1961, 0,
      1147) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (7963175309692,
      1, 1845, 0, 946) (BinaryTree.node (7872253835109, 0, 731, 0,
      1181) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node (8361929844704,
      1, 551, 0, 1274) (BinaryTree.node (8151175532812, 0, 155, 0,
      1196) (BinaryTree.node (8130742728024, 1, 814, 0,
      1587) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (8674258972856,
      0, 1029, 0, 184) (BinaryTree.nil) (BinaryTree.nil)))))) (BinaryTree.node (14049852385191, 0,
      1543, 0, 1265) (BinaryTree.node (11847836422509, 0, 367, 0,
      95) (BinaryTree.node (9644000496461, 0, 2294, 0, 1619) (BinaryTree.node (9142434042490, 0,
      554, 0, 7) (BinaryTree.node (8739512577171, 0, 1855, 0, 677) (BinaryTree.node (8709044472457,
      0, 1829, 0,
      2194) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (9250528466134,
      1, 1205, 0, 2352) (BinaryTree.node (9200021324204, 0, 1547, 0,
      2060) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node (11173329855280,
      1, 2056, 0, 2341) (BinaryTree.node (10234941398071, 0, 759, 0,
      1931) (BinaryTree.node (9843427352331, 0, 1320, 0,
      2092) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (11594682146694,
      0, 1706, 0, 1234) (BinaryTree.node (11220223699490, 1, 1336, 0,
      1958) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)))) (BinaryTree.node (12829521339214,
      1, 1281, 0, 1459) (BinaryTree.node (12344552619304, 1, 1150, 0,
      477) (BinaryTree.node (12084979315457, 0, 1659, 0, 946) (BinaryTree.node (11902589394839, 1,
      580, 0,
      2365) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (12790207158873,
      1, 2508, 0, 609) (BinaryTree.node (12541470414098, 0, 1768, 0,
      692) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node (13472586783881,
      0, 975, 0, 1802) (BinaryTree.node (13218332772197, 0, 1345, 0,
      827) (BinaryTree.node (13095581403373, 0, 1924, 0,
      397) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (13912845767806,
      1, 205, 0, 1258) (BinaryTree.node (13546399393107, 0, 984, 0,
      2029) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))))) (BinaryTree.node
      (16179147920869, 0, 534, 0, 114) (BinaryTree.node (15659516108440, 0, 2121, 0,
      1796) (BinaryTree.node (14870612728371, 1, 36, 0, 0) (BinaryTree.node (14320290524824, 0,
      1193, 0, 1307) (BinaryTree.node (14156841048849, 1, 364, 0,
      122) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (15427493310753,
      0, 2422, 0, 218) (BinaryTree.node (15206400309298, 0, 588, 0,
      300) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node (16034147071520,
      1, 2333, 0, 1276) (BinaryTree.node (15944006218631, 1, 1686, 0,
      1883) (BinaryTree.node (15731278457924, 1, 263, 0,
      1274) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (16165454399477,
      0, 1337, 0, 293) (BinaryTree.node (16042440286465, 0, 1331, 0,
      2136) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)))) (BinaryTree.node (17367048400279,
      1, 131, 0, 1838) (BinaryTree.node (16908568444132, 0, 1529, 0,
      1642) (BinaryTree.node (16761481742887, 0, 809, 0, 321) (BinaryTree.node (16667347984549, 0,
      268, 0,
      963) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (17304045531228,
      0, 93, 0, 1849) (BinaryTree.node (17272250889840, 0, 2180, 0,
      201) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node (17655416769533,
      0, 1365, 0, 160) (BinaryTree.node (17569196820583, 1, 134, 0,
      1117) (BinaryTree.node (17445123827560, 0, 16, 0,
      0) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (17744483501067, 0,
      2352, 0, 894) (BinaryTree.nil) (BinaryTree.nil))))))) (BinaryTree.node (27333031700124, 0,
      1209, 0, 744) (BinaryTree.node (21665675677193, 0, 1726, 0,
      1615) (BinaryTree.node (19311030637489, 0, 168, 0, 688) (BinaryTree.node (18565255134727, 1,
      2337, 0, 1776) (BinaryTree.node (18490262346069, 1, 183, 0,
      122) (BinaryTree.node (18347138086135, 1, 635, 0, 2175) (BinaryTree.node (18123592151048, 0,
      263, 0,
      1274) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (18530500475634,
      1, 2032, 0, 285) (BinaryTree.node (18525010823356, 1, 488, 0,
      476) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node (18798684653459,
      1, 1895, 0, 1682) (BinaryTree.node (18780947864260, 0, 1964, 0,
      2350) (BinaryTree.node (18720096097864, 1, 1936, 0,
      536) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (19024577870437,
      0, 1101, 0, 512) (BinaryTree.node (18995487296615, 0, 241, 0,
      662) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)))) (BinaryTree.node (20388163699945,
      0, 2252, 0, 1101) (BinaryTree.node (19596024845111, 1, 888, 0,
      1953) (BinaryTree.node (19536195361383, 1, 2024, 0, 2262) (BinaryTree.node (19331116771771,
      0, 321, 0,
      1487) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (20294030381157,
      0, 1711, 0, 112) (BinaryTree.node (19729208570147, 1, 855, 0,
      2323) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node (21127785447167,
      0, 1771, 0, 1049) (BinaryTree.node (20963635860047, 1, 195, 0,
      37) (BinaryTree.node (20890060945821, 0, 1183, 0,
      1615) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (21395995811924,
      0, 399, 0, 295) (BinaryTree.node (21219691884272, 1, 984, 0,
      2029) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))))) (BinaryTree.node
      (24692535102511, 1, 2293, 0, 2098) (BinaryTree.node (23820338812637, 0, 316, 0,
      625) (BinaryTree.node (22723055034626, 0, 2229, 0, 1445) (BinaryTree.node (22184898832927, 1,
      2484, 0, 993) (BinaryTree.node (21849110837060, 0, 1932, 0,
      1347) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (23005654070471,
      0, 977, 0, 1017) (BinaryTree.node (22898668017067, 1, 2156, 0,
      784) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node (24489462168172,
      0, 1206, 0, 249) (BinaryTree.node (24225990779630, 1, 1239, 0,
      1648) (BinaryTree.node (24014475526677, 0, 2335, 0,
      1275) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (24514036867076,
      0, 752, 0, 124) (BinaryTree.node (24511391251881, 0, 2189, 0,
      2236) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)))) (BinaryTree.node (25664461153698,
      0, 2431, 0, 869) (BinaryTree.node (25207678174325, 0, 2153, 0,
      869) (BinaryTree.node (25152918061189, 1, 1940, 0, 2230) (BinaryTree.node (24970532151503, 0,
      861, 0,
      2394) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (25460825642420,
      0, 814, 0, 1587) (BinaryTree.node (25269064162119, 1, 1215, 0,
      1479) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node (26685462237528,
      1, 1798, 0, 1603) (BinaryTree.node (26546308804880, 0, 2424, 0,
      1717) (BinaryTree.node (25835284791022, 1, 1184, 0,
      853) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (26699558084392,
      0, 2080, 0, 1528) (BinaryTree.nil) (BinaryTree.nil)))))) (BinaryTree.node (33533437216909, 0,
      1462, 0, 231) (BinaryTree.node (30546924094156, 0, 426, 0,
      1722) (BinaryTree.node (29092335696238, 1, 675, 0, 1953) (BinaryTree.node (28381258598416, 0,
      1491, 0, 2174) (BinaryTree.node (28353212121000, 0, 1039, 0,
      595) (BinaryTree.node (27917991018527, 1, 2443, 0,
      451) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (28693581300868,
      1, 1969, 0, 31) (BinaryTree.node (28680183105488, 1, 1293, 0,
      2452) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node (29818912928319,
      0, 1584, 0, 2113) (BinaryTree.node (29450886236356, 0, 253, 0,
      1390) (BinaryTree.node (29248181002160, 0, 869, 0,
      1312) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (30378758747301,
      0, 1769, 0, 1508) (BinaryTree.node (29977326815178, 1, 549, 0,
      1585) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)))) (BinaryTree.node (32267810566871,
      1, 1521, 0, 1863) (BinaryTree.node (32036919865923, 1, 1858, 0,
      342) (BinaryTree.node (31156591326219, 1, 1622, 0, 1155) (BinaryTree.node (30729377736552, 0,
      698, 0,
      1415) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (32242377315036,
      1, 1900, 0, 2058) (BinaryTree.node (32207660903465, 0, 1777, 0,
      1098) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node (32606990338072,
      1, 854, 0, 499) (BinaryTree.node (32319323978722, 0, 1330, 0,
      2101) (BinaryTree.node (32304541737696, 0, 1614, 0,
      1717) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (32665825194195,
      1, 100, 0, 1533) (BinaryTree.node (32634740884605, 0, 1304, 0,
      221) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))))) (BinaryTree.node (35542645520170,
      1, 2370, 0, 2066) (BinaryTree.node (34921929631859, 0, 1845, 0,
      946) (BinaryTree.node (34644873034975, 0, 324, 0, 1897) (BinaryTree.node (33956417503187, 0,
      897, 0, 1360) (BinaryTree.node (33624782961792, 0, 2254, 0,
      1804) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (34873057928824,
      1, 1177, 0, 741) (BinaryTree.node (34854319550603, 1, 2070, 0,
      1587) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node (35201064960895,
      0, 770, 0, 1978) (BinaryTree.node (35074660210099, 0, 2375, 0,
      1588) (BinaryTree.node (34930142614185, 1, 2081, 0,
      1173) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (35307409746879,
      0, 2145, 0, 717) (BinaryTree.node (35290385649598, 0, 1629, 0,
      29) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)))) (BinaryTree.node (35988330317415,
      0, 858, 0, 1287) (BinaryTree.node (35636751602929, 1, 1676, 0,
      1795) (BinaryTree.node (35632557036850, 0, 2135, 0, 749) (BinaryTree.node (35575445176077, 1,
      1516, 0,
      216) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (35693625359920,
      1, 2332, 0, 756) (BinaryTree.node (35658361654473, 1, 1681, 0,
      2366) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node (36797599898014,
      0, 1318, 0, 2059) (BinaryTree.node (36654421935114, 0, 2061, 0,
      815) (BinaryTree.node (36484519125050, 0, 849, 0,
      2345) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (36968467313938,
      1, 516, 0, 361) (BinaryTree.nil) (BinaryTree.nil)))))))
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
  have hyt_0 : sieve45CheckM1Tree 2467 1189 987 true bst 412 ([(true,
      0x3c603480283000002cc046a0000029c000001f4000004100000), (true,
      0x4c6000000000063036800a6011600c501b3000003040000000002110000010d), (true,
      0x85000000ae000000000000031102e2), (true,
      0x11033500000000042d00000000000000a201a703e00000032b000000000377)]) = true := by
        decide +kernel
  have hytlen_0 : sieve45YTreeLen ([(true, 0x3c603480283000002cc046a0000029c000001f4000004100000),
      (true, 0x4c6000000000063036800a6011600c501b3000003040000000002110000010d), (true,
      0x85000000ae000000000000031102e2), (true,
      0x11033500000000042d00000000000000a201a703e00000032b000000000377)]) = 64 := by decide
  have hyt_1 : sieve45CheckM1Tree 2467 1189 987 true bst 476 ([(true,
      0x2b9007d00990000000000000000021c0415000001a9008a02a8002f00000000), (true,
      0x232000003730000033900000042000002b6041703f8027b0000000002490000), (true,
      0x30100000000044f0000000000f2042b0000046f0000000000000000036d0000), (true,
      0x452000000000000000000000000032e0000018303c601fa)]) = true := by decide +kernel
  have hytlen_1 : sieve45YTreeLen ([(true,
      0x2b9007d00990000000000000000021c0415000001a9008a02a8002f00000000), (true,
      0x232000003730000033900000042000002b6041703f8027b0000000002490000), (true,
      0x30100000000044f0000000000f2042b0000046f0000000000000000036d0000), (true,
      0x452000000000000000000000000032e0000018303c601fa)]) = 64 := by decide
  have hyt_2 : sieve45CheckM1Tree 2467 1189 987 true bst 540 ([(true,
      0x322035e03fa0000002202c901b6000000000000029104b301eb0000049a), (true,
      0x332000004020000048a000000000000035e000001d600000000034f0000), (true,
      0xeb04b502fb01ec035c0082000000000000000000000000000000a7008b01a7), (true,
      0x28020500000327017401c6000000000052015a0000047b00000000028e0000)]) = true := by
        decide +kernel
  have hytlen_2 : sieve45YTreeLen ([(true,
      0x322035e03fa0000002202c901b6000000000000029104b301eb0000049a), (true,
      0x332000004020000048a000000000000035e000001d600000000034f0000), (true,
      0xeb04b502fb01ec035c0082000000000000000000000000000000a7008b01a7), (true,
      0x28020500000327017401c6000000000052015a0000047b00000000028e0000)]) = 64 := by decide
  have hyt_3 : sieve45CheckM1Tree 2467 1189 987 true bst 604 ([(true,
      0x1f9010f00000499022a0000000000000000014200780000007c017600000000), (true,
      0x467026d00000111000000000000000000000000035d0000047c000000000000), (true,
      0x3cb0000042a00110000049200000352000001a6000002da000001500000029b), (true,
      0x4aa000000d503d7000001c500000248000002280000000000dd03db00350226)]) = true := by
        decide +kernel
  have hytlen_3 : sieve45YTreeLen ([(true,
      0x1f9010f00000499022a0000000000000000014200780000007c017600000000), (true,
      0x467026d00000111000000000000000000000000035d0000047c000000000000), (true,
      0x3cb0000042a00110000049200000352000001a6000002da000001500000029b), (true,
      0x4aa000000d503d7000001c500000248000002280000000000dd03db00350226)]) = 64 := by decide
  have hyt_4 : sieve45CheckM1Tree 2467 1189 987 true bst 668 ([(true,
      0x2f100000000047b02c903630000019b033602880000000002060202), (true,
      0xa300000332026d0000001b0099048702450000012d0000000003e8000000f5), (true,
      0x3be000000000081000000000114031f00000355000000c902e7008d00000000), (true,
      0x8101f700000311000000000000035400000000020d0000016f00000000)]) = true := by decide +kernel
  have hytlen_4 : sieve45YTreeLen ([(true,
      0x2f100000000047b02c903630000019b033602880000000002060202), (true,
      0xa300000332026d0000001b0099048702450000012d0000000003e8000000f5), (true,
      0x3be000000000081000000000114031f00000355000000c902e7008d00000000), (true,
      0x8101f700000311000000000000035400000000020d0000016f00000000)]) = 64 := by decide
  have hyt_5 : sieve45CheckM1Tree 2467 1189 987 true bst 732 ([(true,
      0x3d401e704c1007400000000042d01a202890466047d023100000000000001e7), (true,
      0x9d00000063000003da03440231000000000000000002ee01c303bd0000035c), (true,
      0x23f021803fe000000000282016904a503a80000000000000000000000000000), (true,
      0x1b20000025900000000029900000000021302a40000005b013b00cd00000000)]) = true := by
        decide +kernel
  have hytlen_5 : sieve45YTreeLen ([(true,
      0x3d401e704c1007400000000042d01a202890466047d023100000000000001e7), (true,
      0x9d00000063000003da03440231000000000000000002ee01c303bd0000035c), (true,
      0x23f021803fe000000000282016904a503a80000000000000000000000000000), (true,
      0x1b20000025900000000029900000000021302a40000005b013b00cd00000000)]) = 64 := by decide
  have hyt_6 : sieve45CheckM1Tree 2467 1189 987 true bst 796 ([(true,
      0x3f800000000035c016000000000012f0000035c00000443000003e1024c027c), (false, 631), (false, 0),
      (false, 494), (false, 0), (false, 0), (false, 0), (false, 0), (false, 0), (false, 584),
      (false, 1002), (false, 322), (false, 249)]) = true := by decide +kernel
  have hytlen_6 : sieve45YTreeLen ([(true,
      0x3f800000000035c016000000000012f0000035c00000443000003e1024c027c), (false, 631), (false, 0),
      (false, 494), (false, 0), (false, 0), (false, 0), (false, 0), (false, 0), (false, 584),
      (false, 1002), (false, 322), (false, 249)]) = 28 := by decide
  have hx_res : ∃ d : Sieve45Div, valid d ∧ toJ d =
      (1189 : ℕ) • j45Point x y hy hs ∧ sieve45BSTMem bst (sieve45DivPack 2467 d) = true := by
    by_cases hxc_0 : x.val < 476
    · exact hComb.2.2.2.2.2.2.2.2.2 2467 1189 987 h2 valid toJ hM
        (by
            decide)
              (by
                  decide) true bst 412 ([(true,
                    0x3c603480283000002cc046a0000029c000001f4000004100000), (true,
                    0x4c6000000000063036800a6011600c501b3000003040000000002110000010d), (true,
                    0x85000000ae000000000000031102e2), (true,
                    0x11033500000000042d00000000000000a201a703e00000032b000000000377)]) hyt_0 x y W
                    hy hs (by omega) (by rw [hytlen_0]; omega) hW
    by_cases hxc_1 : x.val < 540
    · exact hComb.2.2.2.2.2.2.2.2.2 2467 1189 987 h2 valid toJ hM
        (by
            decide)
              (by
                  decide) true bst 476 ([(true,
                    0x2b9007d00990000000000000000021c0415000001a9008a02a8002f00000000), (true,
                    0x232000003730000033900000042000002b6041703f8027b0000000002490000), (true,
                    0x30100000000044f0000000000f2042b0000046f0000000000000000036d0000), (true,
                    0x452000000000000000000000000032e0000018303c601fa)]) hyt_1 x y W hy hs
                      (by omega) (by rw [hytlen_1]; omega) hW
    by_cases hxc_2 : x.val < 604
    · exact hComb.2.2.2.2.2.2.2.2.2 2467 1189 987 h2 valid toJ hM
        (by
            decide)
              (by
                  decide) true bst 540 ([(true,
                    0x322035e03fa0000002202c901b6000000000000029104b301eb0000049a), (true,
                    0x332000004020000048a000000000000035e000001d600000000034f0000), (true,
                    0xeb04b502fb01ec035c0082000000000000000000000000000000a7008b01a7), (true,
                    0x28020500000327017401c6000000000052015a0000047b00000000028e0000)]) hyt_2 x y W
                    hy hs (by omega) (by rw [hytlen_2]; omega) hW
    by_cases hxc_3 : x.val < 668
    · exact hComb.2.2.2.2.2.2.2.2.2 2467 1189 987 h2 valid toJ hM
        (by
            decide)
              (by
                  decide) true bst 604 ([(true,
                    0x1f9010f00000499022a0000000000000000014200780000007c017600000000), (true,
                    0x467026d00000111000000000000000000000000035d0000047c000000000000), (true,
                    0x3cb0000042a00110000049200000352000001a6000002da000001500000029b), (true,
                    0x4aa000000d503d7000001c500000248000002280000000000dd03db00350226)]) hyt_3 x y W
                    hy hs (by omega) (by rw [hytlen_3]; omega) hW
    by_cases hxc_4 : x.val < 732
    · exact hComb.2.2.2.2.2.2.2.2.2 2467 1189 987 h2 valid toJ hM
        (by
            decide)
              (by
                  decide) true bst 668 ([(true,
                    0x2f100000000047b02c903630000019b033602880000000002060202), (true,
                    0xa300000332026d0000001b0099048702450000012d0000000003e8000000f5), (true,
                    0x3be000000000081000000000114031f00000355000000c902e7008d00000000), (true,
                    0x8101f700000311000000000000035400000000020d0000016f00000000)]) hyt_4 x y W hy
                    hs (by omega) (by rw [hytlen_4]; omega) hW
    by_cases hxc_5 : x.val < 796
    · exact hComb.2.2.2.2.2.2.2.2.2 2467 1189 987 h2 valid toJ hM
        (by
            decide)
              (by
                  decide) true bst 732 ([(true,
                    0x3d401e704c1007400000000042d01a202890466047d023100000000000001e7), (true,
                    0x9d00000063000003da03440231000000000000000002ee01c303bd0000035c), (true,
                    0x23f021803fe000000000282016904a503a80000000000000000000000000000), (true,
                    0x1b20000025900000000029900000000021302a40000005b013b00cd00000000)]) hyt_5 x y W
                    hy hs (by omega) (by rw [hytlen_5]; omega) hW
    exact hComb.2.2.2.2.2.2.2.2.2 2467 1189 987 h2 valid toJ hM
        (by
            decide)
              (by
                  decide) true bst 796 ([(true,
                    0x3f800000000035c016000000000012f0000035c00000443000003e1024c027c), (false,
                    631), (false, 0), (false, 494), (false, 0), (false, 0), (false, 0), (false, 0),
                    (false, 0), (false, 584), (false, 1002), (false, 322), (false,
                    249)]) hyt_6 x y W hy hs (by omega) (by rw [hytlen_6]; omega) hW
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
