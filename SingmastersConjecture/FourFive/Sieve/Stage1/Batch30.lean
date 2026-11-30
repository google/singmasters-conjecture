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
# Mordell–Weil Sieve Stage 1 Batch30 (Pillar 6)

Proves `sieve45_stage1_batch_30` (ported from the LEMMA proof graph).
-/

@[expose] public section

namespace SingmastersConjecture

set_option linter.style.longLine false in
set_option maxHeartbeats 4000000 in
-- Ported certificate proof from LEMMA graph requires >200k heartbeats
/-- Stage 1 bootstrap certificate (`Batch30`). -/
theorem sieve45_stage1_batch_30 (hArith : Sieve45AllArithSound) (hComb : Sieve45CombSound)
    (m : Fin 4 → ℤ)
    (hp : Sieve45GoodPrime 809) [Fact (Nat.Prime 809)] [Fact ((5 : ZMod 809) ≠ 0)]
    (h2 : (2 : ZMod 809) ≠ 0)
    (x y W : ZMod 809)
    (hy : y ^ 2 = (curvePoly45 (ZMod 809)).eval x)
    (hs : 2 * y ≠ 0 ∨ (curvePoly45 (ZMod 809)).derivative.eval x ≠ 0)
    (hpt : j45Point x y hy hs =
      m 0 • sieve45BasisModP 809 h2 0 + m 1 • sieve45BasisModP 809 h2 1 +
      m 2 • sieve45BasisModP 809 h2 2 + m 3 • sieve45BasisModP 809 h2 3)
    (hW : W ^ 2 = 4 * (5 : ZMod 809)⁻¹ * y + 5)
    (hlo : 405 ≤ x.val) (hhi : x.val < 809) :
    Nat.testBit
      0x108020000000000400208040012a00080000080040000000000002000400000008000000000000211000000001000080008000000800000000200000000a002300020180008000020002000044000000065000000000810000010080000010040000000002004000000000000000000010800000404010000800000080000200000100600000000000000000080005000002000000000000000000080002420000a00040100400000000000000040000080300304000000080000020000000200000000000400020080002820124400040004000800040004000000000800000000000000000400000000000000000000000040000010000200001000000000000008005400a8000000000000000000000000000004000100000000008000800000000000004000000000000800002004404000200040000000049009280002000000040000000000800020048000042000002000881002000004000100004000000000284000200000000082000020500000000000080000100800004000000000000000c000010000000000000002040100404000000100000100000004000000400801000004000100080000010000002000000000cc0000040440000800000000000020080018000a0400000200000000000000022000000080000000091000000000000001000000040000000000400000000200200202081000402080040000000000802000000080000480100480200000000000020000018040201020000000000000000000000000058400000000000020000000008000420001000000000040010108080020000000010801000101000002400000000000080000000000010004000000004000808000000000010000000000000100200400000002020000000000000000000000000100000000000000000080000000000000000000600000004000000000000000000000200000008100040000500000400008000090410800000002100000100000000000020000000000000400000c00000000080000000020000000100400040000001000000000000000010004010000400000000000001001420000000210002080100018000000000000850010008a000000000400010040010004000000001000100000004000441000000028000041000000601008400000004000000000009000000000000004011000000000210002010028000400000600404001020002000800000010020000000000040000000c0000000080020001000008000000100000000100080000000400000000001000000000800000080000000000000000000000000002020000042000204100004800008000000000000080008000000020010021010000000000202101000020010010000000840102000000000800000000000000000020000000020000000000000010280400000000000000000000080200000a010002 ((((m 1 + m 2) % (2 : ℤ)) * (4200 : ℤ) + (((1844 : ℤ) * m 0 + (1493 : ℤ) * m 1 + (2540 : ℤ) * m 2 + m 3) % (4200 : ℤ))).toNat) = true :=
  by
  rcases hArith 809 hp h2 with ⟨valid, toJ, hM⟩
  set P0 := sieve45BasisModP 809 h2 0
  set P1 := sieve45BasisModP 809 h2 1
  set P2 := sieve45BasisModP 809 h2 2
  set P3 := sieve45BasisModP 809 h2 3
  have hkr_0 : sieve45LinComb 809 (79) (0) (0) (186124) = s45Zero := by decide +kernel
  have hk0 : (79 : ℤ) • P0 + (0 : ℤ) • P1 + (0 : ℤ) • P2 + (186124 : ℤ) • P3 = 0 := by
    have h := hComb.2.2.2.2.1 809 h2 valid toJ hM (79) (0) (0) (186124)
        (by decide) (by decide) (by decide) (by decide) (by rw [hkr_0]; decide)
    rw [hkr_0, hM.2.1] at h; exact h.2.symm
  have hkr_1 : sieve45LinComb 809 (0) (79) (79) (13193) = s45Zero := by decide +kernel
  have hk1 : (0 : ℤ) • P0 + (79 : ℤ) • P1 + (79 : ℤ) • P2 + (13193 : ℤ) • P3 = 0 := by
    have h := hComb.2.2.2.2.1 809 h2 valid toJ hM (0) (79) (79) (13193)
        (by decide) (by decide) (by decide) (by decide) (by rw [hkr_1]; decide)
    rw [hkr_1, hM.2.1] at h; exact h.2.symm
  have hkr_2 : sieve45LinComb 809 (0) (0) (158) (262280) = s45Zero := by decide +kernel
  have hk2 : (0 : ℤ) • P0 + (0 : ℤ) • P1 + (158 : ℤ) • P2 + (262280 : ℤ) • P3 = 0 := by
    have h := hComb.2.2.2.2.1 809 h2 valid toJ hM (0) (0) (158) (262280)
        (by decide) (by decide) (by decide) (by decide) (by rw [hkr_2]; decide)
    rw [hkr_2, hM.2.1] at h; exact h.2.symm
  have hkr_3 : sieve45LinComb 809 (0) (0) (0) (331800) = s45Zero := by decide +kernel
  have hk3 : (0 : ℤ) • P0 + (0 : ℤ) • P1 + (0 : ℤ) • P2 + (331800 : ℤ) • P3 = 0 := by
    have h := hComb.2.2.2.2.1 809 h2 valid toJ hM (0) (0) (0) (331800)
        (by decide) (by decide) (by decide) (by decide) (by rw [hkr_3]; decide)
    rw [hkr_3, hM.2.1] at h; exact h.2.symm
  have hdge_0 : sieve45LinComb 809 (0) (0) (79) (131140) = s45Deg2 316 268 0 0 := by decide +kernel
  have hdg_0 := hComb.2.2.2.2.1 809 h2 valid toJ hM (0) (0) (79) (131140)
      (by decide) (by decide) (by decide) (by decide) (by rw [hdge_0]; decide)
  rw [hdge_0] at hdg_0
  have hvg0 : valid (s45Deg2 316 268 0 0) := hdg_0.1
  set g0 : J45 (ZMod 809) := toJ (s45Deg2 316 268 0 0)
  have hg0_eq : g0 = (0 : ℤ) • P0 + (0 : ℤ) • P1 + (79 : ℤ) • P2 + (131140 : ℤ) • P3 := hdg_0.2
  have hord0 : (2 : ℤ) • g0 = 0 := by
    have hlin : (2 : ℤ) • g0 = (0 : ℤ) • ((79 : ℤ) • P0 + (0 : ℤ) • P1 + (0 : ℤ) • P2 +
        (186124 : ℤ) • P3) + (0 : ℤ) • ((0 : ℤ) • P0 + (79 : ℤ) • P1 + (79 : ℤ) • P2 +
        (13193 : ℤ) • P3) + (1 : ℤ) • ((0 : ℤ) • P0 + (0 : ℤ) • P1 + (158 : ℤ) • P2 +
        (262280 : ℤ) • P3) + (0 : ℤ) • ((0 : ℤ) • P0 + (0 : ℤ) • P1 + (0 : ℤ) • P2 +
        (331800 : ℤ) • P3) := by rw [hg0_eq]; module
    rw [hlin, hk0, hk1, hk2, hk3]; simp only [smul_zero, add_zero]
  have hdge_1 : sieve45LinComb 809 (0) (0) (0) (79) = s45Deg2 620 682 667 202 := by decide +kernel
  have hdg_1 := hComb.2.2.2.2.1 809 h2 valid toJ hM (0) (0) (0) (79)
      (by decide) (by decide) (by decide) (by decide) (by rw [hdge_1]; decide)
  rw [hdge_1] at hdg_1
  have hvg1 : valid (s45Deg2 620 682 667 202) := hdg_1.1
  set g1 : J45 (ZMod 809) := toJ (s45Deg2 620 682 667 202)
  have hg1_eq : g1 = (0 : ℤ) • P0 + (0 : ℤ) • P1 + (0 : ℤ) • P2 + (79 : ℤ) • P3 := hdg_1.2
  have hord1 : (4200 : ℤ) • g1 = 0 := by
    have hlin : (4200 : ℤ) • g1 = (0 : ℤ) • ((79 : ℤ) • P0 + (0 : ℤ) • P1 + (0 : ℤ) • P2 +
        (186124 : ℤ) • P3) + (0 : ℤ) • ((0 : ℤ) • P0 + (79 : ℤ) • P1 + (79 : ℤ) • P2 +
        (13193 : ℤ) • P3) + (0 : ℤ) • ((0 : ℤ) • P0 + (0 : ℤ) • P1 + (158 : ℤ) • P2 +
        (262280 : ℤ) • P3) + (1 : ℤ) • ((0 : ℤ) • P0 + (0 : ℤ) • P1 + (0 : ℤ) • P2 +
        (331800 : ℤ) • P3) := by rw [hg1_eq]; module
    rw [hlin, hk0, hk1, hk2, hk3]; simp only [smul_zero, add_zero]
  set a0 : ℕ := ((m 1 + m 2) % (2 : ℤ)).toNat
  have ha0_lt : a0 < 2 := by
    have hnn : 0 ≤ (m 1 + m 2) % (2 : ℤ) := Int.emod_nonneg _ (by omega)
    have hlt : (m 1 + m 2) % (2 : ℤ) < (2 : ℤ) := Int.emod_lt_of_pos _ (by omega)
    omega
  have ha0_smul : (m 1 + m 2) • g0 = (a0 : ℤ) • g0 := by
    have hnn : 0 ≤ (m 1 + m 2) % (2 : ℤ) := Int.emod_nonneg _ (by omega)
    have hca : (a0 : ℤ) = (m 1 + m 2) % (2 : ℤ) := Int.toNat_of_nonneg hnn
    have hdiv := Int.mul_ediv_add_emod (m 1 + m 2) (2 : ℤ)
    rw [← hdiv, add_zsmul, mul_comm (2 : ℤ), mul_zsmul, hord0, smul_zero, zero_add, hca]
  set a1 : ℕ := (((1844 : ℤ) * m 0 + (1493 : ℤ) * m 1 + (2540 : ℤ) * m 2 + m 3) % (4200 : ℤ)).toNat
  have ha1_lt : a1 < 4200 := by
    have hnn : 0 ≤ ((1844 : ℤ) * m 0 + (1493 : ℤ) * m 1 + (2540 : ℤ) * m 2 + m 3) % (4200 : ℤ) :=
        Int.emod_nonneg _ (by omega)
    have hlt : ((1844 : ℤ) * m 0 + (1493 : ℤ) * m 1 + (2540 : ℤ) * m 2 + m 3) % (4200 : ℤ) <
        (4200 : ℤ) := Int.emod_lt_of_pos _ (by omega)
    omega
  have ha1_smul : ((1844 : ℤ) * m 0 + (1493 : ℤ) * m 1 + (2540 : ℤ) * m 2 + m 3) • g1 =
      (a1 : ℤ) • g1 := by
    have hnn : 0 ≤ ((1844 : ℤ) * m 0 + (1493 : ℤ) * m 1 + (2540 : ℤ) * m 2 + m 3) % (4200 : ℤ) :=
        Int.emod_nonneg _ (by omega)
    have hca : (a1 : ℤ) = ((1844 : ℤ) * m 0 + (1493 : ℤ) * m 1 + (2540 : ℤ) * m 2 +
        m 3) % (4200 : ℤ) := Int.toNat_of_nonneg hnn
    have hdiv := Int.mul_ediv_add_emod ((1844 : ℤ) * m 0 + (1493 : ℤ) * m 1 + (2540 : ℤ) * m 2 +
        m 3) (4200 : ℤ)
    rw [← hdiv, add_zsmul, mul_comm (4200 : ℤ), mul_zsmul, hord1, smul_zero, zero_add, hca]
  have hphi_m : (79 : ℕ) • j45Point x y hy hs = (a0 : ℤ) • g0 + (a1 : ℤ) • g1 := by
    have h1 : (79 : ℕ) • (m 0 • P0 + m 1 • P1 + m 2 • P2 + m 3 • P3) =
        ((m 1 + m 2) • g0 + ((1844 : ℤ) * m 0 + (1493 : ℤ) * m 1 + (2540 : ℤ) * m 2 + m 3) • g1) +
        ((m 0) • ((79 : ℤ) • P0 + (0 : ℤ) • P1 + (0 : ℤ) • P2 + (186124 : ℤ) • P3) +
        (m 1) • ((0 : ℤ) • P0 + (79 : ℤ) • P1 + (79 : ℤ) • P2 + (13193 : ℤ) • P3) +
        (-m 1) • ((0 : ℤ) • P0 + (0 : ℤ) • P1 + (158 : ℤ) • P2 + (262280 : ℤ) • P3) + (-m 0 +
        -m 2) • ((0 : ℤ) • P0 + (0 : ℤ) • P1 + (0 : ℤ) • P2 + (331800 : ℤ) • P3)) := by
      rw [hg0_eq, hg1_eq, ← natCast_zsmul]; module
    rw [hpt, h1, hk0, hk1, hk2, hk3, ha0_smul, ha1_smul]; simp only [smul_zero, add_zero]
  have hnz_q2_0_1_chk : (sieve45DivCanonical 809 (sieve45Nsmul 809 2100 (s45Deg2 620 682 667 202))
      && !(sieve45DivEq (sieve45Nsmul 809 2100 (s45Deg2 620 682 667 202)) s45Zero)) = true := by
        decide +kernel
  have hnz_q2_0_1 : (2100 : ℤ) • g1 ≠ 0 := by
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hnz_q2_0_1_chk
    have hne := hComb.2.1 809 (sieve45Nsmul 809 2100 (s45Deg2 620 682 667 202)) hnz_q2_0_1_chk.1
    rcases hComb.2.2.1 809 h2 valid toJ hM 2100
        (by decide) (s45Deg2 620 682 667 202) hvg1 hne with ⟨hv, hj⟩
    intro h0; have hj0 : toJ (sieve45Nsmul 809 2100 (s45Deg2 620 682 667 202)) = toJ s45Zero := by
      rw [hj, hM.2.1, ← natCast_zsmul]; exact h0
    have heq := hM.2.2.2.2.2.1 _ s45Zero hv hM.1 hj0
    have h1 : sieve45DivEq (sieve45Nsmul 809 2100 (s45Deg2 620 682 667 202)) s45Zero = true := by
      rw [heq]; rfl
    rw [h1] at hnz_q2_0_1_chk; cases hnz_q2_0_1_chk.2
  have hnz_q2_1_0_chk : (sieve45DivCanonical 809 (s45Deg2 316 268 0 0) && !(sieve45DivEq (s45Deg2
      316 268 0 0) s45Zero)) = true := by decide +kernel
  have hnz_q2_1_0 : (1 : ℤ) • g0 ≠ 0 := by
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hnz_q2_1_0_chk
    intro h0; have heq := hM.2.2.2.2.2.1 _ s45Zero hvg0 hM.1
      (by rw [hM.2.1]; exact (one_zsmul g0).symm.trans h0)
    have h1 : sieve45DivEq (s45Deg2 316 268 0 0) s45Zero = true := by rw [heq]; rfl
    rw [h1] at hnz_q2_1_0_chk; cases hnz_q2_1_0_chk.2
  have hv_q2_1_1_p0 : valid (s45Deg2 316 268 0 0) := hvg0
  have hj_q2_1_1_p0 : toJ (s45Deg2 316 268 0 0) = (1 : ℤ) • g0 := by rw [one_zsmul]
  have hc_q2_1_1_p1 : sieve45DivCanonical 809 (sieve45Nsmul 809 2100 (s45Deg2 620 682 667 202)) =
      true := by decide +kernel
  have h_q2_1_1_p1 := hComb.2.2.1 809 h2 valid toJ hM 2100
      (by decide) (s45Deg2 620 682 667 202) hvg1 (hComb.2.1 809 _ hc_q2_1_1_p1)
  have hv_q2_1_1_p1 : valid (sieve45Nsmul 809 2100 (s45Deg2 620 682 667 202)) := h_q2_1_1_p1.1
  have hj_q2_1_1_p1 : toJ (sieve45Nsmul 809 2100 (s45Deg2 620 682 667 202)) = (2100 : ℤ) • g1 := by
    rw [h_q2_1_1_p1.2]; exact (natCast_zsmul g1 2100).symm
  have hc_q2_1_1_c1 : sieve45DivCanonical 809 (sieve45Add 809 (s45Deg2 316 268 0 0) (sieve45Nsmul
      809 2100 (s45Deg2 620 682 667 202))) = true := by decide +kernel
  have h_q2_1_1_c1 :=
      hM.2.2.2.2.2.2.2.2.1 _ _ hv_q2_1_1_p0 hv_q2_1_1_p1 (hComb.2.1 809 _ hc_q2_1_1_c1)
  have hj_q2_1_1_c1 : toJ (sieve45Add 809 (s45Deg2 316 268 0 0) (sieve45Nsmul 809 2100 (s45Deg2 620
      682 667 202))) = (1 : ℤ) • g0 + (2100 : ℤ) • g1 := by
        rw [h_q2_1_1_c1.2, hj_q2_1_1_p0, hj_q2_1_1_p1]
  have hnz_q2_1_1_eq : sieve45DivEq (sieve45Add 809 (s45Deg2 316 268 0 0) (sieve45Nsmul 809 2100
      (s45Deg2 620 682 667 202))) s45Zero = false := by decide +kernel
  have hnz_q2_1_1 : (1 : ℤ) • g0 + (2100 : ℤ) • g1 ≠ 0 := by
    intro h0; have heq := hM.2.2.2.2.2.1 _ s45Zero h_q2_1_1_c1.1 hM.1
      (by rw [hj_q2_1_1_c1, hM.2.1]; exact h0)
    have h1 : sieve45DivEq (sieve45Add 809 (s45Deg2 316 268 0 0) (sieve45Nsmul 809 2100 (s45Deg2 620
        682 667 202))) s45Zero = true := by rw [heq]; rfl
    rw [h1] at hnz_q2_1_1_eq; cases hnz_q2_1_1_eq
  have hnz_q3_chk : (sieve45DivCanonical 809 (sieve45Nsmul 809 1400 (s45Deg2 620 682 667 202)) &&
      !(sieve45DivEq (sieve45Nsmul 809 1400 (s45Deg2 620 682 667 202)) s45Zero)) = true := by
        decide +kernel
  have hnz_q3 : (1400 : ℤ) • g1 ≠ 0 := by
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hnz_q3_chk
    have hne := hComb.2.1 809 (sieve45Nsmul 809 1400 (s45Deg2 620 682 667 202)) hnz_q3_chk.1
    rcases hComb.2.2.1 809 h2 valid toJ hM 1400
        (by decide) (s45Deg2 620 682 667 202) hvg1 hne with ⟨hv, hj⟩
    intro h0; have hj0 : toJ (sieve45Nsmul 809 1400 (s45Deg2 620 682 667 202)) = toJ s45Zero := by
      rw [hj, hM.2.1, ← natCast_zsmul]; exact h0
    have heq := hM.2.2.2.2.2.1 _ s45Zero hv hM.1 hj0
    have h1 : sieve45DivEq (sieve45Nsmul 809 1400 (s45Deg2 620 682 667 202)) s45Zero = true := by
      rw [heq]; rfl
    rw [h1] at hnz_q3_chk; cases hnz_q3_chk.2
  have hnz_q5_chk : (sieve45DivCanonical 809 (sieve45Nsmul 809 840 (s45Deg2 620 682 667 202)) &&
      !(sieve45DivEq (sieve45Nsmul 809 840 (s45Deg2 620 682 667 202)) s45Zero)) = true := by
        decide +kernel
  have hnz_q5 : (840 : ℤ) • g1 ≠ 0 := by
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hnz_q5_chk
    have hne := hComb.2.1 809 (sieve45Nsmul 809 840 (s45Deg2 620 682 667 202)) hnz_q5_chk.1
    rcases hComb.2.2.1 809 h2 valid toJ hM 840
        (by decide) (s45Deg2 620 682 667 202) hvg1 hne with ⟨hv, hj⟩
    intro h0; have hj0 : toJ (sieve45Nsmul 809 840 (s45Deg2 620 682 667 202)) = toJ s45Zero := by
      rw [hj, hM.2.1, ← natCast_zsmul]; exact h0
    have heq := hM.2.2.2.2.2.1 _ s45Zero hv hM.1 hj0
    have h1 : sieve45DivEq (sieve45Nsmul 809 840 (s45Deg2 620 682 667 202)) s45Zero = true := by
      rw [heq]; rfl
    rw [h1] at hnz_q5_chk; cases hnz_q5_chk.2
  have hnz_q7_chk : (sieve45DivCanonical 809 (sieve45Nsmul 809 600 (s45Deg2 620 682 667 202)) &&
      !(sieve45DivEq (sieve45Nsmul 809 600 (s45Deg2 620 682 667 202)) s45Zero)) = true := by
        decide +kernel
  have hnz_q7 : (600 : ℤ) • g1 ≠ 0 := by
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hnz_q7_chk
    have hne := hComb.2.1 809 (sieve45Nsmul 809 600 (s45Deg2 620 682 667 202)) hnz_q7_chk.1
    rcases hComb.2.2.1 809 h2 valid toJ hM 600
        (by decide) (s45Deg2 620 682 667 202) hvg1 hne with ⟨hv, hj⟩
    intro h0; have hj0 : toJ (sieve45Nsmul 809 600 (s45Deg2 620 682 667 202)) = toJ s45Zero := by
      rw [hj, hM.2.1, ← natCast_zsmul]; exact h0
    have heq := hM.2.2.2.2.2.1 _ s45Zero hv hM.1 hj0
    have h1 : sieve45DivEq (sieve45Nsmul 809 600 (s45Deg2 620 682 667 202)) s45Zero = true := by
      rw [heq]; rfl
    rw [h1] at hnz_q7_chk; cases hnz_q7_chk.2
  have hq_fac : ∀ q : ℕ, q.Prime → q ∣ 4200 → q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 := by
    intro q hqp hqd
    have hle : q ≤ 4200 := Nat.le_of_dvd (by omega) hqd
    have hprod : 4200 = 2 * 2 * 2 * 3 * 5 * 5 * 7 := by decide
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
    · have hqeq : q = 5 := (Nat.prime_dvd_prime_iff_eq hqp (by norm_num)).mp h4
      omega
    · have hqeq : q = 5 := (Nat.prime_dvd_prime_iff_eq hqp (by norm_num)).mp h5
      omega
    · have hqeq : q = 7 := (Nat.prime_dvd_prime_iff_eq hqp (by norm_num)).mp h6
      omega
  have hker : ∀ d0 d1 : ℕ, d0 < 2 → d1 < 4200 → (d0 : ℤ) • g0 + (d1 : ℤ) • g1 = 0 →
      d0 = 0 ∧ d1 = 0 := by
    intro d0 d1 hd0 hd1 h0; by_contra hne
    set o0 := 2 / Nat.gcd d0 2
    have ho0_mul : o0 * Nat.gcd d0 2 = 2 := Nat.div_mul_cancel (Nat.gcd_dvd_right d0 2)
    have ho0_dvd_s : o0 ∣ 4200 := dvd_trans ⟨Nat.gcd d0 2, ho0_mul.symm⟩ (by decide : 2 ∣ 4200)
    set o1 := 4200 / Nat.gcd d1 4200
    have ho1_mul : o1 * Nat.gcd d1 4200 = 4200 := Nat.div_mul_cancel (Nat.gcd_dvd_right d1 4200)
    have ho1_dvd_s : o1 ∣ 4200 := dvd_trans ⟨Nat.gcd d1 4200, ho1_mul.symm⟩
        (by decide : 4200 ∣ 4200)
    set L := Nat.lcm o0 o1
    have hL_dvd : L ∣ 4200 := Nat.lcm_dvd ho0_dvd_s ho1_dvd_s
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
        have hgeq : Nat.gcd d1 4200 = 4200 := by rw [ho1, one_mul] at ho1_mul; exact ho1_mul
        exact Nat.eq_zero_of_dvd_of_lt (hgeq ▸ Nat.gcd_dvd_left d1 4200) hd1
    obtain ⟨q, hqp, hqd⟩ := Nat.exists_prime_and_dvd hL_ne1
    have hqs : q ∣ 4200 := dvd_trans hqd hL_dvd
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
    set r1 := (t * d1) % 4200
    have hr1_lt : r1 < 4200 := Nat.mod_lt _ (by omega)
    have hsdvd1 : 4200 ∣ q * (t * d1) := by
      rcases ho1_dvd_L with ⟨u, hu⟩
      rcases Nat.gcd_dvd_left d1 4200 with ⟨k, hk⟩
      exact ⟨u * k, by
          calc q * (t * d1) = L * (Nat.gcd d1 4200 * k) := by
                (conv_lhs => rw [← mul_assoc, hqt, hk])
        _ = (o1 * Nat.gcd d1 4200) * (u * k) := by rw [hu]; ring
        _ = 4200 * (u * k) := by rw [ho1_mul]⟩
    have hqr1 : 4200 ∣ q * r1 := by
      have hdiv := Nat.div_add_mod (t * d1) 4200
      have h1 : q * (t * d1) = 4200 * (q * ((t * d1) / 4200)) + q * r1 := by
        calc q * (t * d1) = q * (4200 * ((t * d1) / 4200) + r1) := by conv_lhs => rw [← hdiv]
          _ = 4200 * (q * ((t * d1) / 4200)) + q * r1 := by ring
      exact (Nat.dvd_add_right ⟨q * ((t * d1) / 4200), rfl⟩).mp (h1 ▸ hsdvd1)
    have hr1_smul : (t : ℤ) • ((d1 : ℤ) • g1) = (r1 : ℤ) • g1 := by
      have hdiv := Nat.div_add_mod (t * d1) 4200
      have h1 : (t : ℤ) • ((d1 : ℤ) • g1) = ((t * d1 : ℕ) : ℤ) • g1 := by push_cast; rw [mul_zsmul]
      have hcast : ((t * d1 : ℕ) : ℤ) = ((4200 * ((t * d1) / 4200) : ℕ) : ℤ) + (r1 : ℤ) := by
        exact_mod_cast hdiv.symm
      rw [h1, hcast, add_zsmul]; push_cast; rw [mul_comm (4200 : ℤ), mul_zsmul, hord1, smul_zero,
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
        have hpos : 0 < Nat.gcd d1 4200 := Nat.gcd_pos_of_pos_right d1 (by omega)
        have hcop : Nat.Coprime (d1 / Nat.gcd d1 4200) o1 := by
          simpa [o1] using Nat.coprime_div_gcd_div_gcd hpos
        have hm : o1 ∣ t * (d1 / Nat.gcd d1 4200) := ⟨k, Nat.eq_of_mul_eq_mul_left hpos (by
          calc Nat.gcd d1 4200 * (t * (d1 / Nat.gcd d1 4200)) = t * (Nat.gcd d1 4200 *
              (d1 / Nat.gcd d1 4200)) := by ring
            _ = t * d1 := by rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left d1 4200)]
            _ = 4200 * k := hk
            _ = (o1 * Nat.gcd d1 4200) * k := by rw [ho1_mul]
            _ = Nat.gcd d1 4200 * (o1 * k) := by ring)⟩
        exact hcop.symm.dvd_of_dvd_mul_right hm
      have hLt : L ∣ t := Nat.lcm_dvd ho0_t ho1_t
      have hle := Nat.le_of_dvd (by have := hqp.two_le; nlinarith) hLt
      have := hqp.two_le; nlinarith
    rcases hq_fac q hqp hqs with rfl | rfl | rfl | rfl
    · have hdvd_0 : 1 ∣ r0 := Nat.dvd_of_mul_dvd_mul_left
        (by omega : 0 < 2) (by rw [show 2 * 1 = 2 by decide]; exact hqr0)
      rcases hdvd_0 with ⟨c0, hc0⟩
      have hc0_lt : c0 < 2 := by omega
      have hdvd_1 : 2100 ∣ r1 := Nat.dvd_of_mul_dvd_mul_left
          (by omega : 0 < 2) (by rw [show 2 * 2100 = 4200 by decide]; exact hqr1)
      rcases hdvd_1 with ⟨c1, hc1⟩
      have hc1_lt : c1 < 2 := by omega
      have hc0_cases : c0 = 0 ∨ c0 = 1 := by omega
      have hc1_cases : c1 = 0 ∨ c1 = 1 := by omega
      rcases hc0_cases with rfl | rfl
      · rcases hc1_cases with rfl | rfl
        · exact hr_not_all0 ⟨(by omega : r0 = 0), (by omega : r1 = 0)⟩
        · have hrv_0 : r0 = 0 := by omega
          have hrv_1 : r1 = 2100 := by omega
          simp only [hrv_0, hrv_1, Nat.cast_zero, zero_zsmul, zero_add, Nat.cast_ofNat] at hr_sum0
          exact hnz_q2_0_1 hr_sum0
      · rcases hc1_cases with rfl | rfl
        · have hrv_0 : r0 = 1 := by omega
          have hrv_1 : r1 = 0 := by omega
          simp only [hrv_0, hrv_1, Nat.cast_zero, zero_zsmul, add_zero, Nat.cast_one] at hr_sum0
          exact hnz_q2_1_0 hr_sum0
        · have hrv_0 : r0 = 1 := by omega
          have hrv_1 : r1 = 2100 := by omega
          simp only [hrv_0, hrv_1, Nat.cast_one, Nat.cast_ofNat] at hr_sum0
          exact hnz_q2_1_1 hr_sum0
    · have hr0_z : r0 = 0 := by
        have hcop : Nat.Coprime 2 3 := by decide
        exact Nat.eq_zero_of_dvd_of_lt (hcop.dvd_of_dvd_mul_left hqr0) hr0_lt
      have hdvd_1 : 1400 ∣ r1 := Nat.dvd_of_mul_dvd_mul_left
          (by omega : 0 < 3) (by rw [show 3 * 1400 = 4200 by decide]; exact hqr1)
      rcases hdvd_1 with ⟨c1, hc1⟩
      have hc1_lt : c1 < 3 := by omega
      have hc_pos : 0 < c1 := by
        by_contra h0c; apply hr_not_all0; exact ⟨hr0_z, by omega⟩
      have hr_last0 : (r1 : ℤ) • g1 = 0 := by
        simp only [hr0_z, Nat.cast_zero, zero_zsmul, zero_add] at hr_sum0; exact hr_sum0
      have hinv : ∀ u < 3, 0 < u → ∃ k < 3, (k * u) % 3 = 1 := by decide
      rcases hinv c1 hc1_lt hc_pos with ⟨k, _, hk⟩
      have h1 : (1400 : ℤ) • g1 = 0 := by
        have hkm : k * c1 = 3 * ((k * c1) / 3) + 1 := by linarith [Nat.div_add_mod (k * c1) 3]
        have h2 : (k : ℤ) • ((r1 : ℤ) • g1) = (((k * c1) / 3 : ℕ) : ℤ) • ((4200 : ℤ) • g1) +
            (1400 : ℤ) • g1 := by
          have hrc : (r1 : ℤ) = (c1 : ℤ) * (1400 : ℤ) := by
            exact_mod_cast (by linarith : r1 = c1 * 1400)
          have hkmz : (k : ℤ) * (c1 : ℤ) = (3 : ℤ) * (((k * c1) / 3 : ℕ) : ℤ) + 1 := by
            exact_mod_cast hkm
          have hqs_eq : (3 : ℤ) * (1400 : ℤ) = (4200 : ℤ) := by decide
          have hsc : (k : ℤ) * (r1 : ℤ) = (((k * c1) / 3 : ℕ) : ℤ) * (4200 : ℤ) + (1400 : ℤ) := by
            calc (k : ℤ) * (r1 : ℤ) = ((k : ℤ) * (c1 : ℤ)) * (1400 : ℤ) := by rw [hrc]; ring
              _ = ((3 : ℤ) * (((k * c1) / 3 : ℕ) : ℤ) + 1) * (1400 : ℤ) := by rw [hkmz]
              _ = (((k * c1) / 3 : ℕ) : ℤ) * ((3 : ℤ) * (1400 : ℤ)) + (1400 : ℤ) := by ring
              _ = (((k * c1) / 3 : ℕ) : ℤ) * (4200 : ℤ) + (1400 : ℤ) := by rw [hqs_eq]
          rw [← mul_zsmul, hsc, add_zsmul, mul_zsmul]
        rw [hr_last0, smul_zero, hord1, smul_zero, zero_add] at h2; exact h2.symm
      exact hnz_q3 h1
    · have hr0_z : r0 = 0 := by
        have hcop : Nat.Coprime 2 5 := by decide
        exact Nat.eq_zero_of_dvd_of_lt (hcop.dvd_of_dvd_mul_left hqr0) hr0_lt
      have hdvd_1 : 840 ∣ r1 := Nat.dvd_of_mul_dvd_mul_left
          (by omega : 0 < 5) (by rw [show 5 * 840 = 4200 by decide]; exact hqr1)
      rcases hdvd_1 with ⟨c1, hc1⟩
      have hc1_lt : c1 < 5 := by omega
      have hc_pos : 0 < c1 := by
        by_contra h0c; apply hr_not_all0; exact ⟨hr0_z, by omega⟩
      have hr_last0 : (r1 : ℤ) • g1 = 0 := by
        simp only [hr0_z, Nat.cast_zero, zero_zsmul, zero_add] at hr_sum0; exact hr_sum0
      have hinv : ∀ u < 5, 0 < u → ∃ k < 5, (k * u) % 5 = 1 := by decide
      rcases hinv c1 hc1_lt hc_pos with ⟨k, _, hk⟩
      have h1 : (840 : ℤ) • g1 = 0 := by
        have hkm : k * c1 = 5 * ((k * c1) / 5) + 1 := by linarith [Nat.div_add_mod (k * c1) 5]
        have h2 : (k : ℤ) • ((r1 : ℤ) • g1) = (((k * c1) / 5 : ℕ) : ℤ) • ((4200 : ℤ) • g1) +
            (840 : ℤ) • g1 := by
          have hrc : (r1 : ℤ) = (c1 : ℤ) * (840 : ℤ) := by
            exact_mod_cast (by linarith : r1 = c1 * 840)
          have hkmz : (k : ℤ) * (c1 : ℤ) = (5 : ℤ) * (((k * c1) / 5 : ℕ) : ℤ) + 1 := by
            exact_mod_cast hkm
          have hqs_eq : (5 : ℤ) * (840 : ℤ) = (4200 : ℤ) := by decide
          have hsc : (k : ℤ) * (r1 : ℤ) = (((k * c1) / 5 : ℕ) : ℤ) * (4200 : ℤ) + (840 : ℤ) := by
            calc (k : ℤ) * (r1 : ℤ) = ((k : ℤ) * (c1 : ℤ)) * (840 : ℤ) := by rw [hrc]; ring
              _ = ((5 : ℤ) * (((k * c1) / 5 : ℕ) : ℤ) + 1) * (840 : ℤ) := by rw [hkmz]
              _ = (((k * c1) / 5 : ℕ) : ℤ) * ((5 : ℤ) * (840 : ℤ)) + (840 : ℤ) := by ring
              _ = (((k * c1) / 5 : ℕ) : ℤ) * (4200 : ℤ) + (840 : ℤ) := by rw [hqs_eq]
          rw [← mul_zsmul, hsc, add_zsmul, mul_zsmul]
        rw [hr_last0, smul_zero, hord1, smul_zero, zero_add] at h2; exact h2.symm
      exact hnz_q5 h1
    · have hr0_z : r0 = 0 := by
        have hcop : Nat.Coprime 2 7 := by decide
        exact Nat.eq_zero_of_dvd_of_lt (hcop.dvd_of_dvd_mul_left hqr0) hr0_lt
      have hdvd_1 : 600 ∣ r1 := Nat.dvd_of_mul_dvd_mul_left
          (by omega : 0 < 7) (by rw [show 7 * 600 = 4200 by decide]; exact hqr1)
      rcases hdvd_1 with ⟨c1, hc1⟩
      have hc1_lt : c1 < 7 := by omega
      have hc_pos : 0 < c1 := by
        by_contra h0c; apply hr_not_all0; exact ⟨hr0_z, by omega⟩
      have hr_last0 : (r1 : ℤ) • g1 = 0 := by
        simp only [hr0_z, Nat.cast_zero, zero_zsmul, zero_add] at hr_sum0; exact hr_sum0
      have hinv : ∀ u < 7, 0 < u → ∃ k < 7, (k * u) % 7 = 1 := by decide
      rcases hinv c1 hc1_lt hc_pos with ⟨k, _, hk⟩
      have h1 : (600 : ℤ) • g1 = 0 := by
        have hkm : k * c1 = 7 * ((k * c1) / 7) + 1 := by linarith [Nat.div_add_mod (k * c1) 7]
        have h2 : (k : ℤ) • ((r1 : ℤ) • g1) = (((k * c1) / 7 : ℕ) : ℤ) • ((4200 : ℤ) • g1) +
            (600 : ℤ) • g1 := by
          have hrc : (r1 : ℤ) = (c1 : ℤ) * (600 : ℤ) := by
            exact_mod_cast (by linarith : r1 = c1 * 600)
          have hkmz : (k : ℤ) * (c1 : ℤ) = (7 : ℤ) * (((k * c1) / 7 : ℕ) : ℤ) + 1 := by
            exact_mod_cast hkm
          have hqs_eq : (7 : ℤ) * (600 : ℤ) = (4200 : ℤ) := by decide
          have hsc : (k : ℤ) * (r1 : ℤ) = (((k * c1) / 7 : ℕ) : ℤ) * (4200 : ℤ) + (600 : ℤ) := by
            calc (k : ℤ) * (r1 : ℤ) = ((k : ℤ) * (c1 : ℤ)) * (600 : ℤ) := by rw [hrc]; ring
              _ = ((7 : ℤ) * (((k * c1) / 7 : ℕ) : ℤ) + 1) * (600 : ℤ) := by rw [hkmz]
              _ = (((k * c1) / 7 : ℕ) : ℤ) * ((7 : ℤ) * (600 : ℤ)) + (600 : ℤ) := by ring
              _ = (((k * c1) / 7 : ℕ) : ℤ) * (4200 : ℤ) + (600 : ℤ) := by rw [hqs_eq]
          rw [← mul_zsmul, hsc, add_zsmul, mul_zsmul]
        rw [hr_last0, smul_zero, hord1, smul_zero, zero_add] at h2; exact h2.symm
      exact hnz_q7 h1
  have hinj : ∀ u0 u1 v0 v1 : ℕ, u0 < 2 → u1 < 4200 → v0 < 2 → v1 < 4200 →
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
    set d1 := (((u1 : ℤ) - (v1 : ℤ)) % (4200 : ℤ)).toNat
    have hd1_lt : d1 < 4200 := by
      have := Int.emod_nonneg ((u1 : ℤ) - (v1 : ℤ)) (by omega : (4200 : ℤ) ≠ 0)
      have := Int.emod_lt_of_pos ((u1 : ℤ) - (v1 : ℤ)) (by omega : (0 : ℤ) < 4200); omega
    have hd1_smul : ((u1 : ℤ) - (v1 : ℤ)) • g1 = (d1 : ℤ) • g1 := by
      have hnn := Int.emod_nonneg ((u1 : ℤ) - (v1 : ℤ)) (by omega : (4200 : ℤ) ≠ 0)
      have hca : (d1 : ℤ) = ((u1 : ℤ) - (v1 : ℤ)) % (4200 : ℤ) := Int.toNat_of_nonneg hnn
      have hdiv := Int.mul_ediv_add_emod ((u1 : ℤ) - (v1 : ℤ)) (4200 : ℤ)
      rw [← hdiv, add_zsmul, mul_comm (4200 : ℤ), mul_zsmul, hord1, smul_zero, zero_add, hca]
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
    · have hnn := Int.emod_nonneg ((u1 : ℤ) - (v1 : ℤ)) (by omega : (4200 : ℤ) ≠ 0)
      have hmod0 : ((u1 : ℤ) - (v1 : ℤ)) % (4200 : ℤ) = 0 := by omega
      rcases Int.dvd_of_emod_eq_zero hmod0 with ⟨k, hk⟩; omega
  let stepAdd (a b : Sieve45Div) (w : Nat) : Sieve45Div :=
    match Nat.beq w 0 with
    | true => sieve45Add 809 a b
    | false =>
      match a, b with
      | some (some (Sum.inr a2)), some (some (Sum.inr b2)) =>
        let r := sieve45HarleyWit 809 a2 b2 w
        match Nat.beq r.1 809 with | true => s45Invalid | false => s45Div2ToDiv r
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
      cases hrp : Nat.beq (sieve45HarleyWit 809 a2 b2 w).1 809 with
      | true => simp only [hrp] at hne; exact absurd rfl hne
      | false =>
        simp only [hrp] at hne ⊢
        have hnep : (sieve45HarleyWit 809 a2 b2 w).1 ≠ 809 := fun heq => by
            rw [heq, Nat.beq_refl] at hrp; cases hrp
        exact hM.2.2.2.2.2.2.2.2.2.1 a2 b2 w hva hvb hnep
  let chkChain (step : Sieve45Div) : List (Sieve45Div × Nat) → Sieve45Div → Bool := fun l =>
    List.rec (fun _ => true) (fun hd _ ih cur =>
      let nxt := stepAdd cur step hd.2
      sieve45DivCanonical 809 hd.1 && sieve45DivEq nxt hd.1 && ih hd.1) l
  have hchkChain : ∀ (step : Sieve45Div) (g : J45 (ZMod 809)), valid step → toJ step = g →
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
      have hne : stepAdd cur step hd.2 ≠ s45Invalid := by rw [heq]; exact hComb.2.1 809 _ hchk.1.1
      rcases hstepAdd cur step hd.2 hvc hvs hne with ⟨hvn, hjn⟩
      rw [heq] at hvn hjn
      have hjn' : toJ hd.1 = ((k + 1 : ℕ) : ℤ) • g := by
        rw [hjn, hjc, hjs]; push_cast; rw [add_zsmul, one_zsmul]
      cases i with
      | zero => simpa using And.intro hvn hjn'
      | succ i' =>
        have hrec := ih hd.1 (k + 1) hchk.2 hvn hjn' i' (by simpa using hi)
        simpa [Nat.add_assoc, Nat.add_comm 1 i'] using hrec
  let babyTail : List (Sieve45Div × Nat) := [(s45Deg2 620 682 667 202, 0),
      (s45Deg2 404 404 109 705, 0), (s45Deg2 84 307 337 715, 751), (s45Deg2 277 438 108 368, 351),
      (s45Deg2 546 219 333 465, 99), (s45Deg2 586 369 170 708, 167), (s45Deg2 399 130 83 58, 77),
      (s45Deg2 402 134 358 639, 504), (s45Deg2 194 280 649 205, 533), (s45Deg2 278 329 690 314,
      377), (s45Deg2 536 86 656 442, 623), (s45Deg2 455 798 481 476, 411), (s45Deg2 705 70 385 66,
      697), (s45Deg2 120 252 230 600, 613), (s45Deg2 643 753 206 538, 781),
      (s45Deg2 25 505 767 596, 32), (s45Deg2 595 68 5 375, 91), (s45Deg2 235 731 540 196, 185),
      (s45Deg2 219 665 398 476, 641), (s45Deg2 24 116 799 663, 142), (s45Deg2 722 799 772 52, 298),
      (s45Deg2 245 615 765 421, 103), (s45Deg2 297 590 573 342, 596), (s45Deg2 672 181 352 107,
      225), (s45Deg2 745 766 185 6, 347), (s45Deg2 231 203 267 610, 603), (s45Deg2 751 763 325 791,
      796), (s45Deg2 77 571 186 797, 113), (s45Deg2 519 501 403 259, 605), (s45Deg2 505 578 12 728,
      585), (s45Deg2 80 265 319 179, 56), (s45Deg2 86 609 682 152, 97), (s45Deg2 802 654 516 109,
      587), (s45Deg2 772 765 46 700, 569), (s45Deg2 474 773 691 799, 559), (s45Deg2 118 85 630 430,
      735), (s45Deg2 657 481 806 712, 113), (s45Deg2 347 89 486 807, 544),
      (s45Deg2 799 574 426 683, 148), (s45Deg2 66 310 548 137, 69), (s45Deg2 453 412 505 294, 568),
      (s45Deg2 122 773 449 644, 150), (s45Deg2 333 337 790 390, 496), (s45Deg2 85 265 529 685,
      326), (s45Deg2 323 668 79 517, 201), (s45Deg2 794 596 642 181, 439), (s45Deg2 435 443 0 580,
      624), (s45Deg2 806 743 613 368, 78), (s45Deg2 228 227 663 658, 432), (s45Deg2 429 45 273 541,
      711), (s45Deg2 117 747 724 307, 337), (s45Deg2 516 212 665 484, 226),
      (s45Deg2 782 37 308 765, 211), (s45Deg2 425 706 382 262, 777), (s45Deg2 72 788 576 71, 121),
      (s45Deg2 716 608 190 417, 144), (s45Deg2 538 58 48 603, 188), (s45Deg2 75 412 777 415, 507),
      (s45Deg2 90 143 474 61, 125), (s45Deg2 694 629 766 376, 54), (s45Deg2 238 494 377 499, 386),
      (s45Deg2 539 415 752 655, 59), (s45Deg2 189 80 296 118, 565), (s45Deg2 110 352 384 130, 355)]
  have hbaby_chk : chkChain (s45Deg2 620 682 667 202) babyTail s45Zero = true := by decide +kernel
  let getBaby (i : Nat) : Sieve45Div := match i with
  | 0 => s45Zero | j + 1 => (babyTail.getD j (s45Zero, 0)).1
  have hgetBaby : ∀ i : ℕ, i < 65 → valid (getBaby i) ∧ toJ (getBaby i) = (i : ℤ) • g1 := by
    intro i hi; cases i with
    | zero => exact ⟨hM.1, by simp only [getBaby, hM.2.1, Nat.cast_zero, zero_zsmul]⟩
    | succ j =>
      have h0z : toJ s45Zero = ((0 : ℕ) : ℤ) • g1 := by rw [hM.2.1, Nat.cast_zero, zero_zsmul]
      have :=
          hchkChain (s45Deg2 620 682 667 202) g1 hvg1 rfl babyTail s45Zero 0 hbaby_chk hM.1 h0z j
          (by simp only [babyTail, List.length_cons, List.length_nil]; omega)
      simpa only [getBaby, Nat.zero_add] using this
  have hstepB_chk : (sieve45DivCanonical 809 (s45Deg2 536 234 410 179) && sieve45DivEq (stepAdd
      (getBaby 64) (s45Deg2 620 682 667 202) 222) (s45Deg2 536 234 410 179)) = true := by
        decide +kernel
  have hstepB_ok : valid (s45Deg2 536 234 410 179) ∧ toJ (s45Deg2 536 234 410 179) =
      (65 : ℤ) • g1 := by
    simp only [Bool.and_eq_true] at hstepB_chk
    have heq := hComb.1 _ _ hstepB_chk.2
    have hne : stepAdd (getBaby 64) (s45Deg2 620 682 667 202) 222 ≠ s45Invalid := by
      rw [heq]; exact hComb.2.1 809 _ hstepB_chk.1
    rcases hgetBaby 64 (by omega) with ⟨hvb, hjb⟩
    rcases hstepAdd (getBaby 64) (s45Deg2 620 682 667 202) 222 hvb hvg1 hne with ⟨hv, hj⟩
    rw [heq] at hv hj; refine ⟨hv, ?_⟩; rw [hj, hjb]; module
  let giantTail : List (Sieve45Div × Nat) := [(s45Deg2 536 234 410 179, 0),
      (s45Deg2 601 286 319 566, 0), (s45Deg2 650 410 781 695, 0), (s45Deg2 383 115 478 432, 0),
      (s45Deg2 407 367 95 155, 235), (s45Deg2 796 598 233 661, 693), (s45Deg2 332 289 60 552, 159),
      (s45Deg2 17 98 108 156, 689), (s45Deg2 662 373 376 517, 691), (s45Deg2 512 223 126 546, 349),
      (s45Deg2 227 320 279 159, 310), (s45Deg2 444 276 317 57, 658), (s45Deg2 566 608 454 769, 57),
      (s45Deg2 253 656 101 30, 786), (s45Deg2 393 720 654 211, 553), (s45Deg2 73 657 697 381, 69),
      (s45Deg2 561 660 513 559, 16), (s45Deg2 251 795 387 300, 797), (s45Deg2 687 776 184 598,
      379), (s45Deg2 561 758 170 728, 160), (s45Deg2 609 321 63 458, 51), (s45Deg2 630 577 192 58,
      507), (s45Deg2 790 250 460 163, 394), (s45Deg2 141 771 453 343, 777), (s45Deg2 14 386 377 44,
      267), (s45Deg2 22 56 57 765, 681), (s45Deg2 785 310 348 259, 786), (s45Deg2 188 615 423 131,
      332), (s45Deg2 564 172 185 618, 280), (s45Deg2 344 238 357 554, 260),
      (s45Deg2 165 488 29 289, 151), (s45Deg2 748 687 127 723, 88), (s45Deg2 221 245 504 21, 330),
      (s45Deg2 159 207 379 318, 158), (s45Deg2 693 685 219 151, 791), (s45Deg2 574 440 475 231,
      12), (s45Deg2 751 738 227 425, 737), (s45Deg2 454 237 568 648, 784), (s45Deg2 87 176 708 269,
      161), (s45Deg2 534 355 384 171, 500), (s45Deg2 258 433 74 715, 372), (s45Deg2 18 524 206 142,
      294), (s45Deg2 67 663 233 151, 143), (s45Deg2 437 22 250 481, 603), (s45Deg2 369 78 453 793,
      778), (s45Deg2 562 674 279 114, 333), (s45Deg2 571 168 807 476, 44),
      (s45Deg2 657 790 635 783, 511), (s45Deg2 98 498 598 476, 120), (s45Deg2 214 170 553 310,
      149), (s45Deg2 676 20 19 170, 499), (s45Deg2 11 70 461 278, 799), (s45Deg2 191 350 457 617,
      685), (s45Deg2 614 789 674 16, 528), (s45Deg2 32 305 545 53, 192), (s45Deg2 34 64 275 555,
      379), (s45Deg2 660 429 49 206, 302), (s45Deg2 50 126 334 718, 550), (s45Deg2 110 6 33 209,
      377), (s45Deg2 265 528 432 100, 530), (s45Deg2 155 592 565 708, 466),
      (s45Deg2 464 184 780 635, 46), (s45Deg2 790 359 19 437, 272), (s45Deg2 66 310 261 672, 56)]
  have hgiant_chk : chkChain (s45Deg2 536 234 410 179) giantTail s45Zero = true := by decide +kernel
  let getGiant (j : Nat) : Sieve45Div := match j with
  | 0 => s45Zero | k + 1 => (giantTail.getD k (s45Zero, 0)).1
  have hgetGiant : ∀ j : ℕ, j < 65 → valid (getGiant j) ∧ toJ (getGiant j) =
      ((65 * j : ℕ) : ℤ) • g1 := by
    intro j hj; cases j with
    | zero => exact ⟨hM.1, by simp only [getGiant, hM.2.1, mul_zero, Nat.cast_zero, zero_zsmul]⟩
    | succ k =>
      have h0z : toJ s45Zero = ((0 : ℕ) : ℤ) • ((65 : ℤ) • g1) := by
        rw [hM.2.1, Nat.cast_zero, zero_zsmul]
      have h1 :=
          hchkChain (s45Deg2 536 234 410 179) ((65 : ℤ) • g1) hstepB_ok.1 hstepB_ok.2 giantTail
          s45Zero 0 hgiant_chk hM.1 h0z k
          (by simp only [giantTail, List.length_cons, List.length_nil]; omega)
      refine ⟨h1.1, ?_⟩; simp only [getGiant]; rw [h1.2]; push_cast; module
  let extTail0 : List (Sieve45Div × Nat) := [(s45Deg2 316 268 0 0, 0)]
  have hext_chk0 : chkChain (s45Deg2 316 268 0 0) extTail0 s45Zero = true := by decide +kernel
  let getExt0 (i : Nat) : Sieve45Div := match i with
  | 0 => s45Zero | k + 1 => (extTail0.getD k (s45Zero, 0)).1
  have hgetExt0 : ∀ i : ℕ, i < 2 → valid (getExt0 i) ∧ toJ (getExt0 i) = (i : ℤ) • g0 := by
    intro i hi; cases i with
    | zero => exact ⟨hM.1, by simp only [getExt0, hM.2.1, Nat.cast_zero, zero_zsmul]⟩
    | succ k =>
      have h0z : toJ s45Zero = ((0 : ℕ) : ℤ) • g0 := by rw [hM.2.1, Nat.cast_zero, zero_zsmul]
      have := hchkChain (s45Deg2 316 268 0 0) g0 hvg0 rfl extTail0 s45Zero 0 hext_chk0 hM.1 h0z k
          (by simp only [extTail0, List.length_cons, List.length_nil]; omega)
      simpa only [getExt0, Nat.zero_add] using this
  let bst : Sieve45NatBST :=
      BinaryTree.node 213953818340 (BinaryTree.node 99733493657 (BinaryTree.node 44656706665
      (BinaryTree.node 21185900484 (BinaryTree.node 7778832324 (BinaryTree.node 3299204680
      (BinaryTree.node 2453234498 (BinaryTree.node 845862414 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.node 2817541153 (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node 4932475459
      (BinaryTree.node 3740616484 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)))
      (BinaryTree.node 16887838224 (BinaryTree.node 14230157589 (BinaryTree.node 9055262395
      (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 18346915260
      (BinaryTree.node 18135472488 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))))
      (BinaryTree.node 33807234401 (BinaryTree.node 32327862757 (BinaryTree.node 30869087763
      (BinaryTree.node 23380123259 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))
      (BinaryTree.node 33160676144 (BinaryTree.node 32608977122 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.nil))) (BinaryTree.node 35318129907 (BinaryTree.node 34291449626 (BinaryTree.node
      34154262245 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 41887627402
      (BinaryTree.node 40985627560 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)))))
      (BinaryTree.node 74383043465 (BinaryTree.node 59087632216 (BinaryTree.node 53319028972
      (BinaryTree.node 47961429545 (BinaryTree.node 44760876969 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.nil)) (BinaryTree.node 57320252243 (BinaryTree.node 54252268208 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node 61427647311 (BinaryTree.node 60543965215
      (BinaryTree.node 59155070096 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))
      (BinaryTree.node 73590573692 (BinaryTree.node 70946572349 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.nil)))) (BinaryTree.node 85382899852 (BinaryTree.node 76918492287 (BinaryTree.node
      76183859064 (BinaryTree.node 74565446854 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))
      (BinaryTree.node 82852068731 (BinaryTree.node 80008822883 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.nil))) (BinaryTree.node 90143142537 (BinaryTree.node 89454864629 (BinaryTree.node
      85825232396 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 97924810505
      (BinaryTree.node 93550484739 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))))))
      (BinaryTree.node 156940242265 (BinaryTree.node 134836881912 (BinaryTree.node 121983865212
      (BinaryTree.node 109257939830 (BinaryTree.node 104691379662 (BinaryTree.node 102807671373
      (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node 106111327265 (BinaryTree.nil)
      (BinaryTree.nil))) (BinaryTree.node 119020944146 (BinaryTree.node 110491891616
      (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node 130744595927
      (BinaryTree.node 130628720984 (BinaryTree.node 130062564319 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.nil)) (BinaryTree.node 131801100999 (BinaryTree.node 130998803723 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.nil)))) (BinaryTree.node 147196813187 (BinaryTree.node
      143107273994 (BinaryTree.node 140935944180 (BinaryTree.node 137362723856 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 146178681411 (BinaryTree.node
      145849360414 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node
      153537583889 (BinaryTree.node 152061163613 (BinaryTree.node 151557380489 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 155016929427 (BinaryTree.node
      153947361258 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))))) (BinaryTree.node
      195882968099 (BinaryTree.node 183940027820 (BinaryTree.node 170261695426 (BinaryTree.node
      167562991862 (BinaryTree.node 157501249645 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.nil)) (BinaryTree.node 183664231351 (BinaryTree.node 176509795846 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node 188106796735 (BinaryTree.node
      187332434303 (BinaryTree.node 186482379311 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.nil)) (BinaryTree.node 191720142681 (BinaryTree.node 191700085752 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.nil)))) (BinaryTree.node 200788949355 (BinaryTree.node
      198256486510 (BinaryTree.node 197511132746 (BinaryTree.node 196903885125 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 199898899432 (BinaryTree.node
      198469274098 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node
      210245934632 (BinaryTree.node 204246737912 (BinaryTree.node 202152713887 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 211624481463 (BinaryTree.node
      211573607404 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))))))) (BinaryTree.node
      335326237835 (BinaryTree.node 277319831525 (BinaryTree.node 240770264881 (BinaryTree.node
      226724548551 (BinaryTree.node 222712247621 (BinaryTree.node 217302934078 (BinaryTree.node
      215881206609 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node 222657837919 (BinaryTree.nil)
      (BinaryTree.nil))) (BinaryTree.node 224921213433 (BinaryTree.node 224629894176
      (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node 231366125914
      (BinaryTree.node 230620571960 (BinaryTree.node 228977490262 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.nil)) (BinaryTree.node 237177352518 (BinaryTree.node 231972286067 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.nil)))) (BinaryTree.node 257009925077 (BinaryTree.node
      246748027577 (BinaryTree.node 245212933553 (BinaryTree.node 241544404495 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 252366761670 (BinaryTree.node
      248169574144 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node
      269566637987 (BinaryTree.node 263170637235 (BinaryTree.node 261313468226 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 273860207331 (BinaryTree.node
      273245265182 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))))) (BinaryTree.node
      315260602964 (BinaryTree.node 295459246840 (BinaryTree.node 291513942748 (BinaryTree.node
      282698182163 (BinaryTree.node 281679569067 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.nil)) (BinaryTree.node 294039385162 (BinaryTree.node 292153045041 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node 306256232232 (BinaryTree.node
      298132038563 (BinaryTree.node 297075878967 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.nil)) (BinaryTree.node 308776348733 (BinaryTree.node 308181491773 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.nil)))) (BinaryTree.node 328985355633 (BinaryTree.node
      322765481657 (BinaryTree.node 319618604926 (BinaryTree.node 318385163342 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 324708254379 (BinaryTree.node
      324185981594 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node
      330951461593 (BinaryTree.node 330317967722 (BinaryTree.node 329674567906 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 334453562283 (BinaryTree.node
      331958531919 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)))))) (BinaryTree.node
      383073755003 (BinaryTree.node 353074804362 (BinaryTree.node 345702618311 (BinaryTree.node
      339422101921 (BinaryTree.node 338733351805 (BinaryTree.node 338247661817 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 343494498708 (BinaryTree.node
      343051972940 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node
      349198977051 (BinaryTree.node 348868308721 (BinaryTree.node 346722109537 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 352692918830 (BinaryTree.node
      351958896689 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)))) (BinaryTree.node
      368333289895 (BinaryTree.node 360696644782 (BinaryTree.node 357929946039 (BinaryTree.node
      354494366655 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node
      366065429550 (BinaryTree.node 364270182403 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.nil))) (BinaryTree.node 374105474985 (BinaryTree.node 370491110398
      (BinaryTree.node 369789397346 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))
      (BinaryTree.node 382942904057 (BinaryTree.node 374624644594 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.nil))))) (BinaryTree.node 396549157181 (BinaryTree.node 390067349670
      (BinaryTree.node 386988913892 (BinaryTree.node 384219774933 (BinaryTree.node 384115820279
      (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 390042271237
      (BinaryTree.node 387890663686 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)))
      (BinaryTree.node 395558897307 (BinaryTree.node 394585858050 (BinaryTree.node 393558776953
      (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 396267417886
      (BinaryTree.node 395715661942 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))))
      (BinaryTree.node 419028805864 (BinaryTree.node 411988855190 (BinaryTree.node 410530255928
      (BinaryTree.node 405496237185 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))
      (BinaryTree.node 414928636620 (BinaryTree.node 412925683478 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.nil))) (BinaryTree.node 425578199652 (BinaryTree.node 423092446104
      (BinaryTree.node 420936064999 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))
      (BinaryTree.node 428030846962 (BinaryTree.node 427063901754 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.nil)))))))
  let bstW : BinaryTree (Nat × Nat × Nat × Nat × Nat) := BinaryTree.node (213953818340, 0, 3312, 0,
      488) (BinaryTree.node (99733493657, 1, 1746, 313, 786) (BinaryTree.node (44656706665, 0,
      1788, 0, 691) (BinaryTree.node (21185900484, 1, 2514, 646, 302) (BinaryTree.node (7778832324,
      0, 4089, 0, 803) (BinaryTree.node (3299204680, 0, 25, 0, 0) (BinaryTree.node (2453234498, 0,
      225, 0, 170) (BinaryTree.node (845862414, 1, 2707, 372,
      62) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node (2817541153, 0, 1175, 0,
      421) (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node (4932475459, 1, 4073, 795,
      797) (BinaryTree.node (3740616484, 0, 4064, 0,
      270) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node (16887838224, 0,
      3823, 0, 635) (BinaryTree.node (14230157589, 1, 1533, 772, 715) (BinaryTree.node (9055262395,
      1, 2411, 80,
      410) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (18346915260, 0,
      607, 0, 346) (BinaryTree.node (18135472488, 1, 3038, 256,
      2) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)))) (BinaryTree.node (33807234401, 0,
      1092, 0, 302) (BinaryTree.node (32327862757, 0, 1524, 0, 65) (BinaryTree.node (30869087763,
      0, 1596, 0, 501) (BinaryTree.node (23380123259, 0, 493, 0,
      548) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (33160676144, 1,
      2238, 455, 91) (BinaryTree.node (32608977122, 0, 59, 0,
      0) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node (35318129907, 1,
      3566, 63, 501) (BinaryTree.node (34291449626, 1, 1551, 615,
      728) (BinaryTree.node (34154262245, 0, 1702, 0,
      270) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (41887627402, 0,
      2288, 0, 202) (BinaryTree.node (40985627560, 1, 3036, 415,
      790) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))))) (BinaryTree.node (74383043465,
      1, 3687, 139, 461) (BinaryTree.node (59087632216, 0, 3806, 0,
      805) (BinaryTree.node (53319028972, 1, 763, 264, 728) (BinaryTree.node (47961429545, 1, 206,
      182, 405) (BinaryTree.node (44760876969, 1, 2575, 265,
      206) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (57320252243, 0,
      699, 0, 288) (BinaryTree.node (54252268208, 1, 985, 779,
      491) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node (61427647311, 1,
      3759, 787, 11) (BinaryTree.node (60543965215, 0, 2990, 0, 0) (BinaryTree.node (59155070096,
      0, 927, 0,
      247) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (73590573692, 1,
      642, 620, 777) (BinaryTree.node (70946572349, 0, 1480, 0,
      312) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)))) (BinaryTree.node (85382899852, 0,
      2774, 0, 424) (BinaryTree.node (76918492287, 0, 3651, 0, 535) (BinaryTree.node (76183859064,
      0, 164, 0, 131) (BinaryTree.node (74565446854, 0, 2523, 0,
      145) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (82852068731, 1,
      2889, 534, 179) (BinaryTree.node (80008822883, 1, 340, 85,
      599) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node (90143142537, 0,
      1465, 0, 419) (BinaryTree.node (89454864629, 1, 1666, 299,
      492) (BinaryTree.node (85825232396, 1, 1645, 464,
      141) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (97924810505, 1,
      3013, 500, 332) (BinaryTree.node (93550484739, 1, 670, 355,
      175) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)))))) (BinaryTree.node (156940242265,
      1, 1887, 47, 398) (BinaryTree.node (134836881912, 0, 560, 0,
      14) (BinaryTree.node (121983865212, 1, 1155, 343, 773) (BinaryTree.node (109257939830, 0,
      2246, 0, 483) (BinaryTree.node (104691379662, 0, 1936, 0,
      347) (BinaryTree.node (102807671373, 1, 1134, 159,
      806) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node (106111327265, 1, 3424, 741,
      359) (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node (119020944146, 0, 1144, 0,
      150) (BinaryTree.node (110491891616, 0, 1798, 0,
      698) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node (130744595927, 1,
      2098, 241, 112) (BinaryTree.node (130628720984, 0, 1757, 0,
      461) (BinaryTree.node (130062564319, 1, 3865, 441,
      258) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (131801100999, 1,
      3787, 238, 627) (BinaryTree.node (130998803723, 1, 2212, 256,
      224) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)))) (BinaryTree.node (147196813187,
      0, 472, 0, 352) (BinaryTree.node (143107273994, 0, 3922, 0,
      273) (BinaryTree.node (140935944180, 0, 3784, 0, 125) (BinaryTree.node (137362723856, 0,
      1755, 0,
      0) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (146178681411, 0,
      2755, 0, 22) (BinaryTree.node (145849360414, 1, 4018, 372,
      354) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node (153537583889, 1,
      3460, 30, 404) (BinaryTree.node (152061163613, 0, 3919, 0,
      192) (BinaryTree.node (151557380489, 0, 899, 0,
      93) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (155016929427, 0,
      1926, 0, 293) (BinaryTree.node (153947361258, 0, 1646, 0,
      284) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))))) (BinaryTree.node (195882968099,
      1, 3187, 401, 593) (BinaryTree.node (183940027820, 0, 3257, 0,
      496) (BinaryTree.node (170261695426, 0, 2652, 0, 185) (BinaryTree.node (167562991862, 1,
      2498, 76, 433) (BinaryTree.node (157501249645, 1, 2585, 713,
      665) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (183664231351, 1,
      1717, 601, 734) (BinaryTree.node (176509795846, 1, 3130, 451,
      468) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node (188106796735, 1,
      82, 96, 572) (BinaryTree.node (187332434303, 1, 3533, 41,
      131) (BinaryTree.node (186482379311, 0, 573, 0,
      269) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (191720142681, 0,
      1401, 0, 437) (BinaryTree.node (191700085752, 1, 3373, 593,
      641) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)))) (BinaryTree.node (200788949355,
      0, 4164, 0, 152) (BinaryTree.node (198256486510, 0, 2356, 0,
      532) (BinaryTree.node (197511132746, 1, 3950, 249, 55) (BinaryTree.node (196903885125, 0,
      2117, 0,
      797) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (199898899432, 0,
      1485, 0, 71) (BinaryTree.node (198469274098, 1, 2738, 639,
      123) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node (210245934632, 0,
      1390, 0, 234) (BinaryTree.node (204246737912, 1, 920, 664,
      268) (BinaryTree.node (202152713887, 0, 3423, 0,
      263) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (211624481463, 1,
      3627, 179, 565) (BinaryTree.node (211573607404, 1, 3570, 765,
      56) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))))))) (BinaryTree.node (335326237835,
      1, 3530, 454, 177) (BinaryTree.node (277319831525, 0, 3301, 0,
      56) (BinaryTree.node (240770264881, 1, 4118, 713, 754) (BinaryTree.node (226724548551, 0,
      777, 0, 217) (BinaryTree.node (222712247621, 1, 1498, 805,
      342) (BinaryTree.node (217302934078, 1, 630, 44, 773) (BinaryTree.node (215881206609, 1,
      2193, 392, 653) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node (222657837919, 0, 2546,
      0, 483) (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node (224921213433, 0, 4029, 0,
      261) (BinaryTree.node (224629894176, 1, 3280, 145,
      784) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node (231366125914, 1,
      250, 560, 403) (BinaryTree.node (230620571960, 0, 1844, 0,
      45) (BinaryTree.node (228977490262, 0, 2715, 0,
      578) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (237177352518, 1,
      827, 216, 707) (BinaryTree.node (231972286067, 0, 2083, 0,
      684) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)))) (BinaryTree.node (257009925077,
      1, 417, 613, 588) (BinaryTree.node (246748027577, 0, 2137, 0,
      62) (BinaryTree.node (245212933553, 1, 2483, 208, 662) (BinaryTree.node (241544404495, 1,
      667, 768,
      346) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (252366761670, 1,
      1070, 358, 507) (BinaryTree.node (248169574144, 0, 480, 0,
      773) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node (269566637987, 1,
      2917, 790, 32) (BinaryTree.node (263170637235, 0, 1692, 0, 2) (BinaryTree.node (261313468226,
      1, 1702, 733,
      270) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (273860207331, 0,
      2274, 0, 676) (BinaryTree.node (273245265182, 1, 2914, 372,
      57) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))))) (BinaryTree.node (315260602964,
      0, 2732, 0, 487) (BinaryTree.node (295459246840, 0, 1898, 0,
      250) (BinaryTree.node (291513942748, 0, 2445, 0, 597) (BinaryTree.node (282698182163, 0,
      1445, 0, 614) (BinaryTree.node (281679569067, 0, 3728, 0,
      112) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (294039385162, 0,
      3640, 0, 0) (BinaryTree.node (292153045041, 1, 1331, 192,
      293) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node (306256232232, 0,
      1860, 0, 543) (BinaryTree.node (298132038563, 1, 2102, 568,
      4) (BinaryTree.node (297075878967, 1, 413, 571,
      393) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (308776348733, 1,
      280, 680, 14) (BinaryTree.node (308181491773, 1, 2757, 3,
      499) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)))) (BinaryTree.node (328985355633,
      1, 1271, 722, 43) (BinaryTree.node (322765481657, 1, 776, 68,
      245) (BinaryTree.node (319618604926, 0, 1954, 0, 575) (BinaryTree.node (318385163342, 0,
      2402, 0,
      52) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (324708254379, 0,
      4063, 0, 32) (BinaryTree.node (324185981594, 0, 2264, 0,
      3) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node (330951461593, 1,
      1187, 309, 574) (BinaryTree.node (330317967722, 0, 1010, 0,
      794) (BinaryTree.node (329674567906, 0, 3616, 0,
      408) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (334453562283, 0,
      623, 0, 584) (BinaryTree.node (331958531919, 0, 1289, 0,
      465) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)))))) (BinaryTree.node (383073755003,
      1, 3589, 27, 785) (BinaryTree.node (353074804362, 1, 1903, 370,
      393) (BinaryTree.node (345702618311, 0, 3920, 0, 188) (BinaryTree.node (339422101921, 1,
      2534, 510, 263) (BinaryTree.node (338733351805, 0, 2735, 0,
      438) (BinaryTree.node (338247661817, 0, 2111, 0,
      96) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (343494498708, 0,
      1426, 0, 700) (BinaryTree.node (343051972940, 1, 2555, 345,
      640) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node (349198977051, 1,
      481, 27, 205) (BinaryTree.node (348868308721, 1, 3860, 724,
      698) (BinaryTree.node (346722109537, 0, 3539, 0,
      196) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (352692918830, 0,
      4036, 0, 756) (BinaryTree.node (351958896689, 0, 549, 0,
      240) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)))) (BinaryTree.node (368333289895,
      0, 1210, 0, 664) (BinaryTree.node (360696644782, 0, 2839, 0,
      541) (BinaryTree.node (357929946039, 0, 2720, 0, 412) (BinaryTree.node (354494366655, 1, 513,
      670, 763) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (366065429550,
      1, 3242, 399, 507) (BinaryTree.node (364270182403, 0, 679, 0,
      591) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node (374105474985, 1,
      866, 625, 82) (BinaryTree.node (370491110398, 1, 2087, 503,
      220) (BinaryTree.node (369789397346, 0, 394, 0,
      63) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (382942904057, 0,
      1701, 0, 288) (BinaryTree.node (374624644594, 1, 3215, 30,
      639) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))))) (BinaryTree.node (396549157181,
      0, 2676, 0, 672) (BinaryTree.node (390067349670, 1, 3605, 476,
      410) (BinaryTree.node (386988913892, 0, 1912, 0, 782) (BinaryTree.node (384219774933, 0,
      2412, 0, 323) (BinaryTree.node (384115820279, 1, 1625, 544,
      0) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (390042271237, 1,
      3484, 469, 585) (BinaryTree.node (387890663686, 1, 1164, 394,
      2) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node (395558897307, 0,
      1728, 0, 202) (BinaryTree.node (394585858050, 1, 2649, 194,
      509) (BinaryTree.node (393558776953, 1, 634, 746,
      426) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (396267417886, 0,
      4141, 0, 315) (BinaryTree.node (395715661942, 1, 1962, 354,
      618) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)))) (BinaryTree.node (419028805864,
      0, 27, 0, 0) (BinaryTree.node (411988855190, 0, 377, 0, 633) (BinaryTree.node (410530255928,
      0, 3593, 0, 582) (BinaryTree.node (405496237185, 0, 3707, 0,
      296) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (414928636620, 1,
      1594, 305, 695) (BinaryTree.node (412925683478, 0, 3290, 0,
      170) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node (425578199652, 0,
      4175, 0, 685) (BinaryTree.node (423092446104, 0, 3368, 0,
      194) (BinaryTree.node (420936064999, 1, 1742, 712,
      101) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (428030846962, 1,
      1493, 437, 213) (BinaryTree.node (427063901754, 0, 453, 0,
      113) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)))))))
  let chkBST : BinaryTree Nat → BinaryTree (Nat × Nat × Nat × Nat × Nat) → Bool := fun t =>
    @BinaryTree.rec Nat (fun _ => BinaryTree (Nat × Nat × Nat × Nat × Nat) → Bool)
      (fun tw => match tw with | BinaryTree.nil => true | _ => false)
      (fun pk _ _ ihl ihr tw => match tw with
        | BinaryTree.node (pk', c0, c1, w0, w1) lw rw =>
          let d1 := stepAdd (getGiant (c1 / 65)) (getBaby (c1 % 65)) w1
          let dc := stepAdd (getExt0 c0) d1 w0
          Nat.beq pk pk' && Nat.blt c0 2 && Nat.blt c1 4200 && Nat.testBit
            0x108020000000000400208040012a00080000080040000000000002000400000008000000000000211000000001000080008000000800000000200000000a002300020180008000020002000044000000065000000000810000010080000010040000000002004000000000000000000010800000404010000800000080000200000100600000000000000000080005000002000000000000000000080002420000a00040100400000000000000040000080300304000000080000020000000200000000000400020080002820124400040004000800040004000000000800000000000000000400000000000000000000000040000010000200001000000000000008005400a8000000000000000000000000000004000100000000008000800000000000004000000000000800002004404000200040000000049009280002000000040000000000800020048000042000002000881002000004000100004000000000284000200000000082000020500000000000080000100800004000000000000000c000010000000000000002040100404000000100000100000004000000400801000004000100080000010000002000000000cc0000040440000800000000000020080018000a0400000200000000000000022000000080000000091000000000000001000000040000000000400000000200200202081000402080040000000000802000000080000480100480200000000000020000018040201020000000000000000000000000058400000000000020000000008000420001000000000040010108080020000000010801000101000002400000000000080000000000010004000000004000808000000000010000000000000100200400000002020000000000000000000000000100000000000000000080000000000000000000600000004000000000000000000000200000008100040000500000400008000090410800000002100000100000000000020000000000000400000c00000000080000000020000000100400040000001000000000000000010004010000400000000000001001420000000210002080100018000000000000850010008a000000000400010040010004000000001000100000004000441000000028000041000000601008400000004000000000009000000000000004011000000000210002010028000400000600404001020002000800000010020000000000040000000c0000000080020001000008000000100000000100080000000400000000001000000000800000080000000000000000000000000002020000042000204100004800008000000000000080008000000020010021010000000000202101000020010010000000840102000000000800000000000000000020000000020000000000000010280400000000000000000000080200000a010002 (c0 * 4200 + c1) &&
            sieve45DivCanonical 809 d1 && sieve45DivCanonical 809 dc && Nat.beq (sieve45DivPack 809
              dc) pk && ihl lw && ihr rw
        | BinaryTree.nil => false) t
  have hbstW_ok : chkBST bst bstW = true := by decide +kernel
  have hbst_map : ∀ t tw, chkBST t tw = true → ∀ pk, sieve45BSTMem t pk = true →
      ∃ c0 c1 : ℕ, c0 < 2 ∧ c1 <
        4200 ∧ Nat.testBit
        0x108020000000000400208040012a00080000080040000000000002000400000008000000000000211000000001000080008000000800000000200000000a002300020180008000020002000044000000065000000000810000010080000010040000000002004000000000000000000010800000404010000800000080000200000100600000000000000000080005000002000000000000000000080002420000a00040100400000000000000040000080300304000000080000020000000200000000000400020080002820124400040004000800040004000000000800000000000000000400000000000000000000000040000010000200001000000000000008005400a8000000000000000000000000000004000100000000008000800000000000004000000000000800002004404000200040000000049009280002000000040000000000800020048000042000002000881002000004000100004000000000284000200000000082000020500000000000080000100800004000000000000000c000010000000000000002040100404000000100000100000004000000400801000004000100080000010000002000000000cc0000040440000800000000000020080018000a0400000200000000000000022000000080000000091000000000000001000000040000000000400000000200200202081000402080040000000000802000000080000480100480200000000000020000018040201020000000000000000000000000058400000000000020000000008000420001000000000040010108080020000000010801000101000002400000000000080000000000010004000000004000808000000000010000000000000100200400000002020000000000000000000000000100000000000000000080000000000000000000600000004000000000000000000000200000008100040000500000400008000090410800000002100000100000000000020000000000000400000c00000000080000000020000000100400040000001000000000000000010004010000400000000000001001420000000210002080100018000000000000850010008a000000000400010040010004000000001000100000004000441000000028000041000000601008400000004000000000009000000000000004011000000000210002010028000400000600404001020002000800000010020000000000040000000c0000000080020001000008000000100000000100080000000400000000001000000000800000080000000000000000000000000002020000042000204100004800008000000000000080008000000020010021010000000000202101000020010010000000840102000000000800000000000000000020000000020000000000000010280400000000000000000000080200000a010002 (c0 * 4200 + c1) = true ∧
        ∃ dc : Sieve45Div, valid dc ∧ toJ dc = (c0 : ℤ) • g0 +
          (c1 : ℤ) • g1 ∧ sieve45DivPack 809 dc = pk := by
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
          have hc1_lt : c1 < 4200 := Nat.blt_eq.mp hchk.1.1.1.1.1.1.2
          rcases hgetGiant (c1 / 65) (by omega) with ⟨hvg, hjg⟩
          rcases hgetBaby (c1 % 65) (Nat.mod_lt _ (by omega)) with ⟨hvb, hjb⟩
          rcases hstepAdd _ _ w1 hvg hvb (hComb.2.1 809 _ hchk.1.1.1.1.2) with ⟨hvd1, hjd1⟩
          rcases hgetExt0 c0 hc0_lt with ⟨hve0, hje0⟩
          rcases hstepAdd _ _ w0 hve0 hvd1 (hComb.2.1 809 _ hchk.1.1.1.2) with ⟨hvd, hjd⟩
          refine ⟨c0, c1, hc0_lt, hc1_lt, hchk.1.1.1.1.1.2, _, hvd, ?_,
              (Nat.eq_of_beq_eq_true hchk.1.1.2).trans hpkv.symm⟩
          have hcast : ((65 * (c1 / 65) : ℕ) : ℤ) + ((c1 % 65 : ℕ) : ℤ) = (c1 : ℤ) := by
            exact_mod_cast Nat.div_add_mod c1 65
          rw [hjd, hje0, hjd1, hjg, hjb, ← add_zsmul, hcast]
        | false =>
          rw [hbeq] at hmem; cases hblt : Nat.blt pk v with
          | true => rw [hblt] at hmem; exact ihl lw hchk.1.2 pk hmem
          | false => rw [hblt] at hmem; exact ihr rw hchk.2 pk hmem
  have hyt_0 : sieve45CheckM1Tree 809 79 162 true bst 405 ([(true,
      0x8a0000016e010a00f70000008301590144000000000081000000000000), (true,
      0x3f00080000008000a3015a00d50000000000000000010f0000000700ca), (true,
      0x4c01210000000000a1000000a60000000000fa00000000002a000000e70060), (true,
      0xc7000001420000001b01430032000000000017000000370029000000350000)]) = true := by
        decide +kernel
  have hytlen_0 : sieve45YTreeLen ([(true,
      0x8a0000016e010a00f70000008301590144000000000081000000000000), (true,
      0x3f00080000008000a3015a00d50000000000000000010f0000000700ca), (true,
      0x4c01210000000000a1000000a60000000000fa00000000002a000000e70060), (true,
      0xc7000001420000001b01430032000000000017000000370029000000350000)]) = 64 := by decide
  have hyt_1 : sieve45CheckM1Tree 809 79 162 true bst 469 ([(true,
      0xf30098000000000000000000fb01320000000000d5000000000034), (true,
      0x12400000000002200000000000000ca000000ff00be0000014200ec00000000), (true,
      0x71000001840000014500000062016b0000006c0000016f0155000001430000), (true,
      0x18e00f3005c00fd0000000000000088007800a2000000000000017e0000)]) = true := by decide +kernel
  have hytlen_1 : sieve45YTreeLen ([(true,
      0xf30098000000000000000000fb01320000000000d5000000000034), (true,
      0x12400000000002200000000000000ca000000ff00be0000014200ec00000000), (true,
      0x71000001840000014500000062016b0000006c0000016f0155000001430000), (true,
      0x18e00f3005c00fd0000000000000088007800a2000000000000017e0000)]) = 64 := by decide
  have hyt_2 : sieve45CheckM1Tree 809 79 162 true bst 533 ([(true,
      0x167006c0000014400000130006e0000001b00000000000001650112), (true,
      0x6300f4000000e90000006100160000000000000000017f000000000000), (true,
      0x13e0000018a0000009000000000000000e700330000004100000019), (true,
      0x6200000000000000710000000000840000000000b200c0)]) = true := by decide +kernel
  have hytlen_2 : sieve45YTreeLen ([(true,
      0x167006c0000014400000130006e0000001b00000000000001650112), (true,
      0x6300f4000000e90000006100160000000000000000017f000000000000), (true,
      0x13e0000018a0000009000000000000000e700330000004100000019), (true,
      0x6200000000000000710000000000840000000000b200c0)]) = 64 := by decide
  have hyt_3 : sieve45CheckM1Tree 809 79 162 true bst 597 ([(true,
      0x46007600000000000000ed01910000008b014e018f0000000f0000018f0000), (true,
      0x3200b300000000000000000000002b0014013e018f011000cc0000), (true,
      0xc20000000a000000bd000000000000000000890000012f015900cc0000), (true,
      0x14900000000014900ce005c000000000041000000fe0000000000ac000000b4)]) = true := by
        decide +kernel
  have hytlen_3 : sieve45YTreeLen ([(true,
      0x46007600000000000000ed01910000008b014e018f0000000f0000018f0000), (true,
      0x3200b300000000000000000000002b0014013e018f011000cc0000), (true,
      0xc20000000a000000bd000000000000000000890000012f015900cc0000), (true,
      0x14900000000014900ce005c000000000041000000fe0000000000ac000000b4)]) = 64 := by decide
  have hyt_4 : sieve45CheckM1Tree 809 79 162 true bst 661 ([(true,
      0x8a000000f701770046001a00db000000f50086011000000000000000010000), (true,
      0x8800000089000000000000000000cf0025000001140000000000a600000000), (true,
      0x470172016700000183006500000000004d018d00af0130000000cc), (true,
      0x141000000000101000000d101080000000000000094017d0187000000000194)]) = true := by
        decide +kernel
  have hytlen_4 : sieve45YTreeLen ([(true,
      0x8a000000f701770046001a00db000000f50086011000000000000000010000), (true,
      0x8800000089000000000000000000cf0025000001140000000000a600000000), (true,
      0x470172016700000183006500000000004d018d00af0130000000cc), (true,
      0x141000000000101000000d101080000000000000094017d0187000000000194)]) = 64 := by decide
  have hyt_5 : sieve45CheckM1Tree 809 79 162 true bst 725 ([(true,
      0x144000001040183000000000048015b01730000), (true,
      0xc007601160148006a00000105000000000023016f00000000017f013b), (true,
      0xd00000000000000db005d000000000000000000000000018e008b0011), (true,
      0xfb001e00c100000043000000000000009b0000002300a40000)]) = true := by decide +kernel
  have hytlen_5 : sieve45YTreeLen ([(true, 0x144000001040183000000000048015b01730000), (true,
      0xc007601160148006a00000105000000000023016f00000000017f013b), (true,
      0xd00000000000000db005d000000000000000000000000018e008b0011), (true,
      0xfb001e00c100000043000000000000009b0000002300a40000)]) = 64 := by decide
  have hyt_6 : sieve45CheckM1Tree 809 79 162 true bst 789 ([(true,
      0x16e0000000000f900000130015b000000000000000000f200000080), (false, 0), (false, 176), (false,
      5), (false, 5)]) = true := by decide +kernel
  have hytlen_6 : sieve45YTreeLen ([(true,
      0x16e0000000000f900000130015b000000000000000000f200000080), (false, 0), (false, 176), (false,
      5), (false, 5)]) = 20 := by decide
  have hx_res : ∃ d : Sieve45Div, valid d ∧ toJ d =
      (79 : ℕ) • j45Point x y hy hs ∧ sieve45BSTMem bst (sieve45DivPack 809 d) = true := by
    by_cases hxc_0 : x.val < 469
    · exact hComb.2.2.2.2.2.2.2.2.2 809 79 162 h2 valid toJ hM
        (by
            decide)
              (by
                  decide) true bst 405 ([(true,
                    0x8a0000016e010a00f70000008301590144000000000081000000000000), (true,
                    0x3f00080000008000a3015a00d50000000000000000010f0000000700ca), (true,
                    0x4c01210000000000a1000000a60000000000fa00000000002a000000e70060), (true,
                    0xc7000001420000001b01430032000000000017000000370029000000350000)]) hyt_0 x y W
                    hy hs (by omega) (by rw [hytlen_0]; omega) hW
    by_cases hxc_1 : x.val < 533
    · exact hComb.2.2.2.2.2.2.2.2.2 809 79 162 h2 valid toJ hM
        (by
            decide)
              (by
                  decide) true bst 469 ([(true,
                    0xf30098000000000000000000fb01320000000000d5000000000034), (true,
                    0x12400000000002200000000000000ca000000ff00be0000014200ec00000000), (true,
                    0x71000001840000014500000062016b0000006c0000016f0155000001430000), (true,
                    0x18e00f3005c00fd0000000000000088007800a2000000000000017e0000)]) hyt_1 x y W hy
                    hs (by omega) (by rw [hytlen_1]; omega) hW
    by_cases hxc_2 : x.val < 597
    · exact hComb.2.2.2.2.2.2.2.2.2 809 79 162 h2 valid toJ hM
        (by
            decide)
              (by
                  decide) true bst 533 ([(true,
                    0x167006c0000014400000130006e0000001b00000000000001650112), (true,
                    0x6300f4000000e90000006100160000000000000000017f000000000000), (true,
                    0x13e0000018a0000009000000000000000e700330000004100000019), (true,
                    0x6200000000000000710000000000840000000000b200c0)]) hyt_2 x y W hy hs (by omega)
                    (by rw [hytlen_2]; omega) hW
    by_cases hxc_3 : x.val < 661
    · exact hComb.2.2.2.2.2.2.2.2.2 809 79 162 h2 valid toJ hM
        (by
            decide)
              (by
                  decide) true bst 597 ([(true,
                    0x46007600000000000000ed01910000008b014e018f0000000f0000018f0000), (true,
                    0x3200b300000000000000000000002b0014013e018f011000cc0000), (true,
                    0xc20000000a000000bd000000000000000000890000012f015900cc0000), (true,
                    0x14900000000014900ce005c000000000041000000fe0000000000ac000000b4)]) hyt_3 x y W
                    hy hs (by omega) (by rw [hytlen_3]; omega) hW
    by_cases hxc_4 : x.val < 725
    · exact hComb.2.2.2.2.2.2.2.2.2 809 79 162 h2 valid toJ hM
        (by
            decide)
              (by
                  decide) true bst 661 ([(true,
                    0x8a000000f701770046001a00db000000f50086011000000000000000010000), (true,
                    0x8800000089000000000000000000cf0025000001140000000000a600000000), (true,
                    0x470172016700000183006500000000004d018d00af0130000000cc), (true,
                    0x141000000000101000000d101080000000000000094017d0187000000000194)]) hyt_4 x y W
                    hy hs (by omega) (by rw [hytlen_4]; omega) hW
    by_cases hxc_5 : x.val < 789
    · exact hComb.2.2.2.2.2.2.2.2.2 809 79 162 h2 valid toJ hM
        (by
            decide)
              (by
                  decide) true bst 725 ([(true, 0x144000001040183000000000048015b01730000), (true,
                    0xc007601160148006a00000105000000000023016f00000000017f013b), (true,
                    0xd00000000000000db005d000000000000000000000000018e008b0011), (true,
                    0xfb001e00c100000043000000000000009b0000002300a40000)]) hyt_5 x y W hy hs
                      (by omega) (by rw [hytlen_5]; omega) hW
    exact hComb.2.2.2.2.2.2.2.2.2 809 79 162 h2 valid toJ hM
        (by
            decide)
              (by
                  decide) true bst 789 ([(true,
                    0x16e0000000000f900000130015b000000000000000000f200000080), (false, 0), (false,
                    176), (false, 5), (false, 5)]) hyt_6 x y W hy hs
                      (by omega) (by rw [hytlen_6]; omega) hW
  rcases hx_res with ⟨d, hvd, hjd, hmem⟩
  rcases hbst_map bst bstW hbstW_ok (sieve45DivPack 809 d) hmem with ⟨c0, c1, hc0, hc1, hbit, dc,
      hvdc, hjdc, hpk⟩
  have hd_eq : dc = d :=
      hComb.2.2.2.2.2.2.2.2.1 809 dc d (hM.2.2.2.2.2.2.1 dc hvdc) (hM.2.2.2.2.2.2.1 d hvd) hpk
  have hj_eq : (a0 : ℤ) • g0 + (a1 : ℤ) • g1 = (c0 : ℤ) • g0 + (c1 : ℤ) • g1 := by
    rw [← hphi_m, ← hjd, ← hd_eq, hjdc]
  rcases hinj a0 a1 c0 c1 ha0_lt ha1_lt hc0 hc1 hj_eq with ⟨heq0, heq1⟩
  have hcode : ((((m 1 + m 2) % (2 : ℤ)) * (4200 : ℤ) + (((1844 : ℤ) * m 0 + (1493 : ℤ) * m 1 +
      (2540 : ℤ) * m 2 + m 3) % (4200 : ℤ))).toNat) = c0 * 4200 + c1 := by
    have hnn0 := Int.emod_nonneg (m 1 + m 2) (by omega : (2 : ℤ) ≠ 0)
    have hnn1 := Int.emod_nonneg ((1844 : ℤ) * m 0 + (1493 : ℤ) * m 1 + (2540 : ℤ) * m 2 + m 3)
        (by omega : (4200 : ℤ) ≠ 0)
    have h0 : (m 1 + m 2) % (2 : ℤ) = (c0 : ℤ) := by
      rw [← heq0]; exact (Int.toNat_of_nonneg hnn0).symm
    have h1 : ((1844 : ℤ) * m 0 + (1493 : ℤ) * m 1 + (2540 : ℤ) * m 2 + m 3) % (4200 : ℤ) =
        (c1 : ℤ) := by rw [← heq1]; exact (Int.toNat_of_nonneg hnn1).symm
    rw [h0, h1]; exact_mod_cast (rfl : ((c0 * 4200 + c1 : ℕ) : ℤ).toNat = c0 * 4200 + c1)
  rw [hcode]; exact hbit

end SingmastersConjecture
