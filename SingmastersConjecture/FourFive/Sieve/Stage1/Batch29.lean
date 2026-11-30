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
# Mordell–Weil Sieve Stage 1 Batch29 (Pillar 6)

Proves `sieve45_stage1_batch_29` (ported from the LEMMA proof graph).
-/

@[expose] public section

namespace SingmastersConjecture

set_option linter.style.longLine false in
set_option maxHeartbeats 4000000 in
-- Ported certificate proof from LEMMA graph requires >200k heartbeats
/-- Stage 1 bootstrap certificate (`Batch29`). -/
theorem sieve45_stage1_batch_29 (hArith : Sieve45AllArithSound) (hComb : Sieve45CombSound)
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
    (hlo : 0 ≤ x.val) (hhi : x.val < 405) :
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
      BinaryTree.node 231862671710 (BinaryTree.node 100528319573 (BinaryTree.node 56146176555
      (BinaryTree.node 32327862757 (BinaryTree.node 8300953177 (BinaryTree.node 3740616484
      (BinaryTree.node 364 (BinaryTree.node 131 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node
      862679469 (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node 4949706612 (BinaryTree.node
      4290155288 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node 6898612962 (BinaryTree.nil)
      (BinaryTree.nil)))) (BinaryTree.node 20538744438 (BinaryTree.node 8908735677 (BinaryTree.node
      8604791287 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node 9381469299 (BinaryTree.nil)
      (BinaryTree.nil))) (BinaryTree.node 30654572151 (BinaryTree.node 23107833650 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.nil)))) (BinaryTree.node 35816941147 (BinaryTree.node
      34427874678 (BinaryTree.node 33257017072 (BinaryTree.node 33082376797 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.node 33768041600 (BinaryTree.nil) (BinaryTree.nil)))
      (BinaryTree.node 35324393682 (BinaryTree.node 35188832657 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.nil))) (BinaryTree.node 48877581689 (BinaryTree.node 43018733875 (BinaryTree.node
      40064722620 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node 45802679197 (BinaryTree.nil)
      (BinaryTree.nil))) (BinaryTree.node 51946379464 (BinaryTree.node 49474416617 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.nil))))) (BinaryTree.node 84383290129 (BinaryTree.node
      72364002059 (BinaryTree.node 65535427628 (BinaryTree.node 62811658200 (BinaryTree.node
      61235047016 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node 62905368876 (BinaryTree.nil)
      (BinaryTree.nil))) (BinaryTree.node 68180288718 (BinaryTree.node 66346742872 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.node 71198365966 (BinaryTree.nil) (BinaryTree.nil))))
      (BinaryTree.node 80047137058 (BinaryTree.node 76894070170 (BinaryTree.node 75547456727
      (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node 79119743267 (BinaryTree.nil)
      (BinaryTree.nil))) (BinaryTree.node 83476654426 (BinaryTree.node 80460019445 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.nil)))) (BinaryTree.node 91941189316 (BinaryTree.node
      89413782298 (BinaryTree.node 87219062154 (BinaryTree.node 87038344925 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.node 88101034942 (BinaryTree.nil) (BinaryTree.nil)))
      (BinaryTree.node 90994810520 (BinaryTree.node 90489645233 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.nil))) (BinaryTree.node 96656374458 (BinaryTree.node 95816269464 (BinaryTree.node
      92966497727 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node 96014372044 (BinaryTree.nil)
      (BinaryTree.nil))) (BinaryTree.node 97380610747 (BinaryTree.node 97202352717 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.nil)))))) (BinaryTree.node 162525116566 (BinaryTree.node
      128112351721 (BinaryTree.node 111902808101 (BinaryTree.node 106052396862 (BinaryTree.node
      103941893969 (BinaryTree.node 102584517941 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node
      104288363011 (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node 107391721725
      (BinaryTree.node 106490434198 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node 108886724183
      (BinaryTree.nil) (BinaryTree.nil)))) (BinaryTree.node 116513467375 (BinaryTree.node
      112747779173 (BinaryTree.node 112064460271 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node
      115960490857 (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node 126081760798
      (BinaryTree.node 119020944146 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))))
      (BinaryTree.node 146510980610 (BinaryTree.node 143801093263 (BinaryTree.node 132446374422
      (BinaryTree.node 128489260338 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node 139507953338
      (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node 146292488332 (BinaryTree.node
      143812985078 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node
      152789283830 (BinaryTree.node 150040734112 (BinaryTree.node 148655059045 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.node 150594962232 (BinaryTree.nil) (BinaryTree.nil)))
      (BinaryTree.node 161082846586 (BinaryTree.node 158351468765 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.nil))))) (BinaryTree.node 198802696688 (BinaryTree.node 182273165792
      (BinaryTree.node 176083144763 (BinaryTree.node 172755337718 (BinaryTree.node 168128607571
      (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node 174246225356 (BinaryTree.nil)
      (BinaryTree.nil))) (BinaryTree.node 181063073808 (BinaryTree.node 180706981626
      (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node 196558539573
      (BinaryTree.node 185268404201 (BinaryTree.node 183661675958 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.node 192484318649 (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node
      197283498283 (BinaryTree.node 196567777505 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.nil)))) (BinaryTree.node 224587751000 (BinaryTree.node 205466299478
      (BinaryTree.node 201756244489 (BinaryTree.node 199249102629 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.node 205055599536 (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node
      224349035125 (BinaryTree.node 206239123249 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.nil))) (BinaryTree.node 229627492725 (BinaryTree.node 226149029327
      (BinaryTree.node 224629894176 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node 228144776188
      (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node 231099435632 (BinaryTree.node
      230073798868 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))))))) (BinaryTree.node
      331674097853 (BinaryTree.node 282365528666 (BinaryTree.node 254630890738 (BinaryTree.node
      246927294973 (BinaryTree.node 236392139977 (BinaryTree.node 232318072451 (BinaryTree.node
      232308984915 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node 234035793086 (BinaryTree.nil)
      (BinaryTree.nil))) (BinaryTree.node 245215614008 (BinaryTree.node 242873338499
      (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node 246603412244 (BinaryTree.nil)
      (BinaryTree.nil)))) (BinaryTree.node 248169574144 (BinaryTree.node 247166397404
      (BinaryTree.node 247101054259 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node 247474105347
      (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node 252793553811 (BinaryTree.node
      249343992385 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)))) (BinaryTree.node
      270086934899 (BinaryTree.node 266351982406 (BinaryTree.node 260748140767 (BinaryTree.node
      256121818536 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node 261689215487 (BinaryTree.nil)
      (BinaryTree.nil))) (BinaryTree.node 267793355712 (BinaryTree.node 267074214755
      (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node 278281587408
      (BinaryTree.node 276086959420 (BinaryTree.node 271055961967 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.node 276555617282 (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node
      279049684537 (BinaryTree.node 278836050102 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.nil))))) (BinaryTree.node 314893853864 (BinaryTree.node 294328801598
      (BinaryTree.node 289368394794 (BinaryTree.node 285064383460 (BinaryTree.node 282584229696
      (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node 286316181357 (BinaryTree.nil)
      (BinaryTree.nil))) (BinaryTree.node 291460121526 (BinaryTree.node 289375014999
      (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node 312362979739
      (BinaryTree.node 297302709723 (BinaryTree.node 295121146701 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.node 302795557684 (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node
      313719904597 (BinaryTree.node 312916076111 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.nil)))) (BinaryTree.node 322092967536 (BinaryTree.node 316973957755
      (BinaryTree.node 316129058885 (BinaryTree.node 316070226863 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.node 316812296311 (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node
      321989579128 (BinaryTree.node 321485546445 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.nil))) (BinaryTree.node 324935257391 (BinaryTree.node 322824357834
      (BinaryTree.node 322386699592 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node 324295429670
      (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node 328347919825 (BinaryTree.node
      326292668551 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)))))) (BinaryTree.node
      375108397116 (BinaryTree.node 345399950626 (BinaryTree.node 337882060226 (BinaryTree.node
      335318077719 (BinaryTree.node 332861883210 (BinaryTree.node 332620816779 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.node 334857003370 (BinaryTree.nil) (BinaryTree.nil)))
      (BinaryTree.node 335909844927 (BinaryTree.node 335359212494 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.node 336935679970 (BinaryTree.nil) (BinaryTree.nil)))) (BinaryTree.node
      340775205650 (BinaryTree.node 339463484196 (BinaryTree.node 338387413603 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.node 339730113446 (BinaryTree.nil) (BinaryTree.nil)))
      (BinaryTree.node 345088981507 (BinaryTree.node 344493673959 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.nil)))) (BinaryTree.node 355545186976 (BinaryTree.node 348829394138
      (BinaryTree.node 348416321503 (BinaryTree.node 347939981141 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.node 348420468643 (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node
      353328827557 (BinaryTree.node 351982906166 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.nil))) (BinaryTree.node 371325773853 (BinaryTree.node 357801845701
      (BinaryTree.node 357679098248 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node 362529501498
      (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node 372730416913 (BinaryTree.node
      371503014786 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))))) (BinaryTree.node
      400818547839 (BinaryTree.node 393060159149 (BinaryTree.node 385570423947 (BinaryTree.node
      383073755003 (BinaryTree.node 379999154019 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node
      384577216898 (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node 390431022754
      (BinaryTree.node 388811468280 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)))
      (BinaryTree.node 395794438035 (BinaryTree.node 393687345217 (BinaryTree.node 393551951108
      (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node 395108310662 (BinaryTree.nil)
      (BinaryTree.nil))) (BinaryTree.node 396827912418 (BinaryTree.node 396549157181
      (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)))) (BinaryTree.node 416661235345
      (BinaryTree.node 409174399009 (BinaryTree.node 407125483968 (BinaryTree.node 405354429258
      (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node 407845340668 (BinaryTree.nil)
      (BinaryTree.nil))) (BinaryTree.node 416512552214 (BinaryTree.node 414900638861
      (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node 424405189760
      (BinaryTree.node 423641094765 (BinaryTree.node 419968617347 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.node 423927499420 (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node
      428013631005 (BinaryTree.node 426600611365 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.nil)))))))
  let bstW : BinaryTree (Nat × Nat × Nat × Nat × Nat) := BinaryTree.node (231862671710, 1, 506,
      357, 783) (BinaryTree.node (100528319573, 1, 1444, 44, 337) (BinaryTree.node (56146176555, 1,
      2767, 428, 803) (BinaryTree.node (32327862757, 0, 1524, 0, 65) (BinaryTree.node (8300953177,
      1, 978, 655, 50) (BinaryTree.node (3740616484, 0, 4064, 0, 270) (BinaryTree.node (364, 1,
      2100, 0, 0) (BinaryTree.node (131, 0, 2100, 0,
      0) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node (862679469, 0, 2832, 0,
      450) (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node (4949706612, 0, 1056, 0,
      475) (BinaryTree.node (4290155288, 0, 1995, 0,
      93) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node (6898612962, 1, 3919, 719,
      192) (BinaryTree.nil) (BinaryTree.nil)))) (BinaryTree.node (20538744438, 0, 1538, 0,
      528) (BinaryTree.node (8908735677, 0, 1331, 0, 293) (BinaryTree.node (8604791287, 0, 1161, 0,
      84) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node (9381469299, 0, 702, 0,
      278) (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node (30654572151, 1, 1392, 169,
      340) (BinaryTree.node (23107833650, 0, 261, 0,
      311) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)))) (BinaryTree.node (35816941147, 0,
      3474, 0, 767) (BinaryTree.node (34427874678, 1, 816, 3, 160) (BinaryTree.node (33257017072,
      1, 3414, 623, 610) (BinaryTree.node (33082376797, 1, 2935, 225,
      739) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node (33768041600, 0, 3861, 0,
      167) (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node (35324393682, 1, 95, 765,
      658) (BinaryTree.node (35188832657, 1, 4171, 191,
      465) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node (48877581689, 0,
      485, 0, 20) (BinaryTree.node (43018733875, 0, 2132, 0, 456) (BinaryTree.node (40064722620, 0,
      2386, 0, 537) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node (45802679197, 1, 611, 782,
      452) (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node (51946379464, 0, 1443, 0,
      176) (BinaryTree.node (49474416617, 1, 1238, 451,
      577) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))))) (BinaryTree.node (84383290129,
      1, 169, 133, 98) (BinaryTree.node (72364002059, 1, 794, 407,
      723) (BinaryTree.node (65535427628, 1, 1648, 579, 346) (BinaryTree.node (62811658200, 1, 958,
      410, 431) (BinaryTree.node (61235047016, 0, 1794, 0,
      703) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node (62905368876, 0, 1528, 0,
      528) (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node (68180288718, 0, 1361, 0,
      189) (BinaryTree.node (66346742872, 1, 3653, 533,
      740) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node (71198365966, 1, 2745, 44,
      328) (BinaryTree.nil) (BinaryTree.nil)))) (BinaryTree.node (80047137058, 0, 4151, 0,
      6) (BinaryTree.node (76894070170, 1, 131, 364, 435) (BinaryTree.node (75547456727, 1, 2891,
      255, 594) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node (79119743267, 1, 3140, 421,
      558) (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node (83476654426, 1, 3362, 530,
      313) (BinaryTree.node (80460019445, 1, 2874, 95,
      264) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)))) (BinaryTree.node (91941189316, 1,
      3685, 417, 345) (BinaryTree.node (89413782298, 1, 3232, 765,
      672) (BinaryTree.node (87219062154, 1, 3275, 587, 360) (BinaryTree.node (87038344925, 1, 137,
      499, 304) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node (88101034942, 1, 950, 131,
      276) (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node (90994810520, 0, 155, 0,
      431) (BinaryTree.node (90489645233, 0, 2798, 0,
      444) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node (96656374458, 1,
      1469, 244, 444) (BinaryTree.node (95816269464, 0, 1734, 0,
      508) (BinaryTree.node (92966497727, 1, 39, 41,
      0) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node (96014372044, 0, 3801, 0,
      484) (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node (97380610747, 1, 3673, 5,
      130) (BinaryTree.node (97202352717, 1, 531, 64,
      566) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)))))) (BinaryTree.node (162525116566,
      1, 3491, 230, 772) (BinaryTree.node (128112351721, 0, 2726, 0,
      134) (BinaryTree.node (111902808101, 0, 2174, 0, 778) (BinaryTree.node (106052396862, 1,
      1071, 710, 700) (BinaryTree.node (103941893969, 0, 2818, 0,
      801) (BinaryTree.node (102584517941, 1, 3668, 601,
      303) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node (104288363011, 0, 749, 0,
      269) (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node (107391721725, 0, 1, 0,
      0) (BinaryTree.node (106490434198, 1, 4099, 585,
      303) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node (108886724183, 1, 1830, 808,
      375) (BinaryTree.nil) (BinaryTree.nil)))) (BinaryTree.node (116513467375, 1, 2681, 112,
      764) (BinaryTree.node (112747779173, 1, 2790, 735, 773) (BinaryTree.node (112064460271, 1,
      3643, 579, 280) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node (115960490857, 0, 1678,
      0, 84) (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node (126081760798, 1, 2557, 270,
      143) (BinaryTree.node (119020944146, 0, 1144, 0,
      150) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)))) (BinaryTree.node (146510980610,
      0, 2188, 0, 323) (BinaryTree.node (143801093263, 1, 3803, 452,
      376) (BinaryTree.node (132446374422, 1, 1245, 87, 779) (BinaryTree.node (128489260338, 1,
      3820, 233, 199) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node (139507953338, 1, 2115,
      731, 457) (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node (146292488332, 1, 4090, 323,
      413) (BinaryTree.node (143812985078, 0, 2989, 0,
      547) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node (152789283830, 0,
      146, 0, 767) (BinaryTree.node (150040734112, 1, 344, 508, 75) (BinaryTree.node (148655059045,
      1, 2602, 197, 357) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node (150594962232, 0,
      1242, 0, 339) (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node (161082846586, 0, 2601, 0,
      174) (BinaryTree.node (158351468765, 0, 1456, 0,
      706) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))))) (BinaryTree.node (198802696688,
      1, 1660, 142, 667) (BinaryTree.node (182273165792, 1, 4076, 261,
      644) (BinaryTree.node (176083144763, 1, 2466, 93, 425) (BinaryTree.node (172755337718, 0,
      785, 0, 551) (BinaryTree.node (168128607571, 1, 3534, 315,
      583) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node (174246225356, 0, 2024, 0,
      508) (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node (181063073808, 1, 1374, 609,
      251) (BinaryTree.node (180706981626, 0, 3720, 0,
      418) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node (196558539573, 1,
      2549, 651, 18) (BinaryTree.node (185268404201, 1, 2909, 751,
      681) (BinaryTree.node (183661675958, 0, 544, 0,
      17) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node (192484318649, 1, 4055, 519,
      740) (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node (197283498283, 1, 1333, 91,
      32) (BinaryTree.node (196567777505, 1, 2537, 605,
      169) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)))) (BinaryTree.node (224587751000,
      1, 2172, 578, 199) (BinaryTree.node (205466299478, 0, 4178, 0,
      160) (BinaryTree.node (201756244489, 0, 3693, 0, 301) (BinaryTree.node (199249102629, 0,
      2031, 0, 728) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node (205055599536, 1, 3451,
      491, 514) (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node (224349035125, 1, 1522, 457,
      597) (BinaryTree.node (206239123249, 1, 1236, 741,
      477) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node (229627492725, 0,
      2169, 0, 759) (BinaryTree.node (226149029327, 1, 1048, 551,
      261) (BinaryTree.node (224629894176, 1, 3280, 145,
      784) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node (228144776188, 0, 1345, 0,
      550) (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node (231099435632, 0, 2796, 0,
      54) (BinaryTree.node (230073798868, 1, 2540, 667,
      237) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))))))) (BinaryTree.node (331674097853,
      1, 3669, 745, 587) (BinaryTree.node (282365528666, 0, 2012, 0,
      723) (BinaryTree.node (254630890738, 0, 2176, 0, 325) (BinaryTree.node (246927294973, 1,
      1944, 653, 569) (BinaryTree.node (236392139977, 1, 145, 290,
      286) (BinaryTree.node (232318072451, 1, 1651, 158, 61) (BinaryTree.node (232308984915, 1,
      1663, 204, 616) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node (234035793086, 1, 4176,
      201, 619) (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node (245215614008, 0, 3656, 0,
      298) (BinaryTree.node (242873338499, 0, 3438, 0,
      549) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node (246603412244, 1, 124, 548,
      70) (BinaryTree.nil) (BinaryTree.nil)))) (BinaryTree.node (248169574144, 0, 480, 0,
      773) (BinaryTree.node (247166397404, 0, 1993, 0, 465) (BinaryTree.node (247101054259, 1,
      2338, 359, 110) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node (247474105347, 1, 2744,
      194, 538) (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node (252793553811, 1, 1734, 716,
      508) (BinaryTree.node (249343992385, 1, 1779, 570,
      227) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)))) (BinaryTree.node (270086934899,
      0, 157, 0, 686) (BinaryTree.node (266351982406, 1, 709, 579,
      625) (BinaryTree.node (260748140767, 1, 666, 494, 327) (BinaryTree.node (256121818536, 0,
      3415, 0, 762) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node (261689215487, 0, 3914, 0,
      631) (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node (267793355712, 0, 1599, 0,
      58) (BinaryTree.node (267074214755, 0, 3624, 0,
      222) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node (278281587408, 0,
      2958, 0, 4) (BinaryTree.node (276086959420, 0, 4054, 0, 654) (BinaryTree.node (271055961967,
      1, 3165, 3, 732) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node (276555617282, 1, 2530,
      138, 590) (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node (279049684537, 0, 384, 0,
      595) (BinaryTree.node (278836050102, 1, 3856, 301,
      99) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))))) (BinaryTree.node (314893853864,
      1, 896, 213, 175) (BinaryTree.node (294328801598, 1, 1757, 688,
      461) (BinaryTree.node (289368394794, 1, 2085, 78, 458) (BinaryTree.node (285064383460, 0,
      1211, 0, 141) (BinaryTree.node (282584229696, 1, 110, 486,
      777) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node (286316181357, 1, 2854, 122,
      630) (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node (291460121526, 1, 1451, 112,
      737) (BinaryTree.node (289375014999, 0, 1123, 0,
      481) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node (312362979739, 1,
      1519, 697, 725) (BinaryTree.node (297302709723, 0, 428, 0,
      694) (BinaryTree.node (295121146701, 1, 671, 4,
      241) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node (302795557684, 1, 1643, 539,
      796) (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node (313719904597, 1, 3055, 153,
      0) (BinaryTree.node (312916076111, 0, 2522, 0,
      410) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)))) (BinaryTree.node (322092967536,
      0, 536, 0, 738) (BinaryTree.node (316973957755, 0, 2026, 0,
      716) (BinaryTree.node (316129058885, 1, 1410, 74, 406) (BinaryTree.node (316070226863, 0, 16,
      0, 0) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node (316812296311, 1, 557, 230,
      621) (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node (321989579128, 0, 733, 0,
      743) (BinaryTree.node (321485546445, 0, 4199, 0,
      751) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node (324935257391, 0,
      1382, 0, 798) (BinaryTree.node (322824357834, 1, 3129, 99,
      800) (BinaryTree.node (322386699592, 1, 101, 224,
      512) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node (324295429670, 1, 2083, 113,
      684) (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node (328347919825, 1, 2756, 765,
      613) (BinaryTree.node (326292668551, 1, 532, 208,
      808) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)))))) (BinaryTree.node (375108397116,
      0, 964, 0, 341) (BinaryTree.node (345399950626, 1, 838, 279,
      328) (BinaryTree.node (337882060226, 0, 4045, 0, 734) (BinaryTree.node (335318077719, 1,
      3721, 723, 142) (BinaryTree.node (332861883210, 0, 399, 0,
      423) (BinaryTree.node (332620816779, 0, 4154, 0,
      33) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node (334857003370, 0, 3488, 0,
      793) (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node (335909844927, 1, 4161, 768,
      261) (BinaryTree.node (335359212494, 1, 383, 459,
      48) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node (336935679970, 1, 515, 392,
      598) (BinaryTree.nil) (BinaryTree.nil)))) (BinaryTree.node (340775205650, 1, 3250, 678,
      0) (BinaryTree.node (339463484196, 1, 968, 44, 591) (BinaryTree.node (338387413603, 0, 1402,
      0, 632) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node (339730113446, 0, 2084, 0,
      59) (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node (345088981507, 1, 736, 321,
      130) (BinaryTree.node (344493673959, 1, 4031, 676,
      102) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)))) (BinaryTree.node (355545186976,
      0, 2483, 0, 662) (BinaryTree.node (348829394138, 0, 49, 0, 0) (BinaryTree.node (348416321503,
      1, 1326, 714, 206) (BinaryTree.node (347939981141, 0, 2681, 0,
      764) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node (348420468643, 1, 157, 784,
      686) (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node (353328827557, 1, 1309, 554,
      700) (BinaryTree.node (351982906166, 1, 4069, 445,
      492) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node (371325773853, 1,
      4071, 352, 488) (BinaryTree.node (357801845701, 0, 720, 0,
      178) (BinaryTree.node (357679098248, 1, 1455, 765,
      208) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node (362529501498, 1, 547, 276,
      265) (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node (372730416913, 1, 1433, 381,
      133) (BinaryTree.node (371503014786, 0, 3071, 0,
      503) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))))) (BinaryTree.node (400818547839,
      1, 347, 114, 250) (BinaryTree.node (393060159149, 0, 726, 0,
      14) (BinaryTree.node (385570423947, 0, 1300, 0, 0) (BinaryTree.node (383073755003, 1, 3589,
      27, 785) (BinaryTree.node (379999154019, 0, 3715, 0,
      177) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node (384577216898, 0, 3742, 0,
      305) (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node (390431022754, 1, 3965, 672,
      0) (BinaryTree.node (388811468280, 0, 1814, 0,
      149) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node (395794438035, 1,
      1265, 584, 502) (BinaryTree.node (393687345217, 1, 29, 618,
      0) (BinaryTree.node (393551951108, 1, 4105, 44,
      332) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node (395108310662, 0, 339, 0,
      96) (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node (396827912418, 0, 1043, 0,
      653) (BinaryTree.node (396549157181, 0, 2676, 0,
      672) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)))) (BinaryTree.node (416661235345,
      0, 3249, 0, 588) (BinaryTree.node (409174399009, 0, 440, 0,
      203) (BinaryTree.node (407125483968, 0, 3590, 0, 294) (BinaryTree.node (405354429258, 0,
      1999, 0, 1) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node (407845340668, 1, 3644, 406,
      601) (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node (416512552214, 1, 2450, 619,
      633) (BinaryTree.node (414900638861, 1, 3528, 34,
      792) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node (424405189760, 1,
      2864, 372, 0) (BinaryTree.node (423641094765, 0, 754, 0, 212) (BinaryTree.node (419968617347,
      0, 2869, 0, 150) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node (423927499420, 0, 3144,
      0, 443) (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node (428013631005, 0, 1368, 0,
      571) (BinaryTree.node (426600611365, 0, 1683, 0,
      625) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)))))))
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
  have hyt_0 : sieve45CheckM1Tree 809 79 162 true bst 0 ([(true,
      0x12000000bb00dc00000166000000000113000000b300000019000500050005), (true,
      0x13f000000b30000017d0000000000000000002c00000000000000d800030000), (true,
      0xbc00000000010a0000016c00cf01410000000000fb0000011f000000000000), (true,
      0x1540000009e01900182002900e801060000000000000000000000000000)]) = true := by decide +kernel
  have hytlen_0 : sieve45YTreeLen ([(true,
      0x12000000bb00dc00000166000000000113000000b300000019000500050005), (true,
      0x13f000000b30000017d0000000000000000002c00000000000000d800030000), (true,
      0xbc00000000010a0000016c00cf01410000000000fb0000011f000000000000), (true,
      0x1540000009e01900182002900e801060000000000000000000000000000)]) = 64 := by decide
  have hyt_1 : sieve45CheckM1Tree 809 79 162 true bst 64 ([(true,
      0x12800b100b5007a0000000000ae000000000075000b0000), (true,
      0x1430050000000920000004b008200000065008e00bb00170000), (true,
      0x301930000000000000000005200d1000001840000), (true,
      0x1b000000680000000000650038004a018b000000f00000001e00dc00d9000e)]) = true := by
        decide +kernel
  have hytlen_1 : sieve45YTreeLen ([(true, 0x12800b100b5007a0000000000ae000000000075000b0000),
      (true, 0x1430050000000920000004b008200000065008e00bb00170000), (true,
      0x301930000000000000000005200d1000001840000), (true,
      0x1b000000680000000000650038004a018b000000f00000001e00dc00d9000e)]) = 64 := by decide
  have hyt_2 : sieve45CheckM1Tree 809 79 162 true bst 128 ([(true,
      0x14a000000850045016c00000002005b0000000000c2007800f700000011015c), (true,
      0x7d0000018c00ac009b003d00ef002000000092002000000007009b000000e2), (true,
      0x18b006e0078014f00570000000000cb0000008a0043005a000000000095008c), (true,
      0xc00000000000f60000000000f7000000c5017d000000e70000009900e10000)]) = true := by
        decide +kernel
  have hytlen_2 : sieve45YTreeLen ([(true,
      0x14a000000850045016c00000002005b0000000000c2007800f700000011015c), (true,
      0x7d0000018c00ac009b003d00ef002000000092002000000007009b000000e2), (true,
      0x18b006e0078014f00570000000000cb0000008a0043005a000000000095008c), (true,
      0xc00000000000f60000000000f7000000c5017d000000e70000009900e10000)]) = 64 := by decide
  have hyt_3 : sieve45CheckM1Tree 809 79 162 true bst 192 ([(true,
      0x158000000000000000000900000000000000106000201550000014a01580040), (true,
      0xf00000000000000000115009b016f00f700000158000000710000), (true,
      0xed00670000017f00400175014300140000000000000000), (true,
      0xab000000350000013c003e0122009100df00cd003a00b00047018c00000000)]) = true := by
        decide +kernel
  have hytlen_3 : sieve45YTreeLen ([(true,
      0x158000000000000000000900000000000000106000201550000014a01580040), (true,
      0xf00000000000000000115009b016f00f700000158000000710000), (true,
      0xed00670000017f00400175014300140000000000000000), (true,
      0xab000000350000013c003e0122009100df00cd003a00b00047018c00000000)]) = 64 := by decide
  have hyt_4 : sieve45CheckM1Tree 809 79 162 true bst 256 ([(true,
      0x1140000000000dc018a0128006700a001930079006000000000000000000000), (true,
      0xf0008c002300000000003d00000000013101340000000000000000), (true,
      0x7500a000370000000000a7010700000187010a000f0015006d00bc00000000), (true,
      0x179009a007e00030000005d0074000000d100000000000000dd00000000)]) = true := by decide +kernel
  have hytlen_4 : sieve45YTreeLen ([(true,
      0x1140000000000dc018a0128006700a001930079006000000000000000000000), (true,
      0xf0008c002300000000003d00000000013101340000000000000000), (true,
      0x7500a000370000000000a7010700000187010a000f0015006d00bc00000000), (true,
      0x179009a007e00030000005d0074000000d100000000000000dd00000000)]) = 64 := by decide
  have hyt_5 : sieve45CheckM1Tree 809 79 162 true bst 320 ([(true,
      0x65000000000143000000000000002d000000d0009b00000000015200000000), (true,
      0x48009200ab00c50000011400e600000000010e00000000000900000135), (true,
      0x3b00000000003700000051000000b2000000e5005e01880000000001480000), (true,
      0x43015700000000009c018100000065016a005f000000000000012900000000)]) = true := by
        decide +kernel
  have hytlen_5 : sieve45YTreeLen ([(true,
      0x65000000000143000000000000002d000000d0009b00000000015200000000), (true,
      0x48009200ab00c50000011400e600000000010e00000000000900000135), (true,
      0x3b00000000003700000051000000b2000000e5005e01880000000001480000), (true,
      0x43015700000000009c018100000065016a005f000000000000012900000000)]) = 64 := by decide
  have hyt_6 : sieve45CheckM1Tree 809 79 162 true bst 384 ([(true,
      0xf80128009900b8011d000000000113000000c20000007e0001005800000000), (false, 0), (false, 380),
      (false, 0), (false, 0), (false, 246)]) = true := by decide +kernel
  have hytlen_6 : sieve45YTreeLen ([(true,
      0xf80128009900b8011d000000000113000000c20000007e0001005800000000), (false, 0), (false, 380),
      (false, 0), (false, 0), (false, 246)]) = 21 := by decide
  have hx_res : ∃ d : Sieve45Div, valid d ∧ toJ d =
      (79 : ℕ) • j45Point x y hy hs ∧ sieve45BSTMem bst (sieve45DivPack 809 d) = true := by
    by_cases hxc_0 : x.val < 64
    · exact hComb.2.2.2.2.2.2.2.2.2 809 79 162 h2 valid toJ hM
        (by
            decide)
              (by
                  decide) true bst 0 ([(true,
                    0x12000000bb00dc00000166000000000113000000b300000019000500050005), (true,
                    0x13f000000b30000017d0000000000000000002c00000000000000d800030000), (true,
                    0xbc00000000010a0000016c00cf01410000000000fb0000011f000000000000), (true,
                    0x1540000009e01900182002900e801060000000000000000000000000000)]) hyt_0 x y W hy
                    hs (by omega) (by rw [hytlen_0]; omega) hW
    by_cases hxc_1 : x.val < 128
    · exact hComb.2.2.2.2.2.2.2.2.2 809 79 162 h2 valid toJ hM
        (by
            decide)
              (by
                  decide) true bst 64 ([(true, 0x12800b100b5007a0000000000ae000000000075000b0000),
                    (true, 0x1430050000000920000004b008200000065008e00bb00170000), (true,
                    0x301930000000000000000005200d1000001840000), (true,
                    0x1b000000680000000000650038004a018b000000f00000001e00dc00d9000e)]) hyt_1 x y W
                    hy hs (by omega) (by rw [hytlen_1]; omega) hW
    by_cases hxc_2 : x.val < 192
    · exact hComb.2.2.2.2.2.2.2.2.2 809 79 162 h2 valid toJ hM
        (by
            decide)
              (by
                  decide) true bst 128 ([(true,
                    0x14a000000850045016c00000002005b0000000000c2007800f700000011015c), (true,
                    0x7d0000018c00ac009b003d00ef002000000092002000000007009b000000e2), (true,
                    0x18b006e0078014f00570000000000cb0000008a0043005a000000000095008c), (true,
                    0xc00000000000f60000000000f7000000c5017d000000e70000009900e10000)]) hyt_2 x y W
                    hy hs (by omega) (by rw [hytlen_2]; omega) hW
    by_cases hxc_3 : x.val < 256
    · exact hComb.2.2.2.2.2.2.2.2.2 809 79 162 h2 valid toJ hM
        (by
            decide)
              (by
                  decide) true bst 192 ([(true,
                    0x158000000000000000000900000000000000106000201550000014a01580040), (true,
                    0xf00000000000000000115009b016f00f700000158000000710000), (true,
                    0xed00670000017f00400175014300140000000000000000), (true,
                    0xab000000350000013c003e0122009100df00cd003a00b00047018c00000000)]) hyt_3 x y W
                    hy hs (by omega) (by rw [hytlen_3]; omega) hW
    by_cases hxc_4 : x.val < 320
    · exact hComb.2.2.2.2.2.2.2.2.2 809 79 162 h2 valid toJ hM
        (by
            decide)
              (by
                  decide) true bst 256 ([(true,
                    0x1140000000000dc018a0128006700a001930079006000000000000000000000), (true,
                    0xf0008c002300000000003d00000000013101340000000000000000), (true,
                    0x7500a000370000000000a7010700000187010a000f0015006d00bc00000000), (true,
                    0x179009a007e00030000005d0074000000d100000000000000dd00000000)]) hyt_4 x y W hy
                    hs (by omega) (by rw [hytlen_4]; omega) hW
    by_cases hxc_5 : x.val < 384
    · exact hComb.2.2.2.2.2.2.2.2.2 809 79 162 h2 valid toJ hM
        (by
            decide)
              (by
                  decide) true bst 320 ([(true,
                    0x65000000000143000000000000002d000000d0009b00000000015200000000), (true,
                    0x48009200ab00c50000011400e600000000010e00000000000900000135), (true,
                    0x3b00000000003700000051000000b2000000e5005e01880000000001480000), (true,
                    0x43015700000000009c018100000065016a005f000000000000012900000000)]) hyt_5 x y W
                    hy hs (by omega) (by rw [hytlen_5]; omega) hW
    exact hComb.2.2.2.2.2.2.2.2.2 809 79 162 h2 valid toJ hM
        (by
            decide)
              (by
                  decide) true bst 384 ([(true,
                    0xf80128009900b8011d000000000113000000c20000007e0001005800000000), (false, 0),
                    (false, 380), (false, 0), (false, 0), (false, 246)]) hyt_6 x y W hy hs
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
