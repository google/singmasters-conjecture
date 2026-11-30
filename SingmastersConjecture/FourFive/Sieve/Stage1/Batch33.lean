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
# Mordell–Weil Sieve Stage 1 Batch33 (Pillar 6)

Proves `sieve45_stage1_batch_33` (ported from the LEMMA proof graph).
-/

@[expose] public section

namespace SingmastersConjecture

set_option linter.style.longLine false in
set_option maxHeartbeats 4000000 in
-- Ported certificate proof from LEMMA graph requires >200k heartbeats
/-- Stage 1 bootstrap certificate (`Batch33`). -/
theorem sieve45_stage1_batch_33 (hArith : Sieve45AllArithSound) (hComb : Sieve45CombSound)
    (m : Fin 4 → ℤ)
    (hp : Sieve45GoodPrime 977) [Fact (Nat.Prime 977)] [Fact ((5 : ZMod 977) ≠ 0)]
    (h2 : (2 : ZMod 977) ≠ 0)
    (x y W : ZMod 977)
    (hy : y ^ 2 = (curvePoly45 (ZMod 977)).eval x)
    (hs : 2 * y ≠ 0 ∨ (curvePoly45 (ZMod 977)).derivative.eval x ≠ 0)
    (hpt : j45Point x y hy hs =
      m 0 • sieve45BasisModP 977 h2 0 + m 1 • sieve45BasisModP 977 h2 1 +
      m 2 • sieve45BasisModP 977 h2 2 + m 3 • sieve45BasisModP 977 h2 3)
    (hW : W ^ 2 = 4 * (5 : ZMod 977)⁻¹ * y + 5)
    (hlo : 652 ≤ x.val) (hhi : x.val < 977) :
    Nat.testBit
      0xb4c51188928621401c784441a0420ec200600702a0026111d49201462884c48001012808250d200140729840843282842c800651870601c78810220ca40ad4310320032412100c140821028a1400b0000508945100010700000c3a081811b4820c0d4ac3c220d08880314004050478008220c0220011004610a0308b12002060a3ccb6012550004884680400c2806e494830cc0386004480066a33146566a90013c1131420900312d811c408c1100404510f60084021811110a005070e ((((m 2) % (6 : ℤ)) * (252 : ℤ) + (((164 : ℤ) * m 0 + (55 : ℤ) * m 1 + (25 : ℤ) * m 2 + (249 : ℤ) * m 3) % (252 : ℤ))).toNat) = true :=
  by
  rcases hArith 977 hp h2 with ⟨valid, toJ, hM⟩
  set P0 := sieve45BasisModP 977 h2 0
  set P1 := sieve45BasisModP 977 h2 1
  set P2 := sieve45BasisModP 977 h2 2
  set P3 := sieve45BasisModP 977 h2 3
  have hkr_0 : sieve45LinComb 977 (583) (583) (0) (42559) = s45Zero := by decide +kernel
  have hk0 : (583 : ℤ) • P0 + (583 : ℤ) • P1 + (0 : ℤ) • P2 + (42559 : ℤ) • P3 = 0 := by
    have h := hComb.2.2.2.2.1 977 h2 valid toJ hM (583) (583) (0) (42559)
        (by decide) (by decide) (by decide) (by decide) (by rw [hkr_0]; decide)
    rw [hkr_0, hM.2.1] at h; exact h.2.symm
  have hkr_1 : sieve45LinComb 977 (0) (1749) (0) (32065) = s45Zero := by decide +kernel
  have hk1 : (0 : ℤ) • P0 + (1749 : ℤ) • P1 + (0 : ℤ) • P2 + (32065 : ℤ) • P3 = 0 := by
    have h := hComb.2.2.2.2.1 977 h2 valid toJ hM (0) (1749) (0) (32065)
        (by decide) (by decide) (by decide) (by decide) (by rw [hkr_1]; decide)
    rw [hkr_1, hM.2.1] at h; exact h.2.symm
  have hkr_2 : sieve45LinComb 977 (0) (0) (3498) (29150) = s45Zero := by decide +kernel
  have hk2 : (0 : ℤ) • P0 + (0 : ℤ) • P1 + (3498 : ℤ) • P2 + (29150 : ℤ) • P3 = 0 := by
    have h := hComb.2.2.2.2.1 977 h2 valid toJ hM (0) (0) (3498) (29150)
        (by decide) (by decide) (by decide) (by decide) (by rw [hkr_2]; decide)
    rw [hkr_2, hM.2.1] at h; exact h.2.symm
  have hkr_3 : sieve45LinComb 977 (0) (0) (0) (48972) = s45Zero := by decide +kernel
  have hk3 : (0 : ℤ) • P0 + (0 : ℤ) • P1 + (0 : ℤ) • P2 + (48972 : ℤ) • P3 = 0 := by
    have h := hComb.2.2.2.2.1 977 h2 valid toJ hM (0) (0) (0) (48972)
        (by decide) (by decide) (by decide) (by decide) (by rw [hkr_3]; decide)
    rw [hkr_3, hM.2.1] at h; exact h.2.symm
  have hdge_0 : sieve45LinComb 977 (0) (1166) (583) (26235) = s45Deg2 189 399 196 685 := by
    decide +kernel
  have hdg_0 := hComb.2.2.2.2.1 977 h2 valid toJ hM (0) (1166) (583) (26235)
      (by decide) (by decide) (by decide) (by decide) (by rw [hdge_0]; decide)
  rw [hdge_0] at hdg_0
  have hvg0 : valid (s45Deg2 189 399 196 685) := hdg_0.1
  set g0 : J45 (ZMod 977) := toJ (s45Deg2 189 399 196 685)
  have hg0_eq : g0 = (0 : ℤ) • P0 + (1166 : ℤ) • P1 + (583 : ℤ) • P2 + (26235 : ℤ) • P3 := hdg_0.2
  have hord0 : (6 : ℤ) • g0 = 0 := by
    have hlin : (6 : ℤ) • g0 = (0 : ℤ) • ((583 : ℤ) • P0 + (583 : ℤ) • P1 + (0 : ℤ) • P2 +
        (42559 : ℤ) • P3) + (4 : ℤ) • ((0 : ℤ) • P0 + (1749 : ℤ) • P1 + (0 : ℤ) • P2 +
        (32065 : ℤ) • P3) + (1 : ℤ) • ((0 : ℤ) • P0 + (0 : ℤ) • P1 + (3498 : ℤ) • P2 +
        (29150 : ℤ) • P3) + (0 : ℤ) • ((0 : ℤ) • P0 + (0 : ℤ) • P1 + (0 : ℤ) • P2 +
        (48972 : ℤ) • P3) := by rw [hg0_eq]; module
    rw [hlin, hk0, hk1, hk2, hk3]; simp only [smul_zero, add_zero]
  have hdge_1 : sieve45LinComb 977 (0) (583) (0) (10494) = s45Deg2 66 351 240 513 := by
    decide +kernel
  have hdg_1 := hComb.2.2.2.2.1 977 h2 valid toJ hM (0) (583) (0) (10494)
      (by decide) (by decide) (by decide) (by decide) (by rw [hdge_1]; decide)
  rw [hdge_1] at hdg_1
  have hvg1 : valid (s45Deg2 66 351 240 513) := hdg_1.1
  set g1 : J45 (ZMod 977) := toJ (s45Deg2 66 351 240 513)
  have hg1_eq : g1 = (0 : ℤ) • P0 + (583 : ℤ) • P1 + (0 : ℤ) • P2 + (10494 : ℤ) • P3 := hdg_1.2
  have hord1 : (252 : ℤ) • g1 = 0 := by
    have hlin : (252 : ℤ) • g1 = (0 : ℤ) • ((583 : ℤ) • P0 + (583 : ℤ) • P1 + (0 : ℤ) • P2 +
        (42559 : ℤ) • P3) + (84 : ℤ) • ((0 : ℤ) • P0 + (1749 : ℤ) • P1 + (0 : ℤ) • P2 +
        (32065 : ℤ) • P3) + (0 : ℤ) • ((0 : ℤ) • P0 + (0 : ℤ) • P1 + (3498 : ℤ) • P2 +
        (29150 : ℤ) • P3) + (-1 : ℤ) • ((0 : ℤ) • P0 + (0 : ℤ) • P1 + (0 : ℤ) • P2 +
        (48972 : ℤ) • P3) := by rw [hg1_eq]; module
    rw [hlin, hk0, hk1, hk2, hk3]; simp only [smul_zero, add_zero]
  set a0 : ℕ := ((m 2) % (6 : ℤ)).toNat
  have ha0_lt : a0 < 6 := by
    have hnn : 0 ≤ (m 2) % (6 : ℤ) := Int.emod_nonneg _ (by omega)
    have hlt : (m 2) % (6 : ℤ) < (6 : ℤ) := Int.emod_lt_of_pos _ (by omega)
    omega
  have ha0_smul : (m 2) • g0 = (a0 : ℤ) • g0 := by
    have hnn : 0 ≤ (m 2) % (6 : ℤ) := Int.emod_nonneg _ (by omega)
    have hca : (a0 : ℤ) = (m 2) % (6 : ℤ) := Int.toNat_of_nonneg hnn
    have hdiv := Int.mul_ediv_add_emod (m 2) (6 : ℤ)
    rw [← hdiv, add_zsmul, mul_comm (6 : ℤ), mul_zsmul, hord0, smul_zero, zero_add, hca]
  set a1 : ℕ := (((164 : ℤ) * m 0 + (55 : ℤ) * m 1 + (25 : ℤ) * m 2 +
      (249 : ℤ) * m 3) % (252 : ℤ)).toNat
  have ha1_lt : a1 < 252 := by
    have hnn : 0 ≤ ((164 : ℤ) * m 0 + (55 : ℤ) * m 1 + (25 : ℤ) * m 2 +
        (249 : ℤ) * m 3) % (252 : ℤ) := Int.emod_nonneg _ (by omega)
    have hlt : ((164 : ℤ) * m 0 + (55 : ℤ) * m 1 + (25 : ℤ) * m 2 + (249 : ℤ) * m 3) % (252 : ℤ) <
        (252 : ℤ) := Int.emod_lt_of_pos _ (by omega)
    omega
  have ha1_smul : ((164 : ℤ) * m 0 + (55 : ℤ) * m 1 + (25 : ℤ) * m 2 + (249 : ℤ) * m 3) • g1 =
      (a1 : ℤ) • g1 := by
    have hnn : 0 ≤ ((164 : ℤ) * m 0 + (55 : ℤ) * m 1 + (25 : ℤ) * m 2 +
        (249 : ℤ) * m 3) % (252 : ℤ) := Int.emod_nonneg _ (by omega)
    have hca : (a1 : ℤ) = ((164 : ℤ) * m 0 + (55 : ℤ) * m 1 + (25 : ℤ) * m 2 +
        (249 : ℤ) * m 3) % (252 : ℤ) := Int.toNat_of_nonneg hnn
    have hdiv := Int.mul_ediv_add_emod ((164 : ℤ) * m 0 + (55 : ℤ) * m 1 + (25 : ℤ) * m 2 +
        (249 : ℤ) * m 3) (252 : ℤ)
    rw [← hdiv, add_zsmul, mul_comm (252 : ℤ), mul_zsmul, hord1, smul_zero, zero_add, hca]
  have hphi_m : (583 : ℕ) • j45Point x y hy hs = (a0 : ℤ) • g0 + (a1 : ℤ) • g1 := by
    have h1 : (583 : ℕ) • (m 0 • P0 + m 1 • P1 + m 2 • P2 + m 3 • P3) =
        ((m 2) • g0 + ((164 : ℤ) * m 0 + (55 : ℤ) * m 1 + (25 : ℤ) * m 2 + (249 : ℤ) * m 3) • g1) +
        ((m 0) • ((583 : ℤ) • P0 + (583 : ℤ) • P1 + (0 : ℤ) • P2 + (42559 : ℤ) • P3) +
        ((-55 : ℤ) * m 0 + (-18 : ℤ) * m 1 + (-9 : ℤ) * m 2 + (-83 : ℤ) * m 3) • ((0 : ℤ) • P0 +
        (1749 : ℤ) • P1 + (0 : ℤ) • P2 + (32065 : ℤ) • P3) + ((0 : ℤ)) • ((0 : ℤ) • P0 +
        (0 : ℤ) • P1 + (3498 : ℤ) • P2 + (29150 : ℤ) • P3) + (m 3) • ((0 : ℤ) • P0 + (0 : ℤ) • P1 +
        (0 : ℤ) • P2 + (48972 : ℤ) • P3)) := by
      rw [hg0_eq, hg1_eq, ← natCast_zsmul]; module
    rw [hpt, h1, hk0, hk1, hk2, hk3, ha0_smul, ha1_smul]; simp only [smul_zero, add_zero]
  have hnz_q2_0_1_chk : (sieve45DivCanonical 977 (sieve45Nsmul 977 126 (s45Deg2 66 351 240 513)) &&
      !(sieve45DivEq (sieve45Nsmul 977 126 (s45Deg2 66 351 240 513)) s45Zero)) = true := by
        decide +kernel
  have hnz_q2_0_1 : (126 : ℤ) • g1 ≠ 0 := by
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hnz_q2_0_1_chk
    have hne := hComb.2.1 977 (sieve45Nsmul 977 126 (s45Deg2 66 351 240 513)) hnz_q2_0_1_chk.1
    rcases hComb.2.2.1 977 h2 valid toJ hM 126
        (by decide) (s45Deg2 66 351 240 513) hvg1 hne with ⟨hv, hj⟩
    intro h0; have hj0 : toJ (sieve45Nsmul 977 126 (s45Deg2 66 351 240 513)) = toJ s45Zero := by
      rw [hj, hM.2.1, ← natCast_zsmul]; exact h0
    have heq := hM.2.2.2.2.2.1 _ s45Zero hv hM.1 hj0
    have h1 : sieve45DivEq (sieve45Nsmul 977 126 (s45Deg2 66 351 240 513)) s45Zero = true := by
      rw [heq]; rfl
    rw [h1] at hnz_q2_0_1_chk; cases hnz_q2_0_1_chk.2
  have hnz_q2_1_0_chk : (sieve45DivCanonical 977 (sieve45Nsmul 977 3 (s45Deg2 189 399 196 685)) &&
      !(sieve45DivEq (sieve45Nsmul 977 3 (s45Deg2 189 399 196 685)) s45Zero)) = true := by
        decide +kernel
  have hnz_q2_1_0 : (3 : ℤ) • g0 ≠ 0 := by
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hnz_q2_1_0_chk
    have hne := hComb.2.1 977 (sieve45Nsmul 977 3 (s45Deg2 189 399 196 685)) hnz_q2_1_0_chk.1
    rcases hComb.2.2.1 977 h2 valid toJ hM 3
        (by decide) (s45Deg2 189 399 196 685) hvg0 hne with ⟨hv, hj⟩
    intro h0; have hj0 : toJ (sieve45Nsmul 977 3 (s45Deg2 189 399 196 685)) = toJ s45Zero := by
      rw [hj, hM.2.1, ← natCast_zsmul]; exact h0
    have heq := hM.2.2.2.2.2.1 _ s45Zero hv hM.1 hj0
    have h1 : sieve45DivEq (sieve45Nsmul 977 3 (s45Deg2 189 399 196 685)) s45Zero = true := by
      rw [heq]; rfl
    rw [h1] at hnz_q2_1_0_chk; cases hnz_q2_1_0_chk.2
  have hc_q2_1_1_p0 : sieve45DivCanonical 977 (sieve45Nsmul 977 3 (s45Deg2 189 399 196 685)) =
      true := by decide +kernel
  have h_q2_1_1_p0 := hComb.2.2.1 977 h2 valid toJ hM 3
      (by decide) (s45Deg2 189 399 196 685) hvg0 (hComb.2.1 977 _ hc_q2_1_1_p0)
  have hv_q2_1_1_p0 : valid (sieve45Nsmul 977 3 (s45Deg2 189 399 196 685)) := h_q2_1_1_p0.1
  have hj_q2_1_1_p0 : toJ (sieve45Nsmul 977 3 (s45Deg2 189 399 196 685)) = (3 : ℤ) • g0 := by
    rw [h_q2_1_1_p0.2]; exact (natCast_zsmul g0 3).symm
  have hc_q2_1_1_p1 : sieve45DivCanonical 977 (sieve45Nsmul 977 126 (s45Deg2 66 351 240 513)) =
      true := by decide +kernel
  have h_q2_1_1_p1 := hComb.2.2.1 977 h2 valid toJ hM 126
      (by decide) (s45Deg2 66 351 240 513) hvg1 (hComb.2.1 977 _ hc_q2_1_1_p1)
  have hv_q2_1_1_p1 : valid (sieve45Nsmul 977 126 (s45Deg2 66 351 240 513)) := h_q2_1_1_p1.1
  have hj_q2_1_1_p1 : toJ (sieve45Nsmul 977 126 (s45Deg2 66 351 240 513)) = (126 : ℤ) • g1 := by
    rw [h_q2_1_1_p1.2]; exact (natCast_zsmul g1 126).symm
  have hc_q2_1_1_c1 : sieve45DivCanonical 977 (sieve45Add 977 (sieve45Nsmul 977 3 (s45Deg2 189 399
      196 685)) (sieve45Nsmul 977 126 (s45Deg2 66 351 240 513))) = true := by decide +kernel
  have h_q2_1_1_c1 :=
      hM.2.2.2.2.2.2.2.2.1 _ _ hv_q2_1_1_p0 hv_q2_1_1_p1 (hComb.2.1 977 _ hc_q2_1_1_c1)
  have hj_q2_1_1_c1 : toJ (sieve45Add 977 (sieve45Nsmul 977 3 (s45Deg2 189 399 196 685))
      (sieve45Nsmul 977 126 (s45Deg2 66 351 240 513))) = (3 : ℤ) • g0 + (126 : ℤ) • g1 := by
        rw [h_q2_1_1_c1.2, hj_q2_1_1_p0, hj_q2_1_1_p1]
  have hnz_q2_1_1_eq : sieve45DivEq (sieve45Add 977 (sieve45Nsmul 977 3 (s45Deg2 189 399 196 685))
      (sieve45Nsmul 977 126 (s45Deg2 66 351 240 513))) s45Zero = false := by decide +kernel
  have hnz_q2_1_1 : (3 : ℤ) • g0 + (126 : ℤ) • g1 ≠ 0 := by
    intro h0; have heq := hM.2.2.2.2.2.1 _ s45Zero h_q2_1_1_c1.1 hM.1
      (by rw [hj_q2_1_1_c1, hM.2.1]; exact h0)
    have h1 : sieve45DivEq (sieve45Add 977 (sieve45Nsmul 977 3 (s45Deg2 189 399 196 685))
        (sieve45Nsmul 977 126 (s45Deg2 66 351 240 513))) s45Zero = true := by rw [heq]; rfl
    rw [h1] at hnz_q2_1_1_eq; cases hnz_q2_1_1_eq
  have hnz_q3_0_1_chk : (sieve45DivCanonical 977 (sieve45Nsmul 977 84 (s45Deg2 66 351 240 513)) &&
      !(sieve45DivEq (sieve45Nsmul 977 84 (s45Deg2 66 351 240 513)) s45Zero)) = true := by
        decide +kernel
  have hnz_q3_0_1 : (84 : ℤ) • g1 ≠ 0 := by
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hnz_q3_0_1_chk
    have hne := hComb.2.1 977 (sieve45Nsmul 977 84 (s45Deg2 66 351 240 513)) hnz_q3_0_1_chk.1
    rcases hComb.2.2.1 977 h2 valid toJ hM 84
        (by decide) (s45Deg2 66 351 240 513) hvg1 hne with ⟨hv, hj⟩
    intro h0; have hj0 : toJ (sieve45Nsmul 977 84 (s45Deg2 66 351 240 513)) = toJ s45Zero := by
      rw [hj, hM.2.1, ← natCast_zsmul]; exact h0
    have heq := hM.2.2.2.2.2.1 _ s45Zero hv hM.1 hj0
    have h1 : sieve45DivEq (sieve45Nsmul 977 84 (s45Deg2 66 351 240 513)) s45Zero = true := by
      rw [heq]; rfl
    rw [h1] at hnz_q3_0_1_chk; cases hnz_q3_0_1_chk.2
  have hnz_q3_0_2_chk : (sieve45DivCanonical 977 (sieve45Nsmul 977 168 (s45Deg2 66 351 240 513)) &&
      !(sieve45DivEq (sieve45Nsmul 977 168 (s45Deg2 66 351 240 513)) s45Zero)) = true := by
        decide +kernel
  have hnz_q3_0_2 : (168 : ℤ) • g1 ≠ 0 := by
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hnz_q3_0_2_chk
    have hne := hComb.2.1 977 (sieve45Nsmul 977 168 (s45Deg2 66 351 240 513)) hnz_q3_0_2_chk.1
    rcases hComb.2.2.1 977 h2 valid toJ hM 168
        (by decide) (s45Deg2 66 351 240 513) hvg1 hne with ⟨hv, hj⟩
    intro h0; have hj0 : toJ (sieve45Nsmul 977 168 (s45Deg2 66 351 240 513)) = toJ s45Zero := by
      rw [hj, hM.2.1, ← natCast_zsmul]; exact h0
    have heq := hM.2.2.2.2.2.1 _ s45Zero hv hM.1 hj0
    have h1 : sieve45DivEq (sieve45Nsmul 977 168 (s45Deg2 66 351 240 513)) s45Zero = true := by
      rw [heq]; rfl
    rw [h1] at hnz_q3_0_2_chk; cases hnz_q3_0_2_chk.2
  have hnz_q3_1_0_chk : (sieve45DivCanonical 977 (sieve45Nsmul 977 2 (s45Deg2 189 399 196 685)) &&
      !(sieve45DivEq (sieve45Nsmul 977 2 (s45Deg2 189 399 196 685)) s45Zero)) = true := by
        decide +kernel
  have hnz_q3_1_0 : (2 : ℤ) • g0 ≠ 0 := by
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hnz_q3_1_0_chk
    have hne := hComb.2.1 977 (sieve45Nsmul 977 2 (s45Deg2 189 399 196 685)) hnz_q3_1_0_chk.1
    rcases hComb.2.2.1 977 h2 valid toJ hM 2
        (by decide) (s45Deg2 189 399 196 685) hvg0 hne with ⟨hv, hj⟩
    intro h0; have hj0 : toJ (sieve45Nsmul 977 2 (s45Deg2 189 399 196 685)) = toJ s45Zero := by
      rw [hj, hM.2.1, ← natCast_zsmul]; exact h0
    have heq := hM.2.2.2.2.2.1 _ s45Zero hv hM.1 hj0
    have h1 : sieve45DivEq (sieve45Nsmul 977 2 (s45Deg2 189 399 196 685)) s45Zero = true := by
      rw [heq]; rfl
    rw [h1] at hnz_q3_1_0_chk; cases hnz_q3_1_0_chk.2
  have hc_q3_1_1_p0 : sieve45DivCanonical 977 (sieve45Nsmul 977 2 (s45Deg2 189 399 196 685)) =
      true := by decide +kernel
  have h_q3_1_1_p0 := hComb.2.2.1 977 h2 valid toJ hM 2
      (by decide) (s45Deg2 189 399 196 685) hvg0 (hComb.2.1 977 _ hc_q3_1_1_p0)
  have hv_q3_1_1_p0 : valid (sieve45Nsmul 977 2 (s45Deg2 189 399 196 685)) := h_q3_1_1_p0.1
  have hj_q3_1_1_p0 : toJ (sieve45Nsmul 977 2 (s45Deg2 189 399 196 685)) = (2 : ℤ) • g0 := by
    rw [h_q3_1_1_p0.2]; exact (natCast_zsmul g0 2).symm
  have hc_q3_1_1_p1 : sieve45DivCanonical 977 (sieve45Nsmul 977 84 (s45Deg2 66 351 240 513)) =
      true := by decide +kernel
  have h_q3_1_1_p1 := hComb.2.2.1 977 h2 valid toJ hM 84
      (by decide) (s45Deg2 66 351 240 513) hvg1 (hComb.2.1 977 _ hc_q3_1_1_p1)
  have hv_q3_1_1_p1 : valid (sieve45Nsmul 977 84 (s45Deg2 66 351 240 513)) := h_q3_1_1_p1.1
  have hj_q3_1_1_p1 : toJ (sieve45Nsmul 977 84 (s45Deg2 66 351 240 513)) = (84 : ℤ) • g1 := by
    rw [h_q3_1_1_p1.2]; exact (natCast_zsmul g1 84).symm
  have hc_q3_1_1_c1 : sieve45DivCanonical 977 (sieve45Add 977 (sieve45Nsmul 977 2 (s45Deg2 189 399
      196 685)) (sieve45Nsmul 977 84 (s45Deg2 66 351 240 513))) = true := by decide +kernel
  have h_q3_1_1_c1 :=
      hM.2.2.2.2.2.2.2.2.1 _ _ hv_q3_1_1_p0 hv_q3_1_1_p1 (hComb.2.1 977 _ hc_q3_1_1_c1)
  have hj_q3_1_1_c1 : toJ (sieve45Add 977 (sieve45Nsmul 977 2 (s45Deg2 189 399 196 685))
      (sieve45Nsmul 977 84 (s45Deg2 66 351 240 513))) = (2 : ℤ) • g0 + (84 : ℤ) • g1 := by
        rw [h_q3_1_1_c1.2, hj_q3_1_1_p0, hj_q3_1_1_p1]
  have hnz_q3_1_1_eq : sieve45DivEq (sieve45Add 977 (sieve45Nsmul 977 2 (s45Deg2 189 399 196 685))
      (sieve45Nsmul 977 84 (s45Deg2 66 351 240 513))) s45Zero = false := by decide +kernel
  have hnz_q3_1_1 : (2 : ℤ) • g0 + (84 : ℤ) • g1 ≠ 0 := by
    intro h0; have heq := hM.2.2.2.2.2.1 _ s45Zero h_q3_1_1_c1.1 hM.1
      (by rw [hj_q3_1_1_c1, hM.2.1]; exact h0)
    have h1 : sieve45DivEq (sieve45Add 977 (sieve45Nsmul 977 2 (s45Deg2 189 399 196 685))
        (sieve45Nsmul 977 84 (s45Deg2 66 351 240 513))) s45Zero = true := by rw [heq]; rfl
    rw [h1] at hnz_q3_1_1_eq; cases hnz_q3_1_1_eq
  have hc_q3_1_2_p0 : sieve45DivCanonical 977 (sieve45Nsmul 977 2 (s45Deg2 189 399 196 685)) =
      true := by decide +kernel
  have h_q3_1_2_p0 := hComb.2.2.1 977 h2 valid toJ hM 2
      (by decide) (s45Deg2 189 399 196 685) hvg0 (hComb.2.1 977 _ hc_q3_1_2_p0)
  have hv_q3_1_2_p0 : valid (sieve45Nsmul 977 2 (s45Deg2 189 399 196 685)) := h_q3_1_2_p0.1
  have hj_q3_1_2_p0 : toJ (sieve45Nsmul 977 2 (s45Deg2 189 399 196 685)) = (2 : ℤ) • g0 := by
    rw [h_q3_1_2_p0.2]; exact (natCast_zsmul g0 2).symm
  have hc_q3_1_2_p1 : sieve45DivCanonical 977 (sieve45Nsmul 977 168 (s45Deg2 66 351 240 513)) =
      true := by decide +kernel
  have h_q3_1_2_p1 := hComb.2.2.1 977 h2 valid toJ hM 168
      (by decide) (s45Deg2 66 351 240 513) hvg1 (hComb.2.1 977 _ hc_q3_1_2_p1)
  have hv_q3_1_2_p1 : valid (sieve45Nsmul 977 168 (s45Deg2 66 351 240 513)) := h_q3_1_2_p1.1
  have hj_q3_1_2_p1 : toJ (sieve45Nsmul 977 168 (s45Deg2 66 351 240 513)) = (168 : ℤ) • g1 := by
    rw [h_q3_1_2_p1.2]; exact (natCast_zsmul g1 168).symm
  have hc_q3_1_2_c1 : sieve45DivCanonical 977 (sieve45Add 977 (sieve45Nsmul 977 2 (s45Deg2 189 399
      196 685)) (sieve45Nsmul 977 168 (s45Deg2 66 351 240 513))) = true := by decide +kernel
  have h_q3_1_2_c1 :=
      hM.2.2.2.2.2.2.2.2.1 _ _ hv_q3_1_2_p0 hv_q3_1_2_p1 (hComb.2.1 977 _ hc_q3_1_2_c1)
  have hj_q3_1_2_c1 : toJ (sieve45Add 977 (sieve45Nsmul 977 2 (s45Deg2 189 399 196 685))
      (sieve45Nsmul 977 168 (s45Deg2 66 351 240 513))) = (2 : ℤ) • g0 + (168 : ℤ) • g1 := by
        rw [h_q3_1_2_c1.2, hj_q3_1_2_p0, hj_q3_1_2_p1]
  have hnz_q3_1_2_eq : sieve45DivEq (sieve45Add 977 (sieve45Nsmul 977 2 (s45Deg2 189 399 196 685))
      (sieve45Nsmul 977 168 (s45Deg2 66 351 240 513))) s45Zero = false := by decide +kernel
  have hnz_q3_1_2 : (2 : ℤ) • g0 + (168 : ℤ) • g1 ≠ 0 := by
    intro h0; have heq := hM.2.2.2.2.2.1 _ s45Zero h_q3_1_2_c1.1 hM.1
      (by rw [hj_q3_1_2_c1, hM.2.1]; exact h0)
    have h1 : sieve45DivEq (sieve45Add 977 (sieve45Nsmul 977 2 (s45Deg2 189 399 196 685))
        (sieve45Nsmul 977 168 (s45Deg2 66 351 240 513))) s45Zero = true := by rw [heq]; rfl
    rw [h1] at hnz_q3_1_2_eq; cases hnz_q3_1_2_eq
  have hnz_q3_2_0_chk : (sieve45DivCanonical 977 (sieve45Nsmul 977 4 (s45Deg2 189 399 196 685)) &&
      !(sieve45DivEq (sieve45Nsmul 977 4 (s45Deg2 189 399 196 685)) s45Zero)) = true := by
        decide +kernel
  have hnz_q3_2_0 : (4 : ℤ) • g0 ≠ 0 := by
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hnz_q3_2_0_chk
    have hne := hComb.2.1 977 (sieve45Nsmul 977 4 (s45Deg2 189 399 196 685)) hnz_q3_2_0_chk.1
    rcases hComb.2.2.1 977 h2 valid toJ hM 4
        (by decide) (s45Deg2 189 399 196 685) hvg0 hne with ⟨hv, hj⟩
    intro h0; have hj0 : toJ (sieve45Nsmul 977 4 (s45Deg2 189 399 196 685)) = toJ s45Zero := by
      rw [hj, hM.2.1, ← natCast_zsmul]; exact h0
    have heq := hM.2.2.2.2.2.1 _ s45Zero hv hM.1 hj0
    have h1 : sieve45DivEq (sieve45Nsmul 977 4 (s45Deg2 189 399 196 685)) s45Zero = true := by
      rw [heq]; rfl
    rw [h1] at hnz_q3_2_0_chk; cases hnz_q3_2_0_chk.2
  have hc_q3_2_1_p0 : sieve45DivCanonical 977 (sieve45Nsmul 977 4 (s45Deg2 189 399 196 685)) =
      true := by decide +kernel
  have h_q3_2_1_p0 := hComb.2.2.1 977 h2 valid toJ hM 4
      (by decide) (s45Deg2 189 399 196 685) hvg0 (hComb.2.1 977 _ hc_q3_2_1_p0)
  have hv_q3_2_1_p0 : valid (sieve45Nsmul 977 4 (s45Deg2 189 399 196 685)) := h_q3_2_1_p0.1
  have hj_q3_2_1_p0 : toJ (sieve45Nsmul 977 4 (s45Deg2 189 399 196 685)) = (4 : ℤ) • g0 := by
    rw [h_q3_2_1_p0.2]; exact (natCast_zsmul g0 4).symm
  have hc_q3_2_1_p1 : sieve45DivCanonical 977 (sieve45Nsmul 977 84 (s45Deg2 66 351 240 513)) =
      true := by decide +kernel
  have h_q3_2_1_p1 := hComb.2.2.1 977 h2 valid toJ hM 84
      (by decide) (s45Deg2 66 351 240 513) hvg1 (hComb.2.1 977 _ hc_q3_2_1_p1)
  have hv_q3_2_1_p1 : valid (sieve45Nsmul 977 84 (s45Deg2 66 351 240 513)) := h_q3_2_1_p1.1
  have hj_q3_2_1_p1 : toJ (sieve45Nsmul 977 84 (s45Deg2 66 351 240 513)) = (84 : ℤ) • g1 := by
    rw [h_q3_2_1_p1.2]; exact (natCast_zsmul g1 84).symm
  have hc_q3_2_1_c1 : sieve45DivCanonical 977 (sieve45Add 977 (sieve45Nsmul 977 4 (s45Deg2 189 399
      196 685)) (sieve45Nsmul 977 84 (s45Deg2 66 351 240 513))) = true := by decide +kernel
  have h_q3_2_1_c1 :=
      hM.2.2.2.2.2.2.2.2.1 _ _ hv_q3_2_1_p0 hv_q3_2_1_p1 (hComb.2.1 977 _ hc_q3_2_1_c1)
  have hj_q3_2_1_c1 : toJ (sieve45Add 977 (sieve45Nsmul 977 4 (s45Deg2 189 399 196 685))
      (sieve45Nsmul 977 84 (s45Deg2 66 351 240 513))) = (4 : ℤ) • g0 + (84 : ℤ) • g1 := by
        rw [h_q3_2_1_c1.2, hj_q3_2_1_p0, hj_q3_2_1_p1]
  have hnz_q3_2_1_eq : sieve45DivEq (sieve45Add 977 (sieve45Nsmul 977 4 (s45Deg2 189 399 196 685))
      (sieve45Nsmul 977 84 (s45Deg2 66 351 240 513))) s45Zero = false := by decide +kernel
  have hnz_q3_2_1 : (4 : ℤ) • g0 + (84 : ℤ) • g1 ≠ 0 := by
    intro h0; have heq := hM.2.2.2.2.2.1 _ s45Zero h_q3_2_1_c1.1 hM.1
      (by rw [hj_q3_2_1_c1, hM.2.1]; exact h0)
    have h1 : sieve45DivEq (sieve45Add 977 (sieve45Nsmul 977 4 (s45Deg2 189 399 196 685))
        (sieve45Nsmul 977 84 (s45Deg2 66 351 240 513))) s45Zero = true := by rw [heq]; rfl
    rw [h1] at hnz_q3_2_1_eq; cases hnz_q3_2_1_eq
  have hc_q3_2_2_p0 : sieve45DivCanonical 977 (sieve45Nsmul 977 4 (s45Deg2 189 399 196 685)) =
      true := by decide +kernel
  have h_q3_2_2_p0 := hComb.2.2.1 977 h2 valid toJ hM 4
      (by decide) (s45Deg2 189 399 196 685) hvg0 (hComb.2.1 977 _ hc_q3_2_2_p0)
  have hv_q3_2_2_p0 : valid (sieve45Nsmul 977 4 (s45Deg2 189 399 196 685)) := h_q3_2_2_p0.1
  have hj_q3_2_2_p0 : toJ (sieve45Nsmul 977 4 (s45Deg2 189 399 196 685)) = (4 : ℤ) • g0 := by
    rw [h_q3_2_2_p0.2]; exact (natCast_zsmul g0 4).symm
  have hc_q3_2_2_p1 : sieve45DivCanonical 977 (sieve45Nsmul 977 168 (s45Deg2 66 351 240 513)) =
      true := by decide +kernel
  have h_q3_2_2_p1 := hComb.2.2.1 977 h2 valid toJ hM 168
      (by decide) (s45Deg2 66 351 240 513) hvg1 (hComb.2.1 977 _ hc_q3_2_2_p1)
  have hv_q3_2_2_p1 : valid (sieve45Nsmul 977 168 (s45Deg2 66 351 240 513)) := h_q3_2_2_p1.1
  have hj_q3_2_2_p1 : toJ (sieve45Nsmul 977 168 (s45Deg2 66 351 240 513)) = (168 : ℤ) • g1 := by
    rw [h_q3_2_2_p1.2]; exact (natCast_zsmul g1 168).symm
  have hc_q3_2_2_c1 : sieve45DivCanonical 977 (sieve45Add 977 (sieve45Nsmul 977 4 (s45Deg2 189 399
      196 685)) (sieve45Nsmul 977 168 (s45Deg2 66 351 240 513))) = true := by decide +kernel
  have h_q3_2_2_c1 :=
      hM.2.2.2.2.2.2.2.2.1 _ _ hv_q3_2_2_p0 hv_q3_2_2_p1 (hComb.2.1 977 _ hc_q3_2_2_c1)
  have hj_q3_2_2_c1 : toJ (sieve45Add 977 (sieve45Nsmul 977 4 (s45Deg2 189 399 196 685))
      (sieve45Nsmul 977 168 (s45Deg2 66 351 240 513))) = (4 : ℤ) • g0 + (168 : ℤ) • g1 := by
        rw [h_q3_2_2_c1.2, hj_q3_2_2_p0, hj_q3_2_2_p1]
  have hnz_q3_2_2_eq : sieve45DivEq (sieve45Add 977 (sieve45Nsmul 977 4 (s45Deg2 189 399 196 685))
      (sieve45Nsmul 977 168 (s45Deg2 66 351 240 513))) s45Zero = false := by decide +kernel
  have hnz_q3_2_2 : (4 : ℤ) • g0 + (168 : ℤ) • g1 ≠ 0 := by
    intro h0; have heq := hM.2.2.2.2.2.1 _ s45Zero h_q3_2_2_c1.1 hM.1
      (by rw [hj_q3_2_2_c1, hM.2.1]; exact h0)
    have h1 : sieve45DivEq (sieve45Add 977 (sieve45Nsmul 977 4 (s45Deg2 189 399 196 685))
        (sieve45Nsmul 977 168 (s45Deg2 66 351 240 513))) s45Zero = true := by rw [heq]; rfl
    rw [h1] at hnz_q3_2_2_eq; cases hnz_q3_2_2_eq
  have hnz_q7_chk : (sieve45DivCanonical 977 (sieve45Nsmul 977 36 (s45Deg2 66 351 240 513)) &&
      !(sieve45DivEq (sieve45Nsmul 977 36 (s45Deg2 66 351 240 513)) s45Zero)) = true := by
        decide +kernel
  have hnz_q7 : (36 : ℤ) • g1 ≠ 0 := by
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hnz_q7_chk
    have hne := hComb.2.1 977 (sieve45Nsmul 977 36 (s45Deg2 66 351 240 513)) hnz_q7_chk.1
    rcases hComb.2.2.1 977 h2 valid toJ hM 36
        (by decide) (s45Deg2 66 351 240 513) hvg1 hne with ⟨hv, hj⟩
    intro h0; have hj0 : toJ (sieve45Nsmul 977 36 (s45Deg2 66 351 240 513)) = toJ s45Zero := by
      rw [hj, hM.2.1, ← natCast_zsmul]; exact h0
    have heq := hM.2.2.2.2.2.1 _ s45Zero hv hM.1 hj0
    have h1 : sieve45DivEq (sieve45Nsmul 977 36 (s45Deg2 66 351 240 513)) s45Zero = true := by
      rw [heq]; rfl
    rw [h1] at hnz_q7_chk; cases hnz_q7_chk.2
  have hq_fac : ∀ q : ℕ, q.Prime → q ∣ 252 → q = 2 ∨ q = 3 ∨ q = 7 := by
    intro q hqp hqd
    have hle : q ≤ 252 := Nat.le_of_dvd (by omega) hqd
    have hprod : 252 = 2 * 2 * 3 * 3 * 7 := by decide
    rw [hprod] at hqd
    simp only [hqp.dvd_mul] at hqd
    rcases hqd with ((((h0 | h1) | h2) | h3) | h4)
    · have hqeq : q = 2 := (Nat.prime_dvd_prime_iff_eq hqp (by norm_num)).mp h0
      omega
    · have hqeq : q = 2 := (Nat.prime_dvd_prime_iff_eq hqp (by norm_num)).mp h1
      omega
    · have hqeq : q = 3 := (Nat.prime_dvd_prime_iff_eq hqp (by norm_num)).mp h2
      omega
    · have hqeq : q = 3 := (Nat.prime_dvd_prime_iff_eq hqp (by norm_num)).mp h3
      omega
    · have hqeq : q = 7 := (Nat.prime_dvd_prime_iff_eq hqp (by norm_num)).mp h4
      omega
  have hker : ∀ d0 d1 : ℕ, d0 < 6 → d1 < 252 → (d0 : ℤ) • g0 + (d1 : ℤ) • g1 = 0 →
      d0 = 0 ∧ d1 = 0 := by
    intro d0 d1 hd0 hd1 h0; by_contra hne
    set o0 := 6 / Nat.gcd d0 6
    have ho0_mul : o0 * Nat.gcd d0 6 = 6 := Nat.div_mul_cancel (Nat.gcd_dvd_right d0 6)
    have ho0_dvd_s : o0 ∣ 252 := dvd_trans ⟨Nat.gcd d0 6, ho0_mul.symm⟩ (by decide : 6 ∣ 252)
    set o1 := 252 / Nat.gcd d1 252
    have ho1_mul : o1 * Nat.gcd d1 252 = 252 := Nat.div_mul_cancel (Nat.gcd_dvd_right d1 252)
    have ho1_dvd_s : o1 ∣ 252 := dvd_trans ⟨Nat.gcd d1 252, ho1_mul.symm⟩ (by decide : 252 ∣ 252)
    set L := Nat.lcm o0 o1
    have hL_dvd : L ∣ 252 := Nat.lcm_dvd ho0_dvd_s ho1_dvd_s
    have ho0_dvd_L : o0 ∣ L := Nat.dvd_lcm_left o0 o1
    have ho1_dvd_L : o1 ∣ L := Nat.dvd_lcm_right o0 o1
    have hL_pos : 0 < L := Nat.pos_of_dvd_of_pos hL_dvd (by omega)
    have hL_ne1 : L ≠ 1 := by
      intro hL1; apply hne
      refine ⟨?_, ?_⟩
      · have ho1 : o0 = 1 := Nat.eq_one_of_dvd_one (hL1 ▸ ho0_dvd_L)
        have hgeq : Nat.gcd d0 6 = 6 := by rw [ho1, one_mul] at ho0_mul; exact ho0_mul
        exact Nat.eq_zero_of_dvd_of_lt (hgeq ▸ Nat.gcd_dvd_left d0 6) hd0
      · have ho1 : o1 = 1 := Nat.eq_one_of_dvd_one (hL1 ▸ ho1_dvd_L)
        have hgeq : Nat.gcd d1 252 = 252 := by rw [ho1, one_mul] at ho1_mul; exact ho1_mul
        exact Nat.eq_zero_of_dvd_of_lt (hgeq ▸ Nat.gcd_dvd_left d1 252) hd1
    obtain ⟨q, hqp, hqd⟩ := Nat.exists_prime_and_dvd hL_ne1
    have hqs : q ∣ 252 := dvd_trans hqd hL_dvd
    set t := L / q
    have hqt : q * t = L := Nat.mul_div_cancel' hqd
    set r0 := (t * d0) % 6
    have hr0_lt : r0 < 6 := Nat.mod_lt _ (by omega)
    have hsdvd0 : 6 ∣ q * (t * d0) := by
      rcases ho0_dvd_L with ⟨u, hu⟩
      rcases Nat.gcd_dvd_left d0 6 with ⟨k, hk⟩
      exact ⟨u * k, by
          calc q * (t * d0) = L * (Nat.gcd d0 6 * k) := by (conv_lhs => rw [← mul_assoc, hqt, hk])
        _ = (o0 * Nat.gcd d0 6) * (u * k) := by rw [hu]; ring
        _ = 6 * (u * k) := by rw [ho0_mul]⟩
    have hqr0 : 6 ∣ q * r0 := by
      have hdiv := Nat.div_add_mod (t * d0) 6
      have h1 : q * (t * d0) = 6 * (q * ((t * d0) / 6)) + q * r0 := by
        calc q * (t * d0) = q * (6 * ((t * d0) / 6) + r0) := by conv_lhs => rw [← hdiv]
          _ = 6 * (q * ((t * d0) / 6)) + q * r0 := by ring
      exact (Nat.dvd_add_right ⟨q * ((t * d0) / 6), rfl⟩).mp (h1 ▸ hsdvd0)
    have hr0_smul : (t : ℤ) • ((d0 : ℤ) • g0) = (r0 : ℤ) • g0 := by
      have hdiv := Nat.div_add_mod (t * d0) 6
      have h1 : (t : ℤ) • ((d0 : ℤ) • g0) = ((t * d0 : ℕ) : ℤ) • g0 := by push_cast; rw [mul_zsmul]
      have hcast : ((t * d0 : ℕ) : ℤ) = ((6 * ((t * d0) / 6) : ℕ) : ℤ) + (r0 : ℤ) := by
        exact_mod_cast hdiv.symm
      rw [h1, hcast, add_zsmul]; push_cast; rw [mul_comm (6 : ℤ), mul_zsmul, hord0, smul_zero,
          zero_add]
    set r1 := (t * d1) % 252
    have hr1_lt : r1 < 252 := Nat.mod_lt _ (by omega)
    have hsdvd1 : 252 ∣ q * (t * d1) := by
      rcases ho1_dvd_L with ⟨u, hu⟩
      rcases Nat.gcd_dvd_left d1 252 with ⟨k, hk⟩
      exact ⟨u * k, by
          calc q * (t * d1) = L * (Nat.gcd d1 252 * k) := by (conv_lhs => rw [← mul_assoc, hqt, hk])
        _ = (o1 * Nat.gcd d1 252) * (u * k) := by rw [hu]; ring
        _ = 252 * (u * k) := by rw [ho1_mul]⟩
    have hqr1 : 252 ∣ q * r1 := by
      have hdiv := Nat.div_add_mod (t * d1) 252
      have h1 : q * (t * d1) = 252 * (q * ((t * d1) / 252)) + q * r1 := by
        calc q * (t * d1) = q * (252 * ((t * d1) / 252) + r1) := by conv_lhs => rw [← hdiv]
          _ = 252 * (q * ((t * d1) / 252)) + q * r1 := by ring
      exact (Nat.dvd_add_right ⟨q * ((t * d1) / 252), rfl⟩).mp (h1 ▸ hsdvd1)
    have hr1_smul : (t : ℤ) • ((d1 : ℤ) • g1) = (r1 : ℤ) • g1 := by
      have hdiv := Nat.div_add_mod (t * d1) 252
      have h1 : (t : ℤ) • ((d1 : ℤ) • g1) = ((t * d1 : ℕ) : ℤ) • g1 := by push_cast; rw [mul_zsmul]
      have hcast : ((t * d1 : ℕ) : ℤ) = ((252 * ((t * d1) / 252) : ℕ) : ℤ) + (r1 : ℤ) := by
        exact_mod_cast hdiv.symm
      rw [h1, hcast, add_zsmul]; push_cast; rw [mul_comm (252 : ℤ), mul_zsmul, hord1, smul_zero,
          zero_add]
    have hr_sum0 : (r0 : ℤ) • g0 + (r1 : ℤ) • g1 = 0 := by
      have ht0 : (t : ℤ) • ((d0 : ℤ) • g0 + (d1 : ℤ) • g1) = 0 := by rw [h0, smul_zero]
      simp only [smul_add, hr0_smul, hr1_smul] at ht0; exact ht0
    have hr_not_all0 : ¬ (r0 = 0 ∧ r1 = 0) := by
      rintro ⟨hz0, hz1⟩
      have ho0_t : o0 ∣ t := by
        rcases Nat.dvd_of_mod_eq_zero hz0 with ⟨k, hk⟩
        have hpos : 0 < Nat.gcd d0 6 := Nat.gcd_pos_of_pos_right d0 (by omega)
        have hcop : Nat.Coprime (d0 / Nat.gcd d0 6) o0 := by
          simpa [o0] using Nat.coprime_div_gcd_div_gcd hpos
        have hm : o0 ∣ t * (d0 / Nat.gcd d0 6) := ⟨k, Nat.eq_of_mul_eq_mul_left hpos (by
          calc Nat.gcd d0 6 * (t * (d0 / Nat.gcd d0 6)) = t * (Nat.gcd d0 6 *
              (d0 / Nat.gcd d0 6)) := by ring
            _ = t * d0 := by rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left d0 6)]
            _ = 6 * k := hk
            _ = (o0 * Nat.gcd d0 6) * k := by rw [ho0_mul]
            _ = Nat.gcd d0 6 * (o0 * k) := by ring)⟩
        exact hcop.symm.dvd_of_dvd_mul_right hm
      have ho1_t : o1 ∣ t := by
        rcases Nat.dvd_of_mod_eq_zero hz1 with ⟨k, hk⟩
        have hpos : 0 < Nat.gcd d1 252 := Nat.gcd_pos_of_pos_right d1 (by omega)
        have hcop : Nat.Coprime (d1 / Nat.gcd d1 252) o1 := by
          simpa [o1] using Nat.coprime_div_gcd_div_gcd hpos
        have hm : o1 ∣ t * (d1 / Nat.gcd d1 252) := ⟨k, Nat.eq_of_mul_eq_mul_left hpos (by
          calc Nat.gcd d1 252 * (t * (d1 / Nat.gcd d1 252)) = t * (Nat.gcd d1 252 *
              (d1 / Nat.gcd d1 252)) := by ring
            _ = t * d1 := by rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left d1 252)]
            _ = 252 * k := hk
            _ = (o1 * Nat.gcd d1 252) * k := by rw [ho1_mul]
            _ = Nat.gcd d1 252 * (o1 * k) := by ring)⟩
        exact hcop.symm.dvd_of_dvd_mul_right hm
      have hLt : L ∣ t := Nat.lcm_dvd ho0_t ho1_t
      have hle := Nat.le_of_dvd (by have := hqp.two_le; nlinarith) hLt
      have := hqp.two_le; nlinarith
    rcases hq_fac q hqp hqs with rfl | rfl | rfl
    · -- q = 2, q_rk = 2
      have hdvd_0 : 3 ∣ r0 := Nat.dvd_of_mul_dvd_mul_left
          (by omega : 0 < 2) (by rw [show 2 * 3 = 6 by decide]; exact hqr0)
      rcases hdvd_0 with ⟨c0, hc0⟩
      have hc0_lt : c0 < 2 := by omega
      have hdvd_1 : 126 ∣ r1 := Nat.dvd_of_mul_dvd_mul_left
          (by omega : 0 < 2) (by rw [show 2 * 126 = 252 by decide]; exact hqr1)
      rcases hdvd_1 with ⟨c1, hc1⟩
      have hc1_lt : c1 < 2 := by omega
      have hc0_cases : c0 = 0 ∨ c0 = 1 := by omega
      have hc1_cases : c1 = 0 ∨ c1 = 1 := by omega
      rcases hc0_cases with rfl | rfl
      · rcases hc1_cases with rfl | rfl
        · exact hr_not_all0 ⟨(by omega : r0 = 0), (by omega : r1 = 0)⟩
        · have hrv_0 : r0 = 0 := by omega
          have hrv_1 : r1 = 126 := by omega
          simp only [hrv_0, hrv_1, Nat.cast_zero, zero_zsmul, zero_add, Nat.cast_ofNat] at hr_sum0
          exact hnz_q2_0_1 hr_sum0
      · rcases hc1_cases with rfl | rfl
        · have hrv_0 : r0 = 3 := by omega
          have hrv_1 : r1 = 0 := by omega
          simp only [hrv_0, hrv_1, Nat.cast_zero, zero_zsmul, add_zero, Nat.cast_ofNat] at hr_sum0
          exact hnz_q2_1_0 hr_sum0
        · have hrv_0 : r0 = 3 := by omega
          have hrv_1 : r1 = 126 := by omega
          simp only [hrv_0, hrv_1, Nat.cast_ofNat] at hr_sum0
          exact hnz_q2_1_1 hr_sum0
    · -- q = 3, q_rk = 2
      have hdvd_0 : 2 ∣ r0 := Nat.dvd_of_mul_dvd_mul_left
          (by omega : 0 < 3) (by rw [show 3 * 2 = 6 by decide]; exact hqr0)
      rcases hdvd_0 with ⟨c0, hc0⟩
      have hc0_lt : c0 < 3 := by omega
      have hdvd_1 : 84 ∣ r1 := Nat.dvd_of_mul_dvd_mul_left
          (by omega : 0 < 3) (by rw [show 3 * 84 = 252 by decide]; exact hqr1)
      rcases hdvd_1 with ⟨c1, hc1⟩
      have hc1_lt : c1 < 3 := by omega
      have hc0_cases : c0 = 0 ∨ c0 = 1 ∨ c0 = 2 := by omega
      have hc1_cases : c1 = 0 ∨ c1 = 1 ∨ c1 = 2 := by omega
      rcases hc0_cases with rfl | rfl | rfl
      · rcases hc1_cases with rfl | rfl | rfl
        · exact hr_not_all0 ⟨(by omega : r0 = 0), (by omega : r1 = 0)⟩
        · have hrv_0 : r0 = 0 := by omega
          have hrv_1 : r1 = 84 := by omega
          simp only [hrv_0, hrv_1, Nat.cast_zero, zero_zsmul, zero_add, Nat.cast_ofNat] at hr_sum0
          exact hnz_q3_0_1 hr_sum0
        · have hrv_0 : r0 = 0 := by omega
          have hrv_1 : r1 = 168 := by omega
          simp only [hrv_0, hrv_1, Nat.cast_zero, zero_zsmul, zero_add, Nat.cast_ofNat] at hr_sum0
          exact hnz_q3_0_2 hr_sum0
      · rcases hc1_cases with rfl | rfl | rfl
        · have hrv_0 : r0 = 2 := by omega
          have hrv_1 : r1 = 0 := by omega
          simp only [hrv_0, hrv_1, Nat.cast_zero, zero_zsmul, add_zero, Nat.cast_ofNat] at hr_sum0
          exact hnz_q3_1_0 hr_sum0
        · have hrv_0 : r0 = 2 := by omega
          have hrv_1 : r1 = 84 := by omega
          simp only [hrv_0, hrv_1, Nat.cast_ofNat] at hr_sum0
          exact hnz_q3_1_1 hr_sum0
        · have hrv_0 : r0 = 2 := by omega
          have hrv_1 : r1 = 168 := by omega
          simp only [hrv_0, hrv_1, Nat.cast_ofNat] at hr_sum0
          exact hnz_q3_1_2 hr_sum0
      · rcases hc1_cases with rfl | rfl | rfl
        · have hrv_0 : r0 = 4 := by omega
          have hrv_1 : r1 = 0 := by omega
          simp only [hrv_0, hrv_1, Nat.cast_zero, zero_zsmul, add_zero, Nat.cast_ofNat] at hr_sum0
          exact hnz_q3_2_0 hr_sum0
        · have hrv_0 : r0 = 4 := by omega
          have hrv_1 : r1 = 84 := by omega
          simp only [hrv_0, hrv_1, Nat.cast_ofNat] at hr_sum0
          exact hnz_q3_2_1 hr_sum0
        · have hrv_0 : r0 = 4 := by omega
          have hrv_1 : r1 = 168 := by omega
          simp only [hrv_0, hrv_1, Nat.cast_ofNat] at hr_sum0
          exact hnz_q3_2_2 hr_sum0
    · -- q = 7, q_rk = 1
      have hr0_z : r0 = 0 := by
        have hcop : Nat.Coprime 6 7 := by decide
        exact Nat.eq_zero_of_dvd_of_lt (hcop.dvd_of_dvd_mul_left hqr0) hr0_lt
      have hdvd_1 : 36 ∣ r1 := Nat.dvd_of_mul_dvd_mul_left
          (by omega : 0 < 7) (by rw [show 7 * 36 = 252 by decide]; exact hqr1)
      rcases hdvd_1 with ⟨c1, hc1⟩
      have hc1_lt : c1 < 7 := by omega
      have hc_pos : 0 < c1 := by
        by_contra h0c; apply hr_not_all0; exact ⟨hr0_z, by omega⟩
      have hr_last0 : (r1 : ℤ) • g1 = 0 := by
        simp only [hr0_z, Nat.cast_zero, zero_zsmul, zero_add] at hr_sum0; exact hr_sum0
      have hinv : ∀ u < 7, 0 < u → ∃ k < 7, (k * u) % 7 = 1 := by decide
      rcases hinv c1 hc1_lt hc_pos with ⟨k, _, hk⟩
      have h1 : (36 : ℤ) • g1 = 0 := by
        have hkm : k * c1 = 7 * ((k * c1) / 7) + 1 := by linarith [Nat.div_add_mod (k * c1) 7]
        have h2 : (k : ℤ) • ((r1 : ℤ) • g1) = (((k * c1) / 7 : ℕ) : ℤ) • ((252 : ℤ) • g1) +
            (36 : ℤ) • g1 := by
          have hrc : (r1 : ℤ) = (c1 : ℤ) * (36 : ℤ) := by
            exact_mod_cast (by linarith : r1 = c1 * 36)
          have hkmz : (k : ℤ) * (c1 : ℤ) = (7 : ℤ) * (((k * c1) / 7 : ℕ) : ℤ) + 1 := by
            exact_mod_cast hkm
          have hqs_eq : (7 : ℤ) * (36 : ℤ) = (252 : ℤ) := by decide
          have hsc : (k : ℤ) * (r1 : ℤ) = (((k * c1) / 7 : ℕ) : ℤ) * (252 : ℤ) + (36 : ℤ) := by
            calc (k : ℤ) * (r1 : ℤ) = ((k : ℤ) * (c1 : ℤ)) * (36 : ℤ) := by rw [hrc]; ring
              _ = ((7 : ℤ) * (((k * c1) / 7 : ℕ) : ℤ) + 1) * (36 : ℤ) := by rw [hkmz]
              _ = (((k * c1) / 7 : ℕ) : ℤ) * ((7 : ℤ) * (36 : ℤ)) + (36 : ℤ) := by ring
              _ = (((k * c1) / 7 : ℕ) : ℤ) * (252 : ℤ) + (36 : ℤ) := by rw [hqs_eq]
          rw [← mul_zsmul, hsc, add_zsmul, mul_zsmul]
        rw [hr_last0, smul_zero, hord1, smul_zero, zero_add] at h2; exact h2.symm
      exact hnz_q7 h1
  have hinj : ∀ u0 u1 v0 v1 : ℕ, u0 < 6 → u1 < 252 → v0 < 6 → v1 < 252 →
      (u0 : ℤ) • g0 + (u1 : ℤ) • g1 = (v0 : ℤ) • g0 + (v1 : ℤ) • g1 → u0 = v0 ∧ u1 = v1 := by
    intro u0 u1 v0 v1 hu0 hu1 hv0 hv1 heq
    set d0 := (((u0 : ℤ) - (v0 : ℤ)) % (6 : ℤ)).toNat
    have hd0_lt : d0 < 6 := by
      have := Int.emod_nonneg ((u0 : ℤ) - (v0 : ℤ)) (by omega : (6 : ℤ) ≠ 0)
      have := Int.emod_lt_of_pos ((u0 : ℤ) - (v0 : ℤ)) (by omega : (0 : ℤ) < 6); omega
    have hd0_smul : ((u0 : ℤ) - (v0 : ℤ)) • g0 = (d0 : ℤ) • g0 := by
      have hnn := Int.emod_nonneg ((u0 : ℤ) - (v0 : ℤ)) (by omega : (6 : ℤ) ≠ 0)
      have hca : (d0 : ℤ) = ((u0 : ℤ) - (v0 : ℤ)) % (6 : ℤ) := Int.toNat_of_nonneg hnn
      have hdiv := Int.mul_ediv_add_emod ((u0 : ℤ) - (v0 : ℤ)) (6 : ℤ)
      rw [← hdiv, add_zsmul, mul_comm (6 : ℤ), mul_zsmul, hord0, smul_zero, zero_add, hca]
    set d1 := (((u1 : ℤ) - (v1 : ℤ)) % (252 : ℤ)).toNat
    have hd1_lt : d1 < 252 := by
      have := Int.emod_nonneg ((u1 : ℤ) - (v1 : ℤ)) (by omega : (252 : ℤ) ≠ 0)
      have := Int.emod_lt_of_pos ((u1 : ℤ) - (v1 : ℤ)) (by omega : (0 : ℤ) < 252); omega
    have hd1_smul : ((u1 : ℤ) - (v1 : ℤ)) • g1 = (d1 : ℤ) • g1 := by
      have hnn := Int.emod_nonneg ((u1 : ℤ) - (v1 : ℤ)) (by omega : (252 : ℤ) ≠ 0)
      have hca : (d1 : ℤ) = ((u1 : ℤ) - (v1 : ℤ)) % (252 : ℤ) := Int.toNat_of_nonneg hnn
      have hdiv := Int.mul_ediv_add_emod ((u1 : ℤ) - (v1 : ℤ)) (252 : ℤ)
      rw [← hdiv, add_zsmul, mul_comm (252 : ℤ), mul_zsmul, hord1, smul_zero, zero_add, hca]
    have hd_sum0 : (d0 : ℤ) • g0 + (d1 : ℤ) • g1 = 0 := by
      have hsub : ((u0 : ℤ) • g0 + (u1 : ℤ) • g1) - ((v0 : ℤ) • g0 + (v1 : ℤ) • g1) = 0 :=
          sub_eq_zero.mpr heq
      have hlin : ((u0 : ℤ) • g0 + (u1 : ℤ) • g1) - ((v0 : ℤ) • g0 + (v1 : ℤ) • g1) =
          ((u0 : ℤ) - (v0 : ℤ)) • g0 + ((u1 : ℤ) - (v1 : ℤ)) • g1 := by module
      rw [hlin, hd0_smul, hd1_smul] at hsub; exact hsub
    rcases hker d0 d1 hd0_lt hd1_lt hd_sum0 with ⟨hdz0, hdz1⟩
    refine ⟨?_, ?_⟩
    · have hnn := Int.emod_nonneg ((u0 : ℤ) - (v0 : ℤ)) (by omega : (6 : ℤ) ≠ 0)
      have hmod0 : ((u0 : ℤ) - (v0 : ℤ)) % (6 : ℤ) = 0 := by omega
      rcases Int.dvd_of_emod_eq_zero hmod0 with ⟨k, hk⟩; omega
    · have hnn := Int.emod_nonneg ((u1 : ℤ) - (v1 : ℤ)) (by omega : (252 : ℤ) ≠ 0)
      have hmod0 : ((u1 : ℤ) - (v1 : ℤ)) % (252 : ℤ) = 0 := by omega
      rcases Int.dvd_of_emod_eq_zero hmod0 with ⟨k, hk⟩; omega
  let stepAdd (a b : Sieve45Div) (w : Nat) : Sieve45Div :=
    match Nat.beq w 0 with
    | true => sieve45Add 977 a b
    | false =>
      match a, b with
      | some (some (Sum.inr a2)), some (some (Sum.inr b2)) =>
        let r := sieve45HarleyWit 977 a2 b2 w
        match Nat.beq r.1 977 with | true => s45Invalid | false => s45Div2ToDiv r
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
      cases hrp : Nat.beq (sieve45HarleyWit 977 a2 b2 w).1 977 with
      | true => simp only [hrp] at hne; exact absurd rfl hne
      | false =>
        simp only [hrp] at hne ⊢
        have hnep : (sieve45HarleyWit 977 a2 b2 w).1 ≠ 977 := fun heq => by
            rw [heq, Nat.beq_refl] at hrp; cases hrp
        exact hM.2.2.2.2.2.2.2.2.2.1 a2 b2 w hva hvb hnep
  let chkChain (step : Sieve45Div) : List (Sieve45Div × Nat) → Sieve45Div → Bool := fun l =>
    List.rec (fun _ => true) (fun hd _ ih cur =>
      let nxt := stepAdd cur step hd.2
      sieve45DivCanonical 977 hd.1 && sieve45DivEq nxt hd.1 && ih hd.1) l
  have hchkChain : ∀ (step : Sieve45Div) (g : J45 (ZMod 977)), valid step → toJ step = g →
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
      have hne : stepAdd cur step hd.2 ≠ s45Invalid := by rw [heq]; exact hComb.2.1 977 _ hchk.1.1
      rcases hstepAdd cur step hd.2 hvc hvs hne with ⟨hvn, hjn⟩
      rw [heq] at hvn hjn
      have hjn' : toJ hd.1 = ((k + 1 : ℕ) : ℤ) • g := by
        rw [hjn, hjc, hjs]; push_cast; rw [add_zsmul, one_zsmul]
      cases i with
      | zero => simpa using And.intro hvn hjn'
      | succ i' =>
        have hrec := ih hd.1 (k + 1) hchk.2 hvn hjn' i' (by simpa using hi)
        simpa [Nat.add_assoc, Nat.add_comm 1 i'] using hrec
  let babyTail : List (Sieve45Div × Nat) := [(s45Deg2 66 351 240 513, 0), (s45Deg2 1 361 946 132,
      0), (s45Deg2 240 961 150 417, 857), (s45Deg2 831 148 334 653, 110), (s45Deg2 688 507 248 74,
      448), (s45Deg2 558 15 884 660, 207), (s45Deg2 356 531 195 494, 450), (s45Deg2 35 973 82 718,
      690), (s45Deg2 294 535 852 144, 300), (s45Deg2 325 950 510 722, 416),
      (s45Deg2 845 973 166 846, 973), (s45Deg2 393 340 574 220, 354), (s45Deg2 132 268 268 914,
      605), (s45Deg2 375 395 645 617, 266), (s45Deg2 912 954 728 586, 871)]
  have hbaby_chk : chkChain (s45Deg2 66 351 240 513) babyTail s45Zero = true := by decide +kernel
  let getBaby (i : Nat) : Sieve45Div := match i with
  | 0 => s45Zero | j + 1 => (babyTail.getD j (s45Zero, 0)).1
  have hgetBaby : ∀ i : ℕ, i < 16 → valid (getBaby i) ∧ toJ (getBaby i) = (i : ℤ) • g1 := by
    intro i hi; cases i with
    | zero => exact ⟨hM.1, by simp only [getBaby, hM.2.1, Nat.cast_zero, zero_zsmul]⟩
    | succ j =>
      have h0z : toJ s45Zero = ((0 : ℕ) : ℤ) • g1 := by rw [hM.2.1, Nat.cast_zero, zero_zsmul]
      have := hchkChain (s45Deg2 66 351 240 513) g1 hvg1 rfl babyTail s45Zero 0 hbaby_chk hM.1 h0z j
          (by simp only [babyTail, List.length_cons, List.length_nil]; omega)
      simpa only [getBaby, Nat.zero_add] using this
  have hstepB_chk : (sieve45DivCanonical 977 (s45Deg2 409 604 16 613) && sieve45DivEq (stepAdd
      (getBaby 15) (s45Deg2 66 351 240 513) 23) (s45Deg2 409 604 16 613)) = true := by
        decide +kernel
  have hstepB_ok : valid (s45Deg2 409 604 16 613) ∧ toJ (s45Deg2 409 604 16 613) = (16 : ℤ) • g1 :=
      by
    simp only [Bool.and_eq_true] at hstepB_chk
    have heq := hComb.1 _ _ hstepB_chk.2
    have hne : stepAdd (getBaby 15) (s45Deg2 66 351 240 513) 23 ≠ s45Invalid := by
      rw [heq]; exact hComb.2.1 977 _ hstepB_chk.1
    rcases hgetBaby 15 (by omega) with ⟨hvb, hjb⟩
    rcases hstepAdd (getBaby 15) (s45Deg2 66 351 240 513) 23 hvb hvg1 hne with ⟨hv, hj⟩
    rw [heq] at hv hj; refine ⟨hv, ?_⟩; rw [hj, hjb]; module
  let giantTail : List (Sieve45Div × Nat) := [(s45Deg2 409 604 16 613, 0),
      (s45Deg2 801 275 689 814, 0), (s45Deg2 736 327 280 677, 446), (s45Deg2 97 251 819 174, 605),
      (s45Deg2 502 44 367 628, 315), (s45Deg2 555 381 431 137, 230), (s45Deg2 955 584 492 60, 77),
      (s45Deg2 692 766 279 212, 484), (s45Deg2 388 97 708 528, 81), (s45Deg2 968 558 549 217, 657),
      (s45Deg2 193 537 704 400, 239), (s45Deg2 61 959 810 481, 482), (s45Deg2 476 504 814 125,
      135), (s45Deg2 262 719 98 575, 410), (s45Deg2 393 340 403 757, 565)]
  have hgiant_chk : chkChain (s45Deg2 409 604 16 613) giantTail s45Zero = true := by decide +kernel
  let getGiant (j : Nat) : Sieve45Div := match j with
  | 0 => s45Zero | k + 1 => (giantTail.getD k (s45Zero, 0)).1
  have hgetGiant : ∀ j : ℕ, j < 16 → valid (getGiant j) ∧ toJ (getGiant j) =
      ((16 * j : ℕ) : ℤ) • g1 := by
    intro j hj; cases j with
    | zero => exact ⟨hM.1, by simp only [getGiant, hM.2.1, mul_zero, Nat.cast_zero, zero_zsmul]⟩
    | succ k =>
      have h0z : toJ s45Zero = ((0 : ℕ) : ℤ) • ((16 : ℤ) • g1) := by
        rw [hM.2.1, Nat.cast_zero, zero_zsmul]
      have h1 :=
          hchkChain (s45Deg2 409 604 16 613) ((16 : ℤ) • g1) hstepB_ok.1 hstepB_ok.2 giantTail
          s45Zero 0 hgiant_chk hM.1 h0z k
          (by simp only [giantTail, List.length_cons, List.length_nil]; omega)
      refine ⟨h1.1, ?_⟩; simp only [getGiant]; rw [h1.2]; push_cast; module
  let extTail0 : List (Sieve45Div × Nat) := [(s45Deg2 189 399 196 685, 0),
      (s45Deg2 180 286 182 402, 0), (s45Deg2 726 701 0 0, 961), (s45Deg2 180 286 795 575, 543),
      (s45Deg2 189 399 781 292, 433)]
  have hext_chk0 : chkChain (s45Deg2 189 399 196 685) extTail0 s45Zero = true := by decide +kernel
  let getExt0 (i : Nat) : Sieve45Div := match i with
  | 0 => s45Zero | k + 1 => (extTail0.getD k (s45Zero, 0)).1
  have hgetExt0 : ∀ i : ℕ, i < 6 → valid (getExt0 i) ∧ toJ (getExt0 i) = (i : ℤ) • g0 := by
    intro i hi; cases i with
    | zero => exact ⟨hM.1, by simp only [getExt0, hM.2.1, Nat.cast_zero, zero_zsmul]⟩
    | succ k =>
      have h0z : toJ s45Zero = ((0 : ℕ) : ℤ) • g0 := by rw [hM.2.1, Nat.cast_zero, zero_zsmul]
      have :=
          hchkChain (s45Deg2 189 399 196 685) g0 hvg0 rfl extTail0 s45Zero 0 hext_chk0 hM.1 h0z k
          (by simp only [extTail0, List.length_cons, List.length_nil]; omega)
      simpa only [getExt0, Nat.zero_add] using this
  let bst : Sieve45NatBST :=
      BinaryTree.node 465954693269 (BinaryTree.node 212845049647 (BinaryTree.node 125771896503
      (BinaryTree.node 50503393978 (BinaryTree.node 26097266483 (BinaryTree.node 9428580721
      (BinaryTree.node 3569610502 (BinaryTree.node 2020001343 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.nil)) (BinaryTree.node 17347523924 (BinaryTree.node 12645654688 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node 37310424894 (BinaryTree.node 33307870947
      (BinaryTree.node 32025988480 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))
      (BinaryTree.node 48194443808 (BinaryTree.nil) (BinaryTree.nil)))) (BinaryTree.node 64003239372
      (BinaryTree.node 58471432452 (BinaryTree.node 55025919327 (BinaryTree.node 54649669549
      (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 60311160036
      (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node 91227934673 (BinaryTree.node 71029635190
      (BinaryTree.node 68144233802 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))
      (BinaryTree.node 98135574990 (BinaryTree.nil) (BinaryTree.nil))))) (BinaryTree.node
      161741950190 (BinaryTree.node 141318484225 (BinaryTree.node 135105512179 (BinaryTree.node
      132004948680 (BinaryTree.node 128175481442 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.nil)) (BinaryTree.node 135516977669 (BinaryTree.nil) (BinaryTree.nil)))
      (BinaryTree.node 149863951107 (BinaryTree.node 141990600454 (BinaryTree.node 141700856468
      (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 154847672408
      (BinaryTree.nil) (BinaryTree.nil)))) (BinaryTree.node 178639238802 (BinaryTree.node
      167344826055 (BinaryTree.node 164215023964 (BinaryTree.node 163332172902 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 170004592641 (BinaryTree.nil)
      (BinaryTree.nil))) (BinaryTree.node 203597210455 (BinaryTree.node 200013747962
      (BinaryTree.node 182833230170 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))
      (BinaryTree.node 204162728524 (BinaryTree.nil) (BinaryTree.nil)))))) (BinaryTree.node
      333951363008 (BinaryTree.node 276612038212 (BinaryTree.node 256136975412 (BinaryTree.node
      242439666519 (BinaryTree.node 230916765080 (BinaryTree.node 217629052777 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 255625865792 (BinaryTree.node
      252966924746 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node
      267802662660 (BinaryTree.node 264558405429 (BinaryTree.node 257251701324 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 269598919591 (BinaryTree.nil)
      (BinaryTree.nil)))) (BinaryTree.node 299995222939 (BinaryTree.node 294981542072
      (BinaryTree.node 280420979340 (BinaryTree.node 279444815746 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.nil)) (BinaryTree.node 299447336258 (BinaryTree.nil) (BinaryTree.nil)))
      (BinaryTree.node 326051877427 (BinaryTree.node 325354464705 (BinaryTree.node 319407337667
      (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 327095683853
      (BinaryTree.nil) (BinaryTree.nil))))) (BinaryTree.node 412426853242 (BinaryTree.node
      380727473855 (BinaryTree.node 373703400988 (BinaryTree.node 348932053493 (BinaryTree.node
      339111227151 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node
      375093839916 (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node 395674419315
      (BinaryTree.node 394640486791 (BinaryTree.node 384091608996 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.nil)) (BinaryTree.node 405605586415 (BinaryTree.nil) (BinaryTree.nil))))
      (BinaryTree.node 441268712653 (BinaryTree.node 429175308396 (BinaryTree.node 427308376737
      (BinaryTree.node 421445772428 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))
      (BinaryTree.node 435388547446 (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node
      447307508789 (BinaryTree.node 442201099990 (BinaryTree.node 441531657296 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 451661203276 (BinaryTree.nil)
      (BinaryTree.nil))))))) (BinaryTree.node 742055731399 (BinaryTree.node 612065116083
      (BinaryTree.node 527969674224 (BinaryTree.node 502752643438 (BinaryTree.node 482886655226
      (BinaryTree.node 470530248316 (BinaryTree.node 469859532294 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.nil)) (BinaryTree.node 499634531740 (BinaryTree.node 490614761884 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node 517419643003 (BinaryTree.node
      516386065713 (BinaryTree.node 512120504165 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.nil)) (BinaryTree.node 525949053318 (BinaryTree.nil) (BinaryTree.nil))))
      (BinaryTree.node 572922231221 (BinaryTree.node 563128361093 (BinaryTree.node 545507868146
      (BinaryTree.node 536519022889 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))
      (BinaryTree.node 571685190140 (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node
      586706413963 (BinaryTree.node 578110335918 (BinaryTree.node 572949832513 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 592654627323 (BinaryTree.nil)
      (BinaryTree.nil))))) (BinaryTree.node 656434501950 (BinaryTree.node 631639924890
      (BinaryTree.node 622876706674 (BinaryTree.node 618952655401 (BinaryTree.node 617079716890
      (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 628064425304
      (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node 654809211708 (BinaryTree.node
      637844700981 (BinaryTree.node 632616727630 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.nil)) (BinaryTree.node 655924265540 (BinaryTree.nil) (BinaryTree.nil))))
      (BinaryTree.node 699215756307 (BinaryTree.node 669668906658 (BinaryTree.node 669621938947
      (BinaryTree.node 661716683660 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))
      (BinaryTree.node 681145185684 (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node
      726453667715 (BinaryTree.node 715745294776 (BinaryTree.node 712047921316 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 729228538466 (BinaryTree.nil)
      (BinaryTree.nil)))))) (BinaryTree.node 813925417742 (BinaryTree.node 776955629533
      (BinaryTree.node 761480282021 (BinaryTree.node 748729536138 (BinaryTree.node 747475215620
      (BinaryTree.node 744716509459 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))
      (BinaryTree.node 750319804054 (BinaryTree.node 749009606335 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.nil))) (BinaryTree.node 774897717219 (BinaryTree.node 770742543057
      (BinaryTree.node 770070682454 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))
      (BinaryTree.node 776544291025 (BinaryTree.nil) (BinaryTree.nil)))) (BinaryTree.node
      783885359876 (BinaryTree.node 780939754985 (BinaryTree.node 780078485646 (BinaryTree.node
      780055686418 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node
      783072210192 (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node 795102386359
      (BinaryTree.node 790151823935 (BinaryTree.node 786288782981 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.nil)) (BinaryTree.node 811679834924 (BinaryTree.nil) (BinaryTree.nil)))))
      (BinaryTree.node 853590271336 (BinaryTree.node 841030997968 (BinaryTree.node 820833630171
      (BinaryTree.node 820618489956 (BinaryTree.node 820050397406 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.nil)) (BinaryTree.node 837107172844 (BinaryTree.nil) (BinaryTree.nil)))
      (BinaryTree.node 844459013389 (BinaryTree.node 843916678914 (BinaryTree.node 842812376397
      (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 848057178088
      (BinaryTree.nil) (BinaryTree.nil)))) (BinaryTree.node 885963716495 (BinaryTree.node
      863866201120 (BinaryTree.node 861557139988 (BinaryTree.node 857034548533 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 874751170580 (BinaryTree.nil)
      (BinaryTree.nil))) (BinaryTree.node 899414550036 (BinaryTree.node 896556973682
      (BinaryTree.node 894714308622 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))
      (BinaryTree.node 902632910587 (BinaryTree.nil) (BinaryTree.nil)))))))
  let bstW : BinaryTree (Nat × Nat × Nat × Nat × Nat) := BinaryTree.node (465954693269, 4, 7, 667,
      0) (BinaryTree.node (212845049647, 3, 221, 973, 762) (BinaryTree.node (125771896503, 0, 177,
      0, 642) (BinaryTree.node (50503393978, 3, 8, 696, 0) (BinaryTree.node (26097266483, 0, 150,
      0, 844) (BinaryTree.node (9428580721, 2, 68, 543, 573) (BinaryTree.node (3569610502, 0, 212,
      0, 489) (BinaryTree.node (2020001343, 0, 222, 0,
      236) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (17347523924, 5,
      54, 708, 865) (BinaryTree.node (12645654688, 2, 165, 713,
      180) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node (37310424894, 2,
      111, 456, 768) (BinaryTree.node (33307870947, 1, 34, 718, 827) (BinaryTree.node (32025988480,
      4, 80, 293,
      0) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (48194443808, 0, 55,
      0, 859) (BinaryTree.nil) (BinaryTree.nil)))) (BinaryTree.node (64003239372, 2, 197, 614,
      718) (BinaryTree.node (58471432452, 0, 86, 0, 172) (BinaryTree.node (55025919327, 3, 144,
      445, 0) (BinaryTree.node (54649669549, 3, 32, 321,
      0) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (60311160036, 0,
      169, 0, 59) (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node (91227934673, 0, 163, 0,
      903) (BinaryTree.node (71029635190, 1, 227, 525, 702) (BinaryTree.node (68144233802, 1, 29,
      351, 50) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (98135574990,
      5, 29, 20, 50) (BinaryTree.nil) (BinaryTree.nil))))) (BinaryTree.node (161741950190, 1, 194,
      206, 496) (BinaryTree.node (141318484225, 4, 158, 836, 532) (BinaryTree.node (135105512179,
      0, 9, 0, 0) (BinaryTree.node (132004948680, 5, 36, 288, 553) (BinaryTree.node (128175481442,
      0, 96, 0,
      0) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (135516977669, 4,
      114, 144, 683) (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node (149863951107, 3, 23,
      179, 915) (BinaryTree.node (141990600454, 4, 167, 588, 223) (BinaryTree.node (141700856468,
      3, 151, 779,
      594) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (154847672408, 5,
      178, 510, 462) (BinaryTree.nil) (BinaryTree.nil)))) (BinaryTree.node (178639238802, 4, 135,
      174, 633) (BinaryTree.node (167344826055, 5, 177, 754, 642) (BinaryTree.node (164215023964,
      4, 74, 579, 766) (BinaryTree.node (163332172902, 2, 44, 525,
      716) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (170004592641, 0,
      164, 0, 75) (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node (203597210455, 2, 219, 17,
      858) (BinaryTree.node (200013747962, 4, 202, 149, 789) (BinaryTree.node (182833230170, 0,
      152, 0,
      117) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (204162728524, 1,
      219, 431, 858) (BinaryTree.nil) (BinaryTree.nil)))))) (BinaryTree.node (333951363008, 0, 223,
      0, 312) (BinaryTree.node (276612038212, 5, 6, 569, 0) (BinaryTree.node (256136975412, 4, 129,
      716, 355) (BinaryTree.node (242439666519, 1, 122, 802, 918) (BinaryTree.node (230916765080,
      2, 241, 491, 877) (BinaryTree.node (217629052777, 5, 73, 896,
      718) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (255625865792, 3,
      149, 972, 506) (BinaryTree.node (252966924746, 0, 114, 0,
      683) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node (267802662660, 1,
      161, 66, 229) (BinaryTree.node (264558405429, 0, 70, 0, 560) (BinaryTree.node (257251701324,
      1, 201, 70,
      312) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (269598919591, 1,
      133, 753, 278) (BinaryTree.nil) (BinaryTree.nil)))) (BinaryTree.node (299995222939, 3, 237,
      1, 614) (BinaryTree.node (294981542072, 2, 234, 816, 380) (BinaryTree.node (280420979340, 0,
      61, 0, 381) (BinaryTree.node (279444815746, 3, 3, 151,
      0) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (299447336258, 3,
      205, 18, 265) (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node (326051877427, 0, 172, 0,
      667) (BinaryTree.node (325354464705, 2, 158, 70, 532) (BinaryTree.node (319407337667, 1, 20,
      758, 679) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (327095683853,
      4, 115, 969, 295) (BinaryTree.nil) (BinaryTree.nil))))) (BinaryTree.node (412426853242, 1,
      150, 917, 844) (BinaryTree.node (380727473855, 2, 191, 928,
      17) (BinaryTree.node (373703400988, 0, 176, 0, 0) (BinaryTree.node (348932053493, 3, 248,
      802, 87) (BinaryTree.node (339111227151, 0, 146, 0,
      406) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (375093839916, 2,
      222, 944, 236) (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node (395674419315, 4, 73,
      198, 718) (BinaryTree.node (394640486791, 0, 36, 0, 553) (BinaryTree.node (384091608996, 0,
      85, 0,
      357) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (405605586415, 5,
      125, 41, 249) (BinaryTree.nil) (BinaryTree.nil)))) (BinaryTree.node (441268712653, 3, 131,
      318, 356) (BinaryTree.node (429175308396, 5, 133, 532, 278) (BinaryTree.node (427308376737,
      3, 175, 927, 661) (BinaryTree.node (421445772428, 5, 30, 268,
      248) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (435388547446, 4,
      82, 390, 661) (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node (447307508789, 1, 162,
      606, 258) (BinaryTree.node (442201099990, 2, 250, 164, 604) (BinaryTree.node (441531657296,
      3, 68, 362,
      573) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (451661203276, 5,
      14, 275, 0) (BinaryTree.nil) (BinaryTree.nil))))))) (BinaryTree.node (742055731399, 0, 88, 0,
      530) (BinaryTree.node (612065116083, 3, 15, 976, 0) (BinaryTree.node (527969674224, 0, 167,
      0, 223) (BinaryTree.node (502752643438, 5, 114, 23, 683) (BinaryTree.node (482886655226, 1,
      119, 445, 113) (BinaryTree.node (470530248316, 3, 184, 615,
      826) (BinaryTree.node (469859532294, 4, 2, 813,
      0) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (499634531740, 5,
      102, 60, 227) (BinaryTree.node (490614761884, 1, 222, 709,
      236) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node (517419643003, 0,
      216, 0, 773) (BinaryTree.node (516386065713, 2, 179, 779, 4) (BinaryTree.node (512120504165,
      4, 169, 563,
      59) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (525949053318, 1,
      242, 806, 293) (BinaryTree.nil) (BinaryTree.nil)))) (BinaryTree.node (572922231221, 2, 124,
      207, 712) (BinaryTree.node (563128361093, 3, 4, 175, 0) (BinaryTree.node (545507868146, 2,
      207, 962, 492) (BinaryTree.node (536519022889, 3, 157, 766,
      749) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (571685190140, 0,
      16, 0, 0) (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node (586706413963, 4, 94, 907,
      142) (BinaryTree.node (578110335918, 0, 29, 0, 50) (BinaryTree.node (572949832513, 0, 106, 0,
      881) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (592654627323, 5,
      232, 219, 94) (BinaryTree.nil) (BinaryTree.nil))))) (BinaryTree.node (656434501950, 3, 103,
      5, 716) (BinaryTree.node (631639924890, 0, 191, 0, 17) (BinaryTree.node (622876706674, 4, 9,
      24, 0) (BinaryTree.node (618952655401, 1, 213, 332, 225) (BinaryTree.node (617079716890, 4,
      18, 161,
      7) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (628064425304, 4,
      140, 938, 745) (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node (654809211708, 5, 51,
      907, 223) (BinaryTree.node (637844700981, 5, 211, 923, 108) (BinaryTree.node (632616727630,
      3, 249, 826,
      843) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (655924265540, 2,
      123, 261, 671) (BinaryTree.nil) (BinaryTree.nil)))) (BinaryTree.node (699215756307, 3, 31, 4,
      243) (BinaryTree.node (669668906658, 0, 8, 0, 0) (BinaryTree.node (669621938947, 5, 130, 175,
      945) (BinaryTree.node (661716683660, 4, 200, 940,
      922) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (681145185684, 4,
      11, 486, 0) (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node (726453667715, 5, 64, 853,
      0) (BinaryTree.node (715745294776, 4, 164, 741, 75) (BinaryTree.node (712047921316, 2, 50,
      828, 609) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (729228538466,
      0, 100, 0, 463) (BinaryTree.nil) (BinaryTree.nil)))))) (BinaryTree.node (813925417742, 1,
      223, 957, 312) (BinaryTree.node (776955629533, 0, 243, 0,
      722) (BinaryTree.node (761480282021, 4, 58, 384, 261) (BinaryTree.node (748729536138, 4, 208,
      452, 0) (BinaryTree.node (747475215620, 4, 63, 227, 719) (BinaryTree.node (744716509459, 1,
      75, 223,
      221) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (750319804054, 5,
      58, 771, 261) (BinaryTree.node (749009606335, 0, 188, 0,
      169) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node (774897717219, 3,
      182, 191, 626) (BinaryTree.node (770742543057, 2, 94, 141,
      142) (BinaryTree.node (770070682454, 2, 85, 389,
      357) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (776544291025, 2,
      138, 833, 881) (BinaryTree.nil) (BinaryTree.nil)))) (BinaryTree.node (783885359876, 0, 156,
      0, 950) (BinaryTree.node (780939754985, 4, 174, 372, 471) (BinaryTree.node (780078485646, 5,
      249, 87, 843) (BinaryTree.node (780055686418, 1, 216, 689,
      773) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (783072210192, 3,
      129, 675, 355) (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node (795102386359, 3, 33,
      593, 798) (BinaryTree.node (790151823935, 4, 97, 363, 473) (BinaryTree.node (786288782981, 0,
      75, 0,
      221) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (811679834924, 0,
      209, 0, 552) (BinaryTree.nil) (BinaryTree.nil))))) (BinaryTree.node (853590271336, 0, 166, 0,
      768) (BinaryTree.node (841030997968, 5, 25, 452, 50) (BinaryTree.node (820833630171, 0, 89,
      0, 64) (BinaryTree.node (820618489956, 3, 29, 54, 50) (BinaryTree.node (820050397406, 5, 93,
      909, 335) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (837107172844,
      1, 178, 125, 462) (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node (844459013389, 2, 28,
      779, 669) (BinaryTree.node (843916678914, 5, 223, 626, 312) (BinaryTree.node (842812376397,
      0, 247, 0,
      298) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (848057178088, 4,
      55, 363, 859) (BinaryTree.nil) (BinaryTree.nil)))) (BinaryTree.node (885963716495, 0, 102, 0,
      227) (BinaryTree.node (863866201120, 0, 197, 0, 718) (BinaryTree.node (861557139988, 3, 244,
      281, 498) (BinaryTree.node (857034548533, 3, 108, 532,
      38) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (874751170580, 4,
      141, 521, 487) (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node (899414550036, 4, 87,
      264, 141) (BinaryTree.node (896556973682, 5, 219, 839, 858) (BinaryTree.node (894714308622,
      1, 198, 269,
      700) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (902632910587, 4,
      184, 434, 826) (BinaryTree.nil) (BinaryTree.nil)))))))
  let chkBST : BinaryTree Nat → BinaryTree (Nat × Nat × Nat × Nat × Nat) → Bool := fun t =>
    @BinaryTree.rec Nat (fun _ => BinaryTree (Nat × Nat × Nat × Nat × Nat) → Bool)
      (fun tw => match tw with | BinaryTree.nil => true | _ => false)
      (fun pk _ _ ihl ihr tw => match tw with
        | BinaryTree.node (pk', c0, c1, w0, w1) lw rw =>
          let d1 := stepAdd (getGiant (c1 / 16)) (getBaby (c1 % 16)) w1
          let dc := stepAdd (getExt0 c0) d1 w0
          Nat.beq pk pk' && Nat.blt c0 6 && Nat.blt c1 252 && Nat.testBit
            0xb4c51188928621401c784441a0420ec200600702a0026111d49201462884c48001012808250d200140729840843282842c800651870601c78810220ca40ad4310320032412100c140821028a1400b0000508945100010700000c3a081811b4820c0d4ac3c220d08880314004050478008220c0220011004610a0308b12002060a3ccb6012550004884680400c2806e494830cc0386004480066a33146566a90013c1131420900312d811c408c1100404510f60084021811110a005070e (c0 * 252 + c1) &&
            sieve45DivCanonical 977 d1 && sieve45DivCanonical 977 dc && Nat.beq (sieve45DivPack 977
              dc) pk && ihl lw && ihr rw
        | BinaryTree.nil => false) t
  have hbstW_ok : chkBST bst bstW = true := by decide +kernel
  have hbst_map : ∀ t tw, chkBST t tw = true → ∀ pk, sieve45BSTMem t pk = true →
      ∃ c0 c1 : ℕ, c0 < 6 ∧ c1 <
        252 ∧ Nat.testBit
        0xb4c51188928621401c784441a0420ec200600702a0026111d49201462884c48001012808250d200140729840843282842c800651870601c78810220ca40ad4310320032412100c140821028a1400b0000508945100010700000c3a081811b4820c0d4ac3c220d08880314004050478008220c0220011004610a0308b12002060a3ccb6012550004884680400c2806e494830cc0386004480066a33146566a90013c1131420900312d811c408c1100404510f60084021811110a005070e (c0 * 252 + c1) = true ∧
        ∃ dc : Sieve45Div, valid dc ∧ toJ dc = (c0 : ℤ) • g0 +
          (c1 : ℤ) • g1 ∧ sieve45DivPack 977 dc = pk := by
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
          have hc0_lt : c0 < 6 := Nat.blt_eq.mp hchk.1.1.1.1.1.1.1.2
          have hc1_lt : c1 < 252 := Nat.blt_eq.mp hchk.1.1.1.1.1.1.2
          rcases hgetGiant (c1 / 16) (by omega) with ⟨hvg, hjg⟩
          rcases hgetBaby (c1 % 16) (Nat.mod_lt _ (by omega)) with ⟨hvb, hjb⟩
          rcases hstepAdd _ _ w1 hvg hvb (hComb.2.1 977 _ hchk.1.1.1.1.2) with ⟨hvd1, hjd1⟩
          rcases hgetExt0 c0 hc0_lt with ⟨hve0, hje0⟩
          rcases hstepAdd _ _ w0 hve0 hvd1 (hComb.2.1 977 _ hchk.1.1.1.2) with ⟨hvd, hjd⟩
          refine ⟨c0, c1, hc0_lt, hc1_lt, hchk.1.1.1.1.1.2, _, hvd, ?_,
              (Nat.eq_of_beq_eq_true hchk.1.1.2).trans hpkv.symm⟩
          have hcast : ((16 * (c1 / 16) : ℕ) : ℤ) + ((c1 % 16 : ℕ) : ℤ) = (c1 : ℤ) := by
            exact_mod_cast Nat.div_add_mod c1 16
          rw [hjd, hje0, hjd1, hjg, hjb, ← add_zsmul, hcast]
        | false =>
          rw [hbeq] at hmem; cases hblt : Nat.blt pk v with
          | true => rw [hblt] at hmem; exact ihl lw hchk.1.2 pk hmem
          | false => rw [hblt] at hmem; exact ihr rw hchk.2 pk hmem
  have hyt_0 : sieve45CheckM1Tree 977 583 391 true bst 652 ([(true,
      0xe2000000fa01d400000010000000000000010d0182008c0069000000000051), (true,
      0x3601220000000000fa000000a600000000014f0000000000da000001e80000), (true,
      0x10e016500f90000004000fc0180000000000050000000410000015c00000000), (true,
      0x11800f90000000000d1000001040000009000fa01900000000000000097)]) = true := by decide +kernel
  have hytlen_0 : sieve45YTreeLen ([(true,
      0xe2000000fa01d400000010000000000000010d0182008c0069000000000051), (true,
      0x3601220000000000fa000000a600000000014f0000000000da000001e80000), (true,
      0x10e016500f90000004000fc0180000000000050000000410000015c00000000), (true,
      0x11800f90000000000d1000001040000009000fa01900000000000000097)]) = 64 := by decide
  have hyt_1 : sieve45CheckM1Tree 977 583 391 true bst 716 ([(true,
      0xca003600ea00a401560000016a016b00c600000000000001de0000008f0000), (true,
      0xa700dc00000029000000000129000000b80000000000000000000000000000), (true,
      0x1f00e300000103003800000000000000bb0000000000d201c100000000013c), (true,
      0x7900000000000001e6009c008e00430000000000000000000000000183)]) = true := by decide +kernel
  have hytlen_1 : sieve45YTreeLen ([(true,
      0xca003600ea00a401560000016a016b00c600000000000001de0000008f0000), (true,
      0xa700dc00000029000000000129000000b80000000000000000000000000000), (true,
      0x1f00e300000103003800000000000000bb0000000000d201c100000000013c), (true,
      0x7900000000000001e6009c008e00430000000000000000000000000183)]) = 64 := by decide
  have hyt_2 : sieve45CheckM1Tree 977 583 391 true bst 780 ([(true,
      0x18700000000013f00000000003601af010601e80000000000af0000007d0000), (true,
      0x9b00000000012f00000158012c011b00780199000000660141018c000001a2), (true,
      0x7e011501d30044018300000000016f000000d700000000019e), (true,
      0x83018b0000000000190000000000000111000000000090015e0000006a)]) = true := by decide +kernel
  have hytlen_2 : sieve45YTreeLen ([(true,
      0x18700000000013f00000000003601af010601e80000000000af0000007d0000), (true,
      0x9b00000000012f00000158012c011b00780199000000660141018c000001a2), (true,
      0x7e011501d30044018300000000016f000000d700000000019e), (true,
      0x83018b0000000000190000000000000111000000000090015e0000006a)]) = 64 := by decide
  have hyt_3 : sieve45CheckM1Tree 977 583 391 true bst 844 ([(true,
      0x94000000db00620000007400000000017900bf0000007900000000000001e4), (true,
      0xb5000000ea0000000001e10080000001240000000000000145), (true,
      0xf50000019d0000000000e40000000001b6000000f500000112014b), (true,
      0x550000009a000000aa00000139010300a700000000004301c90000)]) = true := by decide +kernel
  have hytlen_3 : sieve45YTreeLen ([(true,
      0x94000000db00620000007400000000017900bf0000007900000000000001e4), (true,
      0xb5000000ea0000000001e10080000001240000000000000145), (true,
      0xf50000019d0000000000e40000000001b6000000f500000112014b), (true,
      0x550000009a000000aa00000139010300a700000000004301c90000)]) = 64 := by decide
  have hyt_4 : sieve45CheckM1Tree 977 583 391 true bst 908 ([(true,
      0x1dd01e8002f00d301d0002f002200000000015f0000), (true,
      0x66000000000000000001520050018e000000000020000000000000), (true,
      0x1001b4000001050000015300000049004601890000000000a2000000000012), (true,
      0x1620000008e00000000003d000001600000002c00ad000000000097)]) = true := by decide +kernel
  have hytlen_4 : sieve45YTreeLen ([(true, 0x1dd01e8002f00d301d0002f002200000000015f0000), (true,
      0x66000000000000000001520050018e000000000020000000000000), (true,
      0x1001b4000001050000015300000049004601890000000000a2000000000012), (true,
      0x1620000008e00000000003d000001600000002c00ad000000000097)]) = 64 := by decide
  have hyt_5 : sieve45CheckM1Tree 977 583 391 true bst 972 ([(false, 362), (false, 0), (false, 0),
      (false, 5), (false, 5)]) = true := by decide +kernel
  have hytlen_5 : sieve45YTreeLen ([(false, 362), (false, 0), (false, 0), (false, 5), (false,
      5)]) = 5 := by decide
  have hx_res : ∃ d : Sieve45Div, valid d ∧ toJ d =
      (583 : ℕ) • j45Point x y hy hs ∧ sieve45BSTMem bst (sieve45DivPack 977 d) = true := by
    by_cases hxc_0 : x.val < 716
    · exact hComb.2.2.2.2.2.2.2.2.2 977 583 391 h2 valid toJ hM
        (by
            decide)
              (by
                  decide) true bst 652 ([(true,
                    0xe2000000fa01d400000010000000000000010d0182008c0069000000000051), (true,
                    0x3601220000000000fa000000a600000000014f0000000000da000001e80000), (true,
                    0x10e016500f90000004000fc0180000000000050000000410000015c00000000), (true,
                    0x11800f90000000000d1000001040000009000fa01900000000000000097)]) hyt_0 x y W hy
                    hs (by omega) (by rw [hytlen_0]; omega) hW
    by_cases hxc_1 : x.val < 780
    · exact hComb.2.2.2.2.2.2.2.2.2 977 583 391 h2 valid toJ hM
        (by
            decide)
              (by
                  decide) true bst 716 ([(true,
                    0xca003600ea00a401560000016a016b00c600000000000001de0000008f0000), (true,
                    0xa700dc00000029000000000129000000b80000000000000000000000000000), (true,
                    0x1f00e300000103003800000000000000bb0000000000d201c100000000013c), (true,
                    0x7900000000000001e6009c008e00430000000000000000000000000183)]) hyt_1 x y W hy
                    hs (by omega) (by rw [hytlen_1]; omega) hW
    by_cases hxc_2 : x.val < 844
    · exact hComb.2.2.2.2.2.2.2.2.2 977 583 391 h2 valid toJ hM
        (by
            decide)
              (by
                  decide) true bst 780 ([(true,
                    0x18700000000013f00000000003601af010601e80000000000af0000007d0000), (true,
                    0x9b00000000012f00000158012c011b00780199000000660141018c000001a2), (true,
                    0x7e011501d30044018300000000016f000000d700000000019e), (true,
                    0x83018b0000000000190000000000000111000000000090015e0000006a)]) hyt_2 x y W hy
                    hs (by omega) (by rw [hytlen_2]; omega) hW
    by_cases hxc_3 : x.val < 908
    · exact hComb.2.2.2.2.2.2.2.2.2 977 583 391 h2 valid toJ hM
        (by
            decide)
              (by
                  decide) true bst 844 ([(true,
                    0x94000000db00620000007400000000017900bf0000007900000000000001e4), (true,
                    0xb5000000ea0000000001e10080000001240000000000000145), (true,
                    0xf50000019d0000000000e40000000001b6000000f500000112014b), (true,
                    0x550000009a000000aa00000139010300a700000000004301c90000)]) hyt_3 x y W hy hs
                    (by omega) (by rw [hytlen_3]; omega) hW
    by_cases hxc_4 : x.val < 972
    · exact hComb.2.2.2.2.2.2.2.2.2 977 583 391 h2 valid toJ hM
        (by
            decide)
              (by
                  decide) true bst 908 ([(true, 0x1dd01e8002f00d301d0002f002200000000015f0000),
                    (true, 0x66000000000000000001520050018e000000000020000000000000), (true,
                    0x1001b4000001050000015300000049004601890000000000a2000000000012), (true,
                    0x1620000008e00000000003d000001600000002c00ad000000000097)]) hyt_4 x y W hy hs
                    (by omega) (by rw [hytlen_4]; omega) hW
    exact hComb.2.2.2.2.2.2.2.2.2 977 583 391 h2 valid toJ hM
        (by
            decide)
              (by
                  decide) true bst 972 ([(false, 362), (false, 0), (false, 0), (false, 5), (false,
                    5)]) hyt_5 x y W hy hs (by omega) (by rw [hytlen_5]; omega) hW
  rcases hx_res with ⟨d, hvd, hjd, hmem⟩
  rcases hbst_map bst bstW hbstW_ok (sieve45DivPack 977 d) hmem with ⟨c0, c1, hc0, hc1, hbit, dc,
      hvdc, hjdc, hpk⟩
  have hd_eq : dc = d :=
      hComb.2.2.2.2.2.2.2.2.1 977 dc d (hM.2.2.2.2.2.2.1 dc hvdc) (hM.2.2.2.2.2.2.1 d hvd) hpk
  have hj_eq : (a0 : ℤ) • g0 + (a1 : ℤ) • g1 = (c0 : ℤ) • g0 + (c1 : ℤ) • g1 := by
    rw [← hphi_m, ← hjd, ← hd_eq, hjdc]
  rcases hinj a0 a1 c0 c1 ha0_lt ha1_lt hc0 hc1 hj_eq with ⟨heq0, heq1⟩
  have hcode : ((((m 2) % (6 : ℤ)) * (252 : ℤ) + (((164 : ℤ) * m 0 + (55 : ℤ) * m 1 +
      (25 : ℤ) * m 2 + (249 : ℤ) * m 3) % (252 : ℤ))).toNat) = c0 * 252 + c1 := by
    have hnn0 := Int.emod_nonneg (m 2) (by omega : (6 : ℤ) ≠ 0)
    have hnn1 := Int.emod_nonneg ((164 : ℤ) * m 0 + (55 : ℤ) * m 1 + (25 : ℤ) * m 2 +
        (249 : ℤ) * m 3) (by omega : (252 : ℤ) ≠ 0)
    have h0 : (m 2) % (6 : ℤ) = (c0 : ℤ) := by rw [← heq0]; exact (Int.toNat_of_nonneg hnn0).symm
    have h1 : ((164 : ℤ) * m 0 + (55 : ℤ) * m 1 + (25 : ℤ) * m 2 + (249 : ℤ) * m 3) % (252 : ℤ) =
        (c1 : ℤ) := by rw [← heq1]; exact (Int.toNat_of_nonneg hnn1).symm
    rw [h0, h1]; exact_mod_cast (rfl : ((c0 * 252 + c1 : ℕ) : ℤ).toNat = c0 * 252 + c1)
  rw [hcode]; exact hbit

end SingmastersConjecture
