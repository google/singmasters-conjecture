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
public import SingmastersConjecture.FourFive.Matveev
public import SingmastersConjecture.FourFive.Baker.Common
public import SingmastersConjecture.FourFive.Baker.FieldPairN
public import SingmastersConjecture.FourFive.Baker.RemakBounds
public import SingmastersConjecture.FourFive.Baker.HeckeRegulator
public import SingmastersConjecture.FourFive.Baker.RelativeUnitHkz

/-! # Pillar 3: Baker–Matveev Height Bound (`log u ≤ 10^120`) -/

@[expose] public section

namespace SingmastersConjecture

private lemma rpow_div_le {x b : ℝ} {n d : ℕ} (hx : 0 ≤ x) (hb : 0 ≤ b) (hd : d ≠ 0)
    (h : x ^ n ≤ b ^ d) : x ^ ((n : ℝ) / d) ≤ b := by
  rw [← pow_le_pow_iff_left₀ (Real.rpow_nonneg hx _) hb hd, ← Real.rpow_natCast _ d,
    ← Real.rpow_mul hx, div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hd), Real.rpow_natCast]
  exact h

set_option maxHeartbeats 4000000 in
-- Ported Pillar 3 glue proof from LEMMA graph requires >200k heartbeats
/-- Conditional on Matveev's real linear-form lower bound, every solution of
`u - θ = (r - θ) β²` with `u ≥ 3` satisfies `log u ≤ 10^120`. -/
theorem baker_matveev_height_bound
    (h_matveev : MatveevRealLinearFormBound)
    (u : ℤ) (hu : 3 ≤ u)
    (r : ℤ) (hr : r ∈ ({-2, -1, 0, 1, 2} : Finset ℤ))
    (β : K45) (hβ : β ∈ ZTheta45)
    (heq : (u : K45) - theta45 = ((r : K45) - theta45) * β ^ 2) :
    Real.log (u : ℝ) ≤ (10 : ℝ) ^ 120 :=
by
  have hu_pos : (0 : ℝ) < u := by exact_mod_cast (by omega : (0 : ℤ) < u)
  by_cases hu10 : u < 10
  · linarith [Real.log_le_sub_one_of_pos hu_pos, (by exact_mod_cast hu10 : (u : ℝ) < 10),
      show (9 : ℝ) < (10 : ℝ) ^ 120 by norm_num]
  have hlog_u_pos : 0 < Real.log u := Real.log_pos (by exact_mod_cast (by omega : (1 : ℤ) < u))
  rcases field_pair_N_invariants_and_lambda r hr with
    ⟨d, hdegF, hr1F, hr2F, hwF, hdiscrF, hminF, hdegN, hr1N, hr2N, hwN, hdiscrN_lo, hdiscrN_hi,
      hι_inv, hι_norm, hv_bij, hv_mult, hv_Fbij, hD_lo, hD_hi, hc₀_pos, hc₀_h, hlam_all⟩
  let := d.instFieldF; let := d.instNFF; let := d.instFieldN; let := d.instNFN
  let := d.instAlgFN; let := d.instTowerQFN; let := d.instFieldL; let := d.instNFL
  rcases hlam_all u (by omega) β hβ heq with
    ⟨lam, hlam_ne, hlam_norm, hlam_p1, hlam_p2, hratio, hΛ_pos, hΛ_lt, hlam_emb⟩
  rcases remak_regulator_and_unit_height_bounds d.F d.N
      hdegF hr1F hr2F hdiscrF hminF hdegN hdiscrN_lo with ⟨hRF, hv₀⟩
  have hRN_bound : NumberField.Units.regulator d.N ≤ 3 * (10 : ℝ) ^ 31 := by
    have hhecke := hecke_regulator_upper_bound d.N (by omega) (by omega) (7 / 5 : ℝ)
      (by norm_num) (by norm_num)
    rw [hr1N, hr2N, hwN, hdegN] at hhecke
    have hlhs_ge : (100 / 7 : ℝ) * NumberField.Units.regulator d.N ≤
        ((2 : ℝ) ^ 4 * NumberField.classNumber d.N * NumberField.Units.regulator d.N) /
          (((2 : ℕ) : ℝ) * (7 / 5) * (7 / 5 - 1)) := by
      have h1 := le_mul_of_one_le_left (NumberField.Units.regulator_pos d.N).le
        (by exact_mod_cast NumberField.classNumber_pos d.N : (1 : ℝ) ≤ NumberField.classNumber d.N)
      exact (mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 100 / 7)).trans_eq
        (by push_cast; ring)
    have hA_le : Real.sqrt |(NumberField.discr d.N : ℝ)| /
        ((2 : ℝ) ^ 8 * Real.pi ^ (((20 : ℕ) : ℝ) / 2)) ≤
        (100 * 29 ^ 6 * 1009 ^ 3 : ℝ) / Real.pi ^ (10 : ℕ) := by
      rw [show ((20 : ℕ) : ℝ) / 2 = ((10 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
        show (100 * 29 ^ 6 * 1009 ^ 3 : ℝ) / Real.pi ^ (10 : ℕ) =
          (2 ^ 10 * 5 ^ 2 * 29 ^ 6 * 1009 ^ 3 : ℝ) / ((2 : ℝ) ^ 8 * Real.pi ^ (10 : ℕ)) by
          field_simp [Real.pi_pos.ne']; ring]
      exact div_le_div_of_nonneg_right (Real.sqrt_le_iff.mpr ⟨by positivity,
        (by exact_mod_cast hdiscrN_hi : |(NumberField.discr d.N : ℝ)| ≤
          (2 : ℝ) ^ 20 * 5 ^ 4 * (29 ^ 6 * 1009 ^ 3) ^ 2).trans_eq (by ring)⟩)
        (by positivity)
    have hA_rpow : (Real.sqrt |(NumberField.discr d.N : ℝ)| /
        ((2 : ℝ) ^ 8 * Real.pi ^ (((20 : ℕ) : ℝ) / 2))) ^ ((7 : ℝ) / 5) ≤
        (51 * (10 : ℝ) ^ 26) / Real.pi ^ (14 : ℕ) := by
      refine (Real.rpow_le_rpow (by positivity) hA_le (by norm_num)).trans ?_
      rw [Real.div_rpow (by positivity) (by positivity), ← Real.rpow_natCast Real.pi 10,
        ← Real.rpow_mul Real.pi_pos.le,
        show ((10 : ℕ) : ℝ) * (7 / 5) = ((14 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      simpa using rpow_div_le (x := (100 * 29 ^ 6 * 1009 ^ 3 : ℝ)) (b := 51 * (10 : ℝ) ^ 26)
        (n := 7) (d := 5) (by positivity) (by positivity) (by omega) (by norm_num)
    have hG_7_5 : Real.Gamma (7 / 5 : ℝ) ≤ 1 := by
      have hG2 : Real.Gamma (2 : ℝ) = 1 := by
        rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.Gamma_add_one (by norm_num), Real.Gamma_one,
          mul_one]
      have hc := Real.convexOn_Gamma.2 (show (1 : ℝ) ∈ Set.Ioi 0 by norm_num)
        (show (2 : ℝ) ∈ Set.Ioi 0 by norm_num) (show (0 : ℝ) ≤ 3 / 5 by norm_num)
        (show (0 : ℝ) ≤ 2 / 5 by norm_num) (by norm_num)
      simp only [smul_eq_mul, Real.Gamma_one, hG2] at hc; norm_num at hc; exact hc
    have hG1 : Real.Gamma ((7 / 5 : ℝ) / 2) ≤ √Real.pi := by
      rw [show (7 / 5 : ℝ) / 2 = 7 / 10 by norm_num, ← Real.Gamma_one_half_eq]
      exact (Real.Gamma_strictAntiOn_Ioc (show (1 / 2 : ℝ) ∈ Set.Ioc 0 1 by norm_num)
        (show (7 / 10 : ℝ) ∈ Set.Ioc 0 1 by norm_num) (by norm_num)).le
    have hG1_pow : Real.Gamma ((7 / 5 : ℝ) / 2) ^ 4 ≤ Real.pi ^ (2 : ℕ) :=
      (pow_le_pow_left₀ (Real.Gamma_pos_of_pos (by norm_num)).le hG1 4).trans_eq
        (by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Real.sq_sqrt Real.pi_pos.le])
    have hG2_pow : Real.Gamma (7 / 5 : ℝ) ^ 8 ≤ 1 := by
      simpa using pow_le_pow_left₀ (Real.Gamma_pos_of_pos (by norm_num)).le hG_7_5 8
    have hrhs : (Real.sqrt |(NumberField.discr d.N : ℝ)| / ((2 : ℝ) ^ 8 *
        Real.pi ^ (((20 : ℕ) : ℝ) / 2))) ^ ((7 : ℝ) / 5) * Real.Gamma ((7 / 5 : ℝ) / 2) ^ 4 *
        Real.Gamma (7 / 5 : ℝ) ^ 8 * ((7 / 5 : ℝ) / (7 / 5 - 1)) ^ 20 ≤
        (51 * (10 : ℝ) ^ 26 / (3.14 : ℝ) ^ 12) * ((7 / 5 : ℝ) / (7 / 5 - 1)) ^ 20 := by
      refine mul_le_mul_of_nonneg_right (LE.le.trans ?_ (div_le_div_of_nonneg_left (by positivity)
        (by positivity) (pow_le_pow_left₀ (by norm_num) Real.pi_gt_d2.le 12))) (by positivity)
      exact (mul_le_mul (mul_le_mul hA_rpow hG1_pow (by positivity) (by positivity)) hG2_pow
        (by positivity) (by positivity)).trans_eq (by field_simp [Real.pi_pos.ne'])
    linarith [hlhs_ge.trans (hhecke.trans hrhs), show (7 / 100 : ℝ) *
      ((51 * (10 : ℝ) ^ 26 / (3.14 : ℝ) ^ 12) * ((7 / 5 : ℝ) / (7 / 5 - 1)) ^ 20) ≤
      3 * (10 : ℝ) ^ 31 by norm_num]
  rcases relative_unit_hkz_basis_and_reduction d.F d.N hdegF hr1F hr2F hwF hdegN hr1N hr2N hwN
      d.ι hι_inv hι_norm d.vPlus hv_bij hv_mult hv_Fbij ((1 : ℝ) / 100) (by norm_num) hv₀ with
    ⟨μ, hμ_norm, hμ_nt, hμ_prod, hμ_red⟩
  let vμ : Fin 6 → d.N := fun k => ((μ k : NumberField.RingOfIntegers d.N) : d.N)
  have hμ_coe_ne : ∀ k, vμ k ≠ 0 := fun k h0 => (μ k).ne_zero (Subtype.ext h0)
  have hμ_ge : ∀ k, (1 : ℝ) / 100 ≤ absLogHeight (vμ k) := fun k => hv₀ (μ k) (hμ_norm k) (hμ_nt k)
  have h43_bound : ((4 : ℝ) / 3) ^ ((15 : ℝ) / 2) ≤ 87 / 10 := by
    simpa using rpow_div_le (n := 15) (d := 2) (by norm_num) (by norm_num) (by omega) (by norm_num)
  have h2R_bound : 2 * NumberField.Units.regulator d.N ≤ 2 * (3 * (10 : ℝ) ^ 31) := by linarith
  have hμ_prod_bound : ∏ k, absLogHeight (vμ k) ≤ (10 : ℝ) ^ 28 :=
    (hμ_prod.trans (mul_le_mul (by gcongr : 6 ^ 3 * ((4 : ℝ) / 3) ^ ((15 : ℝ) / 2) / 20 ^ 6 ≤
        6 ^ 3 * (87 / 10 : ℝ) / 20 ^ 6) (div_le_div₀ (by positivity) h2R_bound (by norm_num) hRF)
      (div_nonneg (mul_nonneg (by norm_num) (NumberField.Units.regulator_pos d.N).le)
        (by linarith [hRF])) (by positivity))).trans (by norm_num)
  have hμ_max_bound : ∀ k₀, absLogHeight (vμ k₀) ≤ (10 : ℝ) ^ 38 := fun k₀ => by
    have herase : ((1 : ℝ) / 100) ^ 5 ≤ ∏ k ∈ Finset.univ.erase k₀, absLogHeight (vμ k) := by
      simpa [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ k₀)] using
        Finset.prod_le_prod (s := Finset.univ.erase k₀) (f := fun _ => (1 : ℝ) / 100)
          (fun _ _ => by norm_num) fun k _ => hμ_ge k
    linarith [show (10 : ℝ) ^ 38 * ((1 : ℝ) / 100) ^ 5 = (10 : ℝ) ^ 28 by norm_num,
      (mul_le_mul_of_nonneg_left herase (by linarith [hμ_ge k₀])).trans_eq
        (Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k₀)) |>.trans hμ_prod_bound]
  have hM_pos : 0 < Real.log u + 3 := by linarith
  rcases hμ_red lam hlam_ne (Real.log u + 3) hM_pos hlam_emb with
    ⟨δ, b, hδ_ne, hδ_eq, hb_bound, hδ_h⟩
  have hlog848 : Real.log (848569 : ℝ) ≤ 20 * (10 : ℝ) ^ 5 := by
    linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 848569 by norm_num)]
  have hδ_h_num : absLogHeight δ ≤ 3 * (10 : ℝ) ^ 38 + (10 : ℝ) ^ 5 := by
    rw [show (|Algebra.norm ℚ (lam : d.N)| : ℝ) = 848569 by exact_mod_cast hlam_norm] at hδ_h
    linarith [(Finset.sum_le_sum fun k _ => hμ_max_bound k).trans (by simp :
      ∑ _ : Fin 6, (10 : ℝ) ^ 38 ≤ 6 * (10 : ℝ) ^ 38)]
  have hμ_emb_h : ∀ (φ : d.N →+* d.L) k, absLogHeight (φ (vμ k)) = absLogHeight (vμ k) :=
    fun φ k => absLogHeight_embed_of_isIntegral φ (μ k : NumberField.RingOfIntegers d.N).2
  have hδ_emb_h : ∀ φ : d.N →+* d.L,
      absLogHeight (φ δ) ≤ 3 * (10 : ℝ) ^ 38 + 2 * (10 : ℝ) ^ 5 := fun φ => by
    have hιlam_ne : d.ι (lam : d.N) ≠ 0 := (map_ne_zero d.ι).mpr fun h0 => hlam_ne (Subtype.ext h0)
    have hιlamδ_eq : d.ι (lam : d.N) * δ = (lam : d.N) * ∏ k, vμ k ^ (-b k) := by
      have hlam_rw : (lam : d.N) = d.ι (lam : d.N) * (δ * ∏ k, vμ k ^ b k) := by
        rw [← hδ_eq, mul_div_cancel₀ _ hιlam_ne]
      conv_rhs => rw [hlam_rw, mul_assoc, mul_assoc, ← Finset.prod_mul_distrib]
      rw [Finset.prod_eq_one (fun k _ => by
        rw [← zpow_add₀ (hμ_coe_ne k), add_neg_cancel, zpow_zero]), mul_one]
    have hstep := absLogHeight_embed_le_of_denom φ δ (d.ι (lam : d.N)) hιlam_ne
      (lam.2.map d.ι.toRingHom.toIntAlgHom)
      (hιlamδ_eq ▸ lam.2.mul (isIntegral_prod_zpow_units μ (-b)))
    have hnorm_ι : Algebra.norm ℚ (d.ι (lam : d.N)) = Algebra.norm ℚ (lam : d.N) :=
      Algebra.norm_eq_of_algEquiv (d.ι.restrictScalars ℚ) (lam : d.N)
    rw [hnorm_ι, hdegN,
      show (|Algebra.norm ℚ (lam : d.N)| : ℝ) = 848569 by exact_mod_cast hlam_norm,
      show ((20 : ℕ) : ℝ) = 20 by norm_num] at hstep; linarith only [hstep, hδ_h_num, hlog848]
  let raw0 : d.L := d.c₀ * (d.φ₂ δ / d.φ₁ δ)
  let rawk : Fin 6 → d.L := fun k => d.φ₂ (vμ k) / d.φ₁ (vμ k)
  let α : Fin 7 → d.L := Fin.cons (if 0 < d.ιL raw0 then raw0 else -raw0)
    (fun k => if 0 < d.ιL (rawk k) then rawk k else -(rawk k))
  let b' : Fin 7 → ℤ := Fin.cons 1 b
  have hraw0_ne : d.ιL raw0 ≠ 0 := (map_ne_zero d.ιL).mpr (mul_ne_zero
    (fun h0 => by rw [h0, map_zero] at hc₀_pos; exact lt_irrefl 0 hc₀_pos)
    (div_ne_zero ((map_ne_zero d.φ₂).mpr hδ_ne) ((map_ne_zero d.φ₁).mpr hδ_ne)))
  have hrawk_ne : ∀ k, d.ιL (rawk k) ≠ 0 := fun k => (map_ne_zero d.ιL).mpr
    (div_ne_zero ((map_ne_zero d.φ₂).mpr (hμ_coe_ne k)) ((map_ne_zero d.φ₁).mpr (hμ_coe_ne k)))
  have hι_abs : ∀ {x : d.L}, d.ιL x ≠ 0 → d.ιL (if 0 < d.ιL x then x else -x) = |d.ιL x| := by
    intro x hx; split_ifs with h
    · exact (abs_of_pos h).symm
    · rw [map_neg]; exact (abs_of_neg (lt_of_le_of_ne (not_lt.mp h) hx)).symm
  have hα0_val : d.ιL (α 0) = |d.ιL raw0| := by simpa [α] using hι_abs hraw0_ne
  have hαk_val : ∀ k, d.ιL (α k.succ) = |d.ιL (rawk k)| := fun k => by
    simpa [α] using hι_abs (hrawk_ne k)
  have hα_pos : ∀ j, 0 < d.ιL (α j) := Fin.cases
    (hα0_val ▸ abs_pos.mpr hraw0_ne) (fun k => hαk_val k ▸ abs_pos.mpr (hrawk_ne k))
  have hΛ_eq : ∑ j : Fin 7, (b' j : ℝ) * Real.log (d.ιL (α j)) =
      2 * Real.log (d.ιL (d.φ₂ (lam : d.N)) / d.ιL (d.φ₁ (lam : d.N))) := by
    rw [Fin.sum_univ_succ]
    simp only [b', Fin.cons_zero, Fin.cons_succ, Int.cast_one, one_mul, hα0_val, hαk_val]
    have hL_eq : d.c₀ * (d.φ₂ ((lam : d.N) / d.ι (lam : d.N)) /
        d.φ₁ ((lam : d.N) / d.ι (lam : d.N))) = raw0 * ∏ k, rawk k ^ b k := by
      rw [hδ_eq, map_mul, map_mul, map_prod, map_prod]; simp only [map_zpow₀, raw0, rawk, vμ]
      rw [← div_mul_div_comm, ← Finset.prod_div_distrib,
        Finset.prod_congr rfl fun _ _ => (div_zpow _ _ _).symm, mul_assoc]
    have hprod_eq : (d.ιL (d.φ₂ (lam : d.N)) / d.ιL (d.φ₁ (lam : d.N))) ^ 2 =
        |d.ιL raw0| * ∏ k, |d.ιL (rawk k)| ^ b k := by
      have hreal := hratio.symm
      rw [hL_eq, map_mul, map_prod] at hreal; simp only [map_zpow₀] at hreal
      rw [← abs_of_pos (sq_pos_of_pos (div_pos hlam_p2 hlam_p1)), hreal, abs_mul, Finset.abs_prod]
      exact congrArg _ (Finset.prod_congr rfl fun _ _ => abs_zpow _ _)
    have hlog2 : Real.log ((d.ιL (d.φ₂ (lam : d.N)) / d.ιL (d.φ₁ (lam : d.N))) ^ 2) =
        2 * Real.log (d.ιL (d.φ₂ (lam : d.N)) / d.ιL (d.φ₁ (lam : d.N))) := by
      rw [Real.log_pow]; norm_num
    rw [← hlog2, hprod_eq, Real.log_mul (abs_pos.mpr hraw0_ne).ne'
        (Finset.prod_ne_zero_iff.mpr fun k _ => zpow_ne_zero _ (abs_pos.mpr (hrawk_ne k)).ne'),
      Real.log_prod fun k _ => zpow_ne_zero _ (abs_pos.mpr (hrawk_ne k)).ne']
    exact congrArg _ (Finset.sum_congr rfl fun _ _ => (Real.log_zpow _ _).symm)
  let B : ℝ := 2610 * (Real.log u + 4)
  have hB1 : 1 ≤ B := by simp only [B]; linarith only [hlog_u_pos]
  have hB_all : ∀ j, |(b' j : ℝ)| ≤ B := Fin.cases (by simpa [b'] using hB1) fun k => by
    simp only [b', Fin.cons_succ]
    have h1 : 6 * Real.sqrt 6 * ((4 : ℝ) / 3) ^ ((15 : ℝ) / 2) ≤ 6 * (5 / 2) * (87 / 10) := by
      gcongr; exact Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    have hmul : 4 * (6 * Real.sqrt 6 * ((4 : ℝ) / 3) ^ ((15 : ℝ) / 2) / (20 * ((1 : ℝ) / 100))) *
        (Real.log u + 3) + 1 ≤ 2610 * (Real.log u + 3) + 1 := by
      rw [show 4 * (6 * Real.sqrt 6 * ((4 : ℝ) / 3) ^ ((15 : ℝ) / 2) / (20 * ((1 : ℝ) / 100))) =
        20 * (6 * Real.sqrt 6 * ((4 : ℝ) / 3) ^ ((15 : ℝ) / 2)) by ring]
      nlinarith only [h1, hM_pos]
    simp only [B]; linarith only [hb_bound k, hmul]
  let D : ℝ := Module.finrank ℚ d.L
  have hD_lo_r : (20 : ℝ) ≤ D := by dsimp only [D]; exact_mod_cast hD_lo
  have hD_hi_r : D ≤ 120 := by dsimp only [D]; exact_mod_cast hD_hi
  let A : Fin 7 → ℝ := Fin.cons (D * (7 * (10 : ℝ) ^ 38)) (fun k => 2 * D * absLogHeight (vμ k))
  have hh_sign : ∀ x : d.L, absLogHeight (if 0 < d.ιL x then x else -x) = absLogHeight x :=
    fun x => by split_ifs <;> simp only [absLogHeight_neg]
  have hA_h : ∀ j, (Module.finrank ℚ d.L : ℝ) * absLogHeight (α j) ≤ A j := Fin.cases
    (mul_le_mul_of_nonneg_left (by
      rw [show α 0 = if 0 < d.ιL raw0 then raw0 else -raw0 from rfl, hh_sign,
        show raw0 = d.c₀ * (d.φ₂ δ * (d.φ₁ δ)⁻¹) by simp only [raw0, div_eq_mul_inv]]
      linarith only [absLogHeight_mul_le d.c₀ (d.φ₂ δ * (d.φ₁ δ)⁻¹),
        absLogHeight_mul_le (d.φ₂ δ) (d.φ₁ δ)⁻¹, absLogHeight_inv (d.φ₁ δ), hc₀_h,
        hδ_emb_h d.φ₂, hδ_emb_h d.φ₁]) (by linarith only [hD_lo_r])) fun k =>
      have hk : absLogHeight (α k.succ) ≤ 2 * absLogHeight (vμ k) := by
        rw [show α k.succ = if 0 < d.ιL (rawk k) then rawk k else -(rawk k) from rfl, hh_sign,
          show rawk k = d.φ₂ (vμ k) * (d.φ₁ (vμ k))⁻¹ by simp only [rawk, div_eq_mul_inv]]
        linarith only [absLogHeight_mul_le (d.φ₂ (vμ k)) (d.φ₁ (vμ k))⁻¹,
          absLogHeight_inv (d.φ₁ (vμ k)), hμ_emb_h d.φ₂ k, hμ_emb_h d.φ₁ k]
      (mul_le_mul_of_nonneg_left hk (by linarith only [hD_lo_r])).trans_eq
        (by simp only [A, Fin.cons_succ, D]; ring)
  have hA_log : ∀ j, |Real.log (d.ιL (α j))| ≤ A j := Fin.cases
    (let vL := NumberField.InfinitePlace.mk (Complex.ofRealHom.comp d.ιL)
     (by rw [NumberField.InfinitePlace.apply, RingHom.comp_apply, Complex.ofRealHom_eq_coe,
         Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hα_pos 0)] :
         vL (α 0) = d.ιL (α 0)) ▸ (abs_log_infinitePlace_le vL (fun h0 => by
       have := hα_pos 0; rw [h0, map_zero] at this; exact lt_irrefl 0 this)).trans (hA_h 0))
    fun k => by
      simp only [A, Fin.cons_succ, hαk_val k, rawk, map_div₀, abs_div]
      let v₁ := NumberField.InfinitePlace.mk (Complex.ofRealHom.comp (d.ιL.comp d.φ₁))
      let v₂ := NumberField.InfinitePlace.mk (Complex.ofRealHom.comp (d.ιL.comp d.φ₂))
      rw [Real.log_div (abs_ne_zero.mpr ((map_ne_zero d.ιL).mpr ((map_ne_zero d.φ₂).mpr
          (hμ_coe_ne k)))) (abs_ne_zero.mpr ((map_ne_zero d.ιL).mpr ((map_ne_zero d.φ₁).mpr
          (hμ_coe_ne k)))),
        ← (by simp [v₁, NumberField.InfinitePlace.apply] : v₁ (vμ k) = |d.ιL (d.φ₁ (vμ k))|),
        ← (by simp [v₂, NumberField.InfinitePlace.apply] : v₂ (vμ k) = |d.ιL (d.φ₂ (vμ k))|)]
      have h1 := abs_log_infinitePlace_le v₁ (hμ_coe_ne k)
      have h2 := abs_log_infinitePlace_le v₂ (hμ_coe_ne k)
      rw [hdegN, show ((20 : ℕ) : ℝ) = 20 by norm_num] at h1 h2
      nlinarith only [h1, h2, abs_sub (Real.log (v₂ (vμ k))) (Real.log (v₁ (vμ k))), hD_lo_r,
        le_trans (by norm_num : (0 : ℝ) ≤ 1 / 100) (hμ_ge k)]
  have hA_min : ∀ j, (16 : ℝ) / 100 ≤ A j := Fin.cases
    (by simp only [A, Fin.cons_zero]; nlinarith only [hD_lo_r])
    fun k => by simp only [A, Fin.cons_succ]; nlinarith only [hD_lo_r, hμ_ge k]
  have hmat := h_matveev d.L d.ιL 7 (by norm_num) α hα_pos b'
    (by rw [hΛ_eq]; exact hΛ_pos.ne') B hB1 hB_all A hA_h hA_log hA_min
  rw [hΛ_eq, abs_of_pos hΛ_pos, show ((7 : ℕ) : ℝ) = 7 by norm_num] at hmat
  have hlogΛ_lt : Real.log (2 * Real.log (d.ιL (d.φ₂ (lam : d.N)) / d.ιL (d.φ₁ (lam : d.N)))) <
      Real.log 6 - Real.log u := by
    rw [← Real.log_div (by norm_num) hu_pos.ne']; exact Real.log_lt_log hΛ_pos hΛ_lt
  have hC_bound : (14 / 10 : ℝ) * (30 : ℝ) ^ (7 + 3) * (7 : ℝ) ^ ((9 : ℝ) / 2) *
      D ^ 2 * (1 + Real.log D) * (∏ j, A j) ≤ 2 * (10 : ℝ) ^ 108 := by
    have h7pow : (7 : ℝ) ^ ((9 : ℝ) / 2) ≤ 6353 := by
      simpa using rpow_div_le (n := 9) (d := 2) (by norm_num) (by norm_num) (by omega) (by norm_num)
    have hlogD : 1 + Real.log D ≤ 120 := by
      linarith only [Real.log_le_sub_one_of_pos (by linarith only [hD_lo_r] : (0 : ℝ) < D), hD_hi_r]
    have hprodA : ∏ j, A j ≤ (120 * (7 * (10 : ℝ) ^ 38)) * (240 : ℝ) ^ 6 * (10 : ℝ) ^ 28 := by
      rw [Fin.prod_univ_succ]; simp only [A, Fin.cons_zero, Fin.cons_succ, Finset.prod_mul_distrib,
        Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      have hprod_nn : 0 ≤ ∏ k : Fin 6, absLogHeight (vμ k) :=
        Finset.prod_nonneg fun k _ => le_trans (by norm_num : (0 : ℝ) ≤ 1 / 100) (hμ_ge k)
      have hD_nn : 0 ≤ D := by linarith only [hD_lo_r]
      rw [← show 120 * (7 * (10 : ℝ) ^ 38) * (2 ^ 6 * 120 ^ 6 * (10 : ℝ) ^ 28) =
          (120 * (7 * (10 : ℝ) ^ 38)) * (240 : ℝ) ^ 6 * (10 : ℝ) ^ 28 by ring]; gcongr
    have hD2 : D ^ 2 ≤ 120 ^ 2 := pow_le_pow_left₀ (by linarith only [hD_lo_r]) hD_hi_r 2
    have hlogD_nn : 0 ≤ 1 + Real.log D := by
      linarith only [Real.log_nonneg (by linarith only [hD_lo_r] : (1 : ℝ) ≤ D)]
    have hprodA_nn : 0 ≤ ∏ j, A j := Finset.prod_nonneg fun j _ => le_trans (by norm_num) (hA_min j)
    have hC1 : (14 / 10 : ℝ) * (30 : ℝ) ^ (7 + 3) * (7 : ℝ) ^ ((9 : ℝ) / 2) * D ^ 2 *
        (1 + Real.log D) * (∏ j, A j) ≤ (14 / 10 : ℝ) * (30 : ℝ) ^ (7 + 3) * 6353 * 120 ^ 2 *
        120 * ((120 * (7 * (10 : ℝ) ^ 38)) * (240 : ℝ) ^ 6 * (10 : ℝ) ^ 28) := by gcongr
    exact hC1.trans (by norm_num)
  have h1logB_nn : 0 ≤ 1 + Real.log B := by linarith only [Real.log_nonneg hB1]
  have hmain : Real.log u - Real.log 6 < 2 * (10 : ℝ) ^ 108 * (1 + Real.log B) := by
    rw [show -(14 / 10 : ℝ) * (30 : ℝ) ^ (7 + 3) * (7 : ℝ) ^ ((9 : ℝ) / 2) * (D : ℝ) ^ 2 *
        (1 + Real.log D) * (1 + Real.log B) * (∏ j, A j) = -((14 / 10 : ℝ) * (30 : ℝ) ^ (7 + 3) *
        (7 : ℝ) ^ ((9 : ℝ) / 2) * D ^ 2 * (1 + Real.log D) * (∏ j, A j)) * (1 + Real.log B) by
      ring] at hmat
    linarith only [hmat.trans hlogΛ_lt, mul_le_mul_of_nonneg_right hC_bound h1logB_nn]
  by_contra hgt; push Not at hgt; set x : ℝ := Real.log u
  have hx_pos : 0 < x := lt_trans (by positivity) hgt
  have hlogB_le : 1 + Real.log B ≤ 6300 * (x / (10 : ℝ) ^ 120) := by
    have h1 : Real.log B ≤ Real.log 5220 + 120 * Real.log 10 + Real.log (x / (10 : ℝ) ^ 120) := by
      refine (Real.log_le_log (by linarith only [hB1]) (by
        dsimp only [B]; linarith only [hgt, show (4 : ℝ) ≤ (10 : ℝ) ^ 120 by norm_num] :
        B ≤ 5220 * x)).trans_eq ?_
      rw [show 5220 * x = (5220 : ℝ) * ((10 : ℝ) ^ 120 * (x / (10 : ℝ) ^ 120)) by
          field_simp [show ((10 : ℝ) ^ 120) ≠ 0 by positivity],
        Real.log_mul (by norm_num) (by positivity), Real.log_mul (by positivity) (by positivity),
        Real.log_pow, Nat.cast_ofNat]; ring
    linarith only [h1, Real.log_le_sub_one_of_pos (show (0 : ℝ) < 5220 by norm_num),
      Real.log_le_sub_one_of_pos (show (0 : ℝ) < 10 by norm_num),
      Real.log_le_sub_one_of_pos (by positivity : 0 < x / (10 : ℝ) ^ 120),
      (one_lt_div (by positivity : (0 : ℝ) < (10 : ℝ) ^ 120)).mpr hgt]
  have hfinal : x - 5 < 2 * (10 : ℝ) ^ 108 * (6300 * (x / (10 : ℝ) ^ 120)) := by
    linarith only [hmain, Real.log_le_sub_one_of_pos (show (0 : ℝ) < 6 by norm_num),
      mul_le_mul_of_nonneg_left hlogB_le (by positivity : (0 : ℝ) ≤ 2 * (10 : ℝ) ^ 108)]
  have hhalf : (2 : ℝ) * (10 : ℝ) ^ 108 * (6300 * (x / (10 : ℝ) ^ 120)) ≤ (1 / 2 : ℝ) * x :=
    (mul_le_mul_of_nonneg_right (by norm_num : 2 * (10 : ℝ) ^ 108 * 6300 / (10 : ℝ) ^ 120 ≤ 1 / 2)
      hx_pos.le).trans_eq' (by ring)
  linarith only [hfinal, hhalf, hgt, show (10 : ℝ) < (10 : ℝ) ^ 120 by norm_num]

end SingmastersConjecture
