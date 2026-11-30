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

@[expose] public section

namespace SingmastersConjecture

theorem gaussian_lattice_sum_lower_bound (n : ℕ) (B : Matrix (Fin n) (Fin n) ℝ)
    (hB : B.det ≠ 0) :
    ENNReal.ofReal (|B.det|⁻¹) ≤
      ∑' k : Fin n → ℤ,
        ENNReal.ofReal (Real.exp (-Real.pi * ∑ i : Fin n, (∑ j : Fin n, B i j * (k j : ℝ)) ^ 2)) :=
by
  let coeZ : (Fin n → ℤ) → (Fin n → ℝ) := fun k j => (k j : ℝ)
  have hcoeZ_add : ∀ k d : Fin n → ℤ, coeZ (k + d) = coeZ k + coeZ d := by
    intro k d
    funext j
    simp only [coeZ, Pi.add_apply, Int.cast_add]
  let h : (Fin n → ℝ) → ℝ := fun y => Real.exp (-(2 * Real.pi) * ∑ i : Fin n, (y i) ^ 2)
  have hh_cont : Continuous h := by
    refine Real.continuous_exp.comp (continuous_const.mul ?_)
    exact continuous_finsetSum Finset.univ fun i _ => (continuous_apply i).pow 2
  have hh_pos : ∀ y, 0 < h y := fun _ => Real.exp_pos _
  
  have hh_lintegral :
      ∫⁻ y : Fin n → ℝ, ENNReal.ofReal (h y) = ENNReal.ofReal ((Real.sqrt (1 / 2)) ^ n) := by
    let g₁ : ℝ → ℝ := fun t => Real.exp (-(2 * Real.pi) * t ^ 2)
    have hh_eq : ∀ y : Fin n → ℝ, h y = ∏ i : Fin n, g₁ (y i) := by
      intro y
      simp only [h, g₁, Finset.mul_sum, Real.exp_sum]
    have hg₁_int : MeasureTheory.Integrable g₁ MeasureTheory.volume :=
      integrable_exp_neg_mul_sq (by positivity)
    have hprod_int : MeasureTheory.Integrable (fun y : Fin n → ℝ => ∏ i : Fin n, g₁ (y i))
        MeasureTheory.volume := by
      rw [MeasureTheory.volume_pi (α := fun _ : Fin n => ℝ)]
      exact MeasureTheory.Integrable.fintype_prod (f := fun _ : Fin n => g₁) (fun _ => hg₁_int)
    have hprod_nn : 0 ≤ᵐ[MeasureTheory.volume] (fun y : Fin n → ℝ => ∏ i : Fin n, g₁ (y i)) :=
      Filter.Eventually.of_forall fun y =>
        Finset.prod_nonneg fun i _ => (Real.exp_pos _).le
    simp_rw [hh_eq]
    rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hprod_int hprod_nn]
    congr 1
    rw [MeasureTheory.volume_pi (α := fun _ : Fin n => ℝ),
      MeasureTheory.integral_fintype_prod_eq_pow, Fintype.card_fin]
    congr 1
    change ∫ t : ℝ, Real.exp (-(2 * Real.pi) * t ^ 2) = Real.sqrt (1 / 2)
    rw [integral_gaussian (2 * Real.pi)]
    congr 1
    field_simp [Real.pi_ne_zero]
  
  have hh_conv : ∀ v : Fin n → ℝ,
      ∫⁻ y : Fin n → ℝ, ENNReal.ofReal (h y * h (y + v)) =
        ENNReal.ofReal ((1 / 2 : ℝ) ^ n * Real.exp (-Real.pi * ∑ i : Fin n, (v i) ^ 2)) := by
    intro v
    let g₂ : Fin n → ℝ → ℝ := fun i t => Real.exp (-(4 * Real.pi) * (t + v i / 2) ^ 2)
    have hfac : ∀ y : Fin n → ℝ,
        h y * h (y + v) =
          Real.exp (-Real.pi * ∑ i : Fin n, (v i) ^ 2) * ∏ i : Fin n, g₂ i (y i) := by
      intro y
      simp only [h, g₂, ← Real.exp_sum, ← Real.exp_add, Finset.mul_sum, ← Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Pi.add_apply]
      ring
    have hg₂_int : ∀ i : Fin n, MeasureTheory.Integrable (g₂ i) MeasureTheory.volume := by
      intro i
      have hbase : MeasureTheory.Integrable (fun t : ℝ => Real.exp (-(4 * Real.pi) * t ^ 2))
          MeasureTheory.volume :=
        integrable_exp_neg_mul_sq (by positivity)
      exact hbase.comp_add_right (v i / 2)
    have hprod_int : MeasureTheory.Integrable (fun y : Fin n → ℝ => ∏ i : Fin n, g₂ i (y i))
        MeasureTheory.volume := by
      rw [MeasureTheory.volume_pi (α := fun _ : Fin n => ℝ)]
      exact MeasureTheory.Integrable.fintype_prod hg₂_int
    have hprod_nn : 0 ≤ᵐ[MeasureTheory.volume] (fun y : Fin n → ℝ => ∏ i : Fin n, g₂ i (y i)) :=
      Filter.Eventually.of_forall fun y =>
        Finset.prod_nonneg fun i _ => (Real.exp_pos _).le
    have hprod_lint :
        ∫⁻ y : Fin n → ℝ, ENNReal.ofReal (∏ i : Fin n, g₂ i (y i)) =
          ENNReal.ofReal ((1 / 2 : ℝ) ^ n) := by
      rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hprod_int hprod_nn]
      congr 1
      rw [MeasureTheory.volume_pi (α := fun _ : Fin n => ℝ),
        MeasureTheory.integral_fintype_prod_eq_prod]
      have h1d : ∀ i : Fin n, ∫ t : ℝ, g₂ i t = (1 / 2 : ℝ) := by
        intro i
        change ∫ t : ℝ, Real.exp (-(4 * Real.pi) * (t + v i / 2) ^ 2) = 1 / 2
        rw [MeasureTheory.integral_add_right_eq_self
          (fun t : ℝ => Real.exp (-(4 * Real.pi) * t ^ 2)) (v i / 2),
          integral_gaussian (4 * Real.pi)]
        have hdiv : Real.pi / (4 * Real.pi) = (1 / 2 : ℝ) ^ 2 := by
          field_simp [Real.pi_ne_zero]
          norm_num
        rw [hdiv, Real.sqrt_sq (by norm_num)]
      simp_rw [h1d]
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    simp_rw [hfac, ENNReal.ofReal_mul (Real.exp_pos _).le]
    rw [MeasureTheory.lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hprod_lint,
      ← ENNReal.ofReal_mul (Real.exp_pos _).le, mul_comm]
  
  let Q : Set (Fin n → ℝ) := Set.univ.pi fun _ : Fin n => Set.Ico (0 : ℝ) 1
  let Qk : (Fin n → ℤ) → Set (Fin n → ℝ) :=
    fun k => Set.univ.pi fun j : Fin n => Set.Ico (k j : ℝ) ((k j : ℝ) + 1)
  have hQ_meas : MeasurableSet Q := MeasurableSet.univ_pi fun _ => measurableSet_Ico
  have hQk_meas : ∀ k, MeasurableSet (Qk k) := fun _ =>
    MeasurableSet.univ_pi fun _ => measurableSet_Ico
  have hvolQ : MeasureTheory.volume Q = 1 := by
    simp only [Q, MeasureTheory.volume_pi_pi, Real.volume_Ico, sub_zero, ENNReal.ofReal_one,
      Finset.prod_const_one]
  have hQk_union : (⋃ k : Fin n → ℤ, Qk k) = Set.univ := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    refine ⟨fun j => ⌊x j⌋, ?_⟩
    intro j _
    exact ⟨Int.floor_le (x j), Int.lt_floor_add_one (x j)⟩
  have hQk_disj : Pairwise (Function.onFun Disjoint Qk) := by
    intro k₁ k₂ hne
    rw [Function.onFun, Set.disjoint_left]
    intro x hx₁ hx₂
    apply hne
    funext j
    have h₁ := hx₁ j (Set.mem_univ j)
    have h₂ := hx₂ j (Set.mem_univ j)
    have hlt₁ : (k₁ j : ℝ) < ((k₂ j + 1 : ℤ) : ℝ) := by
      push_cast
      linarith [h₁.1, h₂.2]
    have hlt₂ : (k₂ j : ℝ) < ((k₁ j + 1 : ℤ) : ℝ) := by
      push_cast
      linarith [h₂.1, h₁.2]
    have hi₁ : k₁ j < k₂ j + 1 := Int.cast_lt.mp hlt₁
    have hi₂ : k₂ j < k₁ j + 1 := Int.cast_lt.mp hlt₂
    omega
  have htiling : ∀ Φ : (Fin n → ℝ) → ENNReal,
      (∑' k : Fin n → ℤ, ∫⁻ u in Q, Φ (u + coeZ k)) = ∫⁻ x : Fin n → ℝ, Φ x := by
    intro Φ
    symm
    rw [← MeasureTheory.setLIntegral_univ, ← hQk_union,
      MeasureTheory.lintegral_iUnion hQk_meas hQk_disj]
    refine tsum_congr fun k => ?_
    rw [← MeasureTheory.lintegral_indicator (hQk_meas k),
      ← MeasureTheory.lintegral_add_right_eq_self ((Qk k).indicator Φ) (coeZ k)]
    have hind : ∀ u : Fin n → ℝ,
        (Qk k).indicator Φ (u + coeZ k) = Q.indicator (fun w => Φ (w + coeZ k)) u := by
      intro u
      have hmem : u + coeZ k ∈ Qk k ↔ u ∈ Q := by
        simp only [Qk, Q, coeZ, Set.mem_univ_pi, Set.mem_Ico, Pi.add_apply]
        refine forall_congr' fun j => ?_
        constructor <;> intro ⟨ha, hb⟩ <;> exact ⟨by linarith, by linarith⟩
      by_cases hu : u ∈ Q
      · simp only [Set.indicator, if_pos (hmem.mpr hu), if_pos hu]
      · simp only [Set.indicator, if_neg (mt hmem.mp hu), if_neg hu]
    simp_rw [hind]
    exact MeasureTheory.lintegral_indicator hQ_meas _
  
  have hB_cont : Continuous (⇑(Matrix.toLin' B)) := by
    have hfun : (⇑(Matrix.toLin' B)) =
        fun x : Fin n → ℝ => fun i : Fin n => ∑ j : Fin n, B i j * x j := by
      funext x i
      simp only [Matrix.toLin'_apply, Matrix.mulVec, dotProduct]
    rw [hfun]
    exact continuous_pi fun i =>
      continuous_finsetSum Finset.univ fun j _ => continuous_const.mul (continuous_apply j)
  have hB_meas : Measurable (⇑(Matrix.toLin' B)) := hB_cont.measurable
  have hB_chg : ∀ φ : (Fin n → ℝ) → ENNReal, Measurable φ →
      (∫⁻ x : Fin n → ℝ, φ (B.mulVec x)) =
        ENNReal.ofReal (|B.det|⁻¹) * ∫⁻ y : Fin n → ℝ, φ y := by
    intro φ hφ
    have hmul : ∀ x : Fin n → ℝ, φ (B.mulVec x) = φ ((Matrix.toLin' B) x) := fun x => by
      rw [Matrix.toLin'_apply]
    simp_rw [hmul]
    rw [← MeasureTheory.lintegral_map hφ hB_meas,
      Real.map_matrix_volume_pi_eq_smul_volume_pi hB,
      MeasureTheory.lintegral_smul_measure, smul_eq_mul, abs_inv]
  
  let F : (Fin n → ℝ) → ENNReal :=
    fun u => ∑' k : Fin n → ℤ, ENNReal.ofReal (h (B.mulVec (u + coeZ k)))
  let r : ℝ := |B.det|⁻¹ * (Real.sqrt (1 / 2)) ^ n
  let c : ENNReal := ENNReal.ofReal r
  have hr_nonneg : 0 ≤ r := by positivity
  have hφ₁_meas : Measurable (fun y : Fin n → ℝ => ENNReal.ofReal (h y)) :=
    hh_cont.measurable.ennreal_ofReal
  have hB_mulVec_cont : Continuous (fun x : Fin n → ℝ => B.mulVec x) := by
    have : (fun x : Fin n → ℝ => B.mulVec x) = ⇑(Matrix.toLin' B) := by
      funext x
      exact (Matrix.toLin'_apply B x).symm
    rw [this]
    exact hB_cont
  have hF_first : ∫⁻ u in Q, F u = c := by
    have hterm_meas : ∀ k : Fin n → ℤ,
        AEMeasurable (fun u : Fin n → ℝ => ENNReal.ofReal (h (B.mulVec (u + coeZ k))))
          (MeasureTheory.volume.restrict Q) := fun k =>
      (hφ₁_meas.comp
        (hB_mulVec_cont.comp (continuous_id.add continuous_const)).measurable).aemeasurable
    simp only [F]
    rw [MeasureTheory.lintegral_tsum hterm_meas,
      htiling (fun x => ENNReal.ofReal (h (B.mulVec x))),
      hB_chg _ hφ₁_meas, hh_lintegral, ← ENNReal.ofReal_mul (by positivity)]
  have hF_second :
      ∫⁻ u in Q, F u * F u =
        ENNReal.ofReal (|B.det|⁻¹ * (1 / 2 : ℝ) ^ n) *
          ∑' d : Fin n → ℤ,
            ENNReal.ofReal
              (Real.exp (-Real.pi * ∑ i : Fin n, (∑ j : Fin n, B i j * (d j : ℝ)) ^ 2)) := by
    have hF_sq : ∀ u : Fin n → ℝ,
        F u * F u =
          ∑' d : Fin n → ℤ, ∑' k : Fin n → ℤ,
            ENNReal.ofReal (h (B.mulVec (u + coeZ k)) *
              h (B.mulVec (u + coeZ k) + B.mulVec (coeZ d))) := by
      intro u
      simp only [F]
      rw [← ENNReal.tsum_mul_right]
      have hinner : ∀ k : Fin n → ℤ,
          ENNReal.ofReal (h (B.mulVec (u + coeZ k))) *
            (∑' m : Fin n → ℤ, ENNReal.ofReal (h (B.mulVec (u + coeZ m)))) =
          ∑' d : Fin n → ℤ,
            ENNReal.ofReal (h (B.mulVec (u + coeZ k)) *
              h (B.mulVec (u + coeZ k) + B.mulVec (coeZ d))) := by
        intro k
        rw [← ENNReal.tsum_mul_left, ← Equiv.tsum_eq (Equiv.addLeft k)]
        refine tsum_congr fun d => ?_
        have hadd : (Equiv.addLeft k) d = k + d := rfl
        rw [hadd, hcoeZ_add, ← add_assoc, ← ENNReal.ofReal_mul (hh_pos _).le]
        simp only [Matrix.mulVec_add]
      simp_rw [hinner]
      exact ENNReal.tsum_comm
    simp_rw [hF_sq]
    have hφ₂_meas : ∀ v : Fin n → ℝ,
        Measurable (fun y : Fin n → ℝ => ENNReal.ofReal (h y * h (y + v))) := fun v =>
      ((hh_cont.mul (hh_cont.comp (continuous_id.add continuous_const))).measurable).ennreal_ofReal
    have hterm₂_meas : ∀ d k : Fin n → ℤ,
        Measurable (fun u : Fin n → ℝ =>
          ENNReal.ofReal (h (B.mulVec (u + coeZ k)) *
            h (B.mulVec (u + coeZ k) + B.mulVec (coeZ d)))) := fun d k =>
      (hφ₂_meas (B.mulVec (coeZ d))).comp
        (hB_mulVec_cont.comp (continuous_id.add continuous_const)).measurable
    rw [MeasureTheory.lintegral_tsum
      (fun d => (Measurable.tsum (hterm₂_meas d)).aemeasurable)]
    have hper_d : ∀ d : Fin n → ℤ,
        (∫⁻ u in Q, ∑' k : Fin n → ℤ,
          ENNReal.ofReal (h (B.mulVec (u + coeZ k)) *
            h (B.mulVec (u + coeZ k) + B.mulVec (coeZ d)))) =
        ENNReal.ofReal (|B.det|⁻¹ * (1 / 2 : ℝ) ^ n) *
          ENNReal.ofReal
            (Real.exp (-Real.pi * ∑ i : Fin n, (∑ j : Fin n, B i j * (d j : ℝ)) ^ 2)) := by
      intro d
      rw [MeasureTheory.lintegral_tsum (fun k => (hterm₂_meas d k).aemeasurable),
        htiling (fun x => ENNReal.ofReal (h (B.mulVec x) * h (B.mulVec x + B.mulVec (coeZ d)))),
        hB_chg _ (hφ₂_meas (B.mulVec (coeZ d))),
        hh_conv (B.mulVec (coeZ d)),
        ENNReal.ofReal_mul (by positivity),
        ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
      simp only [Matrix.mulVec, dotProduct, coeZ]
    simp_rw [hper_d]
    rw [ENNReal.tsum_mul_left]
  
  have hcs : ∀ a : ENNReal, (c + c) * a ≤ a * a + c * c := by
    intro a
    by_cases ha : a = ⊤
    · subst ha
      rw [ENNReal.top_mul_top, top_add]
      exact le_top
    · set x : ℝ := a.toReal
      have hx : 0 ≤ x := ENNReal.toReal_nonneg
      have ha_eq : a = ENNReal.ofReal x := (ENNReal.ofReal_toReal ha).symm
      rw [ha_eq]
      simp only [c]
      rw [← ENNReal.ofReal_add hr_nonneg hr_nonneg,
        ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul hx,
        ← ENNReal.ofReal_mul hr_nonneg,
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      exact ENNReal.ofReal_le_ofReal (by nlinarith [sq_nonneg (x - r)])
  have hint_le : ∫⁻ u in Q, (c + c) * F u ≤ ∫⁻ u in Q, (F u * F u + c * c) :=
    MeasureTheory.setLIntegral_mono' hQ_meas fun u _ => hcs (F u)
  have hcc_ne_top : c * c ≠ ⊤ := by
    simp only [c, ← ENNReal.ofReal_mul hr_nonneg]
    exact ENNReal.ofReal_ne_top
  have h2c_ne_top : c + c ≠ ⊤ := by
    simp only [c, ← ENNReal.ofReal_add hr_nonneg hr_nonneg]
    exact ENNReal.ofReal_ne_top
  rw [MeasureTheory.lintegral_const_mul' _ _ h2c_ne_top, hF_first, add_mul,
    MeasureTheory.lintegral_add_right _ measurable_const,
    MeasureTheory.setLIntegral_const, hvolQ, mul_one] at hint_le
  have hcs_int : c * c ≤ ∫⁻ u in Q, F u * F u :=
    (ENNReal.add_le_add_iff_right hcc_ne_top).mp hint_le
  have hcc_eq : c * c =
      ENNReal.ofReal (|B.det|⁻¹ * (1 / 2 : ℝ) ^ n) * ENNReal.ofReal (|B.det|⁻¹) := by
    have hpref_nn : 0 ≤ |B.det|⁻¹ * (1 / 2 : ℝ) ^ n := by positivity
    rw [show c * c = ENNReal.ofReal (r * r) from (ENNReal.ofReal_mul hr_nonneg).symm,
      ← ENNReal.ofReal_mul hpref_nn]
    congr 1
    have hsq : (Real.sqrt (1 / 2)) ^ n * (Real.sqrt (1 / 2)) ^ n = (1 / 2 : ℝ) ^ n := by
      rw [← mul_pow, Real.mul_self_sqrt (by norm_num)]
    calc r * r
        = |B.det|⁻¹ * ((Real.sqrt (1 / 2)) ^ n * (Real.sqrt (1 / 2)) ^ n) * |B.det|⁻¹ := by
          dsimp only [r]; ring
      _ = |B.det|⁻¹ * (1 / 2 : ℝ) ^ n * |B.det|⁻¹ := by rw [hsq]
  rw [hcc_eq, hF_second] at hcs_int
  have hpref_pos : 0 < |B.det|⁻¹ * (1 / 2 : ℝ) ^ n := by
    have habs : 0 < |B.det| := abs_pos.mpr hB
    positivity
  exact (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr hpref_pos).ne'
    ENNReal.ofReal_ne_top).mp hcs_int

end SingmastersConjecture
