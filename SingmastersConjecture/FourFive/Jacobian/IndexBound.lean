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
public import SingmastersConjecture.FourFive.Jacobian.Defs

@[expose] public section

namespace SingmastersConjecture

open scoped Matrix

private lemma minkowski_det_bound (M : Matrix (Fin 4) (Fin 4) ℝ) {lam1 : ℝ}
    (hM : M.IsSymm) (hlam : 0 < lam1)
    (hmin : ∀ m : Fin 4 → ℤ, m ≠ 0 →
      lam1 ≤ ∑ i, ∑ j, (m i : ℝ) * (m j : ℝ) * M i j) :
    Real.pi ^ 2 * lam1 ^ 2 / 32 ≤ Real.sqrt M.det := by
  have hM_herm : M.IsHermitian := by
    rwa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  let Q : Matrix (Fin 4) (Fin 4) ℝ := hM_herm.eigenvectorUnitary
  let μ : Fin 4 → ℝ := hM_herm.eigenvalues
  have hQ_star : star Q = Qᵀ := by
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
  have hQ_mul : Q * Qᵀ = 1 := by
    have := Matrix.mem_unitaryGroup_iff.mp hM_herm.eigenvectorUnitary.2; rwa [hQ_star] at this
  have hQ_mul' : Qᵀ * Q = 1 := by
    have := Matrix.mem_unitaryGroup_iff'.mp hM_herm.eigenvectorUnitary.2; rwa [hQ_star] at this
  have hQ_det_sq : Q.det * Q.det = 1 := by
    simpa [Matrix.det_mul, Matrix.det_transpose] using congrArg Matrix.det hQ_mul
  have hQ_abs_det : |Q.det| = 1 := by
    nlinarith [sq_abs Q.det, abs_nonneg Q.det, show Q.det ^ 2 = 1 by rw [sq, hQ_det_sq]]
  have hM_spec : M = Q * Matrix.diagonal μ * Qᵀ := by
    simpa [Q, μ, hQ_star, Unitary.conjStarAlgAut_apply, RCLike.ofReal_real_eq_id] using
      hM_herm.spectral_theorem
  have hM_det : M.det = ∏ k, μ k := by
    rw [hM_spec, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_transpose]
    linear_combination (∏ k, μ k) * hQ_det_sq
  let qM : (Fin 4 → ℝ) → ℝ := fun v => v ⬝ᵥ M.mulVec v
  have hqM_eq (v : Fin 4 → ℝ) : qM v = ∑ i, ∑ j, v i * v j * M i j := by
    simp only [qM, dotProduct, Matrix.mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have hqM_spec (v : Fin 4 → ℝ) : qM v = ∑ k, μ k * (Qᵀ.mulVec v k) ^ 2 := by
    calc qM v = v ⬝ᵥ Q.mulVec ((Matrix.diagonal μ).mulVec (Qᵀ.mulVec v)) := by
          simp only [qM, hM_spec, Matrix.mul_assoc, Matrix.mulVec_mulVec]
      _ = Qᵀ.mulVec v ⬝ᵥ (Matrix.diagonal μ).mulVec (Qᵀ.mulVec v) := by
          rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
      _ = ∑ k, μ k * (Qᵀ.mulVec v k) ^ 2 := by
          simp only [dotProduct, Matrix.mulVec_diagonal]
          exact Finset.sum_congr rfl fun _ _ => by ring
  have hqM_rat (q : Fin 4 → ℚ) : 0 ≤ qM (fun i => (q i : ℝ)) := by
    let D : ℕ := ∏ i : Fin 4, (q i).den
    have hD_pos : (0 : ℝ) < D := Nat.cast_pos.mpr (Finset.prod_pos fun i _ => (q i).den_pos)
    let m : Fin 4 → ℤ := fun i => (q i).num * ((D / (q i).den : ℕ) : ℤ)
    have hm_eq : (fun i => (m i : ℝ)) = (D : ℝ) • (fun i => (q i : ℝ)) := funext fun i => by
      have hmul : ((D / (q i).den : ℕ) : ℝ) * (q i).den = D := by
        exact_mod_cast Nat.div_mul_cancel
          (Finset.dvd_prod_of_mem (fun j => (q j).den) (Finset.mem_univ i))
      have hdn : ((q i).den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (q i).den_nz
      simp only [m, Pi.smul_apply, smul_eq_mul, Int.cast_mul, Int.cast_natCast, Rat.cast_def]
      field_simp; linear_combination (q i).num * hmul
    have hscale : qM (fun i => (m i : ℝ)) = (D : ℝ) ^ 2 * qM (fun i => (q i : ℝ)) := by
      rw [hm_eq]; simp only [qM, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul,
        smul_eq_mul]; ring
    have hnn : 0 ≤ qM (fun i => (m i : ℝ)) := by
      by_cases hm : m = 0
      · simp [qM, hm]
      · exact hlam.le.trans (hqM_eq _ ▸ hmin m hm)
    nlinarith [sq_pos_of_pos hD_pos]
  have hqM_real (v : Fin 4 → ℝ) : 0 ≤ qM v :=
    (DenseRange.piMap fun _ : Fin 4 => Rat.denseRange_cast).induction_on v
      (isClosed_le continuous_const
        (by change Continuous fun v => qM v; simp_rw [hqM_eq]; fun_prop))
      hqM_rat
  have hμ_nonneg (k : Fin 4) : 0 ≤ μ k := by
    have h1 := hqM_real (Q.mulVec (Pi.single k 1))
    rw [hqM_spec, Matrix.mulVec_mulVec, hQ_mul', Matrix.one_mulVec,
      Finset.sum_eq_single k (fun j _ h => by rw [Pi.single_eq_of_ne h]; ring) (by simp)] at h1
    simpa using h1
  let s : Set (EuclideanSpace ℝ (Fin 4)) := Metric.ball 0 (Real.sqrt lam1)
  have hvol_ball : MeasureTheory.volume s = ENNReal.ofReal (Real.pi ^ 2 * lam1 ^ 2 / 2) := by
    rw [show s = Metric.ball 0 (Real.sqrt lam1) from rfl, EuclideanSpace.volume_ball,
      Fintype.card_fin, Nat.cast_ofNat,
      show Real.Gamma ((4 : ℝ) / 2 + 1) = 2 by
        rw [show (4 : ℝ) / 2 + 1 = ((2 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
        norm_num,
      ← ENNReal.ofReal_pow (Real.sqrt_nonneg _), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, pow_mul,
      Real.sq_sqrt hlam.le, Real.sq_sqrt Real.pi_pos.le]; ring
  have hbound_eps (ε : ℝ) (hε : 0 < ε) :
      Real.pi ^ 2 * lam1 ^ 2 / 32 ≤ Real.sqrt (∏ k, (μ k + ε)) := by
    have hμε (k : Fin 4) : 0 < μ k + ε := by linarith [hμ_nonneg k]
    let B : Matrix (Fin 4) (Fin 4) ℝ := Q * Matrix.diagonal (fun k => Real.sqrt (μ k + ε))
    have hB_abs_det : |B.det| = Real.sqrt (∏ k, (μ k + ε)) := by
      have hnn : 0 ≤ ∏ k, Real.sqrt (μ k + ε) := Finset.prod_nonneg fun k _ => Real.sqrt_nonneg _
      rw [Matrix.det_mul, Matrix.det_diagonal, abs_mul, hQ_abs_det, one_mul, abs_of_nonneg hnn,
        ← Real.sqrt_sq hnn, ← Finset.prod_pow]
      congr 1; exact Finset.prod_congr rfl fun k _ => Real.sq_sqrt (hμε k).le
    have hB_det_ne : B.det ≠ 0 := fun h0 =>
      (Real.sqrt_pos.mpr (Finset.prod_pos fun k _ => hμε k)).ne'
        (by rw [h0, abs_zero] at hB_abs_det; exact hB_abs_det.symm)
    have hB_li : LinearIndependent ℝ (fun j => B j) :=
      Fintype.linearIndependent_iff.mpr fun c hc j => by
        by_contra hcj
        exact (by rwa [Matrix.det_transpose] : Bᵀ.det ≠ 0)
          (Matrix.exists_mulVec_eq_zero_iff.mp ⟨c, fun h => hcj (congrFun h j), funext fun k => by
            simpa [Matrix.mulVec, dotProduct, mul_comm] using congrFun hc k⟩)
    let b_pi : Module.Basis (Fin 4) ℝ (Fin 4 → ℝ) :=
      basisOfLinearIndependentOfCardEqFinrank hB_li (by simp)
    let b_E : Module.Basis (Fin 4) ℝ (EuclideanSpace ℝ (Fin 4)) :=
      b_pi.map (WithLp.linearEquiv 2 ℝ (Fin 4 → ℝ)).symm
    let L_E : AddSubgroup (EuclideanSpace ℝ (Fin 4)) :=
      (Submodule.span ℤ (Set.range b_E)).toAddSubgroup
    have : Countable ↥L_E := (show Function.Surjective (fun n : Fin 4 → ℤ =>
      (⟨∑ j, n j • b_E j, Submodule.sum_mem _ fun j _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)⟩ : ↥L_E)) from
      fun ⟨_, hx⟩ => let ⟨n, hn⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).mp hx
        ⟨n, Subtype.ext hn⟩).countable
    have hvol_fund : MeasureTheory.volume (ZSpan.fundamentalDomain b_E) =
        ENNReal.ofReal (Real.sqrt (∏ k, (μ k + ε))) := by
      have hpre : (WithLp.toLp 2) ⁻¹' ZSpan.fundamentalDomain b_E = ZSpan.fundamentalDomain b_pi :=
        by ext x; simp [ZSpan.mem_fundamentalDomain, b_E]
      rw [← (PiLp.volume_preserving_toLp (Fin 4)).measure_preimage
          (ZSpan.fundamentalDomain_measurableSet b_E).nullMeasurableSet,
        hpre, ZSpan.volume_fundamentalDomain b_pi,
        show Matrix.of ⇑b_pi = B by ext j k; simp [b_pi], hB_abs_det]
    have hle_enn : MeasureTheory.volume s ≤
        MeasureTheory.volume (ZSpan.fundamentalDomain b_E) *
          2 ^ Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) := by
      by_contra hlt; push Not at hlt
      obtain ⟨⟨x, hx_mem⟩, hx_ne, hx_ball⟩ :=
        MeasureTheory.exists_ne_zero_mem_lattice_of_measure_mul_two_pow_lt_measure
          (ZSpan.isAddFundamentalDomain' b_E MeasureTheory.volume)
          (fun x hx => by simpa [s, mem_ball_zero_iff] using hx) (convex_ball 0 _) hlt
      obtain ⟨n, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).mp hx_mem
      have hn_ne : n ≠ 0 := fun h0 => hx_ne (Subtype.ext (by simp [h0]))
      have hofLp (k : Fin 4) : (∑ j, n j • b_E j).ofLp k =
          Real.sqrt (μ k + ε) * Qᵀ.mulVec (fun j => (n j : ℝ)) k := by
        change ((WithLp.linearEquiv 2 ℝ (Fin 4 → ℝ)) (∑ j, n j • b_E j)) k = _
        simp only [map_sum, Finset.sum_apply, map_zsmul, zsmul_eq_mul, Pi.mul_apply,
          Pi.intCast_apply, b_E, Module.Basis.map_apply, LinearEquiv.apply_symm_apply, b_pi,
          coe_basisOfLinearIndependentOfCardEqFinrank, B, Matrix.mul_apply, Matrix.diagonal_apply,
          mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Matrix.mulVec,
          dotProduct, Matrix.transpose_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring
      have hnorm_ge : lam1 ≤ ‖∑ j, n j • b_E j‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        have hsq : (∑ k, ‖(∑ j, n j • b_E j).ofLp k‖ ^ 2) =
            ∑ k, (μ k + ε) * (Qᵀ.mulVec (fun j => (n j : ℝ)) k) ^ 2 :=
          Finset.sum_congr rfl fun k _ => by
            rw [Real.norm_eq_abs, sq_abs, hofLp k, mul_pow, Real.sq_sqrt (hμε k).le]
        rw [hsq]
        exact (hqM_eq _ ▸ hmin n hn_ne).trans <| (hqM_spec _).le.trans <|
          Finset.sum_le_sum fun k _ => by nlinarith [sq_nonneg (Qᵀ.mulVec (fun j => (n j : ℝ)) k)]
      have hlt' : ‖∑ j, n j • b_E j‖ < Real.sqrt lam1 := by
        simpa [s, mem_ball_zero_iff] using hx_ball
      nlinarith [norm_nonneg (∑ j, n j • b_E j), Real.sqrt_nonneg lam1, Real.sq_sqrt hlam.le]
    rw [hvol_ball, hvol_fund, finrank_euclideanSpace_fin,
      show (2 : ENNReal) ^ 4 = ENNReal.ofReal 16 by norm_num,
      ← ENNReal.ofReal_mul (Real.sqrt_nonneg _)] at hle_enn
    linarith [(ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hle_enn]
  have hc : Continuous (fun ε : ℝ => Real.sqrt (∏ k : Fin 4, (μ k + ε))) := by fun_prop
  have h0 : Filter.Tendsto (fun ε : ℝ => Real.sqrt (∏ k : Fin 4, (μ k + ε))) (nhds 0)
      (nhds (Real.sqrt M.det)) := by simpa [hM_det] using hc.tendsto 0
  exact ge_of_tendsto (h0.comp tendsto_one_div_add_atTop_nhds_zero_nat)
    (.of_forall fun n => hbound_eps _ (by positivity))

theorem abstract_mordell_weil_index_bound {A : Type*} [AddCommGroup A]
    (P : Fin 4 → A) (h : A → ℝ)
    (C_minus C_plus C_B lam1 D_max : ℝ)
    (hCm : 0 ≤ C_minus) (hCp : 0 ≤ C_plus) (hCB : 0 ≤ C_B)
    (hlam : 0 < lam1) (hDmax : 0 < D_max)
    (hh_nonneg : ∀ x : A, 0 ≤ h x)
    (h_cover : ∀ x : A, ∃ (m : Fin 4 → ℤ) (y : A), x = linComb4 P m + (2 : ℤ) • y)
    (h_indep : ∀ m : Fin 4 → ℤ, (∃ y : A, linComb4 P m = (2 : ℤ) • y) →
      ∀ i : Fin 4, (2 : ℤ) ∣ m i)
    (h_fin : ∀ B : ℝ, {x : A | h x ≤ B}.Finite)
    (h_dup : ∀ x : A, 4 * h x - C_minus ≤ h ((2 : ℕ) • x) ∧
      h ((2 : ℕ) • x) ≤ 4 * h x + C_plus)
    (h_para : ∀ x y : A, h (x + y) + h (x - y) ≤ 2 * h x + 2 * h y + C_B)
    (h_min : ∀ x : A, x ≠ 0 → lam1 ≤ tateHeight h x)
    (h_det : (tateHeightMatrix h P).det ≤ D_max) :
    (∀ (n : ℕ) (x : A), 0 < n → n • x = 0 → x = 0) ∧
    Function.Injective (linComb4 P) ∧
    1 ≤ (linComb4 P).range.index ∧
    ¬ (2 ∣ (linComb4 P).range.index) ∧
    ((linComb4 P).range.index : ℝ) ≤
      32 * Real.sqrt D_max / (Real.pi ^ 2 * lam1 ^ 2) := by
  have _ := And.intro hCp (And.intro hCB hDmax)
  let a : A → ℕ → ℝ := fun x n => h ((2 ^ n : ℕ) • x) / (4 : ℝ) ^ n
  have ha_step (x : A) (n : ℕ) :
      -C_minus / 4 ^ (n + 1) ≤ a x (n + 1) - a x n ∧
      a x (n + 1) - a x n ≤ C_plus / 4 ^ (n + 1) := by
    have hd := h_dup ((2 ^ n : ℕ) • x)
    rw [show a x (n + 1) - a x n = (h ((2 : ℕ) • (2 ^ n : ℕ) • x) -
        4 * h ((2 ^ n : ℕ) • x)) / (4 : ℝ) ^ (n + 1) by
      simp only [a]; rw [pow_succ, mul_nsmul, pow_succ]; field_simp]
    exact ⟨div_le_div_of_nonneg_right (by linarith) (by positivity),
      div_le_div_of_nonneg_right (by linarith) (by positivity)⟩
  have hh_tendsto (x : A) : Filter.Tendsto (a x) Filter.atTop (nhds (tateHeight h x)) := by
    obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete <|
      cauchySeq_of_le_geometric (1 / 4) (max C_plus C_minus / 4) (by norm_num) fun n => by
        rw [Real.dist_eq, abs_sub_comm, abs_le,
          show max C_plus C_minus / 4 * (1 / 4 : ℝ) ^ n = max C_plus C_minus / 4 ^ (n + 1) by
            rw [one_div, inv_pow, pow_succ']; ring]
        have hs := ha_step x n
        have h1 := le_max_left C_plus C_minus; have h2 := le_max_right C_plus C_minus
        refine ⟨le_trans ?_ hs.1, le_trans hs.2 (div_le_div_of_nonneg_right h1 (by positivity))⟩
        rw [← neg_div]; exact div_le_div_of_nonneg_right (by linarith) (by positivity)
    rwa [show tateHeight h x = L from hL.limUnder_eq]
  have hh_nonneg_hat (x : A) : 0 ≤ tateHeight h x :=
    ge_of_tendsto (hh_tendsto x) (.of_forall fun _ => div_nonneg (hh_nonneg _) (by positivity))
  have hh_zero : tateHeight h 0 = 0 :=
    tendsto_nhds_unique (hh_tendsto 0) <| by
      simpa [a, div_eq_mul_inv, inv_pow] using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
        (by norm_num : (4 : ℝ)⁻¹ < 1)).const_mul (h 0)
  have hh_lower (x : A) : h x - C_minus / 3 ≤ tateHeight h x := by
    have hN (N : ℕ) : h x - C_minus / 3 * (1 - 1 / (4 : ℝ) ^ N) ≤ a x N := by
      induction N with
      | zero => simp [a]
      | succ N ih =>
        have h1 := (ha_step x N).1; rw [neg_div] at h1
        have : C_minus / 3 * (1 - 1 / (4 : ℝ) ^ N) + C_minus / 4 ^ (N + 1) =
            C_minus / 3 * (1 - 1 / 4 ^ (N + 1)) := by rw [pow_succ]; field_simp; ring
        linarith
    exact ge_of_tendsto (hh_tendsto x) (.of_forall fun N => by
      linarith [hN N, show (0 : ℝ) ≤ C_minus / 3 * (1 / (4 : ℝ) ^ N) by positivity])
  have hh_dup (x : A) : tateHeight h (x + x) = 4 * tateHeight h x :=
    tendsto_nhds_unique (hh_tendsto _) <| (funext fun n => by
      simp only [a, ← two_nsmul, ← mul_nsmul, ← pow_succ', pow_succ]; ring :
      a (x + x) = fun n => 4 * a x (n + 1)) ▸
        ((Filter.tendsto_add_atTop_iff_nat 1).mpr (hh_tendsto x)).const_mul 4
  have hh_para_le (x y : A) :
      tateHeight h (x + y) + tateHeight h (x - y) ≤ 2 * tateHeight h x + 2 * tateHeight h y := by
    refine le_of_tendsto_of_tendsto ((hh_tendsto _).add (hh_tendsto _)) (by
      simpa using (((hh_tendsto x).const_mul 2).add ((hh_tendsto y).const_mul 2)).add
        ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
          (by norm_num : (4 : ℝ)⁻¹ < 1)).const_mul C_B)) (.of_forall fun n => ?_)
    have hb := h_para ((2 ^ n : ℕ) • x) ((2 ^ n : ℕ) • y)
    rw [← smul_add, ← smul_sub] at hb
    have hdiv := div_le_div_of_nonneg_right hb (by positivity : (0 : ℝ) ≤ 4 ^ n)
    simp only [a, div_eq_mul_inv] at hdiv ⊢; linarith
  have hh_para (x y : A) :
      tateHeight h (x + y) + tateHeight h (x - y) = 2 * tateHeight h x + 2 * tateHeight h y := by
    have h1 := hh_para_le x y; have h2 := hh_para_le (x + y) (x - y)
    rw [show (x + y) + (x - y) = x + x by abel, show (x + y) - (x - y) = y + y by abel,
      hh_dup, hh_dup] at h2; linarith
  let B : A → A → ℝ := fun x y => (tateHeight h (x + y) - tateHeight h x - tateHeight h y) / 2
  have B_alt (x y : A) : B x y = (tateHeight h (x + y) - tateHeight h (x - y)) / 4 := by
    simp only [B]; linarith [hh_para x y]
  have B_symm (x y : A) : B x y = B y x := by simp only [B, add_comm x y]; ring
  have B_diag (x : A) : B x x = tateHeight h x := by simp only [B, hh_dup]; ring
  have B_mid (x₁ x₂ y : A) : B (x₁ + x₂) y + B (x₁ - x₂) y = 2 * B x₁ y := by
    rw [B_alt, B_alt, B_alt]
    have h1 := hh_para (x₁ + y) x₂; have h2 := hh_para (x₁ - y) x₂
    rw [show x₁ + y + x₂ = x₁ + x₂ + y by abel, show x₁ + y - x₂ = x₁ - x₂ + y by abel] at h1
    rw [show x₁ - y + x₂ = x₁ + x₂ - y by abel, show x₁ - y - x₂ = x₁ - x₂ - y by abel] at h2
    linarith
  have B_neg (x y : A) : B (-x) y = -B x y := by
    have := B_mid 0 x y; simp only [zero_add, zero_sub, B, hh_zero] at this ⊢; linarith
  have B_add (x₁ x₂ y : A) : B (x₁ + x₂) y = B x₁ y + B x₂ y := by
    have h1 := B_mid x₁ x₂ y; have h2 := B_mid x₂ x₁ y
    rw [add_comm x₂ x₁, show x₂ - x₁ = -(x₁ - x₂) by abel, B_neg] at h2; linarith
  let B_bi : A →+ A →+ ℝ := AddMonoidHom.mk'
    (fun x => AddMonoidHom.mk' (B x) fun y₁ y₂ => by rw [B_symm, B_add, B_symm y₁, B_symm y₂])
    fun x₁ x₂ => by ext y; exact B_add x₁ x₂ y
  have hB_bi (x y : A) : B_bi x y = B x y := rfl
  have hh_neg (x : A) : tateHeight h (-x) = tateHeight h x := by
    simpa only [hB_bi, B_diag] using (show B_bi (-x) (-x) = B_bi x x by simp)
  have hh_nsmul (n : ℕ) (x : A) : tateHeight h (n • x) = (n : ℝ) ^ 2 * tateHeight h x := by
    simpa only [hB_bi, B_diag] using (show B_bi (n • x) (n • x) = (n : ℝ) ^ 2 * B_bi x x by
      simp only [map_nsmul, AddMonoidHom.nsmul_apply, nsmul_eq_mul]; ring)
  have hh_tri (x y : A) : Real.sqrt (tateHeight h (x + y)) ≤
      Real.sqrt (tateHeight h x) + Real.sqrt (tateHeight h y) := by
    set X := tateHeight h x; set Y := tateHeight h y; set Z := B x y
    have hX := hh_nonneg_hat x; have hY := hh_nonneg_hat y
    have hQ_rat (r : ℚ) : 0 ≤ X * ((r : ℝ) * (r : ℝ)) + (2 * Z) * (r : ℝ) + Y := by
      have hcomb : 0 ≤ B_bi (r.num • x + (r.den : ℤ) • y) (r.num • x + (r.den : ℤ) • y) := by
        simpa only [hB_bi, B_diag] using hh_nonneg_hat _
      simp only [map_add, AddMonoidHom.add_apply, map_zsmul, AddMonoidHom.zsmul_apply,
        zsmul_eq_mul, Int.cast_natCast, hB_bi, B_diag, B_symm y x] at hcomb
      have hden : (0 : ℝ) < r.den := Nat.cast_pos.mpr r.pos
      rw [Rat.cast_def, show X * (((r.num : ℝ) / r.den) * ((r.num : ℝ) / r.den)) +
          2 * Z * ((r.num : ℝ) / r.den) + Y =
          ((r.num : ℝ) * ((r.num : ℝ) * X + (r.den : ℝ) * Z) +
            (r.den : ℝ) * ((r.num : ℝ) * Z + (r.den : ℝ) * Y)) / (r.den : ℝ) ^ 2 by
        field_simp; ring]
      exact div_nonneg hcomb (sq_nonneg _)
    have hQ_real (t : ℝ) : 0 ≤ X * (t * t) + (2 * Z) * t + Y :=
      Rat.denseRange_cast.induction_on t (isClosed_le continuous_const (by fun_prop)) hQ_rat
    have hcs : Z ^ 2 ≤ X * Y := by
      have := discrim_le_zero hQ_real; unfold discrim at this; linarith
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    have hZ : Z ≤ Real.sqrt X * Real.sqrt Y := by
      nlinarith [Real.sq_sqrt hX, Real.sq_sqrt hY,
        mul_nonneg (Real.sqrt_nonneg X) (Real.sqrt_nonneg Y)]
    nlinarith [Real.sq_sqrt hX, Real.sq_sqrt hY,
      show tateHeight h (x + y) = X + Y + 2 * Z by simp [X, Y, Z, B]; ring]
  have hB_bilin4 (v : Fin 4 → A) (a b : Fin 4 → ℤ) :
      B (∑ i, a i • v i) (∑ j, b j • v j) =
      ∑ i, ∑ j, (a i : ℝ) * (b j : ℝ) * B (v i) (v j) := by
    rw [← hB_bi]
    simp only [map_sum, AddMonoidHom.finsetSum_apply, map_zsmul, AddMonoidHom.zsmul_apply,
      zsmul_eq_mul, hB_bi, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have htors (n : ℕ) (x : A) (hn : 0 < n) (hnx : n • x = 0) : x = 0 := by
    by_contra hx
    have : (n : ℝ) ^ 2 * tateHeight h x = 0 := by rw [← hh_nsmul, hnx, hh_zero]
    have : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
    nlinarith [h_min x hx]
  have : IsAddTorsionFree A :=
    { nsmul_right_injective := fun n hn x y hxy => by
        dsimp only at hxy
        exact sub_eq_zero.mp <|
          htors n _ (Nat.pos_of_ne_zero hn) (by rw [smul_sub, hxy, sub_self]) }
  have h_cover01 (x : A) : ∃ (c : Fin 4 → Fin 2) (y : A),
      x = linComb4 P (fun i => ((c i : ℕ) : ℤ)) + (2 : ℤ) • y := by
    obtain ⟨m, y, rfl⟩ := h_cover x
    refine ⟨fun i => ⟨(m i % 2).toNat, by omega⟩, linComb4 P (fun i => m i / 2) + y, ?_⟩
    rw [smul_add, ← add_assoc, ← map_zsmul, ← map_add]
    congr 2; ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; omega
  let rOf : (Fin 4 → Fin 2) → A := fun c => linComb4 P (fun i => ((c i : ℕ) : ℤ))
  let M0 : ℝ := Finset.univ.sup' ⟨0, Finset.mem_univ _⟩ (fun c => Real.sqrt (tateHeight h (rOf c)))
  have hM0_ge (c : Fin 4 → Fin 2) : Real.sqrt (tateHeight h (rOf c)) ≤ M0 :=
    Finset.le_sup' (fun c => Real.sqrt (tateHeight h (rOf c))) (Finset.mem_univ c)
  let S_set : Set A := Set.range rOf ∪ {z | h z ≤ (M0 + 1) ^ 2 + C_minus / 3}
  have hS_fin : S_set.Finite := (Set.finite_range rOf).union (h_fin _)
  have hspan_descent (n : ℕ) : ∀ x : A,
      Real.sqrt (tateHeight h x) - M0 ≤ (2 : ℝ) ^ n → x ∈ Submodule.span ℤ S_set := by
    induction n with
    | zero =>
      intro x hx
      have hle : tateHeight h x ≤ (M0 + 1) ^ 2 :=
        (Real.sqrt_le_iff.mp (by rw [pow_zero] at hx; linarith)).2
      exact Submodule.subset_span (Or.inr (show h x ≤ _ by linarith [hh_lower x]))
    | succ n ih =>
      intro x hx
      obtain ⟨c, y, hxy⟩ := h_cover01 x
      have h2s : 2 * Real.sqrt (tateHeight h y) = Real.sqrt (tateHeight h (x + -rOf c)) := by
        rw [show x + -rOf c = (2 : ℕ) • y by
            rw [← natCast_zsmul]; change _ = (2 : ℤ) • y; rw [hxy]; abel,
          hh_nsmul]; push_cast; rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
      have h1 := hh_tri x (-rOf c); rw [hh_neg] at h1
      rw [hxy]
      exact Submodule.add_mem _ (Submodule.subset_span (Or.inl ⟨c, rfl⟩))
        (Submodule.smul_mem _ (2 : ℤ) (ih y (by rw [pow_succ] at hx; linarith [hM0_ge c])))
  have hspan_top : Submodule.span ℤ S_set = ⊤ := eq_top_iff.mpr fun x _ =>
    let ⟨n, hn⟩ := exists_nat_gt (Real.sqrt (tateHeight h x) - M0)
    hspan_descent n x (hn.le.trans (by exact_mod_cast Nat.lt_two_pow_self.le))
  have : Module.Finite ℤ A :=
    Module.Finite.of_fg_top ⟨hS_fin.toFinset, by rw [Set.Finite.coe_toFinset]; exact hspan_top⟩
  have : Module.Free ℤ A := Module.free_of_finite_type_torsion_free'
  let ι := Module.Free.ChooseBasisIndex ℤ A
  let : Fintype ι := Fintype.ofFinite ι
  let : DecidableEq ι := Classical.decEq ι
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let e_ι : A ≃ₗ[ℤ] (ι → ℤ) := (Module.Free.chooseBasis ℤ A).equivFun
  let U_ι : Matrix ι (Fin 4) ℤ := Matrix.of fun i j => e_ι (P j) i
  have hU_ι_eq (m : Fin 4 → ℤ) : e_ι (linComb4 P m) = U_ι.mulVec m := by
    ext i
    simp only [linComb4, AddMonoidHom.coe_mk, ZeroHom.coe_mk, map_sum, Finset.sum_apply,
      map_zsmul, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, U_ι, Matrix.of_apply]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  let f : (Fin 4 → ZMod 2) →ₗ[ZMod 2] (ι → ZMod 2) :=
    Matrix.toLin' (U_ι.map (Int.castRingHom (ZMod 2)))
  have hf_bij : Function.Bijective f := by
    refine ⟨(injective_iff_map_eq_zero f).mpr fun c hc => ?_, fun v => ?_⟩
    · let m : Fin 4 → ℤ := fun j => ((c j).val : ℤ)
      have heven (i : ι) : (2 : ℤ) ∣ e_ι (linComb4 P m) i := by
        rw [hU_ι_eq m]
        exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp
          (by simpa [f, Matrix.mulVec, dotProduct, m] using congrFun hc i)
      have h2y : ∃ y : A, linComb4 P m = (2 : ℤ) • y :=
        ⟨e_ι.symm (fun i => e_ι (linComb4 P m) i / 2), e_ι.injective <| by
          rw [map_zsmul, e_ι.apply_symm_apply]
          ext i; exact (Int.mul_ediv_cancel' (heven i)).symm⟩
      ext j
      simpa [m] using (ZMod.intCast_zmod_eq_zero_iff_dvd (m j) 2).mpr (h_indep m h2y j)
    · obtain ⟨m, y, hxy⟩ := h_cover (e_ι.symm fun i => ((v i).val : ℤ))
      refine ⟨fun j => ((m j : ℤ) : ZMod 2), funext fun i => ?_⟩
      have h1 := congrArg (fun z => ((e_ι z i : ℤ) : ZMod 2)) hxy
      have h2 : (2 : ZMod 2) = 0 := rfl
      simp only [e_ι.apply_symm_apply, Int.cast_natCast, ZMod.natCast_zmod_val, map_add,
        Pi.add_apply, map_zsmul, Pi.smul_apply, smul_eq_mul, Int.cast_add, Int.cast_mul,
        Int.cast_ofNat, h2, zero_mul, add_zero, hU_ι_eq] at h1
      simpa [f, Matrix.mulVec, dotProduct] using h1.symm
  have hcard : Fintype.card ι = 4 := (Nat.pow_right_injective (le_refl 2) (by
    simpa [ZMod.card] using Fintype.card_of_bijective hf_bij : 2 ^ 4 = 2 ^ Fintype.card ι)).symm
  let eqv : ι ≃ Fin 4 := Fintype.equivFinOfCardEq hcard
  let e : A ≃ₗ[ℤ] (Fin 4 → ℤ) := e_ι.trans (LinearEquiv.funCongrLeft ℤ ℤ eqv.symm)
  let U : Matrix (Fin 4) (Fin 4) ℤ := Matrix.of fun i j => e (P j) i
  have hU_eq (m : Fin 4 → ℤ) : e (linComb4 P m) = U.mulVec m :=
    funext fun i => congrFun (hU_ι_eq m) (eqv.symm i)
  have hU_odd : ((U.det : ℤ) : ZMod 2) ≠ 0 := by
    have hdet : (U.map (Int.castRingHom (ZMod 2))).det = ((U.det : ℤ) : ZMod 2) :=
      (RingHom.map_det (Int.castRingHom (ZMod 2)) U).symm
    rw [← hdet]; intro h0
    obtain ⟨c, hc_ne, hc0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
    exact hc_ne <| hf_bij.1 (by
      rw [map_zero]; ext i
      simpa [U, U_ι, e, f, Matrix.mulVec, dotProduct] using congrFun hc0 (eqv i))
  have hU_det : U.det ≠ 0 := fun h0 => hU_odd (by simp [h0])
  have hinj : Function.Injective (linComb4 P) := (injective_iff_map_eq_zero _).mpr fun m hm => by
    have hmul : U.det • m = 0 := by
      rw [← Matrix.one_mulVec m, ← Matrix.smul_mulVec, ← Matrix.adjugate_mul,
        ← Matrix.mulVec_mulVec, ← hU_eq, hm, map_zero, Matrix.mulVec_zero]
    exact funext fun i => (mul_eq_zero.mp (congrFun hmul i)).resolve_left hU_det
  set G : AddSubgroup A := (linComb4 P).range
  let bA : Module.Basis (Fin 4) ℤ A := (Pi.basisFun ℤ (Fin 4)).map e.symm
  let eG : (Fin 4 → ℤ) ≃ₗ[ℤ] G :=
    { toFun := fun m => ⟨linComb4 P m, ⟨m, rfl⟩⟩
      invFun := fun y => Classical.choose y.2
      left_inv := fun m => hinj (Classical.choose_spec (⟨m, rfl⟩ : linComb4 P m ∈ G))
      right_inv := fun y => Subtype.ext (Classical.choose_spec y.2)
      map_add' := fun m₁ m₂ => Subtype.ext (map_add (linComb4 P) m₁ m₂)
      map_smul' := fun c m => Subtype.ext (map_zsmul (linComb4 P) c m) }
  have hidx_nat : G.index = U.det.natAbs := by
    have hidx := AddSubgroup.index_eq_natAbs_det bA G ((Pi.basisFun ℤ (Fin 4)).map eG)
    have hmat : bA.toMatrix (fun j => (((Pi.basisFun ℤ (Fin 4)).map eG) j).val) = U := by
      ext i j
      simp only [bA, eG, Module.Basis.toMatrix_apply, Module.Basis.map_repr, Module.Basis.map_apply,
        Pi.basisFun_repr, Pi.basisFun_apply, LinearEquiv.symm_symm, LinearEquiv.trans_apply,
        LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, hU_eq, Matrix.mulVec, dotProduct,
        Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
        ↓reduceIte]
    rwa [Module.Basis.det_apply, hmat] at hidx
  have hidx_ge1 : 1 ≤ G.index :=
    Nat.one_le_iff_ne_zero.mpr (hidx_nat ▸ Int.natAbs_ne_zero.mpr hU_det)
  have hodd : ¬ (2 ∣ G.index) := fun hdvd => hU_odd <|
    (ZMod.intCast_zmod_eq_zero_iff_dvd U.det 2).mpr <| Int.natCast_dvd.mpr (hidx_nat ▸ hdvd)
  have hidx_real : (G.index : ℝ) = |(U.det : ℝ)| := by
    rw [hidx_nat, ← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
  let M_A : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun i j => B (bA i) (bA j)
  have hMA_symm : M_A.IsSymm := by ext i j; exact B_symm _ _
  have hsum_v (m : Fin 4 → ℤ) : (∑ i, m i • bA i) = e.symm m := e.injective <| by
    rw [e.apply_symm_apply, map_sum]; ext k; simp [bA, Pi.single_apply]
  have hMA_min (m : Fin 4 → ℤ) (hm : m ≠ 0) :
      lam1 ≤ ∑ i, ∑ j, (m i : ℝ) * (m j : ℝ) * M_A i j := by
    have hne : (∑ i, m i • bA i) ≠ 0 := fun h0 => hm (by
      rw [hsum_v] at h0; simpa using congrArg e h0)
    simp only [M_A, Matrix.of_apply, ← hB_bilin4 bA m m, B_diag]
    exact h_min _ hne
  have hMA_sqrt := minkowski_det_bound M_A hMA_symm hlam hMA_min
  let U_R : Matrix (Fin 4) (Fin 4) ℝ := U.map (Int.cast : ℤ → ℝ)
  have hPj (j : Fin 4) : P j = ∑ i, U i j • bA i := by
    rw [hsum_v]; apply e.injective; rw [e.apply_symm_apply]
    rw [← show linComb4 P (Pi.single j 1) = P j by simp [linComb4, Pi.single_apply], hU_eq]
    ext i; simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  have hMG_eq : tateHeightMatrix h P = U_Rᵀ * M_A * U_R := by
    ext j k
    change B (P j) (P k) = _
    rw [hPj j, hPj k, hB_bilin4]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, U_R, Matrix.map_apply, M_A,
      Matrix.of_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have hMG_det : (tateHeightMatrix h P).det = (G.index : ℝ) ^ 2 * M_A.det := by
    have hUR : U_R.det = (U.det : ℝ) := (RingHom.map_det (Int.castRingHom ℝ) U).symm
    rw [hMG_eq, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hUR, hidx_real, sq_abs]; ring
  have hbound : (G.index : ℝ) ≤ 32 * Real.sqrt D_max / (Real.pi ^ 2 * lam1 ^ 2) := by
    have h1 : (G.index : ℝ) * (Real.pi ^ 2 * lam1 ^ 2 / 32) ≤ Real.sqrt D_max :=
      (mul_le_mul_of_nonneg_left hMA_sqrt (by positivity)).trans <| by
        rw [← Real.sqrt_sq (Nat.cast_nonneg G.index), ← Real.sqrt_mul (sq_nonneg _), ← hMG_det]
        exact Real.sqrt_le_sqrt h_det
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < Real.pi ^ 2 * lam1 ^ 2)]; linarith
  exact ⟨htors, hinj, hidx_ge1, hodd, hbound⟩

end SingmastersConjecture
