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

set_option maxHeartbeats 2000000 in
-- Ported proof from LEMMA proof graph.
theorem real_symm_posdef_minkowski_det_bound (M : Matrix (Fin 4) (Fin 4) ℝ) (lam1 : ℝ)
    (hM : M.IsSymm) (hlam : 0 < lam1)
    (hmin : ∀ m : Fin 4 → ℤ, m ≠ 0 →
      lam1 ≤ ∑ i : Fin 4, ∑ j : Fin 4, (m i : ℝ) * (m j : ℝ) * M i j) :
    0 < M.det ∧ Real.pi ^ 2 * lam1 ^ 2 / 32 ≤ Real.sqrt M.det :=
by
  have hM_herm : M.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    exact hM
  let Q : Matrix (Fin 4) (Fin 4) ℝ := (hM_herm.eigenvectorUnitary : Matrix (Fin 4) (Fin 4) ℝ)
  let μ : Fin 4 → ℝ := hM_herm.eigenvalues
  have hQ_unit : Q ∈ Matrix.unitaryGroup (Fin 4) ℝ := hM_herm.eigenvectorUnitary.2
  have hQ_star : star Q = Q.transpose := by
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
  have hQ_mul : Q * Q.transpose = 1 := by
    have := Matrix.mem_unitaryGroup_iff.mp hQ_unit
    rwa [hQ_star] at this
  have hQ_mul' : Q.transpose * Q = 1 := by
    have := Matrix.mem_unitaryGroup_iff'.mp hQ_unit
    rwa [hQ_star] at this
  have hQ_det_sq : Q.det * Q.det = 1 := by
    have := congrArg Matrix.det hQ_mul
    simpa [Matrix.det_mul, Matrix.det_transpose] using this
  have hQ_abs_det : |Q.det| = 1 := by
    have h1 : |Q.det| ^ 2 = 1 := by rw [sq_abs, sq, hQ_det_sq]
    nlinarith only [h1, abs_nonneg Q.det]
  have hM_spec : M = Q * Matrix.diagonal μ * Q.transpose := by
    have h := hM_herm.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at h
    simpa [Q, μ, hQ_star, RCLike.ofReal_real_eq_id] using h
  have hM_det : M.det = ∏ k : Fin 4, μ k := by
    rw [hM_spec, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_transpose]
    calc Q.det * (∏ k : Fin 4, μ k) * Q.det
        = (Q.det * Q.det) * (∏ k : Fin 4, μ k) := by ring
      _ = ∏ k : Fin 4, μ k := by rw [hQ_det_sq, one_mul]
  let qM : (Fin 4 → ℝ) → ℝ := fun v => ∑ i : Fin 4, ∑ j : Fin 4, v i * v j * M i j
  have hM_entry : ∀ i j : Fin 4, M i j = ∑ k : Fin 4, Q i k * μ k * Q j k := by
    intro i j
    rw [hM_spec, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.transpose_apply]
  have hqM_spec : ∀ v : Fin 4 → ℝ, qM v = ∑ k : Fin 4, μ k * ((Q.transpose.mulVec v) k) ^ 2 := by
    intro v
    dsimp only [qM]
    have h1 : (∑ i : Fin 4, ∑ j : Fin 4, v i * v j * M i j) =
        ∑ i : Fin 4, ∑ j : Fin 4, ∑ k : Fin 4, μ k * ((Q i k * v i) * (Q j k * v j)) := by
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [hM_entry i j, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [h1]
    have h2 : (∑ i : Fin 4, ∑ j : Fin 4, ∑ k : Fin 4, μ k * ((Q i k * v i) * (Q j k * v j))) =
        ∑ k : Fin 4, ∑ i : Fin 4, ∑ j : Fin 4, μ k * ((Q i k * v i) * (Q j k * v j)) := by
      calc (∑ i : Fin 4, ∑ j : Fin 4, ∑ k : Fin 4, μ k * ((Q i k * v i) * (Q j k * v j)))
          = ∑ i : Fin 4, ∑ k : Fin 4, ∑ j : Fin 4, μ k * ((Q i k * v i) * (Q j k * v j)) :=
              Finset.sum_congr rfl fun i _ => Finset.sum_comm
        _ = ∑ k : Fin 4, ∑ i : Fin 4, ∑ j : Fin 4, μ k * ((Q i k * v i) * (Q j k * v j)) :=
              Finset.sum_comm
    rw [h2]
    refine Finset.sum_congr rfl fun k _ => ?_
    have h3 : (∑ i : Fin 4, ∑ j : Fin 4, μ k * ((Q i k * v i) * (Q j k * v j))) =
        μ k * ((∑ i : Fin 4, Q i k * v i) * (∑ j : Fin 4, Q j k * v j)) := by
      rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
    rw [h3, sq]
    congr 1
  have hqM_rat : ∀ q : Fin 4 → ℚ, 0 ≤ qM (fun i => (q i : ℝ)) := by
    intro q
    let D : ℕ := ∏ i : Fin 4, (q i).den
    have hD_pos : 0 < D := Finset.prod_pos fun i _ => (q i).den_pos
    have hD_rpos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD_pos
    let m : Fin 4 → ℤ := fun i => (q i).num * ((D / (q i).den : ℕ) : ℤ)
    have hm_eq : ∀ i : Fin 4, (m i : ℝ) = (D : ℝ) * (q i : ℝ) := by
      intro i
      have hdvd : (q i).den ∣ D := Finset.dvd_prod_of_mem (fun j => (q j).den) (Finset.mem_univ i)
      have hmul : ((D / (q i).den : ℕ) : ℝ) * ((q i).den : ℝ) = (D : ℝ) := by
        exact_mod_cast Nat.div_mul_cancel hdvd
      have hdn : ((q i).den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (q i).den_nz
      have hqi : (q i : ℝ) = ((q i).num : ℝ) / ((q i).den : ℝ) := Rat.cast_def (q i)
      dsimp only [m]
      rw [Int.cast_mul, Int.cast_natCast, hqi]
      calc ((q i).num : ℝ) * ((D / (q i).den : ℕ) : ℝ)
          = ((q i).num : ℝ) * ((D : ℝ) / ((q i).den : ℝ)) := by
              congr 1; exact (eq_div_iff hdn).mpr hmul
        _ = (D : ℝ) * (((q i).num : ℝ) / ((q i).den : ℝ)) := by ring
    have hscale : qM (fun i => (m i : ℝ)) = (D : ℝ) ^ 2 * qM (fun i => (q i : ℝ)) := by
      dsimp only [qM]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hm_eq i, hm_eq j]
      ring
    by_cases hm : m = 0
    · have hq0 : ∀ i : Fin 4, (q i : ℝ) = 0 := by
        intro i
        have h1 := hm_eq i
        rw [hm] at h1
        simp only [Pi.zero_apply, Int.cast_zero] at h1
        exact (mul_eq_zero.mp h1.symm).resolve_left hD_rpos.ne'
      dsimp only [qM]
      simp [hq0]
    · have hge : lam1 ≤ qM (fun i => (m i : ℝ)) := hmin m hm
      rw [hscale] at hge
      have hD2 : (0 : ℝ) < (D : ℝ) ^ 2 := sq_pos_of_pos hD_rpos
      nlinarith only [hge, hD2, hlam]
  have hqM_real : ∀ v : Fin 4 → ℝ, 0 ≤ qM v := by
    intro v
    by_contra hlt
    push Not at hlt
    set η : ℝ := -qM v
    have hη_pos : 0 < η := by linarith
    set S : ℝ := ∑ i : Fin 4, ∑ j : Fin 4, |M i j|
    have hS_nn : 0 ≤ S := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => abs_nonneg _
    set V : ℝ := (∑ i : Fin 4, |v i|) + 1
    have hV_ge1 : 1 ≤ V := by
      have : 0 ≤ ∑ i : Fin 4, |v i| := Finset.sum_nonneg fun i _ => abs_nonneg _
      linarith
    have hden_pos : 0 < 2 * (S + 1) * (2 * V + 1) := by positivity
    set δ : ℝ := min 1 (η / (2 * (S + 1) * (2 * V + 1)))
    have hδ_pos : 0 < δ := lt_min zero_lt_one (div_pos hη_pos hden_pos)
    have hδ_le1 : δ ≤ 1 := min_le_left _ _
    have hδ_le2 : δ ≤ η / (2 * (S + 1) * (2 * V + 1)) := min_le_right _ _
    have hex_q : ∀ i : Fin 4, ∃ qi : ℚ, |(qi : ℝ) - v i| < δ := by
      intro i
      rcases exists_rat_btwn (by linarith : v i - δ < v i + δ) with ⟨qi, hlo, hhi⟩
      exact ⟨qi, abs_lt.mpr ⟨by linarith, by linarith⟩⟩
    choose q hq using hex_q
    have hvi_le : ∀ i : Fin 4, |v i| ≤ V := by
      intro i
      have h1 : |v i| ≤ ∑ k : Fin 4, |v k| :=
        Finset.single_le_sum (fun k _ => abs_nonneg (v k)) (Finset.mem_univ i)
      linarith
    have hdiff_prod : ∀ i j : Fin 4, |(q i : ℝ) * (q j : ℝ) - v i * v j| ≤ (2 * V + 1) * δ := by
      intro i j
      have hi : |(q i : ℝ) - v i| ≤ δ := le_of_lt (hq i)
      have hj : |(q j : ℝ) - v j| ≤ δ := le_of_lt (hq j)
      have hsplit : (q i : ℝ) * (q j : ℝ) - v i * v j =
          ((q i : ℝ) - v i) * v j + v i * ((q j : ℝ) - v j) +
            ((q i : ℝ) - v i) * ((q j : ℝ) - v j) := by ring
      rw [hsplit]
      calc |((q i : ℝ) - v i) * v j + v i * ((q j : ℝ) - v j) +
            ((q i : ℝ) - v i) * ((q j : ℝ) - v j)|
          ≤ |((q i : ℝ) - v i) * v j + v i * ((q j : ℝ) - v j)| +
              |((q i : ℝ) - v i) * ((q j : ℝ) - v j)| := abs_add_le _ _
        _ ≤ |((q i : ℝ) - v i) * v j| + |v i * ((q j : ℝ) - v j)| +
              |((q i : ℝ) - v i) * ((q j : ℝ) - v j)| := by
              linarith [abs_add_le (((q i : ℝ) - v i) * v j) (v i * ((q j : ℝ) - v j))]
        _ = |(q i : ℝ) - v i| * |v j| + |v i| * |(q j : ℝ) - v j| +
              |(q i : ℝ) - v i| * |(q j : ℝ) - v j| := by
              rw [abs_mul, abs_mul, abs_mul]
        _ ≤ δ * V + V * δ + δ * δ := by
              have h1 := mul_le_mul hi (hvi_le j) (abs_nonneg _) (le_of_lt hδ_pos)
              have h2 := mul_le_mul (hvi_le i) hj (abs_nonneg _) (by linarith)
              have h3 := mul_le_mul hi hj (abs_nonneg _) (le_of_lt hδ_pos)
              linarith
        _ ≤ (2 * V + 1) * δ := by nlinarith only [hδ_le1, hδ_pos]
    have hdiff_qM : qM (fun i => (q i : ℝ)) - qM v ≤ (2 * V + 1) * δ * S := by
      have hsub : qM (fun i => (q i : ℝ)) - qM v =
          ∑ i : Fin 4, ∑ j : Fin 4, ((q i : ℝ) * (q j : ℝ) - v i * v j) * M i j := by
        dsimp only [qM]
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [hsub]
      calc ∑ i : Fin 4, ∑ j : Fin 4, ((q i : ℝ) * (q j : ℝ) - v i * v j) * M i j
          ≤ ∑ i : Fin 4, ∑ j : Fin 4, (2 * V + 1) * δ * |M i j| := by
              refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
              calc ((q i : ℝ) * (q j : ℝ) - v i * v j) * M i j
                  ≤ |((q i : ℝ) * (q j : ℝ) - v i * v j) * M i j| := le_abs_self _
                _ = |(q i : ℝ) * (q j : ℝ) - v i * v j| * |M i j| := abs_mul _ _
                _ ≤ (2 * V + 1) * δ * |M i j| :=
                      mul_le_mul_of_nonneg_right (hdiff_prod i j) (abs_nonneg _)
        _ = (2 * V + 1) * δ * S := by
              dsimp only [S]
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.mul_sum]
    have hbound : (2 * V + 1) * δ * S < η := by
      have h1 : δ * (2 * (S + 1) * (2 * V + 1)) ≤ η := (le_div_iff₀ hden_pos).mp hδ_le2
      have h2 : 0 < (2 * V + 1) * δ := by positivity
      nlinarith only [h1, h2, hS_nn]
    have hq_nn := hqM_rat q
    linarith
  have hμ_nonneg : ∀ k : Fin 4, 0 ≤ μ k := by
    intro k
    let vk : Fin 4 → ℝ := Q.mulVec (Pi.single k (1 : ℝ))
    have hQvk : Q.transpose.mulVec vk = Pi.single k (1 : ℝ) := by
      dsimp only [vk]
      rw [Matrix.mulVec_mulVec, hQ_mul', Matrix.one_mulVec]
    have hqvk : qM vk = μ k := by
      rw [hqM_spec vk, hQvk]
      rw [Finset.sum_eq_single k]
      · simp
      · intro j _ hjk
        simp [Pi.single_eq_of_ne hjk]
      · intro hk; exact absurd (Finset.mem_univ k) hk
    rw [← hqvk]
    exact hqM_real vk
  have hμ_pos : ∀ k : Fin 4, 0 < μ k := by
    intro i₀
    by_contra hle
    push Not at hle
    have hμ0 : μ i₀ = 0 := le_antisymm hle (hμ_nonneg i₀)
    set μmax : ℝ := (∑ j : Fin 4, μ j) + 1
    have hμmax_ge1 : 1 ≤ μmax := by
      have : 0 ≤ ∑ j : Fin 4, μ j := Finset.sum_nonneg fun j _ => hμ_nonneg j
      linarith
    have hμ_le_max : ∀ j : Fin 4, μ j ≤ μmax := by
      intro j
      have h1 : μ j ≤ ∑ k : Fin 4, μ k :=
        Finset.single_le_sum (fun k _ => hμ_nonneg k) (Finset.mem_univ j)
      linarith
    set δ : ℝ := Real.sqrt (lam1 / (4 * μmax))
    have hδ_sq : δ ^ 2 = lam1 / (4 * μmax) := Real.sq_sqrt (by positivity)
    have hδ_pos : 0 < δ := Real.sqrt_pos.mpr (by positivity)
    set R : ℝ := 2 / δ ^ 3
    have hR_pos : 0 < R := by positivity
    let a : Fin 4 → ℝ := fun j => if j = i₀ then R else δ
    have ha_pos : ∀ j : Fin 4, 0 < a j := by
      intro j; dsimp only [a]; split_ifs <;> assumption
    have hQ_li : LinearIndependent ℝ (fun j : Fin 4 => Q j) := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      have hmul : Q.transpose.mulVec c = 0 := by
        ext k
        have hk := congrFun hc k
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hk
        simpa [Matrix.mulVec, dotProduct, mul_comm] using hk
      have hc0 : c = 0 := by
        calc c = (Q * Q.transpose).mulVec c := by rw [hQ_mul, Matrix.one_mulVec]
          _ = Q.mulVec (Q.transpose.mulVec c) := (Matrix.mulVec_mulVec c Q Q.transpose).symm
          _ = 0 := by rw [hmul, Matrix.mulVec_zero]
      intro j; rw [hc0]; rfl
    let b_Q : Module.Basis (Fin 4) ℝ (Fin 4 → ℝ) :=
      basisOfLinearIndependentOfCardEqFinrank hQ_li (by simp)
    have hb_Q_mat : Matrix.of ⇑b_Q = Q := by ext j k; simp [b_Q]
    let L_Q : AddSubgroup (Fin 4 → ℝ) := (Submodule.span ℤ (Set.range ⇑b_Q)).toAddSubgroup
    have hLQ_count : Countable ↥L_Q := by
      let g : (Fin 4 → ℤ) → ↥L_Q := fun n =>
        ⟨∑ j : Fin 4, n j • b_Q j, by
          change (∑ j : Fin 4, n j • b_Q j) ∈ Submodule.span ℤ (Set.range ⇑b_Q)
          exact Submodule.sum_mem _ fun j _ =>
            Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)⟩
      have hg : Function.Surjective g := by
        rintro ⟨x, hx⟩
        change x ∈ Submodule.span ℤ (Set.range ⇑b_Q) at hx
        rw [Submodule.mem_span_range_iff_exists_fun] at hx
        rcases hx with ⟨n, rfl⟩
        exact ⟨n, Subtype.ext rfl⟩
      exact hg.countable
    have hfund_Q := ZSpan.isAddFundamentalDomain' b_Q MeasureTheory.volume
    have hvol_fund_Q : MeasureTheory.volume (ZSpan.fundamentalDomain b_Q) = ENNReal.ofReal 1 := by
      rw [ZSpan.volume_fundamentalDomain b_Q, hb_Q_mat, hQ_abs_det]
    let s₁ : Set (Fin 4 → ℝ) := Set.univ.pi fun j => Set.Ioo (-a j) (a j)
    have hvol_s1 : MeasureTheory.volume s₁ = ENNReal.ofReal 32 := by
      have h1 : MeasureTheory.volume s₁ = ∏ j : Fin 4, ENNReal.ofReal (2 * a j) := by
        rw [show s₁ = Set.univ.pi (fun j => Set.Ioo (-a j) (a j)) from rfl,
          MeasureTheory.volume_pi, MeasureTheory.Measure.pi_pi]
        refine Finset.prod_congr rfl fun j _ => ?_
        rw [Real.volume_Ioo]
        congr 1; ring
      rw [h1, ← ENNReal.ofReal_prod_of_nonneg (fun j _ => by linarith [ha_pos j])]
      congr 1
      have hprod : (∏ j : Fin 4, (2 * a j)) = 16 * R * δ ^ 3 := by
        fin_cases i₀ <;> simp [Fin.prod_univ_four, a] <;> ring
      rw [hprod]
      dsimp only [R]
      field_simp [hδ_pos.ne']
      ring
    have hvol_lt : MeasureTheory.volume (ZSpan.fundamentalDomain b_Q) *
        2 ^ Module.finrank ℝ (Fin 4 → ℝ) < MeasureTheory.volume s₁ := by
      rw [hvol_fund_Q, hvol_s1, Module.finrank_pi, Fintype.card_fin]
      rw [show (2 : ENNReal) ^ 4 = ENNReal.ofReal 16 by norm_num]
      rw [← ENNReal.ofReal_mul (by norm_num)]
      exact ENNReal.ofReal_lt_ofReal_iff (by norm_num) |>.mpr (by norm_num)
    have hsym_s1 : ∀ x ∈ s₁, -x ∈ s₁ := by
      intro x hx j _
      have hxj : -a j < x j ∧ x j < a j := hx j (Set.mem_univ j)
      change -a j < -(x j) ∧ -(x j) < a j
      exact ⟨by linarith [hxj.2], by linarith [hxj.1]⟩
    have hconv_s1 : Convex ℝ s₁ := convex_pi fun j _ => convex_Ioo (-a j) (a j)
    rcases MeasureTheory.exists_ne_zero_mem_lattice_of_measure_mul_two_pow_lt_measure
        hfund_Q hsym_s1 hconv_s1 hvol_lt with ⟨⟨x, hx_mem⟩, hx_ne, hx_s1⟩
    change x ∈ Submodule.span ℤ (Set.range ⇑b_Q) at hx_mem
    rw [Submodule.mem_span_range_iff_exists_fun] at hx_mem
    rcases hx_mem with ⟨n, rfl⟩
    have hn_ne : n ≠ 0 := by
      intro h0; apply hx_ne; apply Subtype.ext; simp [h0]
    have hx_eq : (∑ j : Fin 4, n j • b_Q j) = Q.transpose.mulVec (fun j => (n j : ℝ)) := by
      ext k
      simp only [Finset.sum_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hb : b_Q j k = Q j k := by simp [b_Q]
      rw [Pi.smul_apply, zsmul_eq_mul, hb, mul_comm]
    have hq_lt : qM (fun j => (n j : ℝ)) < lam1 := by
      rw [hqM_spec, ← hx_eq]
      have hterm_le : ∀ k : Fin 4, k ≠ i₀ →
          μ k * (∑ j : Fin 4, n j • b_Q j) k ^ 2 ≤ μmax * δ ^ 2 := by
        intro k hk
        have hxk : -a k < (∑ j : Fin 4, n j • b_Q j) k ∧ (∑ j : Fin 4, n j • b_Q j) k < a k :=
          hx_s1 k (Set.mem_univ k)
        have ha_k : a k = δ := if_neg hk
        rw [ha_k] at hxk
        have hsq_le : (∑ j : Fin 4, n j • b_Q j) k ^ 2 ≤ δ ^ 2 := by
          nlinarith only [hxk.1, hxk.2, hδ_pos]
        exact mul_le_mul (hμ_le_max k) hsq_le (sq_nonneg _) (by linarith)
      calc ∑ k : Fin 4, μ k * (∑ j : Fin 4, n j • b_Q j) k ^ 2
          = ∑ k ∈ Finset.univ.erase i₀, μ k * (∑ j : Fin 4, n j • b_Q j) k ^ 2 := by
              rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), hμ0, zero_mul, zero_add]
        _ ≤ ∑ _k ∈ Finset.univ.erase i₀, μmax * δ ^ 2 :=
              Finset.sum_le_sum fun k hk => hterm_le k (Finset.ne_of_mem_erase hk)
        _ = 3 * (μmax * δ ^ 2) := by
              rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i₀),
                Finset.card_univ, Fintype.card_fin]
              norm_num
        _ = (3 / 4 : ℝ) * lam1 := by
              rw [hδ_sq]
              field_simp [show μmax ≠ 0 by linarith]
        _ < lam1 := by linarith
    exact absurd (hmin n hn_ne) (not_le.mpr hq_lt)
  have hdet_pos : 0 < M.det := by
    rw [hM_det]
    exact Finset.prod_pos fun k _ => hμ_pos k
  refine ⟨hdet_pos, ?_⟩
  let B : Matrix (Fin 4) (Fin 4) ℝ := Q * Matrix.diagonal (fun k => Real.sqrt (μ k))
  have hB_abs_det : |B.det| = Real.sqrt M.det := by
    rw [show B = Q * Matrix.diagonal (fun k => Real.sqrt (μ k)) from rfl,
      Matrix.det_mul, Matrix.det_diagonal, abs_mul, hQ_abs_det, one_mul]
    have hprod_nn : 0 ≤ ∏ k : Fin 4, Real.sqrt (μ k) :=
      Finset.prod_nonneg fun k _ => Real.sqrt_nonneg _
    rw [abs_of_nonneg hprod_nn, hM_det]
    have hsq : (∏ k : Fin 4, Real.sqrt (μ k)) ^ 2 = ∏ k : Fin 4, μ k := by
      rw [← Finset.prod_pow]
      refine Finset.prod_congr rfl fun k _ => Real.sq_sqrt (le_of_lt (hμ_pos k))
    rw [← hsq, Real.sqrt_sq hprod_nn]
  have hB_det_ne : B.det ≠ 0 := by
    intro h0
    have h1 := hB_abs_det
    rw [h0, abs_zero] at h1
    exact (Real.sqrt_pos.mpr hdet_pos).ne' h1.symm
  have hB_li : LinearIndependent ℝ (fun j : Fin 4 => B j) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hmul : B.transpose.mulVec c = 0 := by
      ext k
      have hk := congrFun hc k
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hk
      simpa [Matrix.mulVec, dotProduct, mul_comm] using hk
    have hBT_ne : B.transpose.det ≠ 0 := by rw [Matrix.det_transpose]; exact hB_det_ne
    have hc0 : c = 0 := by
      by_contra hne
      exact hBT_ne (Matrix.exists_mulVec_eq_zero_iff.mp ⟨c, hne, hmul⟩)
    intro j; rw [hc0]; rfl
  let b_pi : Module.Basis (Fin 4) ℝ (Fin 4 → ℝ) :=
    basisOfLinearIndependentOfCardEqFinrank hB_li (by simp)
  have hb_pi_eq : Matrix.of ⇑b_pi = B := by ext j k; simp [b_pi]
  let e_Lp : (Fin 4 → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 4) :=
    (WithLp.linearEquiv 2 ℝ (Fin 4 → ℝ)).symm
  let b_E : Module.Basis (Fin 4) ℝ (EuclideanSpace ℝ (Fin 4)) := b_pi.map e_Lp
  let L_E : AddSubgroup (EuclideanSpace ℝ (Fin 4)) :=
    (Submodule.span ℤ (Set.range ⇑b_E)).toAddSubgroup
  have hL_count : Countable ↥L_E := by
    let g : (Fin 4 → ℤ) → ↥L_E := fun n =>
      ⟨∑ j : Fin 4, n j • b_E j, by
        change (∑ j : Fin 4, n j • b_E j) ∈ Submodule.span ℤ (Set.range ⇑b_E)
        exact Submodule.sum_mem _ fun j _ =>
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)⟩
    have hg : Function.Surjective g := by
      rintro ⟨x, hx⟩
      change x ∈ Submodule.span ℤ (Set.range ⇑b_E) at hx
      rw [Submodule.mem_span_range_iff_exists_fun] at hx
      rcases hx with ⟨n, rfl⟩
      exact ⟨n, Subtype.ext rfl⟩
    exact hg.countable
  have hfund := ZSpan.isAddFundamentalDomain' b_E MeasureTheory.volume
  have hvol_fund : MeasureTheory.volume (ZSpan.fundamentalDomain b_E) =
      ENNReal.ofReal (Real.sqrt M.det) := by
    have hpre : (WithLp.toLp 2) ⁻¹' (ZSpan.fundamentalDomain b_E) = ZSpan.fundamentalDomain b_pi :=
        by
      ext x
      simp only [Set.mem_preimage, ZSpan.mem_fundamentalDomain, b_E, Module.Basis.map_repr]
      rfl
    rw [← (PiLp.volume_preserving_toLp (Fin 4)).measure_preimage
      (ZSpan.fundamentalDomain_measurableSet b_E).nullMeasurableSet,
      hpre, ZSpan.volume_fundamentalDomain b_pi, hb_pi_eq, hB_abs_det]
  let s : Set (EuclideanSpace ℝ (Fin 4)) := Metric.ball 0 (Real.sqrt lam1)
  have hvol_ball : MeasureTheory.volume s = ENNReal.ofReal (Real.pi ^ 2 * lam1 ^ 2 / 2) := by
    rw [show s = Metric.ball 0 (Real.sqrt lam1) from rfl, EuclideanSpace.volume_ball]
    rw [Fintype.card_fin]
    have hG : Real.Gamma ((4 : ℝ) / 2 + 1) = 2 := by
      have h2 : (4 : ℝ) / 2 + 1 = ((2 : ℕ) : ℝ) + 1 := by norm_num
      rw [h2, Real.Gamma_nat_eq_factorial 2]
      norm_num
    rw [Nat.cast_ofNat, hG]
    rw [← ENNReal.ofReal_pow (Real.sqrt_nonneg lam1), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    have hlam4 : Real.sqrt lam1 ^ 4 = lam1 ^ 2 := by
      calc Real.sqrt lam1 ^ 4 = (Real.sqrt lam1 ^ 2) ^ 2 := by ring
        _ = lam1 ^ 2 := by rw [Real.sq_sqrt (le_of_lt hlam)]
    have hpi4 : Real.sqrt Real.pi ^ 4 = Real.pi ^ 2 := by
      calc Real.sqrt Real.pi ^ 4 = (Real.sqrt Real.pi ^ 2) ^ 2 := by ring
        _ = Real.pi ^ 2 := by rw [Real.sq_sqrt Real.pi_pos.le]
    rw [hlam4, hpi4]
    ring
  have hno_pt : ¬ ∃ x : ↥L_E, x ≠ 0 ∧ (x : EuclideanSpace ℝ (Fin 4)) ∈ s := by
    rintro ⟨⟨x, hx_mem⟩, hx_ne, hx_ball⟩
    change x ∈ Submodule.span ℤ (Set.range ⇑b_E) at hx_mem
    rw [Submodule.mem_span_range_iff_exists_fun] at hx_mem
    rcases hx_mem with ⟨n, rfl⟩
    have hn_ne : n ≠ 0 := by
      intro h0; apply hx_ne; apply Subtype.ext; simp [h0]
    have hofLp : ∀ k : Fin 4, (∑ j : Fin 4, n j • b_E j).ofLp k =
        Real.sqrt (μ k) * (Q.transpose.mulVec (fun j => (n j : ℝ))) k := by
      intro k
      have hsmul : (∑ j : Fin 4, n j • b_E j).ofLp k = ∑ j : Fin 4, (n j : ℝ) * B j k := by
        change (WithLp.linearEquiv 2 ℝ (Fin 4 → ℝ)) (∑ j : Fin 4, n j • b_E j) k = _
        rw [map_sum, Finset.sum_apply]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [map_zsmul, Pi.smul_apply, ← Int.cast_smul_eq_zsmul ℝ, smul_eq_mul]
        have hj : (WithLp.linearEquiv 2 ℝ (Fin 4 → ℝ)) (b_E j) k = B j k := by
          simp [b_E, e_Lp, b_pi]
        rw [hj]
      rw [hsmul]
      have hBjk : ∀ j : Fin 4, B j k = Q j k * Real.sqrt (μ k) := by
        intro j
        simp [B, Matrix.mul_apply, Matrix.diagonal_apply]
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hBjk j]
      ring
    have hnorm_ge : lam1 ≤ ‖∑ j : Fin 4, n j • b_E j‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      have hsq : (∑ k : Fin 4, ‖(∑ j : Fin 4, n j • b_E j).ofLp k‖ ^ 2) =
          qM (fun j => (n j : ℝ)) := by
        rw [hqM_spec]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Real.norm_eq_abs, sq_abs, hofLp k, mul_pow, Real.sq_sqrt (le_of_lt (hμ_pos k))]
      rw [hsq]
      exact hmin n hn_ne
    have hnorm_lt : ‖∑ j : Fin 4, n j • b_E j‖ < Real.sqrt lam1 := by
      simpa [s, mem_ball_zero_iff] using hx_ball
    have hnorm_sq_lt : ‖∑ j : Fin 4, n j • b_E j‖ ^ 2 < lam1 := by
      have h1 : ‖∑ j : Fin 4, n j • b_E j‖ ^ 2 < (Real.sqrt lam1) ^ 2 :=
        sq_lt_sq' (by linarith [norm_nonneg (∑ j : Fin 4, n j • b_E j),
          Real.sqrt_nonneg lam1]) hnorm_lt
      rwa [Real.sq_sqrt (le_of_lt hlam)] at h1
    linarith
  have hle_enn : MeasureTheory.volume s ≤
      MeasureTheory.volume (ZSpan.fundamentalDomain b_E) *
        2 ^ Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) := by
    by_contra hlt
    push Not at hlt
    exact hno_pt (MeasureTheory.exists_ne_zero_mem_lattice_of_measure_mul_two_pow_lt_measure
      hfund (fun x hx => by simpa [s, mem_ball_zero_iff] using hx) (convex_ball 0 _) hlt)
  rw [hvol_ball, hvol_fund, finrank_euclideanSpace_fin] at hle_enn
  have h2pow : ((2 : ENNReal) ^ 4) = ENNReal.ofReal 16 := by
    rw [show (2 : ENNReal) ^ 4 = (16 : ENNReal) by norm_num, ENNReal.ofReal_ofNat]
  rw [h2pow, ← ENNReal.ofReal_mul (Real.sqrt_nonneg _)] at hle_enn
  have hle_real : Real.pi ^ 2 * lam1 ^ 2 / 2 ≤ Real.sqrt M.det * 16 :=
    (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hle_enn
  linarith

end SingmastersConjecture
