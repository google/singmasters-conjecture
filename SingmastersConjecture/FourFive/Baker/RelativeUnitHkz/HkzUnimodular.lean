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

theorem exists_hkz_unimodular_basis (n : ℕ) (hn : 1 ≤ n)
    (W₀ : Matrix (Fin n) (Fin n) ℝ) (hW₀ : W₀.det ≠ 0) :
    ∃ T : Matrix (Fin n) (Fin n) ℤ,
      |T.det| = 1 ∧
      let U : Matrix (Fin n) (Fin n) ℝ := W₀ * T.map (Int.cast : ℤ → ℝ)
      ∏ k : Fin n, Real.sqrt (∑ j : Fin n, U j k ^ 2) ≤
        ((4 : ℝ) / 3) ^ (((n * (n - 1) : ℕ) : ℝ) / 4) * |U.det| :=
by
  have h_mulVec_ne_zero : ∀ {R : Type} [CommRing R] [IsDomain R] {d : ℕ}
      (A : Matrix (Fin d) (Fin d) R), A.det ≠ 0 →
      ∀ v : Fin d → R, v ≠ 0 → A.mulVec v ≠ 0 := by
    intro R _ _ d A hA v hv h0
    have h1 : A.adjugate.mulVec (A.mulVec v) = 0 := by rw [h0, Matrix.mulVec_zero]
    rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec] at h1
    apply hv
    ext i
    have hi : A.det * v i = 0 := by
      simpa [Pi.smul_apply, smul_eq_mul] using congrFun h1 i
    exact (mul_eq_zero.mp hi).resolve_left hA
  have hLdiagL : ∀ {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) (v : Fin d → ℝ) (p q : Fin d),
      (M.transpose * Matrix.diagonal v * M) p q = ∑ s : Fin d, M s p * v s * M s q := by
    intro d M v p q
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Matrix.mul_diagonal, Matrix.transpose_apply]
  have h_s1 : ∀ (m : ℕ) (G : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ), G.PosDef →
      ∃ c : Fin (m + 1) → ℤ,
        c ≠ 0 ∧
        (∀ k : ℕ, (∀ i : Fin (m + 1), (k : ℤ) ∣ c i) → k = 1) ∧
        (∀ y : Fin (m + 1) → ℤ, y ≠ 0 →
          (fun i => (c i : ℝ)) ⬝ᵥ G.mulVec (fun i => (c i : ℝ)) ≤
            (fun i => (y i : ℝ)) ⬝ᵥ G.mulVec (fun i => (y i : ℝ))) := by
    intro m G hG
    let f : (Fin (m + 1) → ℝ) → ℝ := fun x => x ⬝ᵥ G.mulVec x
    have hf_cont : Continuous f := by
      unfold f dotProduct Matrix.mulVec
      refine continuous_finsetSum _ fun i _ => ?_
      refine (continuous_apply i).mul ?_
      refine continuous_finsetSum _ fun j _ => ?_
      exact continuous_const.mul (continuous_apply j)
    have hf_scale : ∀ (t : ℝ) (x : Fin (m + 1) → ℝ), f (t • x) = t ^ 2 * f x := by
      intro t x
      simp only [f, dotProduct, Matrix.mulVec, Pi.smul_apply, smul_eq_mul]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, ← mul_assoc, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    let S : Set (Fin (m + 1) → ℝ) := Metric.sphere 0 1
    have hS_compact : IsCompact S := isCompact_sphere 0 1
    let e₀ : Fin (m + 1) → ℝ := Pi.single 0 1
    have he₀_mem : e₀ ∈ S := by
      simp only [S, Metric.mem_sphere, dist_zero_right, e₀, Pi.norm_single, norm_one]
    obtain ⟨x₀, hx₀_mem, hx₀_min⟩ :=
      hS_compact.exists_isMinOn ⟨e₀, he₀_mem⟩ hf_cont.continuousOn
    let δ : ℝ := f x₀
    let B : ℝ := f e₀
    have hx₀_ne : x₀ ≠ 0 := by
      intro h0
      have h1 : ‖x₀‖ = 1 := by simpa [S, Metric.mem_sphere, dist_zero_right] using hx₀_mem
      rw [h0, norm_zero] at h1
      norm_num at h1
    have hδ_pos : 0 < δ := by
      simpa [δ, f, star_trivial] using hG.dotProduct_mulVec_pos hx₀_ne
    have hδ_le_B : δ ≤ B := hx₀_min he₀_mem
    have hcoerc : ∀ x : Fin (m + 1) → ℝ, δ * ‖x‖ ^ 2 ≤ f x := by
      intro x
      by_cases hx : x = 0
      · subst hx
        simp [f]
      · have hnx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
        have hnx_ne : ‖x‖ ≠ 0 := hnx_pos.ne'
        let u : Fin (m + 1) → ℝ := ‖x‖⁻¹ • x
        have hu_mem : u ∈ S := by
          simp only [S, Metric.mem_sphere, dist_zero_right, u, norm_smul, norm_inv, norm_norm]
          exact inv_mul_cancel₀ hnx_ne
        have hdu : δ ≤ f u := hx₀_min hu_mem
        rw [hf_scale] at hdu
        have hmul := mul_le_mul_of_nonneg_right hdu (sq_nonneg ‖x‖)
        have hcancel : (‖x‖⁻¹) ^ 2 * f x * ‖x‖ ^ 2 = f x := by
          field_simp [hnx_ne]
        linarith only [hmul, hcancel]
    let N : ℕ := Nat.ceil (Real.sqrt (B / δ))
    have hN_ge1 : 1 ≤ N := by
      have hdiv : 1 ≤ B / δ := (one_le_div hδ_pos).mpr hδ_le_B
      have hsq : 1 ≤ Real.sqrt (B / δ) := by
        rw [← Real.sqrt_one]
        exact Real.sqrt_le_sqrt hdiv
      have hNr : (1 : ℝ) ≤ (N : ℝ) := hsq.trans (Nat.le_ceil _)
      exact_mod_cast hNr
    let F : Finset (Fin (m + 1) → ℤ) :=
      (Fintype.piFinset (fun _ : Fin (m + 1) => Finset.Icc (-(N : ℤ)) (N : ℤ))).erase 0
    let e₀Z : Fin (m + 1) → ℤ := Pi.single 0 1
    have he₀Z_ne : e₀Z ≠ 0 := by
      intro h0
      have := congrFun h0 0
      simp [e₀Z] at this
    have he₀Z_mem : e₀Z ∈ F := by
      rw [Finset.mem_erase, Fintype.mem_piFinset]
      refine ⟨he₀Z_ne, fun i => Finset.mem_Icc.mpr ?_⟩
      by_cases hi : i = 0
      · subst hi
        simp only [e₀Z, Pi.single_eq_same]
        omega
      · simp only [e₀Z, Pi.single_eq_of_ne hi]
        omega
    obtain ⟨c, hc_mem, hc_min_F⟩ :=
      Finset.exists_min_image F (fun y => f (fun i => (y i : ℝ))) ⟨e₀Z, he₀Z_mem⟩
    have hc_ne : c ≠ 0 := (Finset.mem_erase.mp hc_mem).1
    have he₀Z_cast : (fun i : Fin (m + 1) => (e₀Z i : ℝ)) = e₀ := by
      ext i
      by_cases hi : i = 0
      · subst hi; simp [e₀Z, e₀]
      · simp [e₀Z, e₀, Pi.single_eq_of_ne hi]
    have hc_le_B : f (fun i => (c i : ℝ)) ≤ B := by
      have h1 := hc_min_F e₀Z he₀Z_mem
      rw [he₀Z_cast] at h1
      exact h1
    have hc_min : ∀ y : Fin (m + 1) → ℤ, y ≠ 0 →
        f (fun i => (c i : ℝ)) ≤ f (fun i => (y i : ℝ)) := by
      intro y hy_ne
      by_cases hfy : B < f (fun i => (y i : ℝ))
      · exact hc_le_B.trans hfy.le
      · push Not at hfy
        let yR : Fin (m + 1) → ℝ := fun i => (y i : ℝ)
        have hnorm_sq : ‖yR‖ ^ 2 ≤ B / δ := by
          have h1 : δ * ‖yR‖ ^ 2 ≤ B := (hcoerc yR).trans hfy
          exact (le_div_iff₀' hδ_pos).mpr h1
        have hnorm_le : ‖yR‖ ≤ (N : ℝ) := by
          have h1 : ‖yR‖ ≤ Real.sqrt (B / δ) := by
            rw [← Real.sqrt_sq (norm_nonneg yR)]
            exact Real.sqrt_le_sqrt hnorm_sq
          exact h1.trans (Nat.le_ceil _)
        have hy_mem : y ∈ F := by
          rw [Finset.mem_erase, Fintype.mem_piFinset]
          refine ⟨hy_ne, fun i => Finset.mem_Icc.mpr ?_⟩
          have hi : |(y i : ℝ)| ≤ (N : ℝ) := by
            simpa [yR, Real.norm_eq_abs] using (norm_le_pi_norm yR i).trans hnorm_le
          rcases abs_le.mp hi with ⟨hlo, hhi⟩
          exact ⟨by exact_mod_cast hlo, by exact_mod_cast hhi⟩
        exact hc_min_F y hy_mem
    have hc_prim : ∀ k : ℕ, (∀ i : Fin (m + 1), (k : ℤ) ∣ c i) → k = 1 := by
      intro k hk
      have hk_ne : k ≠ 0 := by
        intro h0
        subst h0
        apply hc_ne
        ext i
        simpa using hk i
      let d : Fin (m + 1) → ℤ := fun i => c i / (k : ℤ)
      have hkd : ∀ i, (k : ℤ) * d i = c i := fun i => Int.mul_ediv_cancel' (hk i)
      have hd_ne : d ≠ 0 := by
        intro h0
        apply hc_ne
        ext i
        have := hkd i
        rw [h0] at this
        simpa using this.symm
      have hcR_eq : (fun i => (c i : ℝ)) = (k : ℝ) • (fun i => (d i : ℝ)) := by
        ext i
        simp only [Pi.smul_apply, smul_eq_mul]
        exact_mod_cast (hkd i).symm
      have hdR_ne : (fun i => (d i : ℝ)) ≠ 0 := by
        intro h0
        apply hd_ne
        ext i
        exact Int.cast_eq_zero.mp (congrFun h0 i)
      have hfd_pos : 0 < f (fun i => (d i : ℝ)) := by
        simpa [f, star_trivial] using hG.dotProduct_mulVec_pos hdR_ne
      have hle : (k : ℝ) ^ 2 * f (fun i => (d i : ℝ)) ≤ 1 * f (fun i => (d i : ℝ)) := by
        rw [← hf_scale, ← hcR_eq, one_mul]
        exact hc_min d hd_ne
      have hk2_r : (k : ℝ) ^ 2 ≤ 1 := le_of_mul_le_mul_right hle hfd_pos
      have hk2 : k ^ 2 ≤ 1 := by exact_mod_cast hk2_r
      have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk_ne
      nlinarith
    exact ⟨c, hc_ne, hc_prim, hc_min⟩
  have h_s2 : ∀ (m : ℕ) (c : Fin (m + 1) → ℤ),
      (∀ k : ℕ, (∀ i : Fin (m + 1), (k : ℤ) ∣ c i) → k = 1) →
      ∃ T : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ,
        |T.det| = 1 ∧ ∀ i : Fin (m + 1), T i 0 = c i := by
    intro m
    induction m with
    | zero =>
      intro c hc
      have hk1 : (c 0).natAbs = 1 := by
        apply hc (c 0).natAbs
        intro i
        rw [Fin.eq_zero i]
        exact Int.natAbs_dvd.mpr dvd_rfl
      refine ⟨Matrix.of fun _ _ => c 0, ?_, ?_⟩
      · rw [Matrix.det_fin_one, Matrix.of_apply, Int.abs_eq_natAbs, hk1]
        rfl
      · intro i
        rw [Fin.eq_zero i, Matrix.of_apply]
    | succ m ih =>
      intro c hc
      let i1 : Fin (m + 2) := (0 : Fin (m + 1)).succ
      let a : ℤ := c 0
      let b : ℤ := c i1
      let g : ℕ := Int.gcd a b
      let c' : Fin (m + 1) → ℤ := Fin.cons (g : ℤ) (fun j : Fin m => c j.succ.succ)
      have hc'_prim : ∀ k : ℕ, (∀ i : Fin (m + 1), (k : ℤ) ∣ c' i) → k = 1 := by
        intro k hk
        apply hc k
        intro r
        refine Fin.cases ?_ ?_ r
        · exact dvd_trans (hk 0) (Int.gcd_dvd_left a b)
        · intro r'
          refine Fin.cases ?_ ?_ r'
          · exact dvd_trans (hk 0) (Int.gcd_dvd_right a b)
          · intro j
            simpa [c'] using hk j.succ
      obtain ⟨T', hT'_det, hT'_col⟩ := ih c' hc'_prim
      have hM2 : ∃ M₂ : Matrix (Fin 2) (Fin 2) ℤ,
          M₂.det = 1 ∧ M₂ 0 0 * (g : ℤ) = a ∧ M₂ 1 0 * (g : ℤ) = b := by
        by_cases hg : g = 0
        · have hab : a = 0 ∧ b = 0 := Int.gcd_eq_zero_iff.mp hg
          refine ⟨1, Matrix.det_one, ?_, ?_⟩
          · simp [hg, hab.1]
          · simp [hg, hab.2]
        · have hg_ne : (g : ℤ) ≠ 0 := by exact_mod_cast hg
          let a₁ : ℤ := a / (g : ℤ)
          let b₁ : ℤ := b / (g : ℤ)
          let u : ℤ := Int.gcdA a b
          let v : ℤ := Int.gcdB a b
          have ha₁ : (g : ℤ) * a₁ = a := Int.mul_ediv_cancel' (Int.gcd_dvd_left a b)
          have hb₁ : (g : ℤ) * b₁ = b := Int.mul_ediv_cancel' (Int.gcd_dvd_right a b)
          have hbez : a₁ * u + b₁ * v = 1 := by
            have h1 : (g : ℤ) = a * u + b * v := Int.gcd_eq_gcd_ab a b
            have h2 : (g : ℤ) * (a₁ * u + b₁ * v) = (g : ℤ) * 1 := by
              calc (g : ℤ) * (a₁ * u + b₁ * v)
                  = ((g : ℤ) * a₁) * u + ((g : ℤ) * b₁) * v := by ring
                _ = a * u + b * v := by rw [ha₁, hb₁]
                _ = (g : ℤ) := h1.symm
                _ = (g : ℤ) * 1 := by ring
            exact mul_left_cancel₀ hg_ne h2
          refine ⟨!![a₁, -v; b₁, u], ?_, ?_, ?_⟩
          · rw [Matrix.det_fin_two]
            simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one]
            linarith only [hbez]
          · simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero]
            linarith only [ha₁]
          · simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one]
            linarith only [hb₁]
      obtain ⟨M₂, hM₂_det, hM₂_0, hM₂_1⟩ := hM2
      let e1 : Fin 1 ⊕ Fin (m + 1) ≃ Fin (m + 2) :=
        (finSumFinEquiv.trans (finCongr (by omega : 1 + (m + 1) = m + 2))).trans
          (Equiv.swap (0 : Fin (m + 2)) i1)
      have he1_l : e1 (Sum.inl 0) = i1 := by
        have h0 : (finSumFinEquiv.trans (finCongr (by omega : 1 + (m + 1) = m + 2)))
          (Sum.inl 0) = 0 := by
          apply Fin.ext; simp [finSumFinEquiv_apply_left]
        simp only [e1, Equiv.trans_apply, h0, Equiv.swap_apply_left]
      have he1_r0 : e1 (Sum.inr 0) = 0 := by
        have h1 : (finSumFinEquiv.trans (finCongr (by omega : 1 + (m + 1) = m + 2)))
          (Sum.inr 0) = i1 := by
          apply Fin.ext; simp [finSumFinEquiv_apply_right, i1]
        simp only [e1, Equiv.trans_apply, h1, Equiv.swap_apply_right]
      have he1_rj : ∀ j : Fin m, e1 (Sum.inr j.succ) = j.succ.succ := by
        intro j
        have hj : (finSumFinEquiv.trans (finCongr (by omega : 1 + (m + 1) = m + 2)))
          (Sum.inr j.succ) =
            j.succ.succ := by
          apply Fin.ext; simp [finSumFinEquiv_apply_right]
        have hne0 : j.succ.succ ≠ (0 : Fin (m + 2)) := by
          intro h; have := congrArg Fin.val h; simp at this
        have hne1 : j.succ.succ ≠ i1 := by
          intro h; have := congrArg Fin.val h; simp [i1] at this
        simp only [e1, Equiv.trans_apply, hj, Equiv.swap_apply_of_ne_of_ne hne0 hne1]
      have he1s_0 : e1.symm 0 = Sum.inr 0 := e1.symm_apply_eq.mpr he1_r0.symm
      have he1s_1 : e1.symm i1 = Sum.inl 0 := e1.symm_apply_eq.mpr he1_l.symm
      have he1s_j : ∀ j : Fin m, e1.symm j.succ.succ = Sum.inr j.succ :=
        fun j => e1.symm_apply_eq.mpr (he1_rj j).symm
      let Ttilde : Matrix (Fin (m + 2)) (Fin (m + 2)) ℤ :=
        Matrix.reindex e1 e1 (Matrix.fromBlocks (1 : Matrix (Fin 1) (Fin 1) ℤ) 0 0 T')
      have hTtilde_det : Ttilde.det = T'.det := by
        simp only [Ttilde, Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₂₁,
          Matrix.det_one, one_mul]
      have hTtilde_0 : Ttilde 0 0 = (g : ℤ) := by
        simp only [Ttilde, Matrix.reindex_apply, Matrix.submatrix_apply, he1s_0,
          Matrix.fromBlocks_apply₂₂, hT'_col 0, c', Fin.cons_zero]
      have hTtilde_1 : Ttilde i1 0 = 0 := by
        simp only [Ttilde, Matrix.reindex_apply, Matrix.submatrix_apply, he1s_1, he1s_0,
          Matrix.fromBlocks_apply₁₂, Matrix.zero_apply]
      have hTtilde_j : ∀ j : Fin m, Ttilde j.succ.succ 0 = c j.succ.succ := by
        intro j
        simp only [Ttilde, Matrix.reindex_apply, Matrix.submatrix_apply, he1s_j j, he1s_0,
          Matrix.fromBlocks_apply₂₂, hT'_col j.succ, c', Fin.cons_succ]
      let e2 : Fin 2 ⊕ Fin m ≃ Fin (m + 2) :=
        finSumFinEquiv.trans (finCongr (by omega : 2 + m = m + 2))
      have he2_l0 : e2 (Sum.inl 0) = 0 := by
        apply Fin.ext; simp [e2, finSumFinEquiv_apply_left]
      have he2_l1 : e2 (Sum.inl 1) = i1 := by
        apply Fin.ext; simp [e2, finSumFinEquiv_apply_left, i1]
      have he2_rj : ∀ j : Fin m, e2 (Sum.inr j) = j.succ.succ := by
        intro j; apply Fin.ext; simp [e2, finSumFinEquiv_apply_right]
      have he2s_0 : e2.symm 0 = Sum.inl 0 := e2.symm_apply_eq.mpr he2_l0.symm
      have he2s_1 : e2.symm i1 = Sum.inl 1 := e2.symm_apply_eq.mpr he2_l1.symm
      have he2s_j : ∀ j : Fin m, e2.symm j.succ.succ = Sum.inr j :=
        fun j => e2.symm_apply_eq.mpr (he2_rj j).symm
      let E : Matrix (Fin (m + 2)) (Fin (m + 2)) ℤ :=
        Matrix.reindex e2 e2 (Matrix.fromBlocks M₂ 0 0 (1 : Matrix (Fin m) (Fin m) ℤ))
      have hE_det : E.det = 1 := by
        simp only [E, Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₂₁, hM₂_det,
          Matrix.det_one, mul_one]
      refine ⟨E * Ttilde, ?_, ?_⟩
      · rw [Matrix.det_mul, hE_det, one_mul, hTtilde_det, hT'_det]
      · intro i
        rw [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_succ]
        change E i 0 * Ttilde 0 0 +
          (E i i1 * Ttilde i1 0 + ∑ j : Fin m, E i j.succ.succ * Ttilde j.succ.succ 0) = c i
        rw [hTtilde_0, hTtilde_1, mul_zero, zero_add]
        refine Fin.cases ?_ ?_ i
        · have hE00 : E 0 0 = M₂ 0 0 := by
            simp [E, Matrix.reindex_apply, he2s_0]
          have hE0j : ∀ j : Fin m, E 0 j.succ.succ = 0 := fun j => by
            simp [E, Matrix.reindex_apply, he2s_0, he2s_j j]
          simp only [hE00, hE0j, zero_mul, Finset.sum_const_zero, add_zero]
          exact hM₂_0
        · intro i'
          refine Fin.cases ?_ ?_ i'
          · change E i1 0 * (g : ℤ) + ∑ j : Fin m, E i1 j.succ.succ * Ttilde j.succ.succ 0 = b
            have hE10 : E i1 0 = M₂ 1 0 := by
              simp [E, Matrix.reindex_apply, he2s_1, he2s_0]
            have hE1j : ∀ j : Fin m, E i1 j.succ.succ = 0 := fun j => by
              simp [E, Matrix.reindex_apply, he2s_1, he2s_j j]
            simp only [hE10, hE1j, zero_mul, Finset.sum_const_zero, add_zero]
            exact hM₂_1
          · intro j₀
            have hEj0 : E j₀.succ.succ 0 = 0 := by
              simp [E, Matrix.reindex_apply, he2s_j j₀, he2s_0]
            have hEjj : ∀ j : Fin m, E j₀.succ.succ j.succ.succ =
              (1 : Matrix (Fin m) (Fin m) ℤ) j₀ j :=
              fun j => by simp [E, Matrix.reindex_apply, he2s_j j₀, he2s_j j]
            simp only [hEj0, zero_mul, zero_add, hEjj, hTtilde_j, Matrix.one_apply, ite_mul,
              one_mul,
              Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  have h_s3 : ∀ (m : ℕ) (G₁ : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ),
      G₁.PosDef →
      (∀ y : Fin (m + 2) → ℤ, y ≠ 0 →
        G₁ 0 0 ≤ (fun i => (y i : ℝ)) ⬝ᵥ G₁.mulVec (fun i => (y i : ℝ))) →
      let G' : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
        Matrix.of fun i j => G₁ i.succ j.succ - (G₁ 0 0)⁻¹ * G₁ 0 i.succ * G₁ 0 j.succ
      G'.PosDef ∧
      (∀ (Tsub : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ)
         (d' : Fin (m + 1) → ℝ)
         (L' : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ),
         |Tsub.det| = 1 →
         (∀ k, 0 < d' k) →
         (∀ j k, (j = k → L' j k = 1) ∧ (k < j → L' j k = 0)) →
         (∀ j k, j < k → |L' j k| ≤ 1 / 2) →
         (∀ j k, j ≤ k → d' j ≤ ((4 : ℝ) / 3) ^ ((k : ℕ) - (j : ℕ)) * d' k) →
         (Tsub.map (Int.cast : ℤ → ℝ)).transpose * G' * Tsub.map (Int.cast : ℤ → ℝ) =
           L'.transpose * Matrix.diagonal d' * L' →
         ∃ (Tstep : Matrix (Fin (m + 2)) (Fin (m + 2)) ℤ)
           (dStar : Fin (m + 2) → ℝ)
           (L : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ),
           |Tstep.det| = 1 ∧
           (∀ k, 0 < dStar k) ∧
           (∀ j k, (j = k → L j k = 1) ∧ (k < j → L j k = 0)) ∧
           (∀ j k, j < k → |L j k| ≤ 1 / 2) ∧
           (∀ j k, j ≤ k → dStar j ≤ ((4 : ℝ) / 3) ^ ((k : ℕ) - (j : ℕ)) * dStar k) ∧
           (Tstep.map (Int.cast : ℤ → ℝ)).transpose * G₁ * Tstep.map (Int.cast : ℤ → ℝ) =
             L.transpose * Matrix.diagonal dStar * L) := by
    intro m G₁ hG₁ hmin
    dsimp only
    let a : ℝ := G₁ 0 0
    have ha_pos : 0 < a := hG₁.diag_pos
    have ha_ne : a ≠ 0 := ha_pos.ne'
    have hG₁_symm : ∀ p q : Fin (m + 2), G₁ p q = G₁ q p := by
      intro p q
      have hH : G₁.transpose = G₁ := by
        rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
        exact hG₁.isHermitian.eq
      exact congrFun (congrFun hH q) p
    let b : Fin (m + 1) → ℝ := fun i => G₁ 0 i.succ
    have hG₁_col0 : ∀ i : Fin (m + 1), G₁ i.succ 0 = b i := fun i => hG₁_symm i.succ 0
    let G' : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
      Matrix.of fun i j => G₁ i.succ j.succ - a⁻¹ * b i * b j
    refine ⟨?_, ?_⟩
    · rw [Matrix.posDef_iff_dotProduct_mulVec]
      refine ⟨?_, ?_⟩
      · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
        ext i j
        simp only [Matrix.transpose_apply, Matrix.of_apply, hG₁_symm j.succ i.succ]
        ring
      · intro y hy
        let s : ℝ := ∑ j : Fin (m + 1), b j * y j
        let x : Fin (m + 2) → ℝ := Fin.cons (-a⁻¹ * s) y
        have hx_ne : x ≠ 0 := by
          intro h0
          apply hy
          ext j
          have := congrFun h0 j.succ
          simpa [x] using this
        have hpos : 0 < x ⬝ᵥ G₁.mulVec x := by
          simpa [star_trivial] using hG₁.dotProduct_mulVec_pos hx_ne
        have heq : x ⬝ᵥ G₁.mulVec x = y ⬝ᵥ G'.mulVec y := by
          have hmv : ∀ p : Fin (m + 2),
              G₁.mulVec x p = G₁ p 0 * (-a⁻¹ * s) + ∑ j : Fin (m + 1), G₁ p j.succ * y j := by
            intro p
            rw [Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
            rfl
          rw [dotProduct, Fin.sum_univ_succ]
          simp only [x, Fin.cons_zero, Fin.cons_succ, hmv]
          have hrow0 : G₁ 0 0 * (-a⁻¹ * s) + ∑ j : Fin (m + 1), G₁ 0 j.succ * y j = 0 := by
            change a * (-a⁻¹ * s) + s = 0
            field_simp [ha_ne]
            ring
          rw [hrow0, mul_zero, zero_add]
          change ∑ i : Fin (m + 1), y i *
            (G₁ i.succ 0 * (-a⁻¹ * s) + ∑ j : Fin (m + 1), G₁ i.succ j.succ * y j) =
              ∑ i : Fin (m + 1), y i * ∑ j : Fin (m + 1), G' i j * y j
          have hsum_split :
              ∑ i : Fin (m + 1), y i *
                (G₁ i.succ 0 * (-a⁻¹ * s) + ∑ j : Fin (m + 1), G₁ i.succ j.succ * y j) =
              -a⁻¹ * s * s + ∑ i : Fin (m + 1), y i * ∑ j : Fin (m + 1), G₁ i.succ j.succ *
                y j := by
            have h1 : ∀ i : Fin (m + 1),
                y i * (G₁ i.succ 0 * (-a⁻¹ * s) + ∑ j : Fin (m + 1), G₁ i.succ j.succ * y j) =
                (-a⁻¹ * s) * (b i * y i) + y i * ∑ j : Fin (m + 1), G₁ i.succ j.succ * y j := by
              intro i
              rw [hG₁_col0 i]
              ring
            simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum]
            rfl
          have hrhs_split :
              ∑ i : Fin (m + 1), y i * ∑ j : Fin (m + 1), G' i j * y j =
              (∑ i : Fin (m + 1), y i * ∑ j : Fin (m + 1), G₁ i.succ j.succ * y j) - a⁻¹ *
                s * s := by
            have h1 : ∀ i : Fin (m + 1),
                y i * ∑ j : Fin (m + 1), G' i j * y j =
                y i * ∑ j : Fin (m + 1), G₁ i.succ j.succ * y j - a⁻¹ * (b i * y i) * s := by
              intro i
              have h2 : ∑ j : Fin (m + 1), G' i j * y j =
                  (∑ j : Fin (m + 1), G₁ i.succ j.succ * y j) - (a⁻¹ * b i) * s := by
                simp only [G', Matrix.of_apply, sub_mul, Finset.sum_sub_distrib]
                congr 1
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun j _ => by ring
              rw [h2]; ring
            simp_rw [h1, Finset.sum_sub_distrib]
            congr 1
            have h3 : ∑ i : Fin (m + 1), a⁻¹ * (b i * y i) * s = a⁻¹ * s * s := by
              rw [← Finset.sum_mul, ← Finset.mul_sum]
            rw [h3]
          rw [hsum_split, hrhs_split]
          ring
        simpa [star_trivial, heq] using hpos
    · intro Tsub d' L' hTsub_det hd'_pos hL'_tri hL'_red hd'_chain hLDL'
      let TsubR : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := Tsub.map (Int.cast : ℤ → ℝ)
      let α : Fin (m + 1) → ℝ := fun k => a⁻¹ * ∑ i : Fin (m + 1), b i * TsubR i k
      have ha_α : ∀ k : Fin (m + 1), a * α k = ∑ i : Fin (m + 1), b i * TsubR i k := by
        intro k
        simp only [α]
        field_simp [ha_ne]
      let r : Fin (m + 1) → ℤ := fun k => Int.floor (α k + 1 / 2)
      have hr_bound : ∀ k : Fin (m + 1), |α k - (r k : ℝ)| ≤ 1 / 2 := by
        intro k
        have hlo := Int.floor_le (α k + 1 / 2)
        have hhi := Int.lt_floor_add_one (α k + 1 / 2)
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      let e : Fin 1 ⊕ Fin (m + 1) ≃ Fin (m + 2) :=
        finSumFinEquiv.trans (finCongr (by omega : 1 + (m + 1) = m + 2))
      have he_l : e (Sum.inl 0) = 0 := by
        apply Fin.ext; simp [e, finSumFinEquiv_apply_left]
      have he_r : ∀ k : Fin (m + 1), e (Sum.inr k) = k.succ := by
        intro k; apply Fin.ext; simp [e, finSumFinEquiv_apply_right]
      have hes_0 : e.symm 0 = Sum.inl 0 := e.symm_apply_eq.mpr he_l.symm
      have hes_r : ∀ k : Fin (m + 1), e.symm k.succ = Sum.inr k :=
        fun k => e.symm_apply_eq.mpr (he_r k).symm
      let Tstep : Matrix (Fin (m + 2)) (Fin (m + 2)) ℤ :=
        Matrix.reindex e e
          (Matrix.fromBlocks (1 : Matrix (Fin 1) (Fin 1) ℤ) (Matrix.of fun _ k => -r k) 0 Tsub)
      have hTstep_det : |Tstep.det| = 1 := by
        simp only [Tstep, Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one,
          one_mul, hTsub_det]
      let TstepR : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ := Tstep.map (Int.cast : ℤ → ℝ)
      have hTstepR_00 : TstepR 0 0 = 1 := by
        simp [TstepR, Tstep, Matrix.reindex_apply, hes_0]
      have hTstepR_0k : ∀ k : Fin (m + 1), TstepR 0 k.succ = -(r k : ℝ) := fun k => by
        simp [TstepR, Tstep, Matrix.reindex_apply, hes_0, hes_r k]
      have hTstepR_i0 : ∀ i : Fin (m + 1), TstepR i.succ 0 = 0 := fun i => by
        simp [TstepR, Tstep, Matrix.reindex_apply, hes_0, hes_r i]
      have hTstepR_ik : ∀ i k : Fin (m + 1), TstepR i.succ k.succ = TsubR i k := fun i k => by
        simp [TstepR, TsubR, Tstep, Matrix.reindex_apply, hes_r i, hes_r k]
      let dStar : Fin (m + 2) → ℝ := Fin.cons a d'
      let L : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ :=
        Matrix.of fun p q =>
          Fin.cases (Fin.cases 1 (fun k => α k - (r k : ℝ)) q)
            (fun i => Fin.cases 0 (fun k => L' i k) q) p
      have hL_00 : L 0 0 = 1 := rfl
      have hL_0k : ∀ k : Fin (m + 1), L 0 k.succ = α k - (r k : ℝ) := fun _ => rfl
      have hL_i0 : ∀ i : Fin (m + 1), L i.succ 0 = 0 := fun _ => rfl
      have hL_ik : ∀ i k : Fin (m + 1), L i.succ k.succ = L' i k := fun _ _ => rfl
      have hdStar_pos : ∀ k : Fin (m + 2), 0 < dStar k := by
        intro k
        refine Fin.cases ha_pos (fun k' => hd'_pos k') k
      have hL_tri : ∀ j k : Fin (m + 2), (j = k → L j k = 1) ∧ (k < j → L j k = 0) := by
        intro j k
        refine Fin.cases ?_ ?_ j <;> refine Fin.cases ?_ ?_ k
        · exact ⟨fun _ => hL_00, fun h => absurd h (lt_irrefl _)⟩
        · intro k'
          exact ⟨fun h => absurd h (Fin.succ_ne_zero k').symm,
            fun h => absurd h (not_lt.mpr (Fin.zero_le _))⟩
        · intro j'
          exact ⟨fun h => absurd h (Fin.succ_ne_zero j'), fun _ => hL_i0 j'⟩
        · intro k' j'
          exact ⟨fun h => (hL'_tri j' k').1 (Fin.succ_injective _ h),
            fun h => (hL'_tri j' k').2 (Fin.succ_lt_succ_iff.mp h)⟩
      have hL_red : ∀ j k : Fin (m + 2), j < k → |L j k| ≤ 1 / 2 := by
        intro j k
        refine Fin.cases ?_ ?_ j <;> refine Fin.cases ?_ ?_ k
        · intro hjk; exact absurd hjk (lt_irrefl _)
        · intro k' _; exact hr_bound k'
        · intro j' hjk; exact absurd hjk (not_lt.mpr (Fin.zero_le _))
        · intro k' j' hjk; exact hL'_red j' k' (Fin.succ_lt_succ_iff.mp hjk)
      have hLDL : TstepR.transpose * G₁ * TstepR = L.transpose * Matrix.diagonal dStar * L := by
        ext p q
        have hrhs : (L.transpose * Matrix.diagonal dStar * L) p q =
            L 0 p * a * L 0 q + ∑ s : Fin (m + 1), L s.succ p * d' s * L s.succ q := by
          rw [hLdiagL, Fin.sum_univ_succ]
          rfl
        have hlhs : (TstepR.transpose * G₁ * TstepR) p q =
            (TstepR 0 p * G₁ 0 0 + ∑ i : Fin (m + 1), TstepR i.succ p * b i) * TstepR 0 q +
            ∑ j : Fin (m + 1),
              (TstepR 0 p * b j + ∑ i : Fin (m + 1), TstepR i.succ p * G₁ i.succ j.succ) *
                TstepR j.succ q := by
          simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_succ, hG₁_col0]
          rfl
        rw [hlhs, hrhs]
        refine Fin.cases ?_ ?_ p <;> refine Fin.cases ?_ ?_ q
        · simp only [hTstepR_00, hTstepR_i0, hL_00, hL_i0, zero_mul, mul_zero,
            Finset.sum_const_zero, add_zero, one_mul, mul_one, a]
        · intro q'
          simp only [hTstepR_00, hTstepR_i0, hTstepR_0k, hTstepR_ik, hL_00, hL_0k, hL_i0,
            zero_mul, Finset.sum_const_zero, add_zero, one_mul]
          have hsum : ∑ j : Fin (m + 1), b j * TsubR j q' = a * α q' := (ha_α q').symm
          rw [hsum]
          change a * -(r q' : ℝ) + a * α q' = a * (α q' - (r q' : ℝ))
          ring
        · intro p'
          simp only [hTstepR_00, hTstepR_i0, hTstepR_0k, hTstepR_ik, hL_00, hL_0k, hL_i0,
            mul_zero, Finset.sum_const_zero, add_zero, mul_one]
          have hsum : ∑ i : Fin (m + 1), TsubR i p' * b i = a * α p' := by
            rw [ha_α p']
            refine Finset.sum_congr rfl fun i _ => mul_comm _ _
          rw [hsum]
          change (-(r p' : ℝ) * a + a * α p') = (α p' - (r p' : ℝ)) * a
          ring
        · intro q' p'
          simp only [hTstepR_0k, hTstepR_ik, hL_0k, hL_ik]
          have hsum_p : ∑ i : Fin (m + 1), TsubR i p' * b i = a * α p' := by
            rw [ha_α p']
            refine Finset.sum_congr rfl fun i _ => mul_comm _ _
          have hsum_q : ∑ j : Fin (m + 1), b j * TsubR j q' = a * α q' := (ha_α q').symm
          have hsub_entry :
              ∑ j : Fin (m + 1), (∑ i : Fin (m + 1), TsubR i p' * G' i j) * TsubR j q' =
              ∑ s : Fin (m + 1), L' s p' * d' s * L' s q' := by
            have h := congrFun (congrFun hLDL' p') q'
            change (TsubR.transpose * G' * TsubR) p' q' =
              (L'.transpose * Matrix.diagonal d' * L') p' q' at h
            rw [hLdiagL] at h
            simpa only [Matrix.mul_apply, Matrix.transpose_apply] using h
          have hG1_split :
              ∑ j : Fin (m + 1),
                (-(r p' : ℝ) * b j + ∑ i : Fin (m + 1), TsubR i p' * G₁ i.succ j.succ) *
                  TsubR j q' =
              -(r p' : ℝ) * (a * α q') +
              (∑ j : Fin (m + 1), (∑ i : Fin (m + 1), TsubR i p' * G' i j) * TsubR j q') +
              a * α p' * α q' := by
            have hterm : ∀ j : Fin (m + 1),
                (-(r p' : ℝ) * b j + ∑ i : Fin (m + 1), TsubR i p' * G₁ i.succ j.succ) *
                  TsubR j q' =
                -(r p' : ℝ) * (b j * TsubR j q') +
                (∑ i : Fin (m + 1), TsubR i p' * G' i j) * TsubR j q' +
                α p' * (b j * TsubR j q') := by
              intro j
              have hinner : ∑ i : Fin (m + 1), TsubR i p' * G₁ i.succ j.succ =
                  (∑ i : Fin (m + 1), TsubR i p' * G' i j) + α p' * b j := by
                have heq_i : ∀ i : Fin (m + 1),
                    TsubR i p' * G₁ i.succ j.succ =
                    TsubR i p' * G' i j + (a⁻¹ * b j) * (TsubR i p' * b i) := by
                  intro i
                  simp only [G', Matrix.of_apply]
                  ring
                simp_rw [heq_i, Finset.sum_add_distrib, ← Finset.mul_sum, hsum_p]
                congr 1
                field_simp [ha_ne]
              rw [hinner]; ring
            simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, hsum_q]
            ring
          rw [hsum_p, hG1_split, hsub_entry]
          change (-(r p' : ℝ) * a + a * α p') * -(r q' : ℝ) +
              (-(r p' : ℝ) * (a * α q') +
                (∑ s : Fin (m + 1), L' s p' * d' s * L' s q') + a * α p' * α q') =
            (α p' - (r p' : ℝ)) * a * (α q' - (r q' : ℝ)) +
              ∑ s : Fin (m + 1), L' s p' * d' s * L' s q'
          ring
      have ha_le_d0 : a ≤ ((4 : ℝ) / 3) * d' 0 := by
        let i1 : Fin (m + 2) := (0 : Fin (m + 1)).succ
        let e₁ : Fin (m + 2) → ℤ := Pi.single i1 1
        have he₁_ne : e₁ ≠ 0 := by
          intro h0; have := congrFun h0 i1; simp [e₁] at this
        have hTstep_det_ne : Tstep.det ≠ 0 := by
          intro h0; rw [h0, abs_zero] at hTstep_det; norm_num at hTstep_det
        let y : Fin (m + 2) → ℤ := Tstep.mulVec e₁
        have hy_ne : y ≠ 0 := h_mulVec_ne_zero Tstep hTstep_det_ne e₁ he₁_ne
        have hy_val : ∀ p : Fin (m + 2), (y p : ℝ) = TstepR p i1 := by
          intro p
          simp only [y, TstepR, Matrix.mulVec, dotProduct, e₁, Matrix.map_apply,
            Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
            Finset.mem_univ, ↓reduceIte]
        have hy_quad : (fun p => (y p : ℝ)) ⬝ᵥ G₁.mulVec (fun p => (y p : ℝ)) =
            a * (α 0 - (r 0 : ℝ)) ^ 2 + d' 0 := by
          have h1 : (fun p => (y p : ℝ)) ⬝ᵥ G₁.mulVec (fun p => (y p : ℝ)) =
              (TstepR.transpose * G₁ * TstepR) i1 i1 := by
            simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.transpose_apply, hy_val]
            trans ∑ p : Fin (m + 2), ∑ q : Fin (m + 2), TstepR p i1 * (G₁ p q * TstepR q i1)
            · refine Finset.sum_congr rfl fun p _ => Finset.mul_sum _ _ _
            · rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun q _ => ?_
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun p _ => by ring
          rw [h1, hLDL, hLdiagL, Fin.sum_univ_succ]
          simp only [dStar, Fin.cons_zero, Fin.cons_succ, i1, hL_0k, hL_ik]
          have hsum0 : ∑ s : Fin (m + 1), L' s 0 * d' s * L' s 0 = d' 0 := by
            rw [Finset.sum_eq_single (0 : Fin (m + 1))]
            · rw [(hL'_tri 0 0).1 rfl]; ring
            · intro s _ hs
              have hlt : (0 : Fin (m + 1)) < s := Fin.pos_of_ne_zero hs
              rw [(hL'_tri s 0).2 hlt]; ring
            · intro h; exact absurd (Finset.mem_univ 0) h
          rw [hsum0]
          ring
        have hmin_y : a ≤ a * (α 0 - (r 0 : ℝ)) ^ 2 + d' 0 := by
          rw [← hy_quad]
          exact hmin y hy_ne
        have hsq : (α 0 - (r 0 : ℝ)) ^ 2 ≤ 1 / 4 := by
          have h := hr_bound 0
          rw [← sq_abs]
          nlinarith [abs_nonneg (α 0 - (r 0 : ℝ))]
        nlinarith
      have hdStar_chain : ∀ j k : Fin (m + 2), j ≤ k →
          dStar j ≤ ((4 : ℝ) / 3) ^ ((k : ℕ) - (j : ℕ)) * dStar k := by
        intro j k
        refine Fin.cases ?_ ?_ j <;> refine Fin.cases ?_ ?_ k
        · intro _; simp [dStar]
        · intro k' _
          simp only [dStar, Fin.cons_zero, Fin.cons_succ, Fin.val_zero, Nat.sub_zero,
            Fin.val_succ]
          have hk' := hd'_chain 0 k' (Fin.zero_le k')
          simp only [Fin.val_zero, Nat.sub_zero] at hk'
          calc a ≤ ((4 : ℝ) / 3) * d' 0 := ha_le_d0
            _ ≤ ((4 : ℝ) / 3) * (((4 : ℝ) / 3) ^ (k' : ℕ) * d' k') :=
              mul_le_mul_of_nonneg_left hk' (by norm_num)
            _ = ((4 : ℝ) / 3) ^ ((k' : ℕ) + 1) * d' k' := by rw [pow_succ']; ring
        · intro j' hjk
          exact absurd hjk (not_le.mpr (Fin.succ_pos j'))
        · intro k' j' hjk
          simp only [dStar, Fin.cons_succ, Fin.val_succ, Nat.succ_sub_succ_eq_sub]
          exact hd'_chain j' k' (Fin.succ_le_succ_iff.mp hjk)
      exact ⟨Tstep, dStar, L, hTstep_det, hdStar_pos, hL_tri, hL_red, hdStar_chain, hLDL⟩
  have h_s4 : ∀ (d : ℕ) (U : Matrix (Fin d) (Fin d) ℝ)
      (dStar : Fin d → ℝ) (L : Matrix (Fin d) (Fin d) ℝ),
      (∀ k, 0 < dStar k) →
      (∀ j k, (j = k → L j k = 1) ∧ (k < j → L j k = 0)) →
      (∀ j k, j < k → |L j k| ≤ 1 / 2) →
      (∀ j k, j ≤ k → dStar j ≤ ((4 : ℝ) / 3) ^ ((k : ℕ) - (j : ℕ)) * dStar k) →
      U.transpose * U = L.transpose * Matrix.diagonal dStar * L →
      ∏ k : Fin d, Real.sqrt (∑ j : Fin d, U j k ^ 2) ≤
        ((4 : ℝ) / 3) ^ (((d * (d - 1) : ℕ) : ℝ) / 4) * |U.det| := by
    intro d U dStar L hd_pos hL_tri hL_red hd_chain hLDL
    have hgeom : ∀ t : ℕ,
        1 + (1 / 4 : ℝ) * ∑ i ∈ Finset.range t, ((4 : ℝ) / 3) ^ (t - i) =
          ((4 : ℝ) / 3) ^ t := by
      intro t
      induction t with
      | zero => simp
      | succ t iht =>
        rw [Finset.sum_range_succ']
        simp only [Nat.succ_sub_succ_eq_sub, Nat.sub_zero]
        rw [mul_add, ← add_assoc, iht, pow_succ]
        ring
    have hcol_sq : ∀ k : Fin d,
        ∑ j : Fin d, U j k ^ 2 ≤ ((4 : ℝ) / 3) ^ (k : ℕ) * dStar k := by
      intro k
      have hkk := congrFun (congrFun hLDL k) k
      rw [hLdiagL] at hkk
      simp only [Matrix.mul_apply, Matrix.transpose_apply] at hkk
      have hU_eq : ∑ j : Fin d, U j k ^ 2 = ∑ j : Fin d, L j k ^ 2 * dStar j := by
        calc ∑ j : Fin d, U j k ^ 2
            = ∑ j : Fin d, U j k * U j k := Finset.sum_congr rfl fun j _ => sq (U j k)
          _ = ∑ j : Fin d, L j k * dStar j * L j k := hkk
          _ = ∑ j : Fin d, L j k ^ 2 * dStar j := Finset.sum_congr rfl fun j _ => by ring
      rw [hU_eq]
      let g : Fin d → ℝ := fun j =>
        (if j = k then dStar k else 0) +
        (if j < k then (1 / 4 : ℝ) * ((4 : ℝ) / 3) ^ ((k : ℕ) - (j : ℕ)) * dStar k else 0)
      have hterm_le : ∀ j : Fin d, L j k ^ 2 * dStar j ≤ g j := by
        intro j
        rcases lt_trichotomy j k with hlt | rfl | hgt
        · simp only [g, hlt.ne, ↓reduceIte, hlt, zero_add]
          have hL2 : L j k ^ 2 ≤ 1 / 4 := by
            have h := hL_red j k hlt
            rw [← sq_abs]
            nlinarith [abs_nonneg (L j k)]
          have hd_le := hd_chain j k hlt.le
          have hd_nn : 0 ≤ dStar j := (hd_pos j).le
          calc L j k ^ 2 * dStar j
              ≤ (1 / 4 : ℝ) * dStar j := mul_le_mul_of_nonneg_right hL2 hd_nn
            _ ≤ (1 / 4 : ℝ) * (((4 : ℝ) / 3) ^ ((k : ℕ) - (j : ℕ)) * dStar k) :=
              mul_le_mul_of_nonneg_left hd_le (by norm_num)
            _ = (1 / 4 : ℝ) * ((4 : ℝ) / 3) ^ ((k : ℕ) - (j : ℕ)) * dStar k := by ring
        · simp only [g, ↓reduceIte, lt_irrefl, add_zero, (hL_tri j j).1 rfl, one_pow,
          one_mul, le_rfl]
        · simp only [g, hgt.ne', ↓reduceIte, not_lt.mpr hgt.le, add_zero, (hL_tri j k).2 hgt,
            zero_pow (by norm_num : 2 ≠ 0), zero_mul, le_rfl]
      have hsum_g : ∑ j : Fin d, g j = ((4 : ℝ) / 3) ^ (k : ℕ) * dStar k := by
        simp only [g, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
          ← Finset.sum_filter]
        have hbij : ∑ j ∈ Finset.univ.filter (· < k),
              (1 / 4 : ℝ) * ((4 : ℝ) / 3) ^ ((k : ℕ) - (j : ℕ)) * dStar k =
            dStar k * ((1 / 4 : ℝ) * ∑ i ∈ Finset.range (k : ℕ),
              ((4 : ℝ) / 3) ^ ((k : ℕ) - i)) := by
          have hfactor : ∑ j ∈ Finset.univ.filter (· < k),
                (1 / 4 : ℝ) * ((4 : ℝ) / 3) ^ ((k : ℕ) - (j : ℕ)) * dStar k =
              dStar k * ((1 / 4 : ℝ) *
                ∑ j ∈ Finset.univ.filter (· < k), ((4 : ℝ) / 3) ^ ((k : ℕ) - (j : ℕ))) := by
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => by ring
          rw [hfactor]
          congr 2
          refine Finset.sum_bij (fun (j : Fin d) _ => (j : ℕ)) ?_ ?_ ?_ ?_
          · intro j hj
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
            exact Finset.mem_range.mpr hj
          · intro j₁ _ j₂ _ h
            exact Fin.ext h
          · intro i hi
            have hik : i < (k : ℕ) := Finset.mem_range.mp hi
            refine ⟨⟨i, lt_trans hik k.isLt⟩, ?_, rfl⟩
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hik⟩
          · intro _ _; rfl
        rw [hbij]
        calc dStar k + dStar k * ((1 / 4 : ℝ) *
                ∑ i ∈ Finset.range (k : ℕ), ((4 : ℝ) / 3) ^ ((k : ℕ) - i))
            = dStar k * (1 + (1 / 4 : ℝ) *
                ∑ i ∈ Finset.range (k : ℕ), ((4 : ℝ) / 3) ^ ((k : ℕ) - i)) := by ring
          _ = dStar k * ((4 : ℝ) / 3) ^ (k : ℕ) := by rw [hgeom (k : ℕ)]
          _ = ((4 : ℝ) / 3) ^ (k : ℕ) * dStar k := by ring
      calc ∑ j : Fin d, L j k ^ 2 * dStar j
          ≤ ∑ j : Fin d, g j := Finset.sum_le_sum fun j _ => hterm_le j
        _ = ((4 : ℝ) / 3) ^ (k : ℕ) * dStar k := hsum_g
    have hL_det : L.det = 1 := by
      have hbt : L.BlockTriangular id := fun j k hkj => (hL_tri j k).2 hkj
      rw [Matrix.det_of_isUpperTriangular hbt]
      exact Finset.prod_eq_one fun k _ => (hL_tri k k).1 rfl
    have hdet_sq : U.det ^ 2 = ∏ k : Fin d, dStar k := by
      have h := congrArg Matrix.det hLDL
      simp only [Matrix.det_mul, Matrix.det_transpose, Matrix.det_diagonal, hL_det,
        one_mul, mul_one, ← sq] at h
      exact h
    let LHS : ℝ := ∏ k : Fin d, Real.sqrt (∑ j : Fin d, U j k ^ 2)
    let RHS : ℝ := ((4 : ℝ) / 3) ^ (((d * (d - 1) : ℕ) : ℝ) / 4) * |U.det|
    have hLHS_nn : 0 ≤ LHS := Finset.prod_nonneg fun k _ => Real.sqrt_nonneg _
    have hRHS_nn : 0 ≤ RHS := mul_nonneg (by positivity) (abs_nonneg _)
    have hsq_le : LHS ^ 2 ≤ RHS ^ 2 := by
      have hLHS_sq : LHS ^ 2 = ∏ k : Fin d, ∑ j : Fin d, U j k ^ 2 := by
        dsimp only [LHS]
        rw [← Finset.prod_pow]
        refine Finset.prod_congr rfl fun k _ => ?_
        exact Real.sq_sqrt (Finset.sum_nonneg fun j _ => sq_nonneg _)
      have hprod_le : ∏ k : Fin d, ∑ j : Fin d, U j k ^ 2 ≤
          ((4 : ℝ) / 3) ^ (d * (d - 1) / 2) * U.det ^ 2 := by
        calc ∏ k : Fin d, ∑ j : Fin d, U j k ^ 2
            ≤ ∏ k : Fin d, (((4 : ℝ) / 3) ^ (k : ℕ) * dStar k) :=
              Finset.prod_le_prod (fun k _ => Finset.sum_nonneg fun j _ => sq_nonneg _)
                (fun k _ => hcol_sq k)
          _ = (∏ k : Fin d, ((4 : ℝ) / 3) ^ (k : ℕ)) * (∏ k : Fin d, dStar k) :=
              Finset.prod_mul_distrib
          _ = ((4 : ℝ) / 3) ^ (∑ k : Fin d, (k : ℕ)) * U.det ^ 2 := by
              rw [Finset.prod_pow_eq_pow_sum, hdet_sq]
          _ = ((4 : ℝ) / 3) ^ (d * (d - 1) / 2) * U.det ^ 2 := by
              rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => i) d, Finset.sum_range_id]
      have hRHS_sq : RHS ^ 2 = ((4 : ℝ) / 3) ^ (d * (d - 1) / 2) * U.det ^ 2 := by
        dsimp only [RHS]
        rw [mul_pow, sq_abs, ← Real.rpow_natCast _ 2,
          ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 4 / 3)]
        have heven : 2 ∣ d * (d - 1) := even_iff_two_dvd.mp (Nat.even_mul_pred_self d)
        have hexp : (((d * (d - 1) : ℕ) : ℝ) / 4) * ((2 : ℕ) : ℝ) =
            ((d * (d - 1) / 2 : ℕ) : ℝ) := by
          have hnat : 2 * (d * (d - 1) / 2) = d * (d - 1) := Nat.mul_div_cancel' heven
          have hreal : (2 : ℝ) * ((d * (d - 1) / 2 : ℕ) : ℝ) = ((d * (d - 1) : ℕ) : ℝ) := by
            exact_mod_cast hnat
          rw [Nat.cast_ofNat]
          linarith only [hreal]
        rw [hexp, Real.rpow_natCast]
      rw [hLHS_sq, hRHS_sq]
      exact hprod_le
    have hsqrt := Real.sqrt_le_sqrt hsq_le
    rwa [Real.sqrt_sq hLHS_nn, Real.sqrt_sq hRHS_nn] at hsqrt
  have h_ind : ∀ (m : ℕ) (G : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ), G.PosDef →
      ∃ (T : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ)
        (dStar : Fin (m + 1) → ℝ)
        (L : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ),
        |T.det| = 1 ∧
        (∀ k, 0 < dStar k) ∧
        (∀ j k, (j = k → L j k = 1) ∧ (k < j → L j k = 0)) ∧
        (∀ j k, j < k → |L j k| ≤ 1 / 2) ∧
        (∀ j k, j ≤ k → dStar j ≤ ((4 : ℝ) / 3) ^ ((k : ℕ) - (j : ℕ)) * dStar k) ∧
        (T.map (Int.cast : ℤ → ℝ)).transpose * G * T.map (Int.cast : ℤ → ℝ) =
          L.transpose * Matrix.diagonal dStar * L := by
    intro m
    induction m with
    | zero =>
      intro G hG
      refine ⟨1, fun _ => G 0 0, 1, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp
      · intro _; exact hG.diag_pos
      · intro j k
        refine ⟨fun h => by subst h; simp, fun h =>
          by rw [Fin.eq_zero j, Fin.eq_zero k] at h; exact absurd h (lt_irrefl _)⟩
      · intro j k h
        rw [Fin.eq_zero j, Fin.eq_zero k] at h
        exact absurd h (lt_irrefl _)
      · intro j k _
        rw [Fin.eq_zero j, Fin.eq_zero k]
        simp
      · have h1map : (1 : Matrix (Fin 1) (Fin 1) ℤ).map (Int.cast : ℤ → ℝ) = 1 := by
          ext i j; simp [Matrix.one_apply]
        rw [h1map]
        ext i j
        rw [Fin.eq_zero i, Fin.eq_zero j]
        simp
    | succ m ih =>
      intro G hG
      obtain ⟨c, hc_ne, hc_prim, hc_min⟩ := h_s1 (m + 1) G hG
      obtain ⟨T₁, hT₁_det, hT₁_col⟩ := h_s2 (m + 1) c hc_prim
      let T₁R : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ := T₁.map (Int.cast : ℤ → ℝ)
      let G₁ : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ := T₁R.transpose * G * T₁R
      have hT₁_det_ne : T₁.det ≠ 0 := by
        intro h0; rw [h0, abs_zero] at hT₁_det; norm_num at hT₁_det
      have hT₁R_det_ne : T₁R.det ≠ 0 := by
        have hmap : T₁R = (Int.castRingHom ℝ).mapMatrix T₁ := rfl
        have hdet : T₁R.det = (T₁.det : ℝ) := by
          rw [hmap, ← RingHom.map_det (Int.castRingHom ℝ) T₁]; rfl
        rw [hdet]
        exact_mod_cast hT₁_det_ne
      have hquad_pullback : ∀ v : Fin (m + 2) → ℝ,
          v ⬝ᵥ G₁.mulVec v = (T₁R.mulVec v) ⬝ᵥ G.mulVec (T₁R.mulVec v) := by
        intro v
        dsimp only [G₁]
        rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
          Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
      have hG₁_pos : G₁.PosDef := by
        rw [Matrix.posDef_iff_dotProduct_mulVec]
        refine ⟨?_, ?_⟩
        · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
          have hGs : G.transpose = G := by
            rw [← Matrix.conjTranspose_eq_transpose_of_trivial]; exact hG.isHermitian.eq
          simp only [G₁, Matrix.transpose_mul, Matrix.transpose_transpose, hGs, Matrix.mul_assoc]
        · intro x hx
          have hTx_ne : T₁R.mulVec x ≠ 0 := h_mulVec_ne_zero T₁R hT₁R_det_ne x hx
          rw [star_trivial, hquad_pullback x]
          simpa [star_trivial] using hG.dotProduct_mulVec_pos hTx_ne
      have hG₁_00 : G₁ 0 0 = (fun i => (c i : ℝ)) ⬝ᵥ G.mulVec (fun i => (c i : ℝ)) := by
        have hcolR : ∀ p : Fin (m + 2), T₁R p 0 = (c p : ℝ) := fun p => by
          simp [T₁R, hT₁_col p]
        have he0 : T₁R.mulVec (Pi.single 0 1) = fun i => (c i : ℝ) := by
          ext p
          simp [Matrix.mulVec, dotProduct, Pi.single_apply, hcolR]
        have h1 : G₁ 0 0 = (Pi.single (0 : Fin (m + 2)) (1 : ℝ)) ⬝ᵥ
            G₁.mulVec (Pi.single (0 : Fin (m + 2)) (1 : ℝ)) := by
          simp [dotProduct, Matrix.mulVec, Pi.single_apply]
        rw [h1, hquad_pullback, he0]
      have hmin₁ : ∀ y : Fin (m + 2) → ℤ, y ≠ 0 →
          G₁ 0 0 ≤ (fun i => (y i : ℝ)) ⬝ᵥ G₁.mulVec (fun i => (y i : ℝ)) := by
        intro y hy
        let z : Fin (m + 2) → ℤ := T₁.mulVec y
        have hz_ne : z ≠ 0 := h_mulVec_ne_zero T₁ hT₁_det_ne y hy
        have hz_cast : (fun i => (z i : ℝ)) = T₁R.mulVec (fun i => (y i : ℝ)) := by
          ext i
          simp [z, T₁R, Matrix.mulVec, dotProduct]
        rw [hG₁_00, hquad_pullback, ← hz_cast]
        exact hc_min z hz_ne
      obtain ⟨hG'_pos, hlift⟩ := h_s3 m G₁ hG₁_pos hmin₁
      let G' : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
        Matrix.of fun i j => G₁ i.succ j.succ - (G₁ 0 0)⁻¹ * G₁ 0 i.succ * G₁ 0 j.succ
      obtain ⟨Tsub, d', L', hTsub_det, hd'_pos, hL'_tri, hL'_red, hd'_chain, hLDL'⟩ := ih G' hG'_pos
      obtain ⟨Tstep, dStar, L, hTstep_det, hdStar_pos, hL_tri, hL_red, hdStar_chain, hLDL⟩ :=
        hlift Tsub d' L' hTsub_det hd'_pos hL'_tri hL'_red hd'_chain hLDL'
      refine ⟨T₁ * Tstep, dStar, L, ?_, hdStar_pos, hL_tri, hL_red, hdStar_chain, ?_⟩
      · rw [Matrix.det_mul, abs_mul, hT₁_det, hTstep_det, mul_one]
      · have hmap_mul : (T₁ * Tstep).map (Int.cast : ℤ → ℝ) =
            T₁R * Tstep.map (Int.cast : ℤ → ℝ) := by
          ext i j
          simp [T₁R, Matrix.mul_apply]
        rw [hmap_mul, Matrix.transpose_mul]
        calc (Tstep.map (Int.cast : ℤ → ℝ)).transpose * T₁R.transpose * G *
          (T₁R * Tstep.map (Int.cast : ℤ → ℝ))
            = (Tstep.map (Int.cast : ℤ → ℝ)).transpose * G₁ * Tstep.map (Int.cast : ℤ → ℝ) := by
              simp only [G₁, Matrix.mul_assoc]
          _ = L.transpose * Matrix.diagonal dStar * L := hLDL
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  let G : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := W₀.transpose * W₀
  have hG_pos : G.PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨?_, ?_⟩
    · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
      simp [G, Matrix.transpose_mul]
    · intro x hx
      have hWx_ne : W₀.mulVec x ≠ 0 := h_mulVec_ne_zero W₀ hW₀ x hx
      have hquad : star x ⬝ᵥ G.mulVec x = ∑ i : Fin (m + 1), (W₀.mulVec x i) ^ 2 := by
        rw [star_trivial]
        dsimp only [G]
        rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
        simp only [dotProduct, sq]
      rw [hquad]
      have hex : ∃ i : Fin (m + 1), W₀.mulVec x i ≠ 0 := by
        by_contra hall
        push Not at hall
        exact hWx_ne (funext hall)
      obtain ⟨i₀, hi₀⟩ := hex
      exact Finset.sum_pos' (fun i _ => sq_nonneg _) ⟨i₀, Finset.mem_univ i₀, sq_pos_of_ne_zero hi₀⟩
  obtain ⟨T, dStar, L, hT_det, hdStar_pos, hL_tri, hL_red, hdStar_chain, hLDL⟩ := h_ind m G hG_pos
  refine ⟨T, hT_det, ?_⟩
  dsimp only
  let U : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := W₀ * T.map (Int.cast : ℤ → ℝ)
  have hU_LDL : U.transpose * U = L.transpose * Matrix.diagonal dStar * L := by
    calc U.transpose * U
        = (T.map (Int.cast : ℤ → ℝ)).transpose * G * T.map (Int.cast : ℤ → ℝ) := by
          simp only [U, G, Matrix.transpose_mul, Matrix.mul_assoc]
      _ = L.transpose * Matrix.diagonal dStar * L := hLDL
  exact h_s4 (m + 1) U dStar L hdStar_pos hL_tri hL_red hdStar_chain hU_LDL

end SingmastersConjecture
