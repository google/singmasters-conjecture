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

namespace SingmastersConjecture
section PrivateHelpers
open Matrix Finset
private abbrev rV {d : ℕ} (v : Fin d → ℤ) : Fin d → ℝ := fun i => (v i : ℝ)
private abbrev rM {d : ℕ} (M : Matrix (Fin d) (Fin d) ℤ) := M.map (Int.cast : ℤ → ℝ)
private abbrev IsHkz {d : ℕ} (G : Matrix (Fin d) (Fin d) ℝ) (T : Matrix (Fin d) (Fin d) ℤ)
    (dStar : Fin d → ℝ) (L : Matrix (Fin d) (Fin d) ℝ) : Prop :=
  |T.det| = 1 ∧ (∀ k, 0 < dStar k) ∧ (∀ j k, (j = k → L j k = 1) ∧ (k < j → L j k = 0)) ∧
  (∀ j k, j < k → |L j k| ≤ 1 / 2) ∧ (∀ j k, j ≤ k → dStar j ≤ ((4 : ℝ) / 3) ^
    ((k : ℕ) - (j : ℕ)) * dStar k) ∧ (rM T).transpose * G * rM T = L.transpose * diagonal dStar * L
private theorem mulVec_ne_zero {R : Type} [CommRing R] [IsDomain R] {d : ℕ} {v : Fin d → R}
    (A : Matrix (Fin d) (Fin d) R) (hA : A.det ≠ 0) (hv : v ≠ 0) : A.mulVec v ≠ 0 :=
  fun h0 => hv <| funext fun i => (mul_eq_zero.mp (by
    simpa [mulVec_zero, mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec] using
      congrFun (congrArg A.adjugate.mulVec h0) i)).resolve_left hA
private theorem quad_conj {d : ℕ} (M G : Matrix (Fin d) (Fin d) ℝ) (x : Fin d → ℝ) :
    x ⬝ᵥ (M.transpose * G * M).mulVec x = M.mulVec x ⬝ᵥ G.mulVec (M.mulVec x) := by
  rw [mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
private theorem pd_conj {d : ℕ} (M G : Matrix (Fin d) (Fin d) ℝ) (hG : G.PosDef) (hM : M.det ≠ 0) :
    (M.transpose * G * M).PosDef := posDef_iff_dotProduct_mulVec.mpr
  ⟨by simp only [IsHermitian, conjTranspose_eq_transpose_of_trivial, transpose_mul,
     transpose_transpose, (conjTranspose_eq_transpose_of_trivial G).symm.trans hG.isHermitian.eq,
     mul_assoc], fun x hx => (by
    simpa [star_trivial, quad_conj] using hG.dotProduct_mulVec_pos (mulVec_ne_zero M hM hx))⟩
private theorem ldiagL_apply {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) (v : Fin d → ℝ) (p q : Fin d) :
    (M.transpose * diagonal v * M) p q = ∑ s : Fin d, M s p * v s * M s q := by
  rw [mul_apply]; exact sum_congr rfl fun s _ => by rw [mul_diagonal, transpose_apply]
private theorem quad_col {d : ℕ} (M G : Matrix (Fin d) (Fin d) ℝ) (k : Fin d) :
    (fun p => M p k) ⬝ᵥ G.mulVec (fun p => M p k) = (M.transpose * G * M) k k := by
  rw [← (funext fun p => by simp [mulVec, dotProduct, Pi.single_apply] :
    M.mulVec (Pi.single k 1) = fun p => M p k), ← quad_conj]
  simp [dotProduct, mulVec, Pi.single_apply]
private theorem shortest_lattice_vector (m : ℕ) (G : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (hG : G.PosDef) : ∃ c : Fin (m + 1) → ℤ, c ≠ 0 ∧ (∀ k : ℕ, (∀ i, (k : ℤ) ∣ c i) → k = 1) ∧
    ∀ y : Fin (m + 1) → ℤ, y ≠ 0 → rV c ⬝ᵥ G.mulVec (rV c) ≤ rV y ⬝ᵥ G.mulVec (rV y) := by
  let f : (Fin (m + 1) → ℝ) → ℝ := (fun x => x ⬝ᵥ G.mulVec x); have hf_cont : Continuous f := (by
    fun_prop); have hf_scale (t : ℝ) (x : Fin (m + 1) → ℝ) : f (t • x) = t ^ 2 * f x := (by
    simp only [f, mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]; ring)
  let e₀Z : Fin (m + 1) → ℤ := Pi.single 0 1; let e₀ : Fin (m + 1) → ℝ := rV e₀Z
  have he₀_mem : e₀ ∈ Metric.sphere (0 : Fin (m + 1) → ℝ) 1 := (by
    rw [mem_sphere_zero_iff_norm, show e₀ = Pi.single 0 1 from funext fun i => by
      by_cases hi : i = 0 <;> simp [e₀, e₀Z, rV, hi], Pi.norm_single, norm_one]); obtain ⟨x₀,
    hx₀_mem, hx₀_min⟩ := (isCompact_sphere 0 1).exists_isMinOn ⟨e₀, he₀_mem⟩ hf_cont.continuousOn
  let δ := f x₀; let B := f e₀; have hδ_pos : 0 < δ := (by
    simpa [δ, f, star_trivial] using hG.dotProduct_mulVec_pos fun h0 => by simp [h0] at hx₀_mem)
  have hcoerc (x : Fin (m + 1) → ℝ) : δ * ‖x‖ ^ 2 ≤ f x := (by
    rcases eq_or_ne x 0 with rfl | hx; exacts [by simp [f], (by
      have hdu : δ ≤ f (‖x‖⁻¹ • x) := (
        hx₀_min (by simp [norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]))
      rw [hf_scale] at hdu; exact (mul_le_mul_of_nonneg_right hdu (sq_nonneg ‖x‖)).trans_eq
        (by field_simp [norm_ne_zero_iff.mpr hx]))]); let N := Nat.ceil (Real.sqrt (B / δ)) + 1
  let F := (Fintype.piFinset (fun _ : Fin (m + 1) => Icc (-(N : ℤ)) (N : ℤ))).erase 0
  have he₀Z_mem : e₀Z ∈ F := mem_erase.mpr ⟨fun h0 => by simpa [e₀Z] using congrFun h0 0,
    Fintype.mem_piFinset.mpr fun i => mem_Icc.mpr <| by
      dsimp [N]; by_cases hi : i = 0 <;> simp [e₀Z, hi] <;> omega⟩; obtain ⟨c, hc_mem,
    hc_min_F⟩ := exists_min_image F (fun y => f (rV y)) ⟨e₀Z, he₀Z_mem⟩
  have hc_min (y) (hy : y ≠ 0) : f (rV c) ≤ f (rV y) := (by
    by_cases hfy : B < f (rV y); exacts [(hc_min_F e₀Z he₀Z_mem).trans hfy.le, (by
      refine hc_min_F y (mem_erase.mpr ⟨hy, Fintype.mem_piFinset.mpr fun i => mem_Icc.mpr <|
        abs_le.mp <| by exact_mod_cast (show |(y i : ℝ)| ≤ N from by
          simpa [rV, Real.norm_eq_abs] using (norm_le_pi_norm (rV y) i).trans <| by
            rw [← Real.sqrt_sq (norm_nonneg (rV y))]
            exact ((Real.sqrt_le_sqrt ((le_div_iff₀' hδ_pos).mpr (
              (hcoerc (rV y)).trans (not_lt.mp hfy)))).trans (Nat.le_ceil _)).trans
              (by exact_mod_cast Nat.le_succ _))⟩))]); refine ⟨c, (mem_erase.mp hc_mem).1,
    fun k hk => ?_, hc_min⟩
  let d (i) := c i / (k : ℤ); have hkd (i) : (k : ℤ) * d i = c i := Int.mul_ediv_cancel' (hk i)
  have hd_ne : d ≠ 0 := (
    fun h0 => (mem_erase.mp hc_mem).1 <| funext fun i => by simpa [h0] using (hkd i).symm)
  have hk2 : k ^ 2 ≤ 1 := (by
    exact_mod_cast le_of_mul_le_mul_right (show (k : ℝ) ^ 2 * f (rV d) ≤ 1 * f (rV d) by
      rw [← hf_scale, show (k : ℝ) • rV d = rV c from funext fun i => by
        simp only [Pi.smul_apply, smul_eq_mul, rV]; exact_mod_cast (hkd i), one_mul]
      exact hc_min d hd_ne) (by
        simpa [f, star_trivial] using hG.dotProduct_mulVec_pos
          fun h0 => hd_ne <| funext fun i => Int.cast_eq_zero.mp (congrFun h0 i)))
  exact (Nat.eq_zero_or_pos k).elim (fun h0 => absurd (funext fun i => zero_dvd_iff.mp
    (by simpa [h0] using hk i)) (mem_erase.mp hc_mem).1) fun hk0 => by nlinarith
private theorem extend_primitive_unimodular :
    ∀ (m : ℕ) (c : Fin (m + 1) → ℤ), (∀ k : ℕ, (∀ i : Fin (m + 1), (k : ℤ) ∣ c i) → k =
    1) → ∃ T : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ, |T.det| = 1 ∧ ∀ i, T i 0 = c i :=
  Nat.rec (fun c hc => ⟨of fun _ _ => c 0, by
      rw [det_fin_one, of_apply, Int.abs_eq_natAbs, hc (c 0).natAbs fun i =>
        Int.natAbs_dvd.mpr (by simp [Fin.eq_zero i])]; rfl,
    fun i => by rw [Fin.eq_zero i, of_apply]⟩) fun m ih c hc => (by
  let i1 : Fin (m + 2) := (0 : Fin (m + 1)).succ; let a := c 0; let b := c i1; let g := Int.gcd a b
  let c' : Fin (m + 1) → ℤ := Fin.cons g fun j : Fin m => c j.succ.succ
  obtain ⟨T', hT'_det, hT'_col⟩ := ih c' fun k hk => hc k <| Fin.cases
    (dvd_trans (hk 0) (Int.gcd_dvd_left a b))
    (Fin.cases (dvd_trans (hk 0) (Int.gcd_dvd_right a b)) fun j => by simpa [c'] using hk j.succ)
  obtain ⟨M₂, hM₂_det, hM₂_0, hM₂_1⟩ : ∃ M₂ : Matrix (Fin 2) (Fin 2) ℤ, M₂.det = 1 ∧ M₂ 0 1 *
      (g : ℤ) = a ∧ M₂ 1 1 * (g : ℤ) = b := (by
    by_cases hg : g = 0; exacts
      [⟨1, det_one, by simp [hg, (Int.gcd_eq_zero_iff.mp hg).1],
         by simp [hg, (Int.gcd_eq_zero_iff.mp hg).2]⟩, (by
        have ha₁ := Int.mul_ediv_cancel' (Int.gcd_dvd_left a b)
        have hb₁ := Int.mul_ediv_cancel' (Int.gcd_dvd_right a b)
        have hbez : a / (g : ℤ) * Int.gcdA a b + b / (g : ℤ) * Int.gcdB a b = 1 := (
          mul_left_cancel₀ (by exact_mod_cast hg : (g : ℤ) ≠ 0) <| by
            rw [mul_add, ← mul_assoc, ← mul_assoc, ha₁, hb₁, ← Int.gcd_eq_gcd_ab a b, mul_one])
        exact ⟨!![Int.gcdB a b, a / (g : ℤ); -Int.gcdA a b, b / (g : ℤ)],
          by simp [det_fin_two]; linarith, by simp; linarith, by simp; linarith⟩)])
  let e1 : Fin 1 ⊕ Fin (m + 1) ≃ Fin (m + 2) := finSumFinEquiv.trans (finCongr (by omega))
  let e2 : Fin 2 ⊕ Fin m ≃ Fin (m + 2) := finSumFinEquiv.trans (finCongr (by omega))
  have he2 : e2 (.inl 0) = 0 ∧ e2 (.inl 1) = i1 ∧ ∀ j, e2 (.inr j) = j.succ.succ := ⟨Fin.ext (by
    simp [e2, finSumFinEquiv_apply_left]), Fin.ext (by simp [e2, finSumFinEquiv_apply_left, i1]),
    fun j => Fin.ext (by simp [e2, finSumFinEquiv_apply_right])⟩
  let Ttilde := reindex e1 e1 (fromBlocks 1 0 0 T'); let E := reindex e2 e2 (fromBlocks M₂ 0 0 1)
  let P := (Equiv.swap (0 : Fin (m + 2)) i1).permMatrix ℤ; refine ⟨E * Ttilde * P, by
    rw [det_mul, det_mul, abs_mul, abs_mul, show E.det = 1 by simp [E, hM₂_det],
      show Ttilde.det = T'.det by simp [Ttilde], abs_one, one_mul, hT'_det, one_mul,
      det_permutation, Equiv.Perm.sign_swap (Fin.succ_ne_zero 0).symm]; norm_num, fun i => ?_⟩
  rw [show (E * Ttilde * P) i 0 = (E * Ttilde) i i1 from (by
      change vecMul ((E * Ttilde) i) P 0 = _; dsimp [P]; rw [vecMul_permMatrix]; simp),
    mul_apply, ← Fintype.sum_equiv e1 (fun p => E i (e1 p) * Ttilde (e1 p) i1) _
      (fun _ => rfl), Fintype.sum_sum_type, Fin.sum_univ_one]
  have hT : ∀ p, Ttilde (e1 p) (e1 (.inr 0)) = Sum.elim (fun _ => 0) c' p := (by
    rintro (z | k) <;> [simp [Ttilde]; simp [Ttilde, hT'_col]]); rw [
    show i1 = e1 (.inr 0) from Fin.ext (by simp [e1, finSumFinEquiv_apply_right, i1])]; simp only [
    hT, Sum.elim_inl, mul_zero, zero_add, Sum.elim_inr, Fin.sum_univ_succ]
  simp only [show ∀ k : Fin (m + 1), e1 (.inr k) = k.succ from fun k => Fin.ext (by
    simp [e1, finSumFinEquiv_apply_right]), show (0 : Fin (m + 1)).succ = i1 from rfl]
  have hE (p q) : E (e2 p) (e2 q) = fromBlocks M₂ 0 0 1 p q := (by simp [E]); rw [← he2.2.1,
    ← e2.apply_symm_apply i]; simp_rw [← he2.2.2]
  rcases e2.symm i with p | j₀; exacts
    [(by fin_cases p <;> simp_rw [hE]; exacts
       [by simpa [he2.1, c'] using hM₂_0, by simpa [he2.2.1, c'] using hM₂_1]),
     (by simp_rw [hE]; simp [c', he2.2.2, one_apply])])
private theorem hkz_step (m : ℕ) (G₁ : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ) (hG₁ : G₁.PosDef)
    (hmin : ∀ y : Fin (m + 2) → ℤ, y ≠ 0 → G₁ 0 0 ≤ rV y ⬝ᵥ G₁.mulVec (rV y)) :
    let G' := of fun i j : Fin (m + 1) => G₁ i.succ j.succ - (G₁ 0 0)⁻¹ * G₁ 0 i.succ * G₁ 0 j.succ
    G'.PosDef ∧ ∀ Tsub d' L', IsHkz G' Tsub d' L' → ∃ Tstep dStar L, IsHkz G₁ Tstep dStar L := by
  dsimp only; let a := G₁ 0 0; have ha_pos : 0 < a := hG₁.diag_pos; have ha_ne := ha_pos.ne'
  have hG₁_symm (p q) : G₁ p q = G₁ q p := (congrFun (congrFun ((
    conjTranspose_eq_transpose_of_trivial G₁).symm.trans hG₁.isHermitian.eq) q) p); let b := (
    fun i : Fin (m + 1) => G₁ 0 i.succ); have hG₁_col (i) : G₁ i.succ 0 = b i := hG₁_symm i.succ 0
  let G' := of fun i j : Fin (m + 1) => G₁ i.succ j.succ - a⁻¹ * b i * b j
  refine ⟨posDef_iff_dotProduct_mulVec.mpr
    ⟨by ext i j; simp [star_trivial, hG₁_symm j.succ i.succ]; ring, fun y hy => by
    let s := ∑ j : Fin (m + 1), b j * y j; let x : Fin (m + 2) → ℝ := Fin.cons (-a⁻¹ * s) y
    have heq : x ⬝ᵥ G₁.mulVec x = y ⬝ᵥ G'.mulVec y := (by
      have h0 : G₁.mulVec x 0 = 0 := (by
        rw [mulVec, dotProduct, Fin.sum_univ_succ]; simp only [x, Fin.cons_zero, Fin.cons_succ]
        change a * (-a⁻¹ * s) + s = 0; field_simp [ha_ne]; ring)
      rw [dotProduct, Fin.sum_univ_succ, h0, mul_zero, zero_add]
      refine sum_congr rfl fun i _ => congrArg (y i * ·) ?_
      rw [mulVec, dotProduct, Fin.sum_univ_succ, mulVec, dotProduct]
      simp only [x, Fin.cons_zero, Fin.cons_succ, hG₁_col, G', of_apply, sub_mul, sum_sub_distrib,
        mul_assoc, ← mul_sum]; change b i * (-a⁻¹ * s) + _ = _ - a⁻¹ * (b i * s); ring)
    simpa [star_trivial, heq] using hG₁.dotProduct_mulVec_pos
      fun h0 : x = 0 => hy <| funext fun j => by simpa [x] using congrFun h0 j.succ⟩, ?_⟩
  rintro Tsub d' L' ⟨hTsub_det, hd'_pos, hL'_tri, hL'_red, hd'_chain, hLDL'⟩; let TsubR := rM Tsub
  let α (k) := a⁻¹ * ∑ i, b i * TsubR i k; let r (k) := ⌊α k + 1 / 2⌋
  have hr_bound (k) : |α k - (r k : ℝ)| ≤ 1 / 2 := abs_le.mpr
    ⟨by linarith [Int.floor_le (α k + 1 / 2)], by linarith [Int.lt_floor_add_one (α k + 1 / 2)]⟩
  let e : Fin 1 ⊕ Fin (m + 1) ≃ Fin (m + 2) := finSumFinEquiv.trans (finCongr (by omega))
  have hes_0 : e.symm 0 = .inl 0 := (e.symm_apply_eq.mpr <|
    Fin.ext (by simp [e, finSumFinEquiv_apply_left])); have hes_r (k) : e.symm k.succ = .inr k := (
    e.symm_apply_eq.mpr <| Fin.ext (by simp [e, finSumFinEquiv_apply_right]))
  let Tstep := reindex e e (fromBlocks 1 (of fun _ k => -r k) 0 Tsub)
  have hTstep_det : |Tstep.det| = 1 := (by simp [Tstep, hTsub_det]); let TstepR := rM Tstep
  let dStar : Fin (m + 2) → ℝ := Fin.cons a d'
  let L : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ := of fun p q =>
    Fin.cases (Fin.cases 1 (fun k => α k - (r k : ℝ)) q) (fun i => Fin.cases 0 (L' i) q) p
  have hdStar_pos (k) : 0 < dStar k := Fin.cases ha_pos hd'_pos k
  have hL_tri (j k) : (j = k → L j k = 1) ∧ (k < j → L j k = 0) := Fin.cases
    (Fin.cases ⟨fun _ => rfl, fun h => h.false.elim⟩ (fun k' => ⟨fun h =>
      absurd h (Fin.succ_ne_zero k').symm, fun h => absurd h (Fin.not_lt_zero _)⟩) k)
    (fun j' => Fin.cases ⟨fun h => absurd h (Fin.succ_ne_zero j'), fun _ => rfl⟩
      (fun k' => ⟨fun h => (hL'_tri j' k').1 (Fin.succ_injective _ h),
        fun h => (hL'_tri j' k').2 (Fin.succ_lt_succ_iff.mp h)⟩) k) j
  have hL_red (j k) : j < k → |L j k| ≤ 1 / 2 := Fin.cases
    (Fin.cases (fun h => h.false.elim) (fun k' _ => hr_bound k') k)
    (fun j' => Fin.cases (fun h => absurd h (Fin.not_lt_zero _)) (fun k' h => hL'_red j' k' (
      Fin.succ_lt_succ_iff.mp h)) k) j
  have hLDL : TstepR.transpose * G₁ * TstepR = L.transpose * diagonal dStar * L := (by
    have hTs : (TstepR 0 0 = 1 ∧ (∀ i, TstepR (Fin.succ i) 0 = 0) ∧ (∀ k,
        TstepR 0 (Fin.succ k) = -(r k : ℝ)) ∧
        ∀ i k, TstepR (Fin.succ i) (Fin.succ k) = TsubR i k) := (by
      simp [TstepR, Tstep, TsubR, hes_0, hes_r]); have hα (k) : ∑ i, b i * TsubR i k = a * α k :=
      (by simp only [α, ← mul_assoc, mul_inv_cancel₀ ha_ne, one_mul])
    have hTb (j) : ∑ i, TsubR i j * b i = a * α j := by simp_rw [mul_comm (TsubR _ j) (b _), hα j]
    have hcol0 (p) : (G₁ * TstepR) p 0 = G₁ p 0 := (by
      rw [mul_apply, Fin.sum_univ_succ]; simp [hTs.1, hTs.2.1])
    have hcolk (k) : (G₁ * TstepR) 0 k.succ = a * (α k - (r k : ℝ)) := (by
      rw [mul_apply, Fin.sum_univ_succ]; simp only [hTs.2.2.1, hTs.2.2.2]
      change a * -(r k : ℝ) + ∑ x, b x * TsubR x k = _; rw [hα k]; ring); ext p q
    conv_lhs => rw [mul_assoc, mul_apply, Fin.sum_univ_succ]
    conv_rhs => rw [ldiagL_apply, Fin.sum_univ_succ]
    simp only [transpose_apply, dStar, Fin.cons_zero, Fin.cons_succ]
    refine Fin.cases ?_ (fun j => ?_) p <;> refine Fin.cases ?_ (fun k => ?_) q; exacts
      [by simp [hTs.1, hTs.2.1, hcol0, L, a], by simp [hTs.1, hTs.2.1, hcolk, L],
       (by simp only [hTs.2.2.1, hTs.2.2.2, hcol0, L, of_apply, Fin.cases_zero, Fin.cases_succ,
            mul_zero, hG₁_col, sum_const_zero, add_zero]; rw [hTb j]; dsimp [a]; ring),
       (by have hcolki (i) : (G₁ * TstepR) i.succ k.succ = (G' * TsubR) i k + b i * (α k - r k) :=
             by rw [mul_apply, Fin.sum_univ_succ]; simp only [hTs.2.2.1, hTs.2.2.2, hG₁_col,
                  mul_apply, G', of_apply, sub_mul, sum_sub_distrib, show ∑ j, a⁻¹ * b i * b j *
                    TsubR j k = b i * α k by
                      simp only [α, mul_left_comm a⁻¹ (b i), mul_assoc, ← mul_sum]]; ring
           simp only [hTs.2.2.1, hTs.2.2.2, hcolk, hcolki, mul_add, sum_add_distrib, L, of_apply,
             Fin.cases_zero, Fin.cases_succ]
           rw [show ∑ i, TsubR i j * (G' * TsubR) i k = ∑ i, L' i j * d' i * L' i k from (by
               rw [← ldiagL_apply L' d' j k, ← hLDL', mul_assoc, mul_apply]
               exact sum_congr rfl fun i _ => by rw [transpose_apply]),
             show ∑ i, TsubR i j * (b i * (α k - (r k : ℝ))) = a * α j * (α k - (r k : ℝ)) from
               (by simp_rw [← mul_assoc]; rw [← sum_mul, hTb j])]; ring)])
  have ha_le_d0 : a ≤ ((4 : ℝ) / 3) * d' 0 := (by
    let y := Tstep.mulVec (Pi.single 1 1)
    have hy_quad : rV y ⬝ᵥ G₁.mulVec (rV y) = a * (α 0 - (r 0 : ℝ)) ^ 2 + d' 0 := (by
      rw [show rV y = fun p => TstepR p 1 from funext fun p => by simp [y, TstepR, rM],
        quad_col TstepR G₁ 1, hLDL, ldiagL_apply, Fin.sum_univ_succ]
      change (α 0 - (r 0 : ℝ)) * a * (α 0 - (r 0 : ℝ)) + ∑ s, L' s 0 * d' s * L' s 0 = _
      rw [Fin.sum_univ_succ, (hL'_tri 0 0).1 rfl]
      simp [fun s : Fin m => (hL'_tri s.succ 0).2 (Fin.succ_pos s)]; ring)
    nlinarith [hmin y (mulVec_ne_zero Tstep (fun h0 => by simp [h0] at hTstep_det)
      fun h0 => by simpa using congrFun h0 1), hy_quad,
      (by nlinarith [abs_le.mp (hr_bound 0)] : (α 0 - (r 0 : ℝ)) ^ 2 ≤ 1 / 4)])
  have hdStar_chain (j k) : (j ≤ k → dStar j ≤ ((4 : ℝ) / 3) ^ ((k : ℕ) - (j : ℕ)) *
      dStar k) := Fin.cases
    (Fin.cases (fun _ => by simp [dStar]) (fun k' _ => by
      simpa [dStar, ← mul_assoc, ← pow_succ'] using ha_le_d0.trans
        (mul_le_mul_of_nonneg_left (hd'_chain 0 k' (Fin.zero_le k')) (by norm_num))) k)
    (fun j' => Fin.cases (fun h => absurd h (not_le.mpr (Fin.succ_pos j'))) (fun k' h => by
      simpa [dStar] using hd'_chain j' k' (Fin.succ_le_succ_iff.mp h)) k) j
  exact ⟨Tstep, dStar, L, hTstep_det, hdStar_pos, hL_tri, hL_red, hdStar_chain, hLDL⟩
private theorem hkz_col_prod_le {d : ℕ} (W₀ : Matrix (Fin d) (Fin d) ℝ)
    {T : Matrix (Fin d) (Fin d) ℤ} {dStar : Fin d → ℝ} {L : Matrix (Fin d) (Fin d) ℝ}
    (h : IsHkz (W₀.transpose * W₀) T dStar L) : |T.det| = 1 ∧ let U := W₀ * rM T
    ∏ k, Real.sqrt (∑ j, U j k ^ 2) ≤ ((4 : ℝ) / 3) ^ (((d * (d - 1) : ℕ) : ℝ) / 4) * |U.det| := by
  obtain ⟨hT_det, hd_pos, hL_tri, hL_red, hd_chain, hLDL'⟩ := h; dsimp; let U := W₀ * rM T
  have hLDL : U.transpose * U = L.transpose * diagonal dStar * L := (by
    simpa only [U, transpose_mul, mul_assoc] using hLDL')
  have hgeom (t : ℕ) : (1 + (1 / 4 : ℝ) * ∑ i ∈ range t, ((4 : ℝ) / 3) ^ (t - i) = ((4 : ℝ) / 3)
      ^ t) := Nat.recOn t (by simp) fun t ih => (by
    rw [sum_range_succ']; simp only [Nat.succ_sub_succ_eq_sub, Nat.sub_zero, mul_add, ← add_assoc,
      ih, pow_succ]; ring)
  have hcol_sq (k : Fin d) : ∑ j : Fin d, U j k ^ 2 ≤ ((4 : ℝ) / 3) ^ (k : ℕ) * dStar k := (by
    have hkk := congrFun (congrFun hLDL k) k; rw [ldiagL_apply] at hkk; simp only [mul_apply,
      transpose_apply] at hkk; let g := fun j : Fin d => (if j = k then dStar k else 0) +
      if j < k then (1 / 4 : ℝ) * ((4 : ℝ) / 3) ^ ((k : ℕ) - (j : ℕ)) * dStar k else 0
    have hterm (j : Fin d) : L j k ^ 2 * dStar j ≤ g j := (by
      rcases lt_trichotomy j k with hlt | rfl | hgt; exacts
        [(by simp only [g, hlt.ne, ↓reduceIte, hlt, zero_add]
             nlinarith [show L j k ^ 2 ≤ 1 / 4 from by nlinarith [abs_le.mp (hL_red j k hlt)],
               (hd_pos j).le, hd_chain j k hlt.le]),
         by simp [g, (hL_tri j j).1 rfl], by simp [g, hgt.ne', hgt.asymm, (hL_tri j k).2 hgt]])
    rw [show ∑ j : Fin d, U j k ^ 2 = ∑ j : Fin d, L j k ^ 2 * dStar j from
      ((sum_congr rfl fun j _ => sq _).trans hkk).trans (sum_congr rfl fun j _ => by ring)]
    refine (sum_le_sum fun j _ => hterm j).trans_eq ?_
    simp only [g, sum_add_distrib, sum_ite_eq', mem_univ, ↓reduceIte, ← sum_filter, ← sum_mul,
      ← mul_sum, show ∑ j ∈ univ.filter (· < k), ((4 : ℝ) / 3) ^ ((k : ℕ) - (j : ℕ)) =
        ∑ i ∈ range (k : ℕ), ((4 : ℝ) / 3) ^ ((k : ℕ) - i) from by
      rw [sum_filter]; simp only [Fin.lt_def]; rw [Fin.sum_univ_eq_sum_range (fun i : ℕ =>
        if i < (k : ℕ) then ((4 : ℝ) / 3) ^ ((k : ℕ) - i) else 0) d, ← sum_filter]
      exact sum_congr (by ext i; simp; omega) fun _ _ => rfl]; nth_rw 1 [← one_mul (dStar k)]
    rw [← add_mul, hgeom k]); have hdet_sq : U.det ^ 2 = ∏ k : Fin d, dStar k := (by
    simpa [det_mul, det_transpose, det_diagonal,
      (det_of_isUpperTriangular fun j k h => (hL_tri j k).2 h).trans
        (prod_eq_one fun k _ => (hL_tri k k).1 rfl), ← sq] using congrArg det hLDL)
  refine ⟨hT_det, (by
    rw [← Real.sqrt_sq (prod_nonneg fun _ _ => Real.sqrt_nonneg _), ← Real.sqrt_sq (
      mul_nonneg (by positivity) (abs_nonneg _))]; refine Real.sqrt_le_sqrt ?_
    rw [← prod_pow, mul_pow, sq_abs, ← Real.rpow_natCast _ 2, ← Real.rpow_mul (by norm_num),
      show (((d * (d - 1) : ℕ) : ℝ) / 4) * ((2 : ℕ) : ℝ) = ((d * (d - 1) / 2 : ℕ) : ℝ) from by
        rw [Nat.cast_div (even_iff_two_dvd.mp (Nat.even_mul_pred_self d)) (by norm_num),
          Nat.cast_ofNat]; ring,
      Real.rpow_natCast]; simp_rw [Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)]
    exact (prod_le_prod (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) fun k _ =>
      hcol_sq k).trans_eq <| by rw [prod_mul_distrib, prod_pow_eq_pow_sum, hdet_sq,
        Fin.sum_univ_eq_sum_range (fun i : ℕ => i) d, sum_range_id])⟩
end PrivateHelpers
@[expose] public section
open Matrix Finset in
theorem exists_hkz_unimodular_basis (n : ℕ) (hn : 1 ≤ n)
    (W₀ : Matrix (Fin n) (Fin n) ℝ) (hW₀ : W₀.det ≠ 0) :
    ∃ T : Matrix (Fin n) (Fin n) ℤ,
      |T.det| = 1 ∧
      let U : Matrix (Fin n) (Fin n) ℝ := W₀ * T.map (Int.cast : ℤ → ℝ)
      ∏ k : Fin n, Real.sqrt (∑ j : Fin n, U j k ^ 2) ≤
        ((4 : ℝ) / 3) ^ (((n * (n - 1) : ℕ) : ℝ) / 4) * |U.det| := by
  have h_ind : (∀ (m : ℕ) (G : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ), G.PosDef → ∃ T dStar L,
      IsHkz G T dStar L) := Nat.rec
    (fun G hG => ⟨1, fun _ => G 0 0, 1, by simp, fun _ => hG.diag_pos,
      by simp, by simp, by simp, by ext i j; simp [Fin.eq_zero i, Fin.eq_zero j, rM]⟩)
    (fun m ih G hG => by
    obtain ⟨c, _, hc_prim, hc_min⟩ := shortest_lattice_vector (m + 1) G hG; obtain ⟨T₁, hT₁_det,
      hT₁_col⟩ := extend_primitive_unimodular (m + 1) c hc_prim; let T₁R := rM T₁
    let G₁ := T₁R.transpose * G * T₁R; have hT₁_ne : T₁.det ≠ 0 := (
      fun h0 => (by simp [h0] at hT₁_det)); have hG₁_pos : G₁.PosDef := (pd_conj T₁R G hG <| (by
      rw [show T₁R.det = (T₁.det : ℝ) from (RingHom.map_det (Int.castRingHom ℝ) T₁).symm]
      exact Int.cast_ne_zero.mpr hT₁_ne))
    have hmin₁ (y) (hy : y ≠ 0) : G₁ 0 0 ≤ rV y ⬝ᵥ G₁.mulVec (rV y) := (by
      rw [show G₁ 0 0 = rV c ⬝ᵥ G.mulVec (rV c) from (by
          rw [← (funext fun p => by simp [T₁R, hT₁_col p, rV, rM] : (fun p => T₁R p 0) = rV c),
            quad_col T₁R G 0]), quad_conj T₁R G (rV y),
        ← (funext fun i => by simp [T₁R, mulVec, dotProduct, rV, rM] :
          rV (T₁.mulVec y) = T₁R.mulVec (rV y))]; exact hc_min _ (mulVec_ne_zero T₁ hT₁_ne hy))
    obtain ⟨hG', hlf⟩ := hkz_step m G₁ hG₁_pos hmin₁; obtain ⟨Ts, d', L', hs⟩ := ih _ hG'
    obtain ⟨Tp, ds, L, h⟩ := hlf Ts d' L' hs
    exact ⟨T₁ * Tp, ds, L, (by rw [det_mul, abs_mul, hT₁_det, h.1, mul_one]), h.2.1, h.2.2.1,
      h.2.2.2.1, h.2.2.2.2.1, by
        simpa only [G₁, mul_assoc, transpose_mul, show rM (T₁ * Tp) = T₁R * rM Tp from
          Matrix.ext fun i j => by simp [T₁R, rM, mul_apply]] using h.2.2.2.2.2⟩)
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  obtain ⟨T, dStar, L, h⟩ := h_ind m (W₀.transpose * W₀) (by simpa using pd_conj W₀ 1 .one hW₀)
  exact ⟨T, hkz_col_prod_le W₀ h⟩
end
end SingmastersConjecture
