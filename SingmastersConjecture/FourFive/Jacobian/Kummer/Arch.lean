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
public import SingmastersConjecture.FourFive.HPolyDefs
public import SingmastersConjecture.FourFive.Jacobian.Defs
public import SingmastersConjecture.FourFive.Jacobian.Kummer.Defs
public import SingmastersConjecture.FourFive.Jacobian.Kummer.Arch.Defs
public import SingmastersConjecture.FourFive.Jacobian.Kummer.Arch.HpolyEvalBridge
public import SingmastersConjecture.FourFive.Jacobian.Kummer.Arch.SosChunk1
public import SingmastersConjecture.FourFive.Jacobian.Kummer.Arch.SosChunk2
public import SingmastersConjecture.FourFive.Jacobian.Kummer.Arch.SosChunk3
public import SingmastersConjecture.FourFive.Jacobian.Kummer.Arch.SosChunk4
public import SingmastersConjecture.FourFive.Jacobian.Kummer.Arch.SosLhsDiagOff

@[expose] public section

namespace SingmastersConjecture

set_option maxHeartbeats 2000000 in
-- Ported proof from LEMMA proof graph.
theorem j45_kummer_archimedean_lower_bound (k : Fin 4 → ℝ)
    (hk : rkummerQuarticR45 k = 0) :
    (1 / 6 : ℝ) * (max (max |k 0| |k 1|) (max |k 2| |k 3|)) ^ 4 ≤
      max (max |rkummerDelta1R45 k| |rkummerDelta2R45 k|)
        (max |rkummerDelta3R45 k| |rkummerDelta4R45 k|) :=
by
  have hsos_ineq :
      k 0 ^ 8 + k 1 ^ 8 + k 2 ^ 8 + k 3 ^ 8 ≤
        24 * rkummerDelta2R45 k ^ 2 + 6 * rkummerDelta3R45 k ^ 2 + 6 * rkummerDelta4R45 k ^ 2 := by
    obtain ⟨hAdd3_sound, hScale3_sound, hMul3_sound, sosSumPeeled_sound,
      sosBuildDiagChunked_sound, sosBuildOffChunked_sound,
      hbr_K, hbr_D2, hbr_D3, hbr_D4, hbr_K8⟩ := j45_hpoly_eval_and_bridge k
    obtain ⟨h_p1, h_pv1⟩ := j45_sos_peeled_chunk1_eq
    obtain ⟨h_p2, h_pv2⟩ := j45_sos_peeled_chunk2_eq
    obtain ⟨h_p3, h_pv3⟩ := j45_sos_peeled_chunk3_eq
    obtain ⟨h_p4, h_pv4⟩ := j45_sos_peeled_chunk4_eq
    obtain ⟨h_lhs, h_w5, h_dv, h_ov, h_shK, h_shD2, h_shD3, h_shD4, h_shQ, h_shK8⟩ :=
      j45_sos_lhs_and_diag_off_eq
    have hs1 := sosSumPeeled_sound sosPeeled1 h_pv1
    have hs2 := sosSumPeeled_sound sosPeeled2 h_pv2
    have hs3 := sosSumPeeled_sound sosPeeled3 h_pv3
    have hs4 := sosSumPeeled_sound sosPeeled4 h_pv4
    rw [h_p1] at hs1
    rw [h_p2] at hs2
    rw [h_p3] at hs3
    rw [h_p4] at hs4
    have hd_snd := sosBuildDiagChunked_sound sosDiag h_dv
    have ho_snd := sosBuildOffChunked_sound sosOff h_ov
    have h5_add :=
        hAdd3_sound 8 (sosBuildDiagChunked sosDiag) (sosBuildOffChunked sosOff) hd_snd.1 ho_snd.1
    rw [h_w5] at h5_add
    have hw1_nn : 0 ≤ hEval3D 8 sosW1 k := by
      rw [hs1.2]
      apply List.sum_nonneg
      intro y hy
      rw [List.mem_map] at hy
      rcases hy with ⟨⟨c, r⟩, hmem, rfl⟩
      have hc_pos : 0 < c := by
        have hmem' := List.all_eq_true.mp h_pv1 ⟨c, r⟩ hmem
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hmem'
        exact hmem'.1
      exact mul_nonneg (by exact_mod_cast hc_pos.le) (sq_nonneg _)
    have hw2_nn : 0 ≤ hEval3D 8 sosW2 k := by
      rw [hs2.2]
      apply List.sum_nonneg
      intro y hy
      rw [List.mem_map] at hy
      rcases hy with ⟨⟨c, r⟩, hmem, rfl⟩
      have hc_pos : 0 < c := by
        have hmem' := List.all_eq_true.mp h_pv2 ⟨c, r⟩ hmem
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hmem'
        exact hmem'.1
      exact mul_nonneg (by exact_mod_cast hc_pos.le) (sq_nonneg _)
    have hw3_nn : 0 ≤ hEval3D 8 sosW3 k := by
      rw [hs3.2]
      apply List.sum_nonneg
      intro y hy
      rw [List.mem_map] at hy
      rcases hy with ⟨⟨c, r⟩, hmem, rfl⟩
      have hc_pos : 0 < c := by
        have hmem' := List.all_eq_true.mp h_pv3 ⟨c, r⟩ hmem
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hmem'
        exact hmem'.1
      exact mul_nonneg (by exact_mod_cast hc_pos.le) (sq_nonneg _)
    have hw4_nn : 0 ≤ hEval3D 8 sosW4 k := by
      rw [hs4.2]
      apply List.sum_nonneg
      intro y hy
      rw [List.mem_map] at hy
      rcases hy with ⟨⟨c, r⟩, hmem, rfl⟩
      have hc_pos : 0 < c := by
        have hmem' := List.all_eq_true.mp h_pv4 ⟨c, r⟩ hmem
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hmem'
        exact hmem'.1
      exact mul_nonneg (by exact_mod_cast hc_pos.le) (sq_nonneg _)
    have hw5_nn : 0 ≤ hEval3D 8 sosW5 k := by
      rw [h5_add.2, hd_snd.2, ho_snd.2]
      refine add_nonneg (List.sum_nonneg fun y hy => ?_) (List.sum_nonneg fun y hy => ?_)
      · rw [List.mem_map] at hy
        rcases hy with ⟨⟨c, a, b, g⟩, hmem, rfl⟩
        have hc_pos : 0 < c := by
          have hmem' := List.all_eq_true.mp h_dv ⟨c, a, b, g⟩ hmem
          simp only [decide_eq_true_eq] at hmem'
          exact hmem'.1
        dsimp only [evalDiagTerm]
        exact mul_nonneg (by exact_mod_cast hc_pos.le) (sq_nonneg _)
      · rw [List.mem_map] at hy
        rcases hy with ⟨⟨c, s1, a1, b1, g1, s2, a2, b2, g2⟩, hmem, rfl⟩
        have hc_pos : 0 < c := by
          have hmem' := List.all_eq_true.mp h_ov ⟨c, s1, a1, b1, g1, s2, a2, b2, g2⟩ hmem
          simp only [decide_eq_true_eq] at hmem'
          exact hmem'.1
        dsimp only [evalOffTerm]
        exact mul_nonneg (by exact_mod_cast hc_pos.le) (sq_nonneg _)
    have h45 := hAdd3_sound 8 sosW4 sosW5 hs4.1 h5_add.1
    have h345 := hAdd3_sound 8 sosW3 (hAdd3 sosW4 sosW5) hs3.1 h45.1
    have h2345 := hAdd3_sound 8 sosW2 (hAdd3 sosW3 (hAdd3 sosW4 sosW5)) hs2.1 h345.1
    have h12345 := hAdd3_sound 8 sosW1 (hAdd3 sosW2 (hAdd3 sosW3 (hAdd3 sosW4 sosW5))) hs1.1 h2345.1
    have hrhs_nn : 0 ≤ hEval3D 8 (hAdd3 sosW1 (hAdd3 sosW2 (hAdd3 sosW3 (hAdd3 sosW4 sosW5)))) k :=
        by
      rw [h12345.2, h2345.2, h345.2, h45.2]
      linarith only [hw1_nn, hw2_nn, hw3_nn, hw4_nn, hw5_nn]
    have hD2m := hMul3_sound 4 4 sosD2 sosD2 h_shD2 h_shD2
    have hD2s := hScale3_sound (24 * sosM) 8 (hMul3 sosD2 sosD2) hD2m.1
    have hD3m := hMul3_sound 4 4 sosD3 sosD3 h_shD3 h_shD3
    have hD3s := hScale3_sound (6 * sosM) 8 (hMul3 sosD3 sosD3) hD3m.1
    have hD4m := hMul3_sound 4 4 sosD4 sosD4 h_shD4 h_shD4
    have hD4s := hScale3_sound (6 * sosM) 8 (hMul3 sosD4 sosD4) hD4m.1
    have hK8s := hScale3_sound (-sosM) 8 sosK8 h_shK8
    have hQKm := hMul3_sound 4 4 sosQ sosK h_shQ h_shK
    have hQKs := hScale3_sound (-1) 8 (hMul3 sosQ sosK) hQKm.1
    have h_a1 := hAdd3_sound 8 _ _ hD4s.1 hK8s.1
    have h_a2 := hAdd3_sound 8 _ _ hD3s.1 h_a1.1
    have h_a3 := hAdd3_sound 8 _ _ hD2s.1 h_a2.1
    have h_a4 := hAdd3_sound 8 _ _ h_a3.1 hQKs.1
    have hlhs_ev : hEval3D 8 sosBuildLHS k =
        (68719476736 : ℝ) * (24 * rkummerDelta2R45 k ^ 2 + 6 * rkummerDelta3R45 k ^ 2 +
          6 * rkummerDelta4R45 k ^ 2 - (k 0 ^ 8 + k 1 ^ 8 + k 2 ^ 8 + k 3 ^ 8)) := by
      dsimp only [sosBuildLHS]
      rw [h_a4.2, h_a3.2, h_a2.2, h_a1.2, hD2s.2, hD2m.2, hD3s.2, hD3m.2, hD4s.2, hD4m.2,
        hK8s.2, hQKs.2, hQKm.2, hbr_D2, hbr_D3, hbr_D4, hbr_K8, hbr_K, hk, mul_zero]
      dsimp only [sosM]
      push_cast
      ring
    have heq_lr : hEval3D 8 sosBuildLHS k =
        hEval3D 8 (hAdd3 sosW1 (hAdd3 sosW2 (hAdd3 sosW3 (hAdd3 sosW4 sosW5)))) k :=
      congrArg (fun p => hEval3D 8 p k) h_lhs
    rw [hlhs_ev] at heq_lr
    rw [← heq_lr] at hrhs_nn
    have hdiff_nn : 0 ≤ 24 * rkummerDelta2R45 k ^ 2 + 6 * rkummerDelta3R45 k ^ 2 +
        6 * rkummerDelta4R45 k ^ 2 - (k 0 ^ 8 + k 1 ^ 8 + k 2 ^ 8 + k 3 ^ 8) :=
      nonneg_of_mul_nonneg_right hrhs_nn (by norm_num)
    linarith only [hdiff_nn]
  set A : ℝ := max (max |k 0| |k 1|) (max |k 2| |k 3|)
  set B : ℝ := max (max |rkummerDelta1R45 k| |rkummerDelta2R45 k|)
    (max |rkummerDelta3R45 k| |rkummerDelta4R45 k|)
  have hpow8 : ∀ x : ℝ, (|x| ^ 4) ^ 2 = x ^ 8 := fun x => by
    calc (|x| ^ 4) ^ 2 = (|x| ^ 2) ^ 4 := by ring
      _ = (x ^ 2) ^ 4 := by rw [sq_abs]
      _ = x ^ 8 := by ring
  have hA_cases : A = |k 0| ∨ A = |k 1| ∨ A = |k 2| ∨ A = |k 3| := by
    dsimp only [A]
    rcases le_total (max |k 0| |k 1|) (max |k 2| |k 3|) with h | h
    · rw [max_eq_right h]
      rcases le_total |k 2| |k 3| with h23 | h23
      · right; right; right; exact max_eq_right h23
      · right; right; left; exact max_eq_left h23
    · rw [max_eq_left h]
      rcases le_total |k 0| |k 1| with h01 | h01
      · right; left; exact max_eq_right h01
      · left; exact max_eq_left h01
  have hk0_nn : 0 ≤ k 0 ^ 8 := by positivity
  have hk1_nn : 0 ≤ k 1 ^ 8 := by positivity
  have hk2_nn : 0 ≤ k 2 ^ 8 := by positivity
  have hk3_nn : 0 ≤ k 3 ^ 8 := by positivity
  have hA8 : (A ^ 4) ^ 2 ≤ k 0 ^ 8 + k 1 ^ 8 + k 2 ^ 8 + k 3 ^ 8 := by
    rcases hA_cases with h | h | h | h <;> rw [h, hpow8] <;>
      linarith only [hk0_nn, hk1_nn, hk2_nn, hk3_nn]
  have h2le : |rkummerDelta2R45 k| ≤ B := (le_max_right _ _).trans (le_max_left _ _)
  have h3le : |rkummerDelta3R45 k| ≤ B := (le_max_left _ _).trans (le_max_right _ _)
  have h4le : |rkummerDelta4R45 k| ≤ B := (le_max_right _ _).trans (le_max_right _ _)
  have h2sq : rkummerDelta2R45 k ^ 2 ≤ B ^ 2 := by
    rw [← sq_abs (rkummerDelta2R45 k)]
    exact pow_le_pow_left₀ (abs_nonneg _) h2le 2
  have h3sq : rkummerDelta3R45 k ^ 2 ≤ B ^ 2 := by
    rw [← sq_abs (rkummerDelta3R45 k)]
    exact pow_le_pow_left₀ (abs_nonneg _) h3le 2
  have h4sq : rkummerDelta4R45 k ^ 2 ≤ B ^ 2 := by
    rw [← sq_abs (rkummerDelta4R45 k)]
    exact pow_le_pow_left₀ (abs_nonneg _) h4le 2
  have hB2 : 24 * rkummerDelta2R45 k ^ 2 + 6 * rkummerDelta3R45 k ^ 2 +
      6 * rkummerDelta4R45 k ^ 2 ≤ (6 * B) ^ 2 := by
    linarith only [h2sq, h3sq, h4sq]
  have hB_nn : 0 ≤ B := le_trans (abs_nonneg _) h4le
  have h_le : A ^ 4 ≤ 6 * B :=
    le_of_sq_le_sq (by linarith only [hA8, hsos_ineq, hB2]) (by linarith only [hB_nn])
  linarith only [h_le]

end SingmastersConjecture
