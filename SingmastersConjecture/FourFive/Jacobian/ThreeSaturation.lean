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
public import SingmastersConjecture.FourFive.Jacobian.LocDefs
public import SingmastersConjecture.FourFive.Jacobian.ThreeSaturation.LocHelpers
public import SingmastersConjecture.FourFive.Jacobian.ThreeSaturation.MumfordQSat
public import SingmastersConjecture.FourFive.Jacobian.ThreeSaturation.ReductionHomModQ
public import SingmastersConjecture.FourFive.Jacobian.ThreeSaturation.CardCount
public import SingmastersConjecture.FourFive.Jacobian.ThreeSaturation.CertVerify

@[expose] public section

namespace SingmastersConjecture

set_option maxHeartbeats 1500000 in
-- Assembling the 4-prime mod-3 saturation linear system requires extra heartbeats.
theorem j45_three_saturation (h_mumQ : J45MumfordRep ℚ)
    (h_mumF : ∀ (q : ℕ) [Fact q.Prime] [Fact ((5 : ZMod q) ≠ 0)],
      q ∈ ({3, 13, 17, 23} : Finset ℕ) → J45MumfordRep (ZMod q)) :
    ∀ m : Fin 4 → ℤ, (∃ E : J45 ℚ, j45LinComb m = (3 : ℤ) • E) →
      ∀ i : Fin 4, (3 : ℤ) ∣ m i := by
  have h_class_uniq : ∀ (q : ℕ) [Fact q.Prime] [Fact ((5 : ZMod q) ≠ 0)]
      (D₁ D₂ : J45 (ZMod q)) (I : Ideal (CoordRing45 (ZMod q))),
      j45ClassOfIdeal D₁ I → j45ClassOfIdeal D₂ I → D₁ = D₂ := by
    rintro q _ _ D₁ D₂ I ⟨U₁, hU₁, rfl⟩ ⟨U₂, hU₂, rfl⟩
    rw [show U₁ = U₂ from Units.ext (hU₁.trans hU₂.symm)]
  have h_basis_mum : ∀ (q : ℕ) [Fact q.Prime] [Fact ((5 : ZMod q) ≠ 0)] (u : ZMod q),
      u ∈ ({(-2 : ZMod q), -1, 0, 1} : Finset (ZMod q)) →
      (Polynomial.X - Polynomial.C u).Monic ∧
      Polynomial.X - Polynomial.C u ∣ curvePoly45 (ZMod q) - (Polynomial.C (5 : ZMod q)) ^ 2 := by
    intro q _ _ u hu
    refine ⟨Polynomial.monic_X_sub_C u, ?_⟩
    rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def, Polynomial.eval_sub,
      Polynomial.eval_pow, Polynomial.eval_C]
    simp only [curvePoly45, polyF45, Polynomial.eval_mul, Polynomial.eval_add,
      Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_ofNat]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl | rfl <;> ring
  have h_deg2_red : ∀ (q : ℕ) [Fact q.Prime] (a0 a1 : ℕ) (b : List ℕ), b.length ≤ 2 →
      (pToPoly q [a0, a1, 1]).natDegree = 2 ∧
      (pToPoly q b).degree < (pToPoly q [a0, a1, 1]).degree := by
    intro q _ a0 a1 b hblen
    have ha : pToPoly q [a0, a1, 1] =
        Polynomial.X ^ 2 +
          (Polynomial.C (a1 : ZMod q) * Polynomial.X + Polynomial.C (a0 : ZMod q)) := by
      simp only [pToPoly, List.foldr_cons, List.foldr_nil, Nat.cast_one, map_one, mul_zero,
        add_zero]; ring
    have hlow : (Polynomial.C (a1 : ZMod q) * Polynomial.X + Polynomial.C (a0 : ZMod q)).natDegree <
        2 := by compute_degree!
    have hnd : (pToPoly q [a0, a1, 1]).natDegree = 2 := by
      rw [ha, Polynomial.natDegree_add_eq_left_of_natDegree_lt (by simpa using hlow),
        Polynomial.natDegree_X_pow]
    have hne : pToPoly q [a0, a1, 1] ≠ 0 := fun h0 => by
      rw [h0, Polynomial.natDegree_zero] at hnd; omega
    have hdeg : (pToPoly q [a0, a1, 1]).degree = (2 : ℕ) := by
      rw [Polynomial.degree_eq_natDegree hne, hnd]
    refine ⟨hnd, ?_⟩
    rw [hdeg, Polynomial.degree_lt_iff_coeff_zero]
    intro n hn
    rcases b with _ | ⟨b0, _ | ⟨b1, _ | _⟩⟩
    · simp [pToPoly]
    · simp only [pToPoly, List.foldr_cons, List.foldr_nil, mul_zero, add_zero]
      rcases n with _ | _ | n <;> [omega; omega; simp]
    · simp only [pToPoly, List.foldr_cons, List.foldr_nil, mul_zero, add_zero]
      rcases n with _ | _ | n <;> [omega; omega; simp [Polynomial.coeff_X]]
    · simp at hblen
  intro m ⟨E, hE⟩
  have h_prime_congr : ∀ (q : ℕ) [Fact q.Prime] [Fact ((5 : ZMod q) ≠ 0)]
      (h2 : (2 : ZMod q) ≠ 0) (h29 : (29261 : ZMod q) ≠ 0)
      (hq_mem : q ∈ ({3, 13, 17, 23} : Finset ℕ))
      (N_q m_q : ℕ) (hNm : m_q * 3 = N_q) (hcard : j45CardCountNat q = N_q)
      (a0 a1 : ℕ) (gb : List ℕ) (hgb : gb.length ≤ 2) (g2_q : List ℕ × List ℕ)
      (row : Fin 4 → ℕ) (j₀ : Fin 4) (hrow_lt : ∀ i : Fin 4, row i ≤ 2) (hrow_j₀ : row j₀ = 1)
      (c2 c3 : J45StepCert)
      (h2g : pCheckStep q ([a0, a1, 1], gb) ([a0, a1, 1], gb) g2_q c2 = true)
      (h3g : pCheckStep q g2_q ([a0, a1, 1], gb) ([1], []) c3 = true)
      (chains : Fin 4 → List (Bool × (List ℕ × List ℕ) × J45StepCert))
      (hch : ∀ i : Fin 4, pCheckChain q (pBasisNat q i) (chains i) =
        (true, m_q, pTargetNat ([a0, a1, 1], gb) g2_q (row i))),
      ∑ i : Fin 4, (row i : ZMod 3) * (m i : ZMod 3) = 0 := by
    intro q _ _ h2 h29 hq_mem N_q m_q hNm hcard a0 a1 gb hgb g2_q row j₀ hrow_lt hrow_j₀
      c2 c3 h2g h3g chains hch
    have hqp : q.Prime := Fact.out
    have : NeZero q := ⟨hqp.ne_zero⟩
    let g_q : List ℕ × List ℕ := ([a0, a1, 1], gb)
    have hsf : Squarefree (polyF45 (ZMod q)) := polyF45_squarefree_of_29261 h29
    have h_mum : J45MumfordRep (ZMod q) := h_mumF q hq_mem
    obtain ⟨red, hP1, hP2, hP3, hP4⟩ := j45_reduction_hom_mod_q h_mumQ q
      (fun a b hab => j45_mumford_q_saturation h_mumQ q h2 hsf a b hab)
    obtain ⟨instFin, hFinCard⟩ := j45_card_eq_nat q h2 h_mum
    let : Fintype (J45 (ZMod q)) := instFin
    have hCardEq : Fintype.card (J45 (ZMod q)) = N_q := hFinCard.trans hcard
    let Pbar : Fin 4 → J45 (ZMod q) := ![red P1_45, red P2_45, red P3_45, red P4_45]
    have hsub1 : ((q - 1 % q : ℕ) : ZMod q) = -(1 : ZMod q) := by
      rw [Nat.cast_sub (le_of_lt (Nat.mod_lt 1 (NeZero.pos q))), ZMod.natCast_self,
        ZMod.natCast_mod, zero_sub, Nat.cast_one]
    have hpt : ∀ (a : ℕ) (u : ZMod q) (P : J45 (ZMod q)),
        (a : ZMod q) = -u → u ∈ ({(-2 : ZMod q), -1, 0, 1} : Finset (ZMod q)) →
        j45ClassOfIdeal P (j45MumfordIdeal (Polynomial.X - Polynomial.C u) (Polynomial.C 5)) →
        ((pToPoly q [a, 1]).Monic ∧
          pToPoly q [a, 1] ∣ curvePoly45 (ZMod q) - pToPoly q [5 % q] ^ 2) ∧
        j45ClassOfIdeal P (j45MumfordIdeal (pToPoly q [a, 1]) (pToPoly q [5 % q])) := by
      intro a u P ha hu hP
      have h1 : pToPoly q [a, 1] = Polynomial.X - Polynomial.C u := by
        simp only [pToPoly, List.foldr_cons, List.foldr_nil, Nat.cast_one, map_one, mul_zero,
          add_zero, mul_one, ha, map_neg]; ring
      have h2' : pToPoly q [5 % q] = Polynomial.C (5 : ZMod q) := by
        simp only [pToPoly, List.foldr_cons, List.foldr_nil, mul_zero, add_zero, ZMod.natCast_mod,
          Nat.cast_ofNat]
      rw [h1, h2']; exact ⟨h_basis_mum q u hu, hP⟩
    have hPbar_rep : ∀ i : Fin 4,
        ((pToPoly q (pBasisNat q i).1).Monic ∧
          pToPoly q (pBasisNat q i).1 ∣ curvePoly45 (ZMod q) - pToPoly q (pBasisNat q i).2 ^ 2) ∧
        j45ClassOfIdeal (Pbar i)
          (j45MumfordIdeal (pToPoly q (pBasisNat q i).1) (pToPoly q (pBasisNat q i).2)) := by
      intro i; fin_cases i
      · exact hpt (2 % q) (-2) (red P1_45) (by simp [ZMod.natCast_mod]) (by simp) hP1
      · exact hpt (1 % q) (-1) (red P2_45) (by simp [ZMod.natCast_mod]) (by simp) hP2
      · exact hpt 0 0 (red P3_45) (by simp) (by simp) hP3
      · exact hpt ((q - 1 % q) % q) 1 (red P4_45)
          (by rw [ZMod.natCast_mod, hsub1]) (by simp) hP4
    have hmul_rep : ∀ i : Fin 4,
        ((pToPoly q (pTargetNat g_q g2_q (row i)).1).Monic ∧
          pToPoly q (pTargetNat g_q g2_q (row i)).1 ∣
            curvePoly45 (ZMod q) - pToPoly q (pTargetNat g_q g2_q (row i)).2 ^ 2) ∧
        j45ClassOfIdeal (m_q • Pbar i)
          (j45MumfordIdeal (pToPoly q (pTargetNat g_q g2_q (row i)).1)
            (pToPoly q (pTargetNat g_q g2_q (row i)).2)) := fun i =>
      j45_checkChain_sound q h_mum (pBasisNat q i) (Pbar i) (hPbar_rep i).1 (hPbar_rep i).2
        (chains i) m_q _ (hch i)
    set G : J45 (ZMod q) := m_q • Pbar j₀
    have hG_rep : ((pToPoly q g_q.1).Monic ∧
        pToPoly q g_q.1 ∣ curvePoly45 (ZMod q) - pToPoly q g_q.2 ^ 2) ∧
        j45ClassOfIdeal G (j45MumfordIdeal (pToPoly q g_q.1) (pToPoly q g_q.2)) := by
      have h0 := hmul_rep j₀; rw [hrow_j₀] at h0; simpa [pTargetNat] using h0
    have h2G_rep := j45_checkStep_sound q h_mum hG_rep.1 hG_rep.1 hG_rep.2 hG_rep.2 h2g
    rw [← two_nsmul] at h2G_rep
    have h10a : pToPoly q [1] = 1 := by simp [pToPoly]
    have h10b : pToPoly q [] = 0 := rfl
    have hPbar_eq : ∀ i : Fin 4, m_q • Pbar i = (row i) • G := by
      intro i; have hi := hmul_rep i; have hle := hrow_lt i
      have hcases : row i = 0 ∨ row i = 1 ∨ row i = 2 := by omega
      rcases hcases with h0 | h1 | h2'
      · rw [h0] at hi ⊢; simp only [pTargetNat, ↓reduceIte, h10a, h10b, zero_nsmul] at hi ⊢
        exact h_class_uniq q _ 0 _ hi.2 (j45_zero_class (ZMod q)).2
      · rw [h1] at hi ⊢; simp only [pTargetNat, one_ne_zero, ↓reduceIte, one_nsmul] at hi ⊢
        exact h_class_uniq q _ G _ hi.2 hG_rep.2
      · rw [h2'] at hi ⊢
        simp only [pTargetNat, OfNat.ofNat_ne_zero, (by decide : (2 : ℕ) ≠ 1), ↓reduceIte] at hi ⊢
        exact h_class_uniq q _ ((2 : ℕ) • G) _ hi.2 h2G_rep.2
    have h3G : (3 : ℕ) • G = 0 := by
      have h3 := (j45_checkStep_sound q h_mum h2G_rep.1 hG_rep.1 h2G_rep.2 hG_rep.2 h3g).2
      rw [show (2 : ℕ) • G + G = (3 : ℕ) • G by rw [show (3 : ℕ) = 2 + 1 from rfl, add_nsmul,
        one_nsmul], h10a, h10b] at h3
      exact h_class_uniq q _ 0 _ h3 (j45_zero_class (ZMod q)).2
    have hG_ne : G ≠ 0 := fun hG0 => by
      have hdeg2 := h_deg2_red q a0 a1 gb hgb
      have hredG : IsReducedMumford45 (pToPoly q g_q.1) (pToPoly q g_q.2) :=
        ⟨hG_rep.1.1, hdeg2.1.le, hdeg2.2, hG_rep.1.2⟩
      have hG0_rep : j45ClassOfIdeal 0 (j45MumfordIdeal (pToPoly q g_q.1) (pToPoly q g_q.2)) :=
        hG0 ▸ hG_rep.2
      have heq : (pToPoly q g_q.1, pToPoly q g_q.2) = (1, 0) :=
        (h_mum.2.2.2 0).unique ⟨hredG, hG0_rep⟩ (j45_zero_class (ZMod q))
      have hnd := congrArg (fun p : Polynomial (ZMod q) × Polynomial (ZMod q) => p.1.natDegree) heq
      dsimp only at hnd; rw [hdeg2.1, Polynomial.natDegree_one] at hnd; omega
    set S : ℤ := ∑ i : Fin 4, m i * (row i : ℤ)
    have hsum0 : S • G = 0 := by
      have hredE := congrArg (fun x : J45 ℚ => m_q • red x) hE
      have hrhs : m_q • red ((3 : ℤ) • E) = 0 := by
        rw [map_zsmul, show (3 : ℤ) = ((3 : ℕ) : ℤ) from rfl, natCast_zsmul, ← mul_nsmul,
          mul_comm 3 m_q, hNm, ← hCardEq]
        exact card_nsmul_eq_zero
      have hlhs : m_q • red (j45LinComb m) = S • G := by
        have hlin : red (j45LinComb m) = ∑ i : Fin 4, m i • Pbar i := by
          simp only [j45LinComb, map_add, map_zsmul, Fin.sum_univ_four, Pbar,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        rw [hlin, Finset.smul_sum, Finset.sum_smul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [smul_comm, hPbar_eq i, ← natCast_zsmul, mul_zsmul]
      rw [hlhs, hrhs] at hredE; exact hredE
    have h3Gz : (3 : ℤ) • G = 0 := (natCast_zsmul G 3).trans h3G
    have hrem0 : (S % 3) • G = 0 := by
      have h : ((3 * (S / 3)) : ℤ) • G + (S % 3) • G = 0 := by
        rw [← add_zsmul, Int.mul_ediv_add_emod]; exact hsum0
      rwa [mul_comm, mul_zsmul, h3Gz, smul_zero, zero_add] at h
    have hSmod : S % 3 = 0 := by
      have hlt : 0 ≤ S % 3 ∧ S % 3 < 3 :=
        ⟨Int.emod_nonneg S (by norm_num), Int.emod_lt_of_pos S (by norm_num)⟩
      by_contra hne
      rcases (by omega : S % 3 = 1 ∨ S % 3 = 2) with h1 | h2'
      · exact hG_ne (by simpa [h1] using hrem0)
      · rw [h2'] at hrem0
        exact hG_ne (by
          calc G = ((3 : ℤ) - 2) • G := by norm_num
            _ = (3 : ℤ) • G + -((2 : ℤ) • G) := sub_zsmul G 3 2
            _ = 0 := by rw [h3Gz, hrem0, neg_zero, add_zero])
    simpa [S, mul_comm] using
      (ZMod.intCast_zmod_eq_zero_iff_dvd S 3).mpr (Int.dvd_of_emod_eq_zero hSmod)
  have heq3 : ∑ i : Fin 4, ((![1, 1, 2, 1] : Fin 4 → ℕ) i : ZMod 3) * (m i : ZMod 3) = 0 := by
    have hnz : (5 : ZMod 3) ≠ 0 ∧ (2 : ZMod 3) ≠ 0 ∧ (29261 : ZMod 3) ≠ 0 := by decide
    have : Fact (Nat.Prime 3) := ⟨by decide⟩; have : Fact ((5 : ZMod 3) ≠ 0) := ⟨hnz.1⟩
    exact h_prime_congr 3 hnz.2.1 hnz.2.2 (by decide) 27 9 (by norm_num) j45_card_3
      0 2 [2] (by decide) ([0, 2, 1], [1]) ![1, 1, 2, 1] 0 (fun i => by fin_cases i <;> decide)
      rfl _ _ j45_cert_3.1 j45_cert_3.2.1 j45Chains3 j45_cert_3.2.2
  have heq13 : ∑ i : Fin 4, ((![1, 2, 2, 2] : Fin 4 → ℕ) i : ZMod 3) * (m i : ZMod 3) = 0 := by
    have hnz : (5 : ZMod 13) ≠ 0 ∧ (2 : ZMod 13) ≠ 0 ∧ (29261 : ZMod 13) ≠ 0 := by decide
    have : Fact (Nat.Prime 13) := ⟨by decide⟩; have : Fact ((5 : ZMod 13) ≠ 0) := ⟨hnz.1⟩
    exact h_prime_congr 13 hnz.2.1 hnz.2.2 (by decide) 276 92 (by norm_num) j45_card_13
      2 10 [8] (by decide) ([2, 10, 1], [5]) ![1, 2, 2, 2] 0 (fun i => by fin_cases i <;> decide)
      rfl _ _ j45_cert_13.1 j45_cert_13.2.1 j45Chains13 j45_cert_13.2.2
  have heq17 : ∑ i : Fin 4, ((![0, 1, 2, 2] : Fin 4 → ℕ) i : ZMod 3) * (m i : ZMod 3) = 0 := by
    have hnz : (5 : ZMod 17) ≠ 0 ∧ (2 : ZMod 17) ≠ 0 ∧ (29261 : ZMod 17) ≠ 0 := by decide
    have : Fact (Nat.Prime 17) := ⟨by decide⟩; have : Fact ((5 : ZMod 17) ≠ 0) := ⟨hnz.1⟩
    exact h_prime_congr 17 hnz.2.1 hnz.2.2 (by decide) 342 114 (by norm_num) j45_card_17
      13 14 [10, 15] (by decide) ([13, 14, 1], [7, 2]) ![0, 1, 2, 2] 1
      (fun i => by fin_cases i <;> decide) rfl _ _ j45_cert_17.1 j45_cert_17.2.1
      j45Chains17 j45_cert_17.2.2
  have heq23 : ∑ i : Fin 4, ((![1, 1, 0, 2] : Fin 4 → ℕ) i : ZMod 3) * (m i : ZMod 3) = 0 := by
    have hnz : (5 : ZMod 23) ≠ 0 ∧ (2 : ZMod 23) ≠ 0 ∧ (29261 : ZMod 23) ≠ 0 := by decide
    have : Fact (Nat.Prime 23) := ⟨by decide⟩; have : Fact ((5 : ZMod 23) ≠ 0) := ⟨hnz.1⟩
    exact h_prime_congr 23 hnz.2.1 hnz.2.2 (by decide) 720 240 (by norm_num) j45_card_23
      0 0 [18, 21] (by decide) ([0, 0, 1], [5, 2]) ![1, 1, 0, 2] 0
      (fun i => by fin_cases i <;> decide) rfl _ _ j45_cert_23.1 j45_cert_23.2.1
      j45Chains23 j45_cert_23.2.2
  have hinv3 : ∀ v : Fin 4 → ZMod 3,
      v 0 + v 1 + 2 * v 2 + v 3 = 0 → v 0 + 2 * v 1 + 2 * v 2 + 2 * v 3 = 0 →
      v 1 + 2 * v 2 + 2 * v 3 = 0 → v 0 + v 1 + 2 * v 3 = 0 → ∀ i : Fin 4, v i = 0 := by
    intro v e1 e2 e3 e4 i
    have h3 : (3 : ZMod 3) = 0 := rfl
    have hv3 : v 3 = 0 := by linear_combination 2 * e4 - 2 * e2 + 2 * e3 - v 3 * h3
    have hv2 : v 2 = 0 := by linear_combination 2 * e1 - 2 * e2 + 2 * e3 - 2 * hv3 - v 2 * h3
    have hv1 : v 1 = 0 := by linear_combination e3 - 2 * hv2 - 2 * hv3
    have hv0 : v 0 = 0 := by linear_combination e2 - e3 - hv1
    fin_cases i <;> assumption
  intro i
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd (m i) 3).mp
    (hinv3 (fun j => (m j : ZMod 3))
      (by simpa [Fin.sum_univ_four] using heq3) (by simpa [Fin.sum_univ_four] using heq13)
      (by simpa [Fin.sum_univ_four] using heq17) (by simpa [Fin.sum_univ_four] using heq23) i)

end SingmastersConjecture
