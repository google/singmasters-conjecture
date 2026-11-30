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
public import SingmastersConjecture.FourFive.Jacobian.ThreeSaturation.MumfordQSat
public import SingmastersConjecture.FourFive.Jacobian.ThreeSaturation.ReductionHomModQ
public import SingmastersConjecture.FourFive.Jacobian.ThreeSaturation.CardEqDiscSum
public import SingmastersConjecture.FourFive.Jacobian.ThreeSaturation.CantorSoundness
public import SingmastersConjecture.FourFive.Jacobian.ThreeSaturation.FourPrimeCerts

@[expose] public section

namespace SingmastersConjecture

set_option maxHeartbeats 2000000 in
-- Ported proof from LEMMA proof graph.
theorem j45_three_saturation (h_mumQ : J45MumfordRep ℚ)
    (h_mumF : ∀ (q : ℕ) [Fact q.Prime] [Fact ((5 : ZMod q) ≠ 0)],
      q ∈ ({3, 13, 17, 23} : Finset ℕ) → J45MumfordRep (ZMod q)) :
    ∀ m : Fin 4 → ℤ, (∃ E : J45 ℚ, j45LinComb m = (3 : ℤ) • E) →
      ∀ i : Fin 4, (3 : ℤ) ∣ m i := by
  have h_sf_of_29261 : ∀ (k : Type) [Field k], (29261 : k) ≠ 0 → Squarefree (polyF45 k) := by
    intro k _ h29
    let U : Polynomial k :=
      3650 * Polynomial.X ^ 3 + 2500 * Polynomial.X ^ 2 - 4400 * Polynomial.X + 5625
    let V : Polynomial k :=
      (-730) * Polynomial.X ^ 4 - 500 * Polynomial.X ^ 3 + 2340 * Polynomial.X ^ 2 -
        125 * Polynomial.X + 284
    have hderiv : (polyF45 k).derivative =
        5 * Polynomial.X ^ 4 - 15 * Polynomial.X ^ 2 + 4 := by
      simp [polyF45, map_ofNat]; ring
    have hbez : U * polyF45 k + V * (polyF45 k).derivative = Polynomial.C (29261 : k) := by
      rw [hderiv]; simp only [U, V, polyF45, map_ofNat]; ring
    intro g hg
    rcases hg with ⟨r, hr⟩
    have hgd1 : g ∣ polyF45 k := ⟨g * r, by rw [hr]; ring⟩
    have hgd2 : g ∣ (polyF45 k).derivative := by
      have hd := congrArg Polynomial.derivative hr
      rw [Polynomial.derivative_mul, Polynomial.derivative_mul] at hd
      refine ⟨g.derivative * r + g.derivative * r + g * r.derivative, ?_⟩
      rw [hd]; ring
    have hgd3 : g ∣ Polynomial.C (29261 : k) := by
      rw [← hbez]
      exact dvd_add (dvd_mul_of_dvd_right hgd1 U) (dvd_mul_of_dvd_right hgd2 V)
    have hgd4 : g ∣ 1 := by
      rcases hgd3 with ⟨w, hw⟩
      refine ⟨w * Polynomial.C (29261 : k)⁻¹, ?_⟩
      have hc : Polynomial.C (29261 : k) * Polynomial.C (29261 : k)⁻¹ = 1 := by
        rw [← map_mul, mul_inv_cancel₀ h29, map_one]
      calc (1 : Polynomial k) = Polynomial.C (29261 : k) * Polynomial.C (29261 : k)⁻¹ := hc.symm
        _ = g * w * Polynomial.C (29261 : k)⁻¹ := by rw [hw]
        _ = g * (w * Polynomial.C (29261 : k)⁻¹) := by ring
    exact isUnit_of_dvd_one hgd4
  rcases j45_four_prime_finite_certificates with
    ⟨⟨hns3, hcard3⟩, ⟨hns13, hcard13⟩, ⟨hns17, hcard17⟩, ⟨hns23, hcard23⟩,
     ⟨h2g3, h3g3, hch3⟩, ⟨h2g13, h3g13, hch13⟩, ⟨h2g17, h3g17, hch17⟩, ⟨h2g23, h3g23, hch23⟩,
     hinv3⟩
  have hp3 : Nat.Prime 3 := by decide
  have hp13 : Nat.Prime 13 := by decide
  have hp17 : Nat.Prime 17 := by decide
  have hp23 : Nat.Prime 23 := by decide
  have h5_3 : (5 : ZMod 3) ≠ 0 := by decide
  have h5_13 : (5 : ZMod 13) ≠ 0 := by decide
  have h5_17 : (5 : ZMod 17) ≠ 0 := by decide
  have h5_23 : (5 : ZMod 23) ≠ 0 := by decide
  have h2_3 : (2 : ZMod 3) ≠ 0 := by decide
  have h2_13 : (2 : ZMod 13) ≠ 0 := by decide
  have h2_17 : (2 : ZMod 17) ≠ 0 := by decide
  have h2_23 : (2 : ZMod 23) ≠ 0 := by decide
  have h29_3 : (29261 : ZMod 3) ≠ 0 := by decide
  have h29_13 : (29261 : ZMod 13) ≠ 0 := by decide
  have h29_17 : (29261 : ZMod 17) ≠ 0 := by decide
  have h29_23 : (29261 : ZMod 23) ≠ 0 := by decide
  have hmem3 : (3 : ℕ) ∈ ({3, 13, 17, 23} : Finset ℕ) := by decide
  have hmem13 : (13 : ℕ) ∈ ({3, 13, 17, 23} : Finset ℕ) := by decide
  have hmem17 : (17 : ℕ) ∈ ({3, 13, 17, 23} : Finset ℕ) := by decide
  have hmem23 : (23 : ℕ) ∈ ({3, 13, 17, 23} : Finset ℕ) := by decide
  have h_chain_false : ∀ (q : ℕ) (base : List (ZMod q) × List (ZMod q))
      (steps : List (Bool × (List (ZMod q) × List (ZMod q))))
      (k : ℕ) (p : List (ZMod q) × List (ZMod q)),
      (steps.foldl (lPoly45CantorChainStep q base) (false, k, p)).1 = false := by
    intro q base steps
    induction steps with
    | nil => intro k p; rfl
    | cons s rest ih =>
      intro k p
      rw [List.foldl_cons]
      dsimp only [lPoly45CantorChainStep]
      cases s.1 <;> simpa using ih _ _
  have h_chain_sound : ∀ (q : ℕ) [Fact q.Prime] [Fact ((5 : ZMod q) ≠ 0)]
      (h_mum : J45MumfordRep (ZMod q))
      (base : List (ZMod q) × List (ZMod q)) (D : J45 (ZMod q))
      (hbase_red : IsReducedMumford45 (lPoly45ToPoly base.1) (lPoly45ToPoly base.2))
      (hbase_cls : j45ClassOfIdeal D (j45MumfordIdeal (lPoly45ToPoly base.1) (lPoly45ToPoly
        base.2)))
      (steps : List (Bool × (List (ZMod q) × List (ZMod q))))
      (k_out : ℕ) (p_out : List (ZMod q) × List (ZMod q)),
      lPoly45CantorChainValid q base steps = (true, k_out, p_out) →
      IsReducedMumford45 (lPoly45ToPoly p_out.1) (lPoly45ToPoly p_out.2) ∧
      j45ClassOfIdeal (k_out • D) (j45MumfordIdeal (lPoly45ToPoly p_out.1) (lPoly45ToPoly p_out.2))
        := by
    intro q _ _ h_mum base D hbase_red hbase_cls steps k_out p_out hval
    have hadd := j45_cantor_soundness_mod_q q h_mum
    have hgen : ∀ (steps : List (Bool × (List (ZMod q) × List (ZMod q))))
        (k : ℕ) (p : List (ZMod q) × List (ZMod q)),
        IsReducedMumford45 (lPoly45ToPoly p.1) (lPoly45ToPoly p.2) →
        j45ClassOfIdeal (k • D) (j45MumfordIdeal (lPoly45ToPoly p.1) (lPoly45ToPoly p.2)) →
        steps.foldl (lPoly45CantorChainStep q base) (true, k, p) = (true, k_out, p_out) →
        IsReducedMumford45 (lPoly45ToPoly p_out.1) (lPoly45ToPoly p_out.2) ∧
        j45ClassOfIdeal (k_out • D) (j45MumfordIdeal (lPoly45ToPoly p_out.1) (lPoly45ToPoly
          p_out.2)) := by
      intro steps
      induction steps with
      | nil =>
        intro k p hpr hpcl hEq
        simp only [List.foldl_nil, Prod.mk.injEq] at hEq
        rcases hEq with ⟨_, rfl, rfl⟩
        exact ⟨hpr, hpcl⟩
      | cons s rest ih =>
        intro k p hpr hpcl hEq
        rw [List.foldl_cons] at hEq
        rcases s with ⟨b, nxt⟩
        cases b
        · simp only [lPoly45CantorChainStep, Bool.true_and, Bool.false_eq_true, ite_false] at hEq
          by_cases hdec : lPoly45CantorAdd q p p = nxt
          · simp only [hdec, decide_true] at hEq
            have hn := hadd p p (k • D) (k • D) hpr hpr hpcl hpcl
            rw [hdec, show k • D + k • D = (2 * k) • D by rw [two_mul, add_nsmul]] at hn
            exact ih (2 * k) nxt hn.1 hn.2 hEq
          · simp only [hdec, decide_false] at hEq
            have hf := congrArg Prod.fst hEq
            rw [h_chain_false] at hf
            exact False.elim (Bool.false_ne_true hf)
        · simp only [lPoly45CantorChainStep, Bool.true_and, ite_true] at hEq
          by_cases hdec : lPoly45CantorAdd q p base = nxt
          · simp only [hdec, decide_true] at hEq
            have hn := hadd p base (k • D) D hpr hbase_red hpcl hbase_cls
            rw [hdec, show k • D + D = (k + 1) • D by rw [add_nsmul, one_nsmul]] at hn
            exact ih (k + 1) nxt hn.1 hn.2 hEq
          · simp only [hdec, decide_false] at hEq
            have hf := congrArg Prod.fst hEq
            rw [h_chain_false] at hf
            exact False.elim (Bool.false_ne_true hf)
    exact hgen steps 1 base hbase_red (by rw [one_nsmul]; exact hbase_cls) hval
  have h_units_ext : ∀ {M : Type} {inst : Monoid M} (u₁ u₂ : @Units M inst),
      @Units.val M inst u₁ = @Units.val M inst u₂ → u₁ = u₂ :=
    fun {_ _} u₁ u₂ h => @Units.ext _ _ u₁ u₂ h
  have h_class_uniq : ∀ (q : ℕ) [Fact q.Prime] [Fact ((5 : ZMod q) ≠ 0)]
      (D₁ D₂ : J45 (ZMod q)) (I : Ideal (CoordRing45 (ZMod q))),
      j45ClassOfIdeal D₁ I → j45ClassOfIdeal D₂ I → D₁ = D₂ := by
    intro q _ _ D₁ D₂ I ⟨U₁, hU₁, hD₁⟩ ⟨U₂, hU₂, hD₂⟩
    have hU : U₁ = U₂ := h_units_ext U₁ U₂ (hU₁.trans hU₂.symm)
    rw [hD₁, hD₂, hU]
  have h_zero_class : ∀ (q : ℕ) [Fact q.Prime] [Fact ((5 : ZMod q) ≠ 0)],
      IsReducedMumford45 (1 : Polynomial (ZMod q)) 0 ∧
      j45ClassOfIdeal (0 : J45 (ZMod q)) (j45MumfordIdeal (1 : Polynomial (ZMod q)) 0) := by
    intro q _ _
    constructor
    · refine ⟨Polynomial.monic_one, by simp, by simp, one_dvd _⟩
    · refine ⟨1, ?_, by simp⟩
      have htop : j45MumfordIdeal (1 : Polynomial (ZMod q)) 0 = ⊤ := by
        rw [Ideal.eq_top_iff_one]
        exact Ideal.subset_span (Set.mem_insert _ _)
      rw [htop, FractionalIdeal.coeIdeal_top]
      rfl
  have h_basis_red : ∀ (q : ℕ) [Fact q.Prime] [Fact ((5 : ZMod q) ≠ 0)] (u : ZMod q),
      u ∈ ({(-2 : ZMod q), -1, 0, 1} : Finset (ZMod q)) →
      IsReducedMumford45 (Polynomial.X - Polynomial.C u) (Polynomial.C (5 : ZMod q)) := by
    intro q _ _ u hu
    refine ⟨Polynomial.monic_X_sub_C u, by simp, ?_, ?_⟩
    · exact lt_of_le_of_lt Polynomial.degree_C_le (by rw [Polynomial.degree_X_sub_C]; decide)
    · rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def, Polynomial.eval_sub,
        Polynomial.eval_pow, Polynomial.eval_C]
      simp only [curvePoly45, polyF45, Polynomial.eval_mul, Polynomial.eval_add,
        Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_ofNat]
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl | rfl <;> ring
  intro m ⟨E, hE⟩
  have h_prime_congr : ∀ (q : ℕ) [Fact q.Prime] [Fact ((5 : ZMod q) ≠ 0)]
      (h2 : (2 : ZMod q) ≠ 0) (h29 : (29261 : ZMod q) ≠ 0)
      (hq_mem : q ∈ ({3, 13, 17, 23} : Finset ℕ))
      (N_q m_q : ℕ) (hNm : m_q * 3 = N_q)
      (d_q : ZMod q) (hd : ¬ IsSquare d_q) (hcard : discCardSum45 q d_q = N_q)
      (g_q g2_q : List (ZMod q) × List (ZMod q)) (row : Fin 4 → ℕ) (j₀ : Fin 4)
      (hrow_lt : ∀ i : Fin 4, row i ≤ 2)
      (hg_coeff2 : (lPoly45ToPoly g_q.1).coeff 2 = 1)
      (hrow_j₀ : row j₀ = 1)
      (h2g : lPoly45CantorAdd q g_q g_q = g2_q)
      (h3g : lPoly45CantorAdd q g2_q g_q = ([1], []))
      (hch : ∀ i : Fin 4, ∃ steps,
        lPoly45CantorChainValid q (lPoly45Basis q i) steps =
          (true, m_q, lPoly45Target g_q g2_q (row i))),
      ∑ i : Fin 4, (row i : ZMod 3) * (m i : ZMod 3) = 0 := by
    intro q _ _ h2 h29 hq_mem N_q m_q hNm d_q hd hcard g_q g2_q row j₀
      hrow_lt hg_coeff2 hrow_j₀ h2g h3g hch
    have hsf : Squarefree (polyF45 (ZMod q)) := h_sf_of_29261 (ZMod q) h29
    have h_mum : J45MumfordRep (ZMod q) := h_mumF q hq_mem
    have h_sat := fun a b hab => j45_mumford_q_saturation q h2 hsf a b hab
    obtain ⟨red, hP1, hP2, hP3, hP4⟩ := j45_reduction_hom_mod_q h_mumQ q h_sat
    obtain ⟨instFin, hFinCard⟩ := j45_card_eq_disc_sum q h2 hsf h_mum d_q hd
    let : Fintype (J45 (ZMod q)) := instFin
    have hCardEq : Fintype.card (J45 (ZMod q)) = N_q := hFinCard.trans hcard
    let Pbar : Fin 4 → J45 (ZMod q) := ![red P1_45, red P2_45, red P3_45, red P4_45]
    have hPbar_rep : ∀ i : Fin 4,
        IsReducedMumford45 (lPoly45ToPoly (lPoly45Basis q i).1)
          (lPoly45ToPoly (lPoly45Basis q i).2) ∧
        j45ClassOfIdeal (Pbar i)
          (j45MumfordIdeal (lPoly45ToPoly (lPoly45Basis q i).1)
            (lPoly45ToPoly (lPoly45Basis q i).2)) := by
      intro i
      fin_cases i
      · change IsReducedMumford45 (lPoly45ToPoly (lPoly45Basis q 0).1) (lPoly45ToPoly (lPoly45Basis
          q 0).2) ∧
          j45ClassOfIdeal (Pbar 0)
            (j45MumfordIdeal (lPoly45ToPoly (lPoly45Basis q 0).1) (lPoly45ToPoly (lPoly45Basis q
              0).2))
        have ha : lPoly45ToPoly (lPoly45Basis q 0).1 = Polynomial.X - Polynomial.C (-2 : ZMod q) :=
            by
          simp [lPoly45Basis, lPoly45ToPoly]; ring
        have hb : lPoly45ToPoly (lPoly45Basis q 0).2 = Polynomial.C (5 : ZMod q) := by
          simp [lPoly45Basis, lPoly45ToPoly]
        rw [ha, hb]; exact ⟨h_basis_red q (-2) (by simp), hP1⟩
      · change IsReducedMumford45 (lPoly45ToPoly (lPoly45Basis q 1).1) (lPoly45ToPoly (lPoly45Basis
          q 1).2) ∧
          j45ClassOfIdeal (Pbar 1)
            (j45MumfordIdeal (lPoly45ToPoly (lPoly45Basis q 1).1) (lPoly45ToPoly (lPoly45Basis q
              1).2))
        have ha : lPoly45ToPoly (lPoly45Basis q 1).1 = Polynomial.X - Polynomial.C (-1 : ZMod q) :=
            by
          simp [lPoly45Basis, lPoly45ToPoly]; ring
        have hb : lPoly45ToPoly (lPoly45Basis q 1).2 = Polynomial.C (5 : ZMod q) := by
          simp [lPoly45Basis, lPoly45ToPoly]
        rw [ha, hb]; exact ⟨h_basis_red q (-1) (by simp), hP2⟩
      · change IsReducedMumford45 (lPoly45ToPoly (lPoly45Basis q 2).1) (lPoly45ToPoly (lPoly45Basis
          q 2).2) ∧
          j45ClassOfIdeal (Pbar 2)
            (j45MumfordIdeal (lPoly45ToPoly (lPoly45Basis q 2).1) (lPoly45ToPoly (lPoly45Basis q
              2).2))
        have ha : lPoly45ToPoly (lPoly45Basis q 2).1 = Polynomial.X - Polynomial.C (0 : ZMod q) :=
            by
          simp [lPoly45Basis, lPoly45ToPoly]
        have hb : lPoly45ToPoly (lPoly45Basis q 2).2 = Polynomial.C (5 : ZMod q) := by
          simp [lPoly45Basis, lPoly45ToPoly]
        rw [ha, hb]; exact ⟨h_basis_red q 0 (by simp), hP3⟩
      · change IsReducedMumford45 (lPoly45ToPoly (lPoly45Basis q 3).1) (lPoly45ToPoly (lPoly45Basis
          q 3).2) ∧
          j45ClassOfIdeal (Pbar 3)
            (j45MumfordIdeal (lPoly45ToPoly (lPoly45Basis q 3).1) (lPoly45ToPoly (lPoly45Basis q
              3).2))
        have ha : lPoly45ToPoly (lPoly45Basis q 3).1 = Polynomial.X - Polynomial.C (1 : ZMod q) :=
            by
          simp [lPoly45Basis, lPoly45ToPoly]; ring
        have hb : lPoly45ToPoly (lPoly45Basis q 3).2 = Polynomial.C (5 : ZMod q) := by
          simp [lPoly45Basis, lPoly45ToPoly]
        rw [ha, hb]; exact ⟨h_basis_red q 1 (by simp), hP4⟩
    have hmul_rep : ∀ i : Fin 4,
        IsReducedMumford45 (lPoly45ToPoly (lPoly45Target g_q g2_q (row i)).1)
          (lPoly45ToPoly (lPoly45Target g_q g2_q (row i)).2) ∧
        j45ClassOfIdeal (m_q • Pbar i)
          (j45MumfordIdeal (lPoly45ToPoly (lPoly45Target g_q g2_q (row i)).1)
            (lPoly45ToPoly (lPoly45Target g_q g2_q (row i)).2)) := by
      intro i
      rcases hch i with ⟨steps, hsteps⟩
      exact h_chain_sound q h_mum (lPoly45Basis q i) (Pbar i)
        (hPbar_rep i).1 (hPbar_rep i).2 steps m_q (lPoly45Target g_q g2_q (row i)) hsteps
    set G : J45 (ZMod q) := m_q • Pbar j₀
    have hG_rep : IsReducedMumford45 (lPoly45ToPoly g_q.1) (lPoly45ToPoly g_q.2) ∧
        j45ClassOfIdeal G (j45MumfordIdeal (lPoly45ToPoly g_q.1) (lPoly45ToPoly g_q.2)) := by
      have h0 := hmul_rep j₀
      rw [hrow_j₀] at h0
      simpa [lPoly45Target] using h0
    have hadd := j45_cantor_soundness_mod_q q h_mum
    have h2G_rep : IsReducedMumford45 (lPoly45ToPoly g2_q.1) (lPoly45ToPoly g2_q.2) ∧
        j45ClassOfIdeal ((2 : ℕ) • G)
          (j45MumfordIdeal (lPoly45ToPoly g2_q.1) (lPoly45ToPoly g2_q.2)) := by
      have h2G := hadd g_q g_q G G hG_rep.1 hG_rep.1 hG_rep.2 hG_rep.2
      rw [h2g, ← two_nsmul] at h2G
      exact h2G
    have h10a : lPoly45ToPoly ([1] : List (ZMod q)) = 1 := by simp [lPoly45ToPoly]
    have h10b : lPoly45ToPoly ([] : List (ZMod q)) = 0 := by simp [lPoly45ToPoly]
    have hPbar_eq : ∀ i : Fin 4, m_q • Pbar i = (row i) • G := by
      intro i
      have hi := hmul_rep i
      have hle := hrow_lt i
      have hcases : row i = 0 ∨ row i = 1 ∨ row i = 2 := by omega
      rcases hcases with h0 | h1 | h2'
      · rw [h0] at hi ⊢
        simp only [lPoly45Target, ite_true, h10a, h10b, zero_nsmul] at hi ⊢
        exact h_class_uniq q (m_q • Pbar i) 0 (j45MumfordIdeal 1 0) hi.2 (h_zero_class q).2
      · rw [h1] at hi ⊢
        simp only [lPoly45Target, show (1 : ℕ) ≠ 0 by decide, ite_false, ite_true,
            one_nsmul] at hi ⊢
        exact h_class_uniq q (m_q • Pbar i) G
          (j45MumfordIdeal (lPoly45ToPoly g_q.1) (lPoly45ToPoly g_q.2)) hi.2 hG_rep.2
      · rw [h2'] at hi ⊢
        simp only [lPoly45Target, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide,
            ite_false] at hi ⊢
        exact h_class_uniq q (m_q • Pbar i) ((2 : ℕ) • G)
          (j45MumfordIdeal (lPoly45ToPoly g2_q.1) (lPoly45ToPoly g2_q.2)) hi.2 h2G_rep.2
    have h3G : (3 : ℕ) • G = 0 := by
      have h3 := (hadd g2_q g_q ((2 : ℕ) • G) G h2G_rep.1 hG_rep.1 h2G_rep.2 hG_rep.2).2
      rw [h3g, show (2 : ℕ) • G + G = (3 : ℕ) • G by rw [show (3 : ℕ) =
          2 + 1 from rfl, add_nsmul, one_nsmul],
        h10a, h10b] at h3
      exact h_class_uniq q ((3 : ℕ) • G) 0 (j45MumfordIdeal 1 0) h3 (h_zero_class q).2
    have hG_ne : G ≠ 0 := by
      intro hG0
      rw [hG0] at hG_rep
      rcases h_mum.2.2.2 0 with ⟨p₀, _, huniq⟩
      have h1 := huniq (lPoly45ToPoly g_q.1, lPoly45ToPoly g_q.2) hG_rep
      have h2' := huniq (1, 0) (h_zero_class q)
      have heq : lPoly45ToPoly g_q.1 = 1 := congrArg Prod.fst (h1.trans h2'.symm)
      have hc2 := congrArg (fun p : Polynomial (ZMod q) => p.coeff 2) heq
      rw [hg_coeff2] at hc2
      simp only [Polynomial.coeff_one, show (2 : ℕ) ≠ 0 by decide, ite_false] at hc2
      exact one_ne_zero hc2
    have hsum0 : (∑ i : Fin 4, m i * (row i : ℤ)) • G = 0 := by
      have hredE : m_q • red (j45LinComb m) = m_q • red ((3 : ℤ) • E) :=
        congrArg (fun x : J45 ℚ => m_q • red x) hE
      have hrhs : m_q • red ((3 : ℤ) • E) = 0 := by
        rw [map_zsmul, show (3 : ℤ) • red E = (3 : ℕ) • red E from natCast_zsmul (red E) 3,
          ← mul_nsmul, mul_comm 3 m_q, hNm, ← hCardEq]
        exact card_nsmul_eq_zero
      have hlhs : m_q • red (j45LinComb m) = (∑ i : Fin 4, m i * (row i : ℤ)) • G := by
        have hlin : red (j45LinComb m) = ∑ i : Fin 4, m i • Pbar i := by
          simp only [j45LinComb, map_add, map_zsmul, Fin.sum_univ_four, Pbar,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        rw [hlin, Finset.smul_sum, Finset.sum_smul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [smul_comm, hPbar_eq i, ← natCast_zsmul, mul_zsmul]
      rw [hlhs, hrhs] at hredE
      exact hredE
    set S : ℤ := ∑ i : Fin 4, m i * (row i : ℤ)
    have h3Gz : (3 : ℤ) • G = 0 := (natCast_zsmul G 3).trans h3G
    have hrem0 : (S % 3) • G = 0 := by
      have hdiv := Int.mul_ediv_add_emod S 3
      have : ((3 * (S / 3)) : ℤ) • G + (S % 3) • G = 0 := by
        rw [← add_zsmul, hdiv]; exact hsum0
      rw [mul_comm, mul_zsmul, h3Gz, smul_zero, zero_add] at this
      exact this
    have hmod_lt : 0 ≤ S % 3 ∧ S % 3 < 3 :=
      ⟨Int.emod_nonneg S (by norm_num), Int.emod_lt_of_pos S (by norm_num)⟩
    have hSmod : S % 3 = 0 := by
      by_contra hne
      have h12 : S % 3 = 1 ∨ S % 3 = 2 := by omega
      rcases h12 with h1 | h2'
      · rw [h1, one_zsmul] at hrem0; exact hG_ne hrem0
      · rw [h2'] at hrem0
        have hG0 : G = 0 := by
          calc G = (1 : ℤ) • G := (one_zsmul G).symm
            _ = ((3 : ℤ) - 2) • G := by norm_num
            _ = (3 : ℤ) • G + -((2 : ℤ) • G) := sub_zsmul G 3 2
            _ = 0 := by rw [h3Gz, hrem0, neg_zero, add_zero]
        exact hG_ne hG0
    have hdvd : (3 : ℤ) ∣ S := Int.dvd_of_emod_eq_zero hSmod
    have hSz : (S : ZMod 3) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd S 3).mpr hdvd
    simpa [S, mul_comm] using hSz
  have heq3 : ∑ i : Fin 4, ((![1, 1, 2, 1] : Fin 4 → ℕ) i : ZMod 3) * (m i : ZMod 3) = 0 := by
    have : Fact (Nat.Prime 3) := ⟨hp3⟩
    have : Fact ((5 : ZMod 3) ≠ 0) := ⟨h5_3⟩
    exact h_prime_congr 3 h2_3 h29_3 hmem3 27 9 (by norm_num) 2 hns3 hcard3
      ([0, 2, 1], [2]) ([0, 2, 1], [1]) ![1, 1, 2, 1] 0 (fun i => by fin_cases i <;> decide)
      (by simp [lPoly45ToPoly]) rfl h2g3 h3g3 hch3
  have heq13 : ∑ i : Fin 4, ((![1, 2, 2, 2] : Fin 4 → ℕ) i : ZMod 3) * (m i : ZMod 3) = 0 := by
    have : Fact (Nat.Prime 13) := ⟨hp13⟩
    have : Fact ((5 : ZMod 13) ≠ 0) := ⟨h5_13⟩
    exact h_prime_congr 13 h2_13 h29_13 hmem13 276 92 (by norm_num) 2 hns13 hcard13
      ([2, 10, 1], [8]) ([2, 10, 1], [5]) ![1, 2, 2, 2] 0 (fun i => by fin_cases i <;> decide)
      (by simp [lPoly45ToPoly]) rfl h2g13 h3g13 hch13
  have heq17 : ∑ i : Fin 4, ((![0, 1, 2, 2] : Fin 4 → ℕ) i : ZMod 3) * (m i : ZMod 3) = 0 := by
    have : Fact (Nat.Prime 17) := ⟨hp17⟩
    have : Fact ((5 : ZMod 17) ≠ 0) := ⟨h5_17⟩
    exact h_prime_congr 17 h2_17 h29_17 hmem17 342 114 (by norm_num) 3 hns17 hcard17
      ([13, 14, 1], [10, 15]) ([13, 14, 1], [7, 2]) ![0, 1, 2,
        2] 1 (fun i => by fin_cases i <;> decide)
      (by simp [lPoly45ToPoly]) rfl h2g17 h3g17 hch17
  have heq23 : ∑ i : Fin 4, ((![1, 1, 0, 2] : Fin 4 → ℕ) i : ZMod 3) * (m i : ZMod 3) = 0 := by
    have : Fact (Nat.Prime 23) := ⟨hp23⟩
    have : Fact ((5 : ZMod 23) ≠ 0) := ⟨h5_23⟩
    exact h_prime_congr 23 h2_23 h29_23 hmem23 720 240 (by norm_num) 5 hns23 hcard23
      ([0, 0, 1], [18, 21]) ([0, 0, 1], [5, 2]) ![1, 1, 0, 2] 0 (fun i => by fin_cases i <;> decide)
      (by simp [lPoly45ToPoly]) rfl h2g23 h3g23 hch23
  let v : Fin 4 → ZMod 3 := fun i => (m i : ZMod 3)
  have hv0 : v 0 + v 1 + 2 * v 2 + v 3 = 0 := by
    simpa [v, Fin.sum_univ_four] using heq3
  have hv1 : v 0 + 2 * v 1 + 2 * v 2 + 2 * v 3 = 0 := by
    simpa [v, Fin.sum_univ_four] using heq13
  have hv2 : v 1 + 2 * v 2 + 2 * v 3 = 0 := by
    simpa [v, Fin.sum_univ_four] using heq17
  have hv3 : v 0 + v 1 + 2 * v 3 = 0 := by
    simpa [v, Fin.sum_univ_four] using heq23
  intro i
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd (m i) 3).mp (hinv3 v hv0 hv1 hv2 hv3 i)

end SingmastersConjecture
