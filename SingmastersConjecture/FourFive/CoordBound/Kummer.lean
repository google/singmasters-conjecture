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
public import SingmastersConjecture.FourFive.CoordBound.Defs
public import SingmastersConjecture.FourFive.CoordBound.Kummer.CantorSymDiagZero
public import SingmastersConjecture.FourFive.CoordBound.Kummer.DuplicationDeg2
public import SingmastersConjecture.FourFive.CoordBound.Kummer.BiquadDeg2Deg1
public import SingmastersConjecture.FourFive.CoordBound.Kummer.CoprimeDeg2
public import SingmastersConjecture.FourFive.CoordBound.Kummer.SharedRoot

/-!
# Kummer quartic and biquadratic law (Pillar 5)

Proves `kummer_quartic_and_biquadratic_law` (ported from the LEMMA proof graph).
-/

@[expose] public section

namespace SingmastersConjecture

set_option maxHeartbeats 4000000 in
-- Ported proof from LEMMA graph requires >200k heartbeats
/-- Kummer quartic and biquadratic law (Pillar 5). -/
theorem kummer_quartic_and_biquadratic_law (D E : Polynomial ℚ × Polynomial ℚ)
    (hD : IsMumfordRed45 D.1 D.2) (hE : IsMumfordRed45 E.1 E.2) :
    (kummerVec45 D ≠ 0) ∧
    (kummerQuartic45 (kummerVec45 D) = 0) ∧
    (∃ lam : ℚ, lam ≠ 0 ∧
      ∀ i j : Fin 4,
        kummerBiquad45 i j (kummerVec45 D) (kummerVec45 E) =
          lam * (if i = j then
              kummerVec45 (cantorAdd45 D E) i * kummerVec45 (cantorAdd45 D (cantorNeg45 E)) i
            else
              kummerVec45 (cantorAdd45 D E) i * kummerVec45 (cantorAdd45 D (cantorNeg45 E)) j +
              kummerVec45 (cantorAdd45 D E) j * kummerVec45 (cantorAdd45 D (cantorNeg45 E)) i)) ∧
    (∃ lam2 : ℚ, lam2 ≠ 0 ∧
      kummerDup45 (kummerVec45 D) = fun i => lam2 * kummerVec45 (cantorAdd45 D D) i) :=
  by
  rcases kummer45_cantor_sym_and_diag_zero D E hD hE with
    ⟨hadd_comm, _, _, hquart, hzero_biq, h11_biq, hdup_le1, hdiag_biq⟩
  have hvec_ne : kummerVec45 D ≠ 0 := by
    intro h0
    by_cases hd0 : D.1.natDegree = 0
    · have h3 := congrFun h0 3
      simp only [kummerVec45, hd0, ↓reduceIte, Pi.zero_apply] at h3
      exact one_ne_zero h3
    · by_cases hd1 : D.1.natDegree = 1
      · have h1 := congrFun h0 1
        simp only [kummerVec45, hd1, ↓reduceIte, Pi.zero_apply] at h1
        exact one_ne_zero h1
      · have h0' := congrFun h0 0
        simp only [kummerVec45, hd0, hd1, ↓reduceIte, Pi.zero_apply] at h0'
        exact one_ne_zero h0'
  have hdup : ∃ lam2 : ℚ, lam2 ≠ 0 ∧
      kummerDup45 (kummerVec45 D) = fun i => lam2 * kummerVec45 (cantorAdd45 D D) i := by
    by_cases hle1 : D.1.natDegree ≤ 1
    · exact hdup_le1 hle1
    · have hdeg2 : D.1.natDegree = 2 := by have := hD.2.1; omega
      exact kummer45_duplication_deg2 D hD hdeg2
  have hneg_red : ∀ X : Polynomial ℚ × Polynomial ℚ,
      IsMumfordRed45 X.1 X.2 → IsMumfordRed45 (cantorNeg45 X).1 (cantorNeg45 X).2 := by
    intro X hX
    refine ⟨hX.1, hX.2.1, ?_, ?_⟩
    · simpa [cantorNeg45] using hX.2.2.1
    · simpa [cantorNeg45, neg_sq] using hX.2.2.2
  have hneg_neg : ∀ X : Polynomial ℚ × Polynomial ℚ, cantorNeg45 (cantorNeg45 X) = X := by
    intro X
    exact Prod.ext rfl (neg_neg X.2)
  have hkvec_neg : ∀ X : Polynomial ℚ × Polynomial ℚ,
      kummerVec45 (cantorNeg45 X) = kummerVec45 X := by
    intro X
    ext i
    by_cases hd0 : X.1.natDegree = 0
    · simp only [kummerVec45, cantorNeg45, hd0, ↓reduceIte]
    · by_cases hd1 : X.1.natDegree = 1
      · simp only [kummerVec45, cantorNeg45, hd1, ↓reduceIte]
      · simp only [kummerVec45, cantorNeg45, hd0, hd1, ↓reduceIte, Polynomial.coeff_neg, neg_sq]
  have hbiquad_symm : ∀ (i j : Fin 4) (k l : Fin 4 → ℚ),
      kummerBiquad45 i j l k = kummerBiquad45 i j k l := by
    intro i j k l
    fin_cases i <;> fin_cases j <;>
      simp only [kummerBiquad45, kummerM11_45, kummerM12_45, kummerM13_45, kummerM14_45,
        kummerM22_45, kummerM23_45, kummerM24_45, kummerM33_45, kummerM34_45, kummerM44_45] <;>
      ring
  have hbiq : ∃ lam : ℚ, lam ≠ 0 ∧
      ∀ i j : Fin 4,
        kummerBiquad45 i j (kummerVec45 D) (kummerVec45 E) =
          lam * (if i = j then
              kummerVec45 (cantorAdd45 D E) i * kummerVec45 (cantorAdd45 D (cantorNeg45 E)) i
            else
              kummerVec45 (cantorAdd45 D E) i * kummerVec45 (cantorAdd45 D (cantorNeg45 E)) j +
              kummerVec45 (cantorAdd45 D E) j * kummerVec45 (cantorAdd45 D (cantorNeg45 E)) i) := by
    by_cases h0 : D.1.natDegree = 0 ∨ E.1.natDegree = 0
    · exact hzero_biq h0
    by_cases hdiag : E = D ∨ E = cantorNeg45 D
    · exact hdiag_biq hdup hdiag
    have hD_pos : D.1.natDegree = 1 ∨ D.1.natDegree = 2 := by
      have := hD.2.1; push Not at h0; omega
    have hE_pos : E.1.natDegree = 1 ∨ E.1.natDegree = 2 := by
      have := hE.2.1; push Not at h0; omega
    rcases hD_pos with hD1 | hD2 <;> rcases hE_pos with hE1 | hE2
    · exact h11_biq ⟨hD1, hE1⟩
    · rcases kummer45_biquad_deg2_deg1 E D hE hD hE2 hD1 with ⟨lam, hlam, hid⟩
      refine ⟨lam, hlam, fun i j => ?_⟩
      have hsub_eq : cantorAdd45 E (cantorNeg45 D) = cantorNeg45 (cantorAdd45 D (cantorNeg45 E)) :=
          by
        have h1 := (kummer45_cantor_sym_and_diag_zero (cantorNeg45 E) D (hneg_red E hE) hD).2.1
        have h2 := (kummer45_cantor_sym_and_diag_zero (cantorNeg45 E) D (hneg_red E hE) hD).1
        rw [hneg_neg E, h2] at h1
        exact h1
      rw [← hbiquad_symm i j, hid i j, ← hadd_comm, hsub_eq, hkvec_neg]
    · exact kummer45_biquad_deg2_deg1 D E hD hE hD2 hE1
    · push Not at hdiag
      by_cases hcop : IsCoprime D.1 E.1
      · exact kummer45_biquad_coprime_deg2 D E hD hE hD2 hE2 hcop
      · exact kummer45_biquad_shared_root_deg2 D E hD hE hD2 hE2 hcop hdiag.1 hdiag.2
  exact ⟨hvec_ne, hquart, hbiq, hdup⟩

end SingmastersConjecture
