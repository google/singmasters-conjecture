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
public import SingmastersConjecture.FourFive.CoordBound.Kummer.CoprimeDeg2.Defs
public import SingmastersConjecture.FourFive.CoordBound.Kummer.CoprimeDeg2.CrtAndDeg4
public import SingmastersConjecture.FourFive.CoordBound.Kummer.CoprimeDeg2.BiquadSmall6
public import SingmastersConjecture.FourFive.CoordBound.Kummer.CoprimeDeg2.BiquadCol4

/-!
# Coprime degree-2 Kummer biquadratic law (Pillar 5)

Proves `kummer45_biquad_coprime_deg2` (ported from the LEMMA proof graph).
-/

@[expose] public section

namespace SingmastersConjecture

set_option maxHeartbeats 4000000 in
-- Ported proof from LEMMA graph requires >200k heartbeats
/-- Coprime degree-2 Kummer biquadratic law (Pillar 5). -/
theorem kummer45_biquad_coprime_deg2 (D E : Polynomial ℚ × Polynomial ℚ)
    (hD : IsMumfordRed45 D.1 D.2) (hE : IsMumfordRed45 E.1 E.2)
    (hdegD : D.1.natDegree = 2) (hdegE : E.1.natDegree = 2)
    (hcop : IsCoprime D.1 E.1) :
    ∃ lam : ℚ, lam ≠ 0 ∧
      ∀ i j : Fin 4,
        kummerBiquad45 i j (kummerVec45 D) (kummerVec45 E) =
          lam * (if i = j then
              kummerVec45 (cantorAdd45 D E) i * kummerVec45 (cantorAdd45 D (cantorNeg45 E)) i
            else
              kummerVec45 (cantorAdd45 D E) i * kummerVec45 (cantorAdd45 D (cantorNeg45 E)) j +
              kummerVec45 (cantorAdd45 D E) j * kummerVec45 (cantorAdd45 D (cantorNeg45 E)) i) :=
  by
  obtain ⟨hR, hb1, hb0, hd1, hd0, rp, rm, hrp, hrm, hUp, hUm⟩ :=
    kummer45_coprime_deg2_crt_and_deg4 D E hD hE hdegD hdegE hcop
  set s₁ : ℚ := -D.1.coeff 1
  set s₂ : ℚ := D.1.coeff 0
  set b₁ : ℚ := D.2.coeff 1
  set b₀ : ℚ := D.2.coeff 0
  set t₁ : ℚ := -E.1.coeff 1
  set t₂ : ℚ := E.1.coeff 0
  set d₁ : ℚ := E.2.coeff 1
  set d₀ : ℚ := E.2.coeff 0
  set R : ℚ := (t₁ - s₁) ^ 2 * s₂ + (t₁ - s₁) * (s₂ - t₂) * s₁ + (s₂ - t₂) ^ 2
  have hkD : kummerVec45 D = ![1, s₁, s₂, b₁ ^ 2 - 5 * s₁ * (s₁ ^ 2 - s₂ - 5)] := by
    simp [kummerVec45, hdegD, s₁, s₂, b₁]
  have hkE : kummerVec45 E = ![1, t₁, t₂, d₁ ^ 2 - 5 * t₁ * (t₁ ^ 2 - t₂ - 5)] := by
    simp [kummerVec45, hdegE, t₁, t₂, d₁]
  have hsmall : ∀ i j : Fin 3,
      R ^ 2 * kummerBiquad45 i.castSucc j.castSucc
        ![1, s₁, s₂, b₁ ^ 2 - 5 * s₁ * (s₁ ^ 2 - s₂ - 5)]
        ![1, t₁, t₂, d₁ ^ 2 - 5 * t₁ * (t₁ ^ 2 - t₂ - 5)] =
        if i = j then
          kummer45CoprimeU4 s₁ s₂ b₁ b₀ t₁ t₂ d₁ d₀ 1 i.castSucc *
          kummer45CoprimeU4 s₁ s₂ b₁ b₀ t₁ t₂ d₁ d₀ (-1) i.castSucc
        else
          kummer45CoprimeU4 s₁ s₂ b₁ b₀ t₁ t₂ d₁ d₀ 1 i.castSucc *
          kummer45CoprimeU4 s₁ s₂ b₁ b₀ t₁ t₂ d₁ d₀ (-1) j.castSucc +
          kummer45CoprimeU4 s₁ s₂ b₁ b₀ t₁ t₂ d₁ d₀ 1 j.castSucc *
          kummer45CoprimeU4 s₁ s₂ b₁ b₀ t₁ t₂ d₁ d₀ (-1) i.castSucc :=
    kummer45_coprime_deg2_biquad_small6 s₁ s₂ b₁ b₀ t₁ t₂ d₁ d₀ hR hb1 hb0 hd1 hd0
  have hcol4 : ∀ i : Fin 4,
      R ^ 2 * kummerBiquad45 i 3
        ![1, s₁, s₂, b₁ ^ 2 - 5 * s₁ * (s₁ ^ 2 - s₂ - 5)]
        ![1, t₁, t₂, d₁ ^ 2 - 5 * t₁ * (t₁ ^ 2 - t₂ - 5)] =
        if i = 3 then
          kummer45CoprimeU4 s₁ s₂ b₁ b₀ t₁ t₂ d₁ d₀ 1 3 *
          kummer45CoprimeU4 s₁ s₂ b₁ b₀ t₁ t₂ d₁ d₀ (-1) 3
        else
          kummer45CoprimeU4 s₁ s₂ b₁ b₀ t₁ t₂ d₁ d₀ 1 i *
          kummer45CoprimeU4 s₁ s₂ b₁ b₀ t₁ t₂ d₁ d₀ (-1) 3 +
          kummer45CoprimeU4 s₁ s₂ b₁ b₀ t₁ t₂ d₁ d₀ 1 3 *
          kummer45CoprimeU4 s₁ s₂ b₁ b₀ t₁ t₂ d₁ d₀ (-1) i :=
    kummer45_coprime_deg2_biquad_col4 s₁ s₂ b₁ b₀ t₁ t₂ d₁ d₀ hR hb1 hb0 hd1 hd0
  have hR2 : R ^ 2 ≠ 0 := pow_ne_zero 2 hR
  refine ⟨rp * rm / R ^ 2, div_ne_zero (mul_ne_zero hrp hrm) hR2, ?_⟩
  intro i j
  rw [hkD, hkE]
  have hsymm : ∀ a b : Fin 4, ∀ k l : Fin 4 → ℚ, kummerBiquad45 a b k l = kummerBiquad45 b a k l :=
      by
    intro a b k l
    fin_cases a <;> fin_cases b <;> rfl
  have hfin0 : ∀ h : 0 < 4, (⟨0, h⟩ : Fin 4) = 0 := fun _ => rfl
  have hfin1 : ∀ h : 1 < 4, (⟨1, h⟩ : Fin 4) = 1 := fun _ => rfl
  have hfin2 : ∀ h : 2 < 4, (⟨2, h⟩ : Fin 4) = 2 := fun _ => rfl
  have hfin3 : ∀ h : 3 < 4, (⟨3, h⟩ : Fin 4) = 3 := fun _ => rfl
  have hc0 : (0 : Fin 3).castSucc = (0 : Fin 4) := rfl
  have hc1 : (1 : Fin 3).castSucc = (1 : Fin 4) := rfl
  have hc2 : (2 : Fin 3).castSucc = (2 : Fin 4) := rfl
  have hU_eq : ∀ a b : Fin 4,
      R ^ 2 * kummerBiquad45 a b ![1, s₁, s₂, b₁ ^ 2 - 5 * s₁ * (s₁ ^ 2 - s₂ - 5)]
        ![1, t₁, t₂, d₁ ^ 2 - 5 * t₁ * (t₁ ^ 2 - t₂ - 5)] =
        if a = b then
          (rp * kummerVec45 (cantorAdd45 D E) a) * (rm *
            kummerVec45 (cantorAdd45 D (cantorNeg45 E)) a)
        else
          (rp * kummerVec45 (cantorAdd45 D E) a) * (rm *
            kummerVec45 (cantorAdd45 D (cantorNeg45 E)) b) +
          (rp * kummerVec45 (cantorAdd45 D E) b) * (rm *
            kummerVec45 (cantorAdd45 D (cantorNeg45 E)) a) := by
    intro a b
    fin_cases a <;> fin_cases b <;> dsimp only <;> simp only [hfin0, hfin1, hfin2, hfin3]
    · have h := hsmall 0 0; simpa only [hc0, hUp, hUm, ↓reduceIte] using h
    · have h := hsmall 0 1; simpa only [hc0, hc1, hUp, hUm, Fin.reduceEq, ↓reduceIte] using h
    · have h := hsmall 0 2; simpa only [hc0, hc2, hUp, hUm, Fin.reduceEq, ↓reduceIte] using h
    · have h := hcol4 0; simpa only [hUp, hUm, Fin.reduceEq, ↓reduceIte] using h
    · have h := hsmall 1 0; simpa only [hc0, hc1, hUp, hUm, Fin.reduceEq, ↓reduceIte] using h
    · have h := hsmall 1 1; simpa only [hc1, hUp, hUm, ↓reduceIte] using h
    · have h := hsmall 1 2; simpa only [hc1, hc2, hUp, hUm, Fin.reduceEq, ↓reduceIte] using h
    · have h := hcol4 1; simpa only [hUp, hUm, Fin.reduceEq, ↓reduceIte] using h
    · have h := hsmall 2 0; simpa only [hc0, hc2, hUp, hUm, Fin.reduceEq, ↓reduceIte] using h
    · have h := hsmall 2 1; simpa only [hc1, hc2, hUp, hUm, Fin.reduceEq, ↓reduceIte] using h
    · have h := hsmall 2 2; simpa only [hc2, hUp, hUm, ↓reduceIte] using h
    · have h := hcol4 2; simpa only [hUp, hUm, Fin.reduceEq, ↓reduceIte] using h
    · rw [hsymm 3 0]; have h := hcol4 0; simpa only [hUp, hUm, Fin.reduceEq, ↓reduceIte,
        add_comm] using h
    · rw [hsymm 3 1]; have h := hcol4 1; simpa only [hUp, hUm, Fin.reduceEq, ↓reduceIte,
        add_comm] using h
    · rw [hsymm 3 2]; have h := hcol4 2; simpa only [hUp, hUm, Fin.reduceEq, ↓reduceIte,
        add_comm] using h
    · have h := hcol4 3; simpa only [hUp, hUm, ↓reduceIte] using h
  have hij := hU_eq i j
  split_ifs at hij ⊢
  · field_simp [hR2]
    linarith [hij]
  · field_simp [hR2]
    linarith [hij]

end SingmastersConjecture
