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
public import SingmastersConjecture.FourFive.Jacobian.Kummer.Defs
public import SingmastersConjecture.FourFive.Jacobian.Kummer.CoprimeDeg2.Defs
public import SingmastersConjecture.FourFive.Jacobian.Kummer.CoprimeDeg2.CrtAndDeg4
public import SingmastersConjecture.FourFive.Jacobian.Kummer.CoprimeDeg2.BiquadSmall6
public import SingmastersConjecture.FourFive.Jacobian.Kummer.CoprimeDeg2.BiquadCol4

@[expose] public section

namespace SingmastersConjecture

set_option maxHeartbeats 2000000 in
-- Ported proof from LEMMA proof graph.
theorem j45_kummer_biquadratic_coprime_deg2 (h_mum : J45MumfordRep ℚ)
    (D₁ D₂ : J45 ℚ)
    (hdeg1 : (j45MumfordPair45 h_mum D₁).1.natDegree = 2)
    (hdeg2 : (j45MumfordPair45 h_mum D₂).1.natDegree = 2)
    (hcop : IsCoprime (j45MumfordPair45 h_mum D₁).1 (j45MumfordPair45 h_mum D₂).1) :
    ∃ lam : ℚ, ∀ i j : Fin 4,
      ((rkummerMap45 h_mum (D₁ + D₂) i : ℚ) * (rkummerMap45 h_mum (D₁ - D₂) j : ℚ) +
       (rkummerMap45 h_mum (D₁ + D₂) j : ℚ) * (rkummerMap45 h_mum (D₁ - D₂) i : ℚ)) =
        2 * lam * rkummerBiquad45 i j
          (fun t => (rkummerMap45 h_mum D₁ t : ℚ))
          (fun t => (rkummerMap45 h_mum D₂ t : ℚ)) := by
  obtain ⟨hR, hb1, hb0, hd1, hd0, rp, rm, c₁, c₂, hc₁, hc₂, hUp, hUm, hX, hY⟩ :=
    j45_coprime_deg2_crt_and_deg4 h_mum D₁ D₂ hdeg1 hdeg2 hcop
  set p₁ := j45MumfordPair45 h_mum D₁
  set p₂ := j45MumfordPair45 h_mum D₂
  set s₁ : ℚ := -p₁.1.coeff 1
  set s₂ : ℚ := p₁.1.coeff 0
  set b₁ : ℚ := p₁.2.coeff 1
  set b₀ : ℚ := p₁.2.coeff 0
  set t₁ : ℚ := -p₂.1.coeff 1
  set t₂ : ℚ := p₂.1.coeff 0
  set d₁ : ℚ := p₂.2.coeff 1
  set d₀ : ℚ := p₂.2.coeff 0
  set R : ℚ := (s₁ - t₁) ^ 2 * s₂ + (s₁ - t₁) * (t₂ - s₂) * s₁ + (t₂ - s₂) ^ 2
  set X : Fin 4 → ℚ := ![1, s₁, s₂, (1 / 5 : ℚ) * b₁ ^ 2 - s₁ * (s₁ ^ 2 - s₂ - 5)]
  set Y : Fin 4 → ℚ := ![1, t₁, t₂, (1 / 5 : ℚ) * d₁ ^ 2 - t₁ * (t₁ ^ 2 - t₂ - 5)]
  have hsmall := j45_coprime_deg2_biquad_small6 s₁ s₂ b₁ b₀ t₁ t₂ d₁ d₀ hR hb1 hb0 hd1 hd0
  have hcol4 := j45_coprime_deg2_biquad_col4 s₁ s₂ b₁ b₀ t₁ t₂ d₁ d₀ hR hb1 hb0 hd1 hd0
  dsimp only at hsmall hcol4
  have hscale : ∀ i j : Fin 4,
      rkummerBiquad45 i j (fun t => c₁ * X t) (fun t => c₂ * Y t) =
        c₁ ^ 2 * c₂ ^ 2 * rkummerBiquad45 i j X Y := by
    have hS : ∀ a b c d : Fin 4,
        rkummerSymPair45 (fun t => c₁ * X t) (fun t => c₂ * Y t) a b c d =
          c₁ ^ 2 * c₂ ^ 2 * rkummerSymPair45 X Y a b c d := by
      intro a b c d; dsimp only [rkummerSymPair45]; ring
    have hD : ∀ a b : Fin 4,
        rkummerDiagPair45 (fun t => c₁ * X t) (fun t => c₂ * Y t) a b =
          c₁ ^ 2 * c₂ ^ 2 * rkummerDiagPair45 X Y a b := by
      intro a b; dsimp only [rkummerDiagPair45]; ring
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp only [rkummerBiquad45, rkummerB11_45, rkummerB12_45, rkummerB13_45, rkummerB14_45,
        rkummerB22_45, rkummerB23_45, rkummerB24_45, rkummerB33_45, rkummerB34_45, rkummerB44_45,
        hS, hD] <;> ring
  have hall : ∀ i j : Fin 4,
      j45CoprimeU4 s₁ s₂ b₁ b₀ t₁ t₂ d₁ d₀ 1 i * j45CoprimeU4 s₁ s₂ b₁ b₀ t₁ t₂ d₁ d₀ (-1) j +
      j45CoprimeU4 s₁ s₂ b₁ b₀ t₁ t₂ d₁ d₀ 1 j * j45CoprimeU4 s₁ s₂ b₁ b₀ t₁ t₂ d₁ d₀ (-1) i =
        50 * R ^ 2 * rkummerBiquad45 i j X Y := by
    intro i j
    fin_cases i <;> fin_cases j
    · exact hsmall 0 0
    · exact hsmall 0 1
    · exact hsmall 0 2
    · exact hcol4 0
    · exact hsmall 1 0
    · exact hsmall 1 1
    · exact hsmall 1 2
    · exact hcol4 1
    · exact hsmall 2 0
    · exact hsmall 2 1
    · exact hsmall 2 2
    · exact hcol4 2
    · rw [add_comm]; exact hcol4 0
    · rw [add_comm]; exact hcol4 1
    · rw [add_comm]; exact hcol4 2
    · exact hcol4 3
  have hmap1 : (fun t => (rkummerMap45 h_mum D₁ t : ℚ)) = fun t => c₁ * X t := funext hX
  have hmap2 : (fun t => (rkummerMap45 h_mum D₂ t : ℚ)) = fun t => c₂ * Y t := funext hY
  have hc12 : c₁ ^ 2 * c₂ ^ 2 ≠ 0 := mul_ne_zero (pow_ne_zero 2 hc₁) (pow_ne_zero 2 hc₂)
  refine ⟨25 * R ^ 2 * rp * rm / (c₁ ^ 2 * c₂ ^ 2), ?_⟩
  intro i j
  rw [hUp i, hUm j, hUp j, hUm i, hmap1, hmap2, hscale i j]
  have hbij := hall i j
  have hfac :
      rp * j45CoprimeU4 s₁ s₂ b₁ b₀ t₁ t₂ d₁ d₀ 1 i * (rm *
        j45CoprimeU4 s₁ s₂ b₁ b₀ t₁ t₂ d₁ d₀ (-1) j) +
      rp * j45CoprimeU4 s₁ s₂ b₁ b₀ t₁ t₂ d₁ d₀ 1 j * (rm *
        j45CoprimeU4 s₁ s₂ b₁ b₀ t₁ t₂ d₁ d₀ (-1) i) =
      rp * rm * (j45CoprimeU4 s₁ s₂ b₁ b₀ t₁ t₂ d₁ d₀ 1 i *
        j45CoprimeU4 s₁ s₂ b₁ b₀ t₁ t₂ d₁ d₀ (-1) j +
        j45CoprimeU4 s₁ s₂ b₁ b₀ t₁ t₂ d₁ d₀ 1 j * j45CoprimeU4 s₁ s₂ b₁ b₀ t₁ t₂ d₁ d₀ (-1) i) :=
          by
          ring
  rw [hfac, hbij]
  field_simp [hc12]
  ring

end SingmastersConjecture
