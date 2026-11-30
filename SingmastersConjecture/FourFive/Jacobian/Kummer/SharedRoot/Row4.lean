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
public import SingmastersConjecture.FourFive.Jacobian.Kummer.SharedRoot.Defs
public import SingmastersConjecture.FourFive.Jacobian.Kummer.SharedRoot.Row4_03
public import SingmastersConjecture.FourFive.Jacobian.Kummer.SharedRoot.Row4_13
public import SingmastersConjecture.FourFive.Jacobian.Kummer.SharedRoot.Row4_23
public import SingmastersConjecture.FourFive.Jacobian.Kummer.SharedRoot.Row4_33

@[expose] public section

namespace SingmastersConjecture

-- Ported proof from LEMMA proof graph.
theorem j45_shared_root_deg2_case2b_row4_poly (r h₁ h₂ x₄ y₄ : ℚ) :
    let Fr : ℚ := j45Sr2Fr r
    let zc : Fin 4 → ℚ := j45Sr2ZVecC r h₁ h₂ x₄ y₄
    let wp : Fin 4 → ℚ := j45Sr2WPoly r h₁ h₂ x₄ y₄
    let lam_E1 : ℚ := 100 * Fr * (h₁ - h₂) ^ 2
    let X : Fin 4 → ℚ := j45Sr2X r h₁ x₄
    let Y : Fin 4 → ℚ := j45Sr2X r h₂ y₄
    rkummerQuarticR45 X = 0 → rkummerQuarticR45 Y = 0 →
    (20 * Fr * zc 0 * wp 3 + zc 3 * wp 0 = 40 * Fr * lam_E1 * rkummerBiquad45 0 3 X Y) ∧
    (20 * Fr * zc 1 * wp 3 + zc 3 * wp 1 = 40 * Fr * lam_E1 * rkummerBiquad45 1 3 X Y) ∧
    (20 * Fr * zc 2 * wp 3 + zc 3 * wp 2 = 40 * Fr * lam_E1 * rkummerBiquad45 2 3 X Y) ∧
    (2 * zc 3 * wp 3 = 40 * Fr * lam_E1 * rkummerBiquad45 3 3 X Y) := by
  dsimp only
  intro hKx hKy
  exact ⟨j45_sr2_row4_03 r h₁ h₂ x₄ y₄ hKx hKy,
         j45_sr2_row4_13 r h₁ h₂ x₄ y₄ hKx hKy,
         j45_sr2_row4_23 r h₁ h₂ x₄ y₄ hKx hKy,
         j45_sr2_row4_33 r h₁ h₂ x₄ y₄ hKx hKy⟩

end SingmastersConjecture
