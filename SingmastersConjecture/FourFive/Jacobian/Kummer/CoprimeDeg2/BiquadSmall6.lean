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
public import SingmastersConjecture.FourFive.Jacobian.Kummer.CoprimeDeg2.Common
public import SingmastersConjecture.FourFive.Jacobian.Kummer.KronPoly

@[expose] public section

namespace SingmastersConjecture

open KronPoly

private def cd2Small6Prog : PCheck :=
  let v (k : ℕ) := PExpr.var k
  let s1 := v 0; let t1 := v 1; let s2 := v 2; let t2 := v 3; let x4 := v 4; let y4 := v 5
  let bd := cd2BDataE x4 s1 s2; let dd := cd2BDataE y4 t1 t2
  let X : Fin 4 → PExpr := ![1, s1, s2, x4]
  let Y : Fin 4 → PExpr := ![1, t1, t2, y4]
  let r2 := cd2Lit 0 cd2_pR ^ 2
  let m1 := cd2Lit 0 cd2_twoM1; let m2 := cd2Lit 0 cd2_twoM2; let m3 := cd2Lit 0 cd2_twoM3
  let n1 := (cd2Lit 0 cd2_N1_1, cd2Lit 0 cd2_N1_2, cd2Lit 0 cd2_N1_2, cd2Lit 0 cd2_N1_4)
  let n2 := (cd2Lit 0 cd2_N2_1, cd2Lit 0 cd2_N2_2, cd2Lit 0 cd2_N2_2, cd2Lit 0 cd2_N2_4)
  let n3 := (cd2Lit 0 cd2_N3_1, cd2Lit 0 cd2_N3_2, cd2Lit 0 cd2_N3_3, cd2Lit 0 cd2_N3_4)
  .eqC (m1 * m1) (cd2FelE bd dd n1 n1 + 100 * (r2 * biquadE 0 0 X Y)) <|
  .eqC (m1 * m2) (cd2FelE bd dd n1 n2 + 100 * (r2 * biquadE 0 1 X Y)) <|
  .eqC (m1 * m3) (cd2FelE bd dd n1 n3 + 100 * (r2 * biquadE 0 2 X Y)) <|
  .eqC (m2 * m2) (cd2FelE bd dd n2 n2 + 100 * (r2 * biquadE 1 1 X Y)) <|
  .eqC (m2 * m3) (cd2FelE bd dd n2 n3 + 100 * (r2 * biquadE 1 2 X Y)) <|
  .eqC (m3 * m3) (cd2FelE bd dd n3 n3 + 100 * (r2 * biquadE 2 2 X Y)) .nil

private theorem cd2Small6_chk : checkPCheck 36 [10, 10, 6, 6, 2, 2] cd2Small6Prog = true := by
  decide +kernel

set_option maxHeartbeats 2000000 in
-- Kronecker polynomial soundness instantiation for the 6 biquadratic identities
theorem j45_coprime_deg2_biquad_small6 (s₁ s₂ b₁ b₀ t₁ t₂ d₁ d₀ : ℚ)
    (_hR : (s₁ - t₁) ^ 2 * s₂ + (s₁ - t₁) * (t₂ - s₂) * s₁ + (t₂ - s₂) ^ 2 ≠ 0)
    (hb1 : 2 * b₁ * b₀ = 5 * (s₁ ^ 4 - 3 * s₁ ^ 2 * s₂ + s₂ ^ 2 - 5 * s₁ ^ 2 + 5 * s₂ +
      4) - s₁ * b₁ ^ 2)
    (hb0 : b₀ ^ 2 = 5 * (-s₁ ^ 3 * s₂ + 2 * s₁ * s₂ ^ 2 + 5 * s₁ * s₂ + 5) + s₂ * b₁ ^ 2)
    (hd1 : 2 * d₁ * d₀ = 5 * (t₁ ^ 4 - 3 * t₁ ^ 2 * t₂ + t₂ ^ 2 - 5 * t₁ ^ 2 + 5 * t₂ +
      4) - t₁ * d₁ ^ 2)
    (hd0 : d₀ ^ 2 = 5 * (-t₁ ^ 3 * t₂ + 2 * t₁ * t₂ ^ 2 + 5 * t₁ * t₂ + 5) + t₂ * d₁ ^ 2) :
    let R : ℚ := (s₁ - t₁) ^ 2 * s₂ + (s₁ - t₁) * (t₂ - s₂) * s₁ + (t₂ - s₂) ^ 2
    let U4p := j45CoprimeU4 s₁ s₂ b₁ b₀ t₁ t₂ d₁ d₀ 1
    let U4m := j45CoprimeU4 s₁ s₂ b₁ b₀ t₁ t₂ d₁ d₀ (-1)
    let X : Fin 4 → ℚ := ![1, s₁, s₂, (1 / 5 : ℚ) * b₁ ^ 2 - s₁ * (s₁ ^ 2 - s₂ - 5)]
    let Y : Fin 4 → ℚ := ![1, t₁, t₂, (1 / 5 : ℚ) * d₁ ^ 2 - t₁ * (t₁ ^ 2 - t₂ - 5)]
    ∀ i j : Fin 3,
      U4p i.castSucc * U4m j.castSucc + U4p j.castSucc * U4m i.castSucc =
        50 * R ^ 2 * rkummerBiquad45 i.castSucc j.castSucc X Y := by
  dsimp only
  set x₄ : ℚ := (1 / 5 : ℚ) * b₁ ^ 2 - s₁ * (s₁ ^ 2 - s₂ - 5)
  set y₄ : ℚ := (1 / 5 : ℚ) * d₁ ^ 2 - t₁ * (t₁ ^ 2 - t₂ - 5)
  obtain ⟨hR, _, _, ⟨hp0, hm0⟩, ⟨hp1, hm1⟩, ⟨hp2, hm2⟩⟩ :=
    cd2_base_identities s₁ s₂ b₁ b₀ t₁ t₂ d₁ d₀ hb1 hb0 hd1 hd0
  dsimp only at hR hp0 hm0 hp1 hm1 hp2 hm2
  change evalPQ3R x₄ y₄ s₁ s₂ t₁ t₂ cd2_pR = _ at hR
  obtain ⟨hbd, _⟩ := cd2_bdata_eq s₁ s₂ b₁ b₀ hb1 hb0
  obtain ⟨hdd, _⟩ := cd2_bdata_eq t₁ t₂ d₁ d₀ hd1 hd0
  have hof : List.ofFn ![s₁, t₁, s₂, t₂, x₄, y₄] = [s₁, t₁, s₂, t₂, x₄, y₄] := rfl
  have hS := checkPCheck_sound (R := ℚ) 36 [10, 10, 6, 6, 2, 2] rfl (by omega)
    cd2Small6Prog cd2Small6_chk ![s₁, t₁, s₂, t₂, x₄, y₄]
  rw [hof] at hS
  dsimp only [cd2Small6Prog, evalPCheckR] at hS
  rcases hS with ⟨h11, h12, h13, h22, h23, h33, _⟩
  have hXeq : (fun i : Fin 4 =>
      evalR [s₁, t₁, s₂, t₂, x₄, y₄] ((![1, .var 0, .var 2, .var 4] : Fin 4 → PExpr) i)) =
      ![1, s₁, s₂, x₄] := by funext i; fin_cases i <;> simp
  have hYeq : (fun i : Fin 4 =>
      evalR [s₁, t₁, s₂, t₂, x₄, y₄] ((![1, .var 1, .var 3, .var 5] : Fin 4 → PExpr) i)) =
      ![1, t₁, t₂, y₄] := by funext i; fin_cases i <;> simp
  have hL : ∀ p : PQ3, evalR [s₁, t₁, s₂, t₂, x₄, y₄] (cd2Lit 0 p) =
      evalPQ3R x₄ y₄ s₁ s₂ t₁ t₂ p := fun _ => rfl
  have hbdE : (evalR [s₁, t₁, s₂, t₂, x₄, y₄] (cd2BDataE (.var 4) (.var 0) (.var 2)).1,
      evalR [s₁, t₁, s₂, t₂, x₄, y₄] (cd2BDataE (.var 4) (.var 0) (.var 2)).2.1,
      evalR [s₁, t₁, s₂, t₂, x₄, y₄] (cd2BDataE (.var 4) (.var 0) (.var 2)).2.2) =
      (b₁ ^ 2, 2 * b₁ * b₀, b₀ ^ 2) := by
    simpa only [cd2BDataE, cd2BDataR, evalR_add, evalR_sub, evalR_mul, evalR_neg, evalR_pow,
      evalR_var, evalR_ofNat, List.getD_cons_zero, List.getD_cons_succ, Nat.cast_ofNat] using hbd
  have hddE : (evalR [s₁, t₁, s₂, t₂, x₄, y₄] (cd2BDataE (.var 5) (.var 1) (.var 3)).1,
      evalR [s₁, t₁, s₂, t₂, x₄, y₄] (cd2BDataE (.var 5) (.var 1) (.var 3)).2.1,
      evalR [s₁, t₁, s₂, t₂, x₄, y₄] (cd2BDataE (.var 5) (.var 1) (.var 3)).2.2) =
      (d₁ ^ 2, 2 * d₁ * d₀, d₀ ^ 2) := by
    simpa only [cd2BDataE, cd2BDataR, evalR_add, evalR_sub, evalR_mul, evalR_neg, evalR_pow,
      evalR_var, evalR_ofNat, List.getD_cons_zero, List.getD_cons_succ, Nat.cast_ofNat] using hdd
  simp only [evalR_add, evalR_mul, evalR_pow, evalR_ofNat, evalR_biquadE, evalR_cd2FelE,
    hXeq, hYeq, hL, hbdE, hddE, cd2_felR_eq, hR, Nat.cast_ofNat] at h11 h12 h13 h22 h23 h33
  have hfin : ∀ (up_i um_i up_j um_j mi mj ni nj b r0 : ℚ),
      2 * up_i = mi + 2 * ni → 2 * um_i = mi - 2 * ni →
      2 * up_j = mj + 2 * nj → 2 * um_j = mj - 2 * nj →
      mi * mj = 4 * ni * nj + 100 * (r0 ^ 2 * b) →
      up_i * um_j + up_j * um_i = 50 * r0 ^ 2 * b := by
    intro up_i um_i up_j um_j mi mj ni nj b r0 h1 h2 h3 h4 h5
    linear_combination (1 / 2 : ℚ) * um_j * h1 + (1 / 2 : ℚ) * up_j * h2 +
      ((mi - 2 * ni) / 4) * h3 + ((mi + 2 * ni) / 4) * h4 + (1 / 2 : ℚ) * h5
  intro i j; fin_cases i <;> fin_cases j
  · exact hfin _ _ _ _ _ _ _ _ _ _ hp0 hm0 hp0 hm0 h11
  · exact hfin _ _ _ _ _ _ _ _ _ _ hp0 hm0 hp1 hm1 h12
  · exact hfin _ _ _ _ _ _ _ _ _ _ hp0 hm0 hp2 hm2 h13
  · rw [add_comm]; exact hfin _ _ _ _ _ _ _ _ _ _ hp0 hm0 hp1 hm1 h12
  · exact hfin _ _ _ _ _ _ _ _ _ _ hp1 hm1 hp1 hm1 h22
  · exact hfin _ _ _ _ _ _ _ _ _ _ hp1 hm1 hp2 hm2 h23
  · rw [add_comm]; exact hfin _ _ _ _ _ _ _ _ _ _ hp0 hm0 hp2 hm2 h13
  · rw [add_comm]; exact hfin _ _ _ _ _ _ _ _ _ _ hp1 hm1 hp2 hm2 h23
  · exact hfin _ _ _ _ _ _ _ _ _ _ hp2 hm2 hp2 hm2 h33

end SingmastersConjecture
