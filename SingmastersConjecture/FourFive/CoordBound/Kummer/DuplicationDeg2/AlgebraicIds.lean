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
public import SingmastersConjecture.FourFive.CoordBound.Defs

/-!
# Degree-2 Kummer Duplication Algebraic Identities (Pillar 5)

Proves `kummer45_dup_deg2_algebraic_ids`: the 5 polynomial identities relating the degree-2
Cantor doubling parameters to `kummerDup45` and `kummerQuartic45`.
-/

@[expose] public section

namespace SingmastersConjecture

abbrev dupAlg_HP1 := List ℤ
abbrev dupAlg_HP2 := List dupAlg_HP1

def dupAlg_add1 : dupAlg_HP1 → dupAlg_HP1 → dupAlg_HP1
  | [], q => q
  | p, [] => p
  | a :: as, b :: bs => (a + b) :: dupAlg_add1 as bs

def dupAlg_scale1 (c : ℤ) : dupAlg_HP1 → dupAlg_HP1
  | [] => []
  | a :: as => (c * a) :: dupAlg_scale1 c as

def dupAlg_mul1 : dupAlg_HP1 → dupAlg_HP1 → dupAlg_HP1
  | [], _ => []
  | _, [] => []
  | a :: as, q =>
    if a = 0 then 0 :: dupAlg_mul1 as q
    else dupAlg_add1 (dupAlg_scale1 a q) (0 :: dupAlg_mul1 as q)

def dupAlg_add2 : dupAlg_HP2 → dupAlg_HP2 → dupAlg_HP2
  | [], q => q
  | p, [] => p
  | a :: as, b :: bs => dupAlg_add1 a b :: dupAlg_add2 as bs

def dupAlg_scale2 (c : ℤ) : dupAlg_HP2 → dupAlg_HP2
  | [] => []
  | a :: as => dupAlg_scale1 c a :: dupAlg_scale2 c as

def dupAlg_mul2 : dupAlg_HP2 → dupAlg_HP2 → dupAlg_HP2
  | [], _ => []
  | _, [] => []
  | a :: as, q =>
    match a with
    | [] => [] :: dupAlg_mul2 as q
    | _ => dupAlg_add2 (q.map (dupAlg_mul1 a)) ([] :: dupAlg_mul2 as q)

def dupAlg_sub2 (p q : dupAlg_HP2) : dupAlg_HP2 := dupAlg_add2 p (dupAlg_scale2 (-1) q)

def dupAlg_zero1 : dupAlg_HP1 → Bool
  | [] => true
  | a :: as => decide (a = 0) && dupAlg_zero1 as

def dupAlg_zero2 : dupAlg_HP2 → Bool
  | [] => true
  | a :: as => dupAlg_zero1 a && dupAlg_zero2 as

def dupAlg_ev1 (s₁ : ℚ) : dupAlg_HP1 → ℚ
  | [] => 0
  | a :: as => (a : ℚ) + s₁ * dupAlg_ev1 s₁ as

def dupAlg_ev2 (s₁ s₂ : ℚ) : dupAlg_HP2 → ℚ
  | [] => 0
  | a :: as => dupAlg_ev1 s₁ a + s₂ * dupAlg_ev2 s₁ s₂ as

def dupAlg_E1 : dupAlg_HP2 := [[0,2]]
def dupAlg_E2 : dupAlg_HP2 := [[0,0,1],[2]]
def dupAlg_K_0 : dupAlg_HP2 := [[16,100,0,-20],[40,20,-16],[33],[10],[1]]
def dupAlg_K_1 : dupAlg_HP2 := [[-20,-8],[0,10],[0,-2]]
def dupAlg_K_2 : dupAlg_HP2 := [[0,0,1],[-4]]
def dupAlg_D1_0 : dupAlg_HP2 := [[500,128,200,0,20],[400,80,-80,16],[80,-32],[0,-20]]
def dupAlg_D1_1 : dupAlg_HP2 := [[-80,-160,-16],[-32],[20],[8]]
def dupAlg_D1_2 : dupAlg_HP2 := [[],[0,-4]]
def dupAlg_D1_3 : dupAlg_HP2 := [[4]]
def dupAlg_D2_0 : dupAlg_HP2 := [[720,2320,64,-400],[656,1000,-240,40],[480,160,16],[164],[20]]
def dupAlg_D2_1 : dupAlg_HP2 := [[-600,-240,40,16],[-80,64],[0,-60]]
def dupAlg_D2_2 : dupAlg_HP2 := [[16],[-60],[4]]
def dupAlg_D2_3 : dupAlg_HP2 := [[0,4]]
def dupAlg_D3_0 : dupAlg_HP2 := [[-800,-1120,-160,64],[-1320,-128,600],[-600,80,60],[-80,32]]
def dupAlg_D3_1 : dupAlg_HP2 := [[128,600,0,-40],[80,-120,-16],[-32],[-20]]
def dupAlg_D3_2 : dupAlg_HP2 := [[-60,-16]]
def dupAlg_D3_3 : dupAlg_HP2 := [[],[4]]
def dupAlg_D4_0 : dupAlg_HP2 := [[2272,1600,560,0,16],[1120,1320,0,200],[192,200,40],[80,-40],[17]]
def dupAlg_D4_1 : dupAlg_HP2 := [[-1000,-192,-200],[-400,-80,-80],[-40,-48]]
def dupAlg_D4_2 : dupAlg_HP2 := [[40,40],[],[10]]
def dupAlg_D4_4 : dupAlg_HP2 := [[1]]
def dupAlg_Dh_0 : dupAlg_HP2 := [[10,4],[0,-5],[0,1]]
def dupAlg_Dh_1 : dupAlg_HP2 := [[0,0,-1],[4]]
def dupAlg_Wq_0 : dupAlg_HP2 := [[20,0,-12],[58,0,-10],[35,0,2],[6]]
def dupAlg_Wq_1 : dupAlg_HP2 := [[0,10,0,-2],[0,2]]
def dupAlg_Wq_2 : dupAlg_HP2 := [[-1]]
def dupAlg_q1_0 : dupAlg_HP2 := [[0,-40]]
def dupAlg_q2_0 : dupAlg_HP2 := [[-100],[-80]]
def dupAlg_q3_0 : dupAlg_HP2 := [[0,100,0,-60],[0,40]]
def dupAlg_q3_1 : dupAlg_HP2 := [[-40]]
def dupAlg_qW_0 : dupAlg_HP2 := [[0,-25,0,15],[0,-10]]
def dupAlg_q4_0 : dupAlg_HP2 := [[2,0,-5,0,3],[-5,0,1],[-3]]
def dupAlg_q4_1 : dupAlg_HP2 := [[0,4]]
def dupAlg_b20_0 : dupAlg_HP2 := [[0,-25,0,5],[0,-5]]
def dupAlg_b20_1 : dupAlg_HP2 := [[5]]
def dupAlg_b11_0 : dupAlg_HP2 := [[20],[25,0,-10],[5]]
def dupAlg_b11_1 : dupAlg_HP2 := [[0,-5]]
def dupAlg_b02_0 : dupAlg_HP2 := [[25],[],[0,5]]
def dupAlg_b02_1 : dupAlg_HP2 := [[],[5]]
def dupAlg_u3_0 : dupAlg_HP2 := [[],[0,3]]
def dupAlg_u3_1 : dupAlg_HP2 := [[1]]
def dupAlg_v3_0 : dupAlg_HP2 := [[-5,0,3],[-2]]
def dupAlg_v3_1 : dupAlg_HP2 := []
def dupAlg_u2_0 : dupAlg_HP2 := [[],[-5,0,-3],[-2]]
def dupAlg_u2_1 : dupAlg_HP2 := [[0,-2]]
def dupAlg_v2_0 : dupAlg_HP2 := [[0,5,0,-3],[0,-1]]
def dupAlg_v2_1 : dupAlg_HP2 := [[-1]]
def dupAlg_u1_0 : dupAlg_HP2 := [[10],[0,-5,0,2],[0,5]]
def dupAlg_u1_1 : dupAlg_HP2 := [[0,0,1],[5]]
def dupAlg_v1_0 : dupAlg_HP2 := [[0,0,-10,0,2],[-5,0,4],[-2]]
def dupAlg_v1_1 : dupAlg_HP2 := [[0,3]]
def dupAlg_p33_0 : dupAlg_HP2 :=
  [[1250,0,-1500,0,450],[1000,-600,-600,360],[200,-740],[0,-250],[0,-20]]
def dupAlg_p33_1 : dupAlg_HP2 := [[-200,0,120],[-80,0,-200],[50,0,40],[20]]
def dupAlg_p33_2 : dupAlg_HP2 := [[0,0,0,-20],[0,70]]
def dupAlg_p33_3 : dupAlg_HP2 := [[10]]
def dupAlg_p32_0 : dupAlg_HP2 :=
  [[0,-1250,0,1500,0,-450],[500,-250,300,150,-360],[1025,100,565],[705,0,200],[200,0,25],[20]]
def dupAlg_p32_1 : dupAlg_HP2 := [[250,300,-150,-180],[100,250,0,250],[0,-25,0,-50],[0,-20]]
def dupAlg_p32_2 : dupAlg_HP2 := [[-20,0,25,0,25],[-25,0,-90],[-5]]
def dupAlg_p32_3 : dupAlg_HP2 := [[0,-15]]
def dupAlg_p22_0 : dupAlg_HP2 :=
  [[0,0,1250,0,-1500,0,450],[0,-1000,-500,0,300,360],[0,-2700,50,-140],[0,-1670,0,-250],
    [0,-350,0,-20],[0,-20]]
def dupAlg_p22_1 : dupAlg_HP2 :=
  [[0,-500,-400,300,240],[200,100,-800,0,-200],[580,0,-400,0,40],[350,0,60],[60]]
def dupAlg_p22_2 : dupAlg_HP2 := [[50,80,0,-100,0,-20],[0,150,0,50],[0,110]]
def dupAlg_p22_3 : dupAlg_HP2 := [[0,0,20],[10]]
def dupAlg_p31_0 : dupAlg_HP2 :=
  [[-1000,0,3100,0,-2000,0,300],[-400,500,-1000,-1100,400,240],[250,25,-650,85],[100,-695,0,-150],
    [0,-350,0,-15],[0,-40]]
def dupAlg_p31_1 : dupAlg_HP2 :=
  [[0,-1000,-300,400,100],[-600,0,770,0,-150],[-740,0,-375,0,30],[-250,0,80],[-20]]
def dupAlg_p31_2 : dupAlg_HP2 := [[100,60,0,25,0,-15],[0,-225,0,20],[0,165]]
def dupAlg_p31_3 : dupAlg_HP2 := [[0,0,-5],[50]]
def dupAlg_p21_0 : dupAlg_HP2 :=
  [[0,1000,0,-3100,0,2000,0,-300],[0,2300,500,2000,900,-700,-240],[500,1250,275,150,-285],
    [1025,250,1110,0,150],[705,0,450,0,15],[200,0,45],[20]]
def dupAlg_p21_1 : dupAlg_HP2 :=
  [[-200,0,2000,500,-600,-140],[-500,500,-300,-950,0,150],[-150,1510,0,575,0,-30],[0,325,0,-90],
    [0,-40]]
def dupAlg_p21_2 : dupAlg_HP2 := [[0,-300,-140,0,-25,0,15],[-100,0,500,0,-15],[-325,0,-195],[-105]]
def dupAlg_p21_3 : dupAlg_HP2 := [[0,0,0,15],[0,-105]]

set_option maxHeartbeats 4000000 in
-- Ported proof from LEMMA graph requires >200k heartbeats
/-- Algebraic identities underlying degree-2 Kummer duplication on `MumfordRed45`. -/
theorem kummer45_dup_deg2_algebraic_ids (s₁ s₂ b₁ b₀ x₄ : ℚ)
    (hR1 : 2 * b₁ * b₀ =
      5 * s₁ ^ 4 - 15 * s₁ ^ 2 * s₂ - 25 * s₁ ^ 2 + 5 * s₂ ^ 2 + 25 * s₂ + 20 - s₁ * b₁ ^ 2)
    (hR0 : b₀ ^ 2 =
      -5 * s₁ ^ 3 * s₂ + 10 * s₁ * s₂ ^ 2 + 25 * s₁ * s₂ + 25 + s₂ * b₁ ^ 2)
    (hb1sq : b₁ ^ 2 = 5 * (x₄ + s₁ * (s₁ ^ 2 - s₂ - 5)))
    (hK : kummerQuartic45 ![1, s₁, s₂, 5 * x₄] = 0) :
    let N_b : ℚ := b₁ ^ 2 * s₂ + b₁ * b₀ * s₁ + b₀ ^ 2
    let D_h : ℚ := 2 * N_b
    let c₃ : ℚ :=
      15 * b₀ * s₁ ^ 2 - 10 * b₀ * s₂ - 25 * b₀ + b₁ ^ 3 - 5 * b₁ * s₁ ^ 3 +
        20 * b₁ * s₁ * s₂ + 25 * b₁ * s₁
    let c₂ : ℚ :=
      -b₀ * b₁ ^ 2 - 10 * b₀ * s₁ ^ 3 - 10 * b₀ * s₁ * s₂ - 2 * b₁ ^ 3 * s₁ +
        10 * b₁ * s₁ ^ 4 - 25 * b₁ * s₁ ^ 2 * s₂ - 50 * b₁ * s₁ ^ 2 -
        10 * b₁ * s₂ ^ 2 - 25 * b₁ * s₂
    let c₁ : ℚ :=
      2 * b₀ ^ 2 * b₁ + 3 * b₀ * b₁ ^ 2 * s₁ - 5 * b₀ * s₁ ^ 4 + 35 * b₀ * s₁ ^ 2 * s₂ +
        25 * b₀ * s₁ ^ 2 - 10 * b₀ * s₂ ^ 2 - 25 * b₀ * s₂ + b₁ ^ 3 * s₁ ^ 2 +
        3 * b₁ ^ 3 * s₂ - 5 * b₁ * s₁ ^ 5 + 25 * b₁ * s₁ ^ 3 + 30 * b₁ * s₁ * s₂ ^ 2 +
        50 * b₁ * s₁ * s₂
    let E₁ : ℚ := 2 * s₁
    let E₂ : ℚ := s₁ ^ 2 + 2 * s₂
    let z₁ : ℚ := c₃ ^ 2
    let z₂ : ℚ := 5 * D_h ^ 2 - 2 * c₃ * c₂ - E₁ * c₃ ^ 2
    let z₃ : ℚ := c₂ ^ 2 + 2 * c₃ * c₁ - E₁ * z₂ - E₂ * c₃ ^ 2
    let W : ℚ := E₁ * c₂ * c₃ + E₂ * c₃ ^ 2 - c₁ * c₃ + c₂ ^ 2
    let rest : ℚ :=
      -E₁ * E₂ * c₃ ^ 2 - E₁ * c₂ ^ 2 - 5 * E₁ * c₃ ^ 2 + 5 * E₂ * D_h ^ 2 -
        4 * E₂ * c₂ * c₃ + 25 * D_h ^ 2 + 2 * c₁ * c₂ - 10 * c₂ * c₃
    let Dh_small : ℚ := -s₁ ^ 2 * x₄ + s₁ * s₂ ^ 2 - 5 * s₁ * s₂ + 4 * s₁ + 4 * s₂ * x₄ + 10
    let W_quot : ℚ :=
      -2 * s₁ ^ 3 * x₄ + 2 * s₁ ^ 2 * s₂ ^ 2 - 10 * s₁ ^ 2 * s₂ - 12 * s₁ ^ 2 +
        2 * s₁ * s₂ * x₄ + 10 * s₁ * x₄ + 6 * s₂ ^ 3 + 35 * s₂ ^ 2 + 58 * s₂ - x₄ ^ 2 + 20
    D_h = 5 * Dh_small ∧
    4 * z₁ = kummerDup45 ![1, s₁, s₂, 5 * x₄] 0 ∧
    4 * z₂ = kummerDup45 ![1, s₁, s₂, 5 * x₄] 1 ∧
    4 * z₃ = kummerDup45 ![1, s₁, s₂, 5 * x₄] 2 ∧
    2 * W = 125 * Dh_small * W_quot ∧
    20 * rest = kummerDup45 ![1, s₁, s₂, 5 * x₄] 3 - 625 * W_quot ^ 2 :=
  by
  intro N_b D_h c₃ c₂ c₁ E₁ E₂ z₁ z₂ z₃ W rest Dh_small W_quot
  set A₁ : ℚ := 5 * s₁ ^ 4 - 15 * s₁ ^ 2 * s₂ - 25 * s₁ ^ 2 + 5 * s₂ ^ 2 + 25 * s₂ + 20
  set A₀ : ℚ := -5 * s₁ ^ 3 * s₂ + 10 * s₁ * s₂ ^ 2 + 25 * s₁ * s₂ + 25
  set B₂₀ : ℚ := 5 * (x₄ + s₁ * (s₁ ^ 2 - s₂ - 5))
  set B₁₁ : ℚ := A₁ - s₁ * B₂₀
  set B₀₂ : ℚ := A₀ + s₂ * B₂₀
  have hb20 : b₁ ^ 2 = B₂₀ := hb1sq
  have hb11 : 2 * b₁ * b₀ = B₁₁ := by dsimp only [B₁₁, A₁, B₂₀]; linear_combination hR1 - s₁ * hb1sq
  have hb02 : b₀ ^ 2 = B₀₂ := by dsimp only [B₀₂, A₀, B₂₀]; linear_combination hR0 + s₂ * hb1sq
  set u₃ : ℚ := 3 * s₁ * s₂ + x₄
  set v₃ : ℚ := 3 * s₁ ^ 2 - 2 * s₂ - 5
  set u₂ : ℚ := -3 * s₁ ^ 2 * s₂ - 2 * s₁ * x₄ - 2 * s₂ ^ 2 - 5 * s₂
  set v₂ : ℚ := -3 * s₁ ^ 3 - s₁ * s₂ + 5 * s₁ - x₄
  set u₁ : ℚ := 2 * s₁ ^ 3 * s₂ + s₁ ^ 2 * x₄ + 5 * s₁ * s₂ ^ 2 - 5 * s₁ * s₂ + 5 * s₂ * x₄ + 10
  set v₁ : ℚ := 2 * s₁ ^ 4 + 4 * s₁ ^ 2 * s₂ - 10 * s₁ ^ 2 + 3 * s₁ * x₄ - 2 * s₂ ^ 2 - 5 * s₂
  set c₃s : ℚ := u₃ * b₁ + v₃ * b₀
  set c₂s : ℚ := u₂ * b₁ + v₂ * b₀
  set c₁s : ℚ := u₁ * b₁ + v₁ * b₀
  have hc3 : c₃ = 5 * c₃s := by dsimp only [c₃, c₃s, u₃, v₃]; linear_combination b₁ * hb1sq
  have hc2 : c₂ = 5 * c₂s := by
    dsimp only [c₂, c₂s, u₂, v₂]; linear_combination -(b₀ + 2 * b₁ * s₁) * hb1sq
  have hc1 : c₁ = 5 * c₁s := by
    dsimp only [c₁, c₁s, u₁, v₁]
    linear_combination 2 * b₁ * hR0 + (3 * b₀ * s₁ + b₁ * s₁ ^ 2 + 5 * b₁ * s₂) * hb1sq
  have hDh : D_h = 5 * Dh_small := by
    dsimp only [D_h, N_b, Dh_small]
    linear_combination s₁ * hR1 + 2 * hR0 + (4 * s₂ - s₁ ^ 2) * hb1sq
  have hmul_b : ∀ u_a v_a u_b v_b : ℚ,
      2 * (u_a * b₁ + v_a * b₀) * (u_b * b₁ + v_b * b₀) =
      2 * u_a * u_b * B₂₀ + (u_a * v_b + v_a * u_b) * B₁₁ + 2 * v_a * v_b * B₀₂ := by
    intro u_a v_a u_b v_b
    linear_combination 2 * u_a * u_b * hb20 + (u_a * v_b + v_a * u_b) * hb11 + 2 * v_a * v_b * hb02
  set p₃₃ : ℚ := 2 * u₃ * u₃ * B₂₀ + (u₃ * v₃ + v₃ * u₃) * B₁₁ + 2 * v₃ * v₃ * B₀₂
  set p₃₂ : ℚ := 2 * u₃ * u₂ * B₂₀ + (u₃ * v₂ + v₃ * u₂) * B₁₁ + 2 * v₃ * v₂ * B₀₂
  set p₂₂ : ℚ := 2 * u₂ * u₂ * B₂₀ + (u₂ * v₂ + v₂ * u₂) * B₁₁ + 2 * v₂ * v₂ * B₀₂
  set p₃₁ : ℚ := 2 * u₃ * u₁ * B₂₀ + (u₃ * v₁ + v₃ * u₁) * B₁₁ + 2 * v₃ * v₁ * B₀₂
  set p₂₁ : ℚ := 2 * u₂ * u₁ * B₂₀ + (u₂ * v₁ + v₂ * u₁) * B₁₁ + 2 * v₂ * v₁ * B₀₂
  have hp33 : 2 * c₃s ^ 2 = p₃₃ := by dsimp only [c₃s, p₃₃]; linear_combination hmul_b u₃ v₃ u₃ v₃
  have hp32 : 2 * c₃s * c₂s = p₃₂ := by
    dsimp only [c₃s, c₂s, p₃₂]; linear_combination hmul_b u₃ v₃ u₂ v₂
  have hp22 : 2 * c₂s ^ 2 = p₂₂ := by dsimp only [c₂s, p₂₂]; linear_combination hmul_b u₂ v₂ u₂ v₂
  have hp31 : 2 * c₃s * c₁s = p₃₁ := by
    dsimp only [c₃s, c₁s, p₃₁]; linear_combination hmul_b u₃ v₃ u₁ v₁
  have hp21 : 2 * c₂s * c₁s = p₂₁ := by
    dsimp only [c₂s, c₁s, p₂₁]; linear_combination hmul_b u₂ v₂ u₁ v₁
  have hz1_red : 4 * z₁ = 25 * (2 * p₃₃) := by
    dsimp only [z₁]; rw [hc3]; linear_combination 50 * hp33
  have hz2_red : 4 * z₂ = 25 * (2 * (10 * Dh_small ^ 2 - 2 * p₃₂ - E₁ * p₃₃)) := by
    dsimp only [z₂]; rw [hDh, hc3, hc2]; linear_combination -100 * hp32 - 50 * E₁ * hp33
  have hz3_red : 4 * z₃ = 25 * (2 * (p₂₂ + 2 * p₃₁ - E₁ * (10 * Dh_small ^ 2 - 2 * p₃₂ -
      E₁ * p₃₃) - E₂ * p₃₃)) := by
    dsimp only [z₃]; rw [hc3, hc2, hc1]
    linear_combination 50 * hp22 + 100 * hp31 - E₁ * hz2_red - 50 * E₂ * hp33
  have hW_red : 2 * W = 25 * (E₁ * p₃₂ + E₂ * p₃₃ - p₃₁ + p₂₂) := by
    dsimp only [W]; rw [hc3, hc2, hc1]
    linear_combination 25 * E₁ * hp32 + 25 * E₂ * hp33 - 25 * hp31 + 25 * hp22
  set rest_s : ℚ :=
    -E₁ * E₂ * c₃s ^ 2 - E₁ * c₂s ^ 2 - 5 * E₁ * c₃s ^ 2 + 5 * E₂ * Dh_small ^ 2 -
      4 * E₂ * c₂s * c₃s + 25 * Dh_small ^ 2 + 2 * c₁s * c₂s - 10 * c₂s * c₃s
  have hrest_scale : rest = 25 * rest_s := by
    dsimp only [rest, rest_s]; rw [hc3, hc2, hc1, hDh]; ring
  set R_elim : ℚ :=
    -E₁ * E₂ * p₃₃ - E₁ * p₂₂ - 5 * E₁ * p₃₃ + 10 * E₂ * Dh_small ^ 2 -
      4 * E₂ * p₃₂ + 50 * Dh_small ^ 2 + 2 * p₂₁ - 10 * p₃₂
  have hrest_elim : 2 * rest_s = R_elim := by
    dsimp only [rest_s, R_elim]
    linear_combination -E₁ * E₂ * hp33 - E₁ * hp22 - 5 * E₁ * hp33 - 4 * E₂ * hp32 +
      2 * hp21 - 10 * hp32
  let ev := dupAlg_ev2 s₁ s₂
  set K_red : ℚ := ev dupAlg_K_0 + ev dupAlg_K_1 * x₄ + ev dupAlg_K_2 * x₄ ^ 2
  set D₁_red : ℚ := ev dupAlg_D1_0 + ev dupAlg_D1_1 * x₄ + ev dupAlg_D1_2 * x₄ ^ 2 +
      ev dupAlg_D1_3 * x₄ ^ 3
  set D₂_red : ℚ := ev dupAlg_D2_0 + ev dupAlg_D2_1 * x₄ + ev dupAlg_D2_2 * x₄ ^ 2 +
      ev dupAlg_D2_3 * x₄ ^ 3
  set D₃_red : ℚ := ev dupAlg_D3_0 + ev dupAlg_D3_1 * x₄ + ev dupAlg_D3_2 * x₄ ^ 2 +
      ev dupAlg_D3_3 * x₄ ^ 3
  set D₄_red : ℚ := ev dupAlg_D4_0 + ev dupAlg_D4_1 * x₄ + ev dupAlg_D4_2 * x₄ ^ 2 +
      ev dupAlg_D4_4 * x₄ ^ 4
  have hK_br : kummerQuartic45 ![1, s₁, s₂, 5 * x₄] = 25 * K_red := by
    simp only [kummerQuartic45, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.tail_cons, Matrix.head_cons]
    dsimp only [K_red, ev, dupAlg_K_0, dupAlg_K_1, dupAlg_K_2, dupAlg_ev2,
      dupAlg_ev1]; push_cast; ring
  have hKr : K_red = 0 := by linarith only [hK, hK_br]
  have hD1_br : kummerDup45 ![1, s₁, s₂, 5 * x₄] 0 = 125 * D₁_red := by
    simp only [kummerDup45, kummerBiquad45, kummerM14_45, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.tail_cons, Matrix.head_cons]
    dsimp only [D₁_red, ev, dupAlg_D1_0, dupAlg_D1_1, dupAlg_D1_2, dupAlg_D1_3, dupAlg_ev2,
      dupAlg_ev1]; push_cast; ring
  have hD2_br : kummerDup45 ![1, s₁, s₂, 5 * x₄] 1 = 125 * D₂_red - 50 * kummerQuartic45 ![1, s₁,
      s₂, 5 * x₄] := by
    simp only [kummerDup45, kummerBiquad45, kummerM24_45, kummerQuartic45, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.tail_cons,
        Matrix.head_cons]
    dsimp only [D₂_red, ev, dupAlg_D2_0, dupAlg_D2_1, dupAlg_D2_2, dupAlg_D2_3, dupAlg_ev2,
      dupAlg_ev1]; push_cast; ring
  have hD2_eq : kummerDup45 ![1, s₁, s₂, 5 * x₄] 1 = 125 * D₂_red := by
    linear_combination hD2_br - 50 * hK
  have hD3_br : kummerDup45 ![1, s₁, s₂, 5 * x₄] 2 = 125 * D₃_red := by
    simp only [kummerDup45, kummerBiquad45, kummerM34_45, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.tail_cons, Matrix.head_cons]
    dsimp only [D₃_red, ev, dupAlg_D3_0, dupAlg_D3_1, dupAlg_D3_2, dupAlg_D3_3, dupAlg_ev2,
      dupAlg_ev1]; push_cast; ring
  have hD4_br : kummerDup45 ![1, s₁, s₂, 5 * x₄] 3 = 625 * D₄_red := by
    simp only [kummerDup45, kummerBiquad45, kummerM44_45, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.tail_cons, Matrix.head_cons]
    dsimp only [D₄_red, ev, dupAlg_D4_0, dupAlg_D4_1, dupAlg_D4_2, dupAlg_D4_4, dupAlg_ev2,
      dupAlg_ev1]; push_cast; ring
  have h_poly_ids :
      2 * p₃₃ - 5 * D₁_red = (-40 * s₁) * K_red ∧
      2 * (10 * Dh_small ^ 2 - 2 * p₃₂ - E₁ * p₃₃) - 5 * D₂_red = (-80 * s₂ - 100) * K_red ∧
      2 * (p₂₂ + 2 * p₃₁ - E₁ * (10 * Dh_small ^ 2 - 2 * p₃₂ - E₁ * p₃₃) - E₂ * p₃₃) - 5 * D₃_red =
        (-60 * s₁ ^ 3 + 40 * s₁ * s₂ + 100 * s₁ - 40 * x₄) * K_red ∧
      (E₁ * p₃₂ + E₂ * p₃₃ - p₃₁ + p₂₂) - 5 * Dh_small * W_quot =
        5 * s₁ * (3 * s₁ ^ 2 - 2 * s₂ - 5) * K_red ∧
      2 * R_elim - 5 * (D₄_red - W_quot ^ 2) =
        20 * (3 * s₁ ^ 4 + s₁ ^ 2 * s₂ - 5 * s₁ ^ 2 + 4 * s₁ * x₄ - 3 * s₂ ^ 2 - 5 * s₂ +
          2) * K_red := by
    clear hR1 hR0 hb1sq hK hK_br hKr hD1_br hD2_br hD2_eq hD3_br hD4_br hb20 hb11 hb02 hc3 hc2 hc1
      hDh hmul_b hp33 hp32 hp22 hp31 hp21 hz1_red hz2_red hz3_red hW_red hrest_scale hrest_elim
      rest_s rest W z₃ z₂ z₁ c₁s c₂s c₃s c₁ c₂ c₃ D_h N_b b₁ b₀
    have hev1_add : ∀ p q : dupAlg_HP1, dupAlg_ev1 s₁ (dupAlg_add1 p q) =
        dupAlg_ev1 s₁ p + dupAlg_ev1 s₁ q := by
      intro p; induction p with
      | nil => intro q; simp [dupAlg_add1, dupAlg_ev1]
      | cons a as ih => intro q; cases q with
        | nil => simp [dupAlg_add1, dupAlg_ev1]
        | cons b bs => simp only [dupAlg_add1, dupAlg_ev1, ih, Int.cast_add]; ring
    have hev1_scale : ∀ (c : ℤ) (p : dupAlg_HP1), dupAlg_ev1 s₁ (dupAlg_scale1 c p) =
        (c : ℚ) * dupAlg_ev1 s₁ p := by
      intro c p; induction p with
      | nil => simp [dupAlg_scale1, dupAlg_ev1]
      | cons a as ih => simp only [dupAlg_scale1, dupAlg_ev1, ih, Int.cast_mul]; ring
    have hev1_mul : ∀ p q : dupAlg_HP1, dupAlg_ev1 s₁ (dupAlg_mul1 p q) =
        dupAlg_ev1 s₁ p * dupAlg_ev1 s₁ q := by
      intro p; induction p with
      | nil => intro q; simp [dupAlg_mul1, dupAlg_ev1]
      | cons a as ih => intro q; cases q with
        | nil => simp [dupAlg_mul1, dupAlg_ev1]
        | cons b bs =>
          by_cases ha : a = 0
          · simp only [dupAlg_mul1, ha, ↓reduceIte, dupAlg_ev1, ih, Int.cast_zero]; ring
          · simp only [dupAlg_mul1, if_neg ha, hev1_add, hev1_scale, dupAlg_ev1, ih,
              Int.cast_zero]; ring
    have hev1_zero : ∀ p : dupAlg_HP1, dupAlg_zero1 p = true → dupAlg_ev1 s₁ p = 0 := by
      intro p; induction p with
      | nil => intro _; rfl
      | cons a as ih =>
        intro h; simp only [dupAlg_zero1, Bool.and_eq_true, decide_eq_true_eq] at h
        simp only [dupAlg_ev1, h.1, ih h.2, Int.cast_zero, mul_zero, add_zero]
    have hev2_add : ∀ p q : dupAlg_HP2, dupAlg_ev2 s₁ s₂ (dupAlg_add2 p q) =
        dupAlg_ev2 s₁ s₂ p + dupAlg_ev2 s₁ s₂ q := by
      intro p; induction p with
      | nil => intro q; simp [dupAlg_add2, dupAlg_ev2]
      | cons a as ih => intro q; cases q with
        | nil => simp [dupAlg_add2, dupAlg_ev2]
        | cons b bs => simp only [dupAlg_add2, dupAlg_ev2, hev1_add, ih]; ring
    have hev2_scale : ∀ (c : ℤ) (p : dupAlg_HP2), dupAlg_ev2 s₁ s₂ (dupAlg_scale2 c p) =
        (c : ℚ) * dupAlg_ev2 s₁ s₂ p := by
      intro c p; induction p with
      | nil => simp [dupAlg_scale2, dupAlg_ev2]
      | cons a as ih => simp only [dupAlg_scale2, dupAlg_ev2, hev1_scale, ih]; ring
    have hev2_sub : ∀ p q : dupAlg_HP2, dupAlg_ev2 s₁ s₂ (dupAlg_sub2 p q) =
        dupAlg_ev2 s₁ s₂ p - dupAlg_ev2 s₁ s₂ q := by
      intro p q; simp only [dupAlg_sub2, hev2_add, hev2_scale, Int.cast_neg, Int.cast_one]; ring
    have hev2_map : ∀ (a : dupAlg_HP1) (q : dupAlg_HP2),
        dupAlg_ev2 s₁ s₂ (q.map (dupAlg_mul1 a)) = dupAlg_ev1 s₁ a * dupAlg_ev2 s₁ s₂ q := by
      intro a q; induction q with
      | nil => simp [dupAlg_ev2]
      | cons b bs ih => simp only [List.map_cons, dupAlg_ev2, hev1_mul, ih]; ring
    have hev2_mul : ∀ p q : dupAlg_HP2, dupAlg_ev2 s₁ s₂ (dupAlg_mul2 p q) =
        dupAlg_ev2 s₁ s₂ p * dupAlg_ev2 s₁ s₂ q := by
      intro p; induction p with
      | nil => intro q; simp [dupAlg_mul2, dupAlg_ev2]
      | cons a as ih => intro q; cases q with
        | nil => simp [dupAlg_mul2, dupAlg_ev2]
        | cons b bs => cases a with
          | nil => simp only [dupAlg_mul2, dupAlg_ev2, dupAlg_ev1, ih]; ring
          | cons hd tl =>
            simp only [dupAlg_mul2, hev2_add, hev2_map, dupAlg_ev2, dupAlg_ev1, ih]; ring
    have hev2_zero : ∀ p : dupAlg_HP2, dupAlg_zero2 p = true → dupAlg_ev2 s₁ s₂ p = 0 := by
      intro p; induction p with
      | nil => intro _; rfl
      | cons a as ih =>
        intro h; simp only [dupAlg_zero2, Bool.and_eq_true] at h
        rw [dupAlg_ev2, hev1_zero a h.1, ih h.2]; ring
    have hpair_x4_id : ∀ (x ua0 ua1 va0 va1 ub0 ub1 vb0 vb1 b20 b21 b10 b11 b00 b01 : ℚ),
        2 * (ua0 + ua1 * x) * (ub0 + ub1 * x) * (b20 + b21 * x) +
        ((ua0 + ua1 * x) * (vb0 + vb1 * x) + (va0 + va1 * x) * (ub0 + ub1 * x)) * (b10 + b11 * x) +
        2 * (va0 + va1 * x) * (vb0 + vb1 * x) * (b00 + b01 * x) =
        (2 * ua0 * ub0 * b20 + (ua0 * vb0 + va0 * ub0) * b10 + 2 * va0 * vb0 * b00) +
        (2 * (ua0 * ub0 * b21 + (ua0 * ub1 + ua1 * ub0) * b20) +
          ((ua0 * vb0 + va0 * ub0) * b11 + (ua0 * vb1 + ua1 * vb0 + va0 * ub1 + va1 * ub0) * b10) +
          2 * (va0 * vb0 * b01 + (va0 * vb1 + va1 * vb0) * b00)) * x +
        (2 * ((ua0 * ub1 + ua1 * ub0) * b21 + ua1 * ub1 * b20) +
          ((ua0 * vb1 + ua1 * vb0 + va0 * ub1 + va1 * ub0) * b11 + (ua1 * vb1 + va1 * ub1) * b10) +
          2 * ((va0 * vb1 + va1 * vb0) * b01 + va1 * vb1 * b00)) * x ^ 2 +
        (2 * ua1 * ub1 * b21 + (ua1 * vb1 + va1 * ub1) * b11 + 2 * va1 * vb1 * b01) * x ^ 3 := by
      intro x ua0 ua1 va0 va1 ub0 ub1 vb0 vb1 b20 b21 b10 b11 b00 b01; ring
    have hE1_ev : E₁ = ev dupAlg_E1 := by
      dsimp only [E₁, ev, dupAlg_E1, dupAlg_ev2, dupAlg_ev1]; push_cast; ring
    have hE2_ev : E₂ = ev dupAlg_E2 := by
      dsimp only [E₂, ev, dupAlg_E2, dupAlg_ev2, dupAlg_ev1]; push_cast; ring
    have hB20 : B₂₀ = ev dupAlg_b20_0 + ev dupAlg_b20_1 * x₄ := by
      dsimp only [B₂₀, ev, dupAlg_b20_0, dupAlg_b20_1, dupAlg_ev2, dupAlg_ev1]; push_cast; ring
    have hB11 : B₁₁ = ev dupAlg_b11_0 + ev dupAlg_b11_1 * x₄ := by
      dsimp only [B₁₁, A₁, B₂₀, ev, dupAlg_b11_0, dupAlg_b11_1, dupAlg_ev2,
      dupAlg_ev1]; push_cast; ring
    have hB02 : B₀₂ = ev dupAlg_b02_0 + ev dupAlg_b02_1 * x₄ := by
      dsimp only [B₀₂, A₀, B₂₀, ev, dupAlg_b02_0, dupAlg_b02_1, dupAlg_ev2,
      dupAlg_ev1]; push_cast; ring
    have hu3 : u₃ = ev dupAlg_u3_0 + ev dupAlg_u3_1 * x₄ := by
      dsimp only [u₃, ev, dupAlg_u3_0, dupAlg_u3_1, dupAlg_ev2, dupAlg_ev1]; push_cast; ring
    have hv3 : v₃ = ev dupAlg_v3_0 + ev dupAlg_v3_1 * x₄ := by
      dsimp only [v₃, ev, dupAlg_v3_0, dupAlg_v3_1, dupAlg_ev2, dupAlg_ev1]; push_cast; ring
    have hu2 : u₂ = ev dupAlg_u2_0 + ev dupAlg_u2_1 * x₄ := by
      dsimp only [u₂, ev, dupAlg_u2_0, dupAlg_u2_1, dupAlg_ev2, dupAlg_ev1]; push_cast; ring
    have hv2 : v₂ = ev dupAlg_v2_0 + ev dupAlg_v2_1 * x₄ := by
      dsimp only [v₂, ev, dupAlg_v2_0, dupAlg_v2_1, dupAlg_ev2, dupAlg_ev1]; push_cast; ring
    have hu1 : u₁ = ev dupAlg_u1_0 + ev dupAlg_u1_1 * x₄ := by
      dsimp only [u₁, ev, dupAlg_u1_0, dupAlg_u1_1, dupAlg_ev2, dupAlg_ev1]; push_cast; ring
    have hv1 : v₁ = ev dupAlg_v1_0 + ev dupAlg_v1_1 * x₄ := by
      dsimp only [v₁, ev, dupAlg_v1_0, dupAlg_v1_1, dupAlg_ev2, dupAlg_ev1]; push_cast; ring
    have h_p33_split : p₃₃ = ev dupAlg_p33_0 + ev dupAlg_p33_1 * x₄ + ev dupAlg_p33_2 * x₄ ^ 2 +
        ev dupAlg_p33_3 * x₄ ^ 3 := by
      have h0 : 2 * ev dupAlg_u3_0 * ev dupAlg_u3_0 * ev dupAlg_b20_0 +
          (ev dupAlg_u3_0 * ev dupAlg_v3_0 + ev dupAlg_v3_0 * ev dupAlg_u3_0) * ev dupAlg_b11_0 +
          2 * ev dupAlg_v3_0 * ev dupAlg_v3_0 * ev dupAlg_b02_0 = ev dupAlg_p33_0 := by
        have hc : dupAlg_zero2 (dupAlg_sub2 (dupAlg_add2 (dupAlg_add2 (dupAlg_scale2 (2)
            (dupAlg_mul2 (dupAlg_mul2 dupAlg_u3_0 dupAlg_u3_0) dupAlg_b20_0)) (dupAlg_mul2
            (dupAlg_add2 (dupAlg_mul2 dupAlg_u3_0 dupAlg_v3_0) (dupAlg_mul2 dupAlg_v3_0
            dupAlg_u3_0)) dupAlg_b11_0)) (dupAlg_scale2 (2) (dupAlg_mul2 (dupAlg_mul2 dupAlg_v3_0
            dupAlg_v3_0) dupAlg_b02_0))) dupAlg_p33_0) = true := rfl
        have he := hev2_zero _ hc
        simp only [hev2_sub, hev2_add, hev2_scale, hev2_mul] at he
        push_cast at he
        linarith only [he]
      have h1 : 2 * (ev dupAlg_u3_0 * ev dupAlg_u3_0 * ev dupAlg_b20_1 +
          (ev dupAlg_u3_0 * ev dupAlg_u3_1 + ev dupAlg_u3_1 * ev dupAlg_u3_0) * ev dupAlg_b20_0) +
          ((ev dupAlg_u3_0 * ev dupAlg_v3_0 + ev dupAlg_v3_0 * ev dupAlg_u3_0) * ev dupAlg_b11_1 +
          (ev dupAlg_u3_0 * ev dupAlg_v3_1 + ev dupAlg_u3_1 * ev dupAlg_v3_0 +
          ev dupAlg_v3_0 * ev dupAlg_u3_1 + ev dupAlg_v3_1 * ev dupAlg_u3_0) * ev dupAlg_b11_0) +
          2 * (ev dupAlg_v3_0 * ev dupAlg_v3_0 * ev dupAlg_b02_1 +
          (ev dupAlg_v3_0 * ev dupAlg_v3_1 + ev dupAlg_v3_1 * ev dupAlg_v3_0) * ev dupAlg_b02_0) =
          ev dupAlg_p33_1 := by
        have hc : dupAlg_zero2 (dupAlg_sub2 (dupAlg_add2 (dupAlg_add2 (dupAlg_scale2 (2)
            (dupAlg_add2 (dupAlg_mul2 (dupAlg_mul2 dupAlg_u3_0 dupAlg_u3_0) dupAlg_b20_1)
            (dupAlg_mul2 (dupAlg_add2 (dupAlg_mul2 dupAlg_u3_0 dupAlg_u3_1) (dupAlg_mul2 dupAlg_u3_1
            dupAlg_u3_0)) dupAlg_b20_0))) (dupAlg_add2 (dupAlg_mul2 (dupAlg_add2 (dupAlg_mul2
            dupAlg_u3_0 dupAlg_v3_0) (dupAlg_mul2 dupAlg_v3_0 dupAlg_u3_0)) dupAlg_b11_1)
            (dupAlg_mul2 (dupAlg_add2 (dupAlg_add2 (dupAlg_mul2 dupAlg_u3_0 dupAlg_v3_1)
            (dupAlg_mul2 dupAlg_u3_1 dupAlg_v3_0)) (dupAlg_add2 (dupAlg_mul2 dupAlg_v3_0
            dupAlg_u3_1) (dupAlg_mul2 dupAlg_v3_1 dupAlg_u3_0))) dupAlg_b11_0))) (dupAlg_scale2 (2)
            (dupAlg_add2 (dupAlg_mul2 (dupAlg_mul2 dupAlg_v3_0 dupAlg_v3_0) dupAlg_b02_1)
            (dupAlg_mul2 (dupAlg_add2 (dupAlg_mul2 dupAlg_v3_0 dupAlg_v3_1) (dupAlg_mul2 dupAlg_v3_1
            dupAlg_v3_0)) dupAlg_b02_0)))) dupAlg_p33_1) = true := rfl
        have he := hev2_zero _ hc
        simp only [hev2_sub, hev2_add, hev2_scale, hev2_mul] at he
        push_cast at he
        linarith only [he]
      have h2 : 2 * ((ev dupAlg_u3_0 * ev dupAlg_u3_1 + ev dupAlg_u3_1 * ev dupAlg_u3_0) *
          ev dupAlg_b20_1 + ev dupAlg_u3_1 * ev dupAlg_u3_1 * ev dupAlg_b20_0) +
          ((ev dupAlg_u3_0 * ev dupAlg_v3_1 + ev dupAlg_u3_1 * ev dupAlg_v3_0 +
          ev dupAlg_v3_0 * ev dupAlg_u3_1 + ev dupAlg_v3_1 * ev dupAlg_u3_0) * ev dupAlg_b11_1 +
          (ev dupAlg_u3_1 * ev dupAlg_v3_1 + ev dupAlg_v3_1 * ev dupAlg_u3_1) * ev dupAlg_b11_0) +
          2 * ((ev dupAlg_v3_0 * ev dupAlg_v3_1 + ev dupAlg_v3_1 * ev dupAlg_v3_0) *
          ev dupAlg_b02_1 + ev dupAlg_v3_1 * ev dupAlg_v3_1 * ev dupAlg_b02_0) = ev dupAlg_p33_2 :=
          by
        have hc : dupAlg_zero2 (dupAlg_sub2 (dupAlg_add2 (dupAlg_add2 (dupAlg_scale2 (2)
            (dupAlg_add2 (dupAlg_mul2 (dupAlg_add2 (dupAlg_mul2 dupAlg_u3_0 dupAlg_u3_1)
            (dupAlg_mul2 dupAlg_u3_1 dupAlg_u3_0)) dupAlg_b20_1) (dupAlg_mul2 (dupAlg_mul2
            dupAlg_u3_1 dupAlg_u3_1) dupAlg_b20_0))) (dupAlg_add2 (dupAlg_mul2 (dupAlg_add2
            (dupAlg_add2 (dupAlg_mul2 dupAlg_u3_0 dupAlg_v3_1) (dupAlg_mul2 dupAlg_u3_1
            dupAlg_v3_0)) (dupAlg_add2 (dupAlg_mul2 dupAlg_v3_0 dupAlg_u3_1) (dupAlg_mul2
            dupAlg_v3_1 dupAlg_u3_0))) dupAlg_b11_1) (dupAlg_mul2 (dupAlg_add2 (dupAlg_mul2
            dupAlg_u3_1 dupAlg_v3_1) (dupAlg_mul2 dupAlg_v3_1 dupAlg_u3_1)) dupAlg_b11_0)))
            (dupAlg_scale2 (2) (dupAlg_add2 (dupAlg_mul2 (dupAlg_add2 (dupAlg_mul2 dupAlg_v3_0
            dupAlg_v3_1) (dupAlg_mul2 dupAlg_v3_1 dupAlg_v3_0)) dupAlg_b02_1) (dupAlg_mul2
            (dupAlg_mul2 dupAlg_v3_1 dupAlg_v3_1) dupAlg_b02_0)))) dupAlg_p33_2) = true := rfl
        have he := hev2_zero _ hc
        simp only [hev2_sub, hev2_add, hev2_scale, hev2_mul] at he
        push_cast at he
        linarith only [he]
      have h3 : 2 * ev dupAlg_u3_1 * ev dupAlg_u3_1 * ev dupAlg_b20_1 +
          (ev dupAlg_u3_1 * ev dupAlg_v3_1 + ev dupAlg_v3_1 * ev dupAlg_u3_1) * ev dupAlg_b11_1 +
          2 * ev dupAlg_v3_1 * ev dupAlg_v3_1 * ev dupAlg_b02_1 = ev dupAlg_p33_3 := by
        have hc : dupAlg_zero2 (dupAlg_sub2 (dupAlg_add2 (dupAlg_add2 (dupAlg_scale2 (2)
            (dupAlg_mul2 (dupAlg_mul2 dupAlg_u3_1 dupAlg_u3_1) dupAlg_b20_1)) (dupAlg_mul2
            (dupAlg_add2 (dupAlg_mul2 dupAlg_u3_1 dupAlg_v3_1) (dupAlg_mul2 dupAlg_v3_1
            dupAlg_u3_1)) dupAlg_b11_1)) (dupAlg_scale2 (2) (dupAlg_mul2 (dupAlg_mul2 dupAlg_v3_1
            dupAlg_v3_1) dupAlg_b02_1))) dupAlg_p33_3) = true := rfl
        have he := hev2_zero _ hc
        simp only [hev2_sub, hev2_add, hev2_scale, hev2_mul] at he
        push_cast at he
        linarith only [he]
      have hraw : p₃₃ =
          (2 * ev dupAlg_u3_0 * ev dupAlg_u3_0 * ev dupAlg_b20_0 +
            (ev dupAlg_u3_0 * ev dupAlg_v3_0 + ev dupAlg_v3_0 * ev dupAlg_u3_0) * ev dupAlg_b11_0 +
            2 * ev dupAlg_v3_0 * ev dupAlg_v3_0 * ev dupAlg_b02_0) +
          (2 * (ev dupAlg_u3_0 * ev dupAlg_u3_0 * ev dupAlg_b20_1 +
            (ev dupAlg_u3_0 * ev dupAlg_u3_1 + ev dupAlg_u3_1 * ev dupAlg_u3_0) * ev dupAlg_b20_0) +
            ((ev dupAlg_u3_0 * ev dupAlg_v3_0 + ev dupAlg_v3_0 * ev dupAlg_u3_0) *
              ev dupAlg_b11_1 + (ev dupAlg_u3_0 * ev dupAlg_v3_1 +
              ev dupAlg_u3_1 * ev dupAlg_v3_0 + ev dupAlg_v3_0 * ev dupAlg_u3_1 +
              ev dupAlg_v3_1 * ev dupAlg_u3_0) * ev dupAlg_b11_0) +
            2 * (ev dupAlg_v3_0 * ev dupAlg_v3_0 * ev dupAlg_b02_1 +
              (ev dupAlg_v3_0 * ev dupAlg_v3_1 + ev dupAlg_v3_1 * ev dupAlg_v3_0) *
              ev dupAlg_b02_0)) * x₄ +
          (2 * ((ev dupAlg_u3_0 * ev dupAlg_u3_1 + ev dupAlg_u3_1 * ev dupAlg_u3_0) *
            ev dupAlg_b20_1 + ev dupAlg_u3_1 * ev dupAlg_u3_1 * ev dupAlg_b20_0) +
            ((ev dupAlg_u3_0 * ev dupAlg_v3_1 + ev dupAlg_u3_1 * ev dupAlg_v3_0 +
              ev dupAlg_v3_0 * ev dupAlg_u3_1 + ev dupAlg_v3_1 * ev dupAlg_u3_0) *
              ev dupAlg_b11_1 + (ev dupAlg_u3_1 * ev dupAlg_v3_1 +
              ev dupAlg_v3_1 * ev dupAlg_u3_1) * ev dupAlg_b11_0) +
            2 * ((ev dupAlg_v3_0 * ev dupAlg_v3_1 + ev dupAlg_v3_1 * ev dupAlg_v3_0) *
              ev dupAlg_b02_1 + ev dupAlg_v3_1 * ev dupAlg_v3_1 * ev dupAlg_b02_0)) * x₄ ^ 2 +
          (2 * ev dupAlg_u3_1 * ev dupAlg_u3_1 * ev dupAlg_b20_1 +
            (ev dupAlg_u3_1 * ev dupAlg_v3_1 + ev dupAlg_v3_1 * ev dupAlg_u3_1) * ev dupAlg_b11_1 +
            2 * ev dupAlg_v3_1 * ev dupAlg_v3_1 * ev dupAlg_b02_1) * x₄ ^ 3 := by
        dsimp only [p₃₃]
        rw [hB20, hB11, hB02, hu3, hv3]
        exact hpair_x4_id _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      rw [hraw, h0, h1, h2, h3]
    have h_p32_split : p₃₂ = ev dupAlg_p32_0 + ev dupAlg_p32_1 * x₄ + ev dupAlg_p32_2 * x₄ ^ 2 +
        ev dupAlg_p32_3 * x₄ ^ 3 := by
      have h0 : 2 * ev dupAlg_u3_0 * ev dupAlg_u2_0 * ev dupAlg_b20_0 +
          (ev dupAlg_u3_0 * ev dupAlg_v2_0 + ev dupAlg_v3_0 * ev dupAlg_u2_0) * ev dupAlg_b11_0 +
          2 * ev dupAlg_v3_0 * ev dupAlg_v2_0 * ev dupAlg_b02_0 = ev dupAlg_p32_0 := by
        have hc : dupAlg_zero2 (dupAlg_sub2 (dupAlg_add2 (dupAlg_add2 (dupAlg_scale2 (2)
            (dupAlg_mul2 (dupAlg_mul2 dupAlg_u3_0 dupAlg_u2_0) dupAlg_b20_0)) (dupAlg_mul2
            (dupAlg_add2 (dupAlg_mul2 dupAlg_u3_0 dupAlg_v2_0) (dupAlg_mul2 dupAlg_v3_0
            dupAlg_u2_0)) dupAlg_b11_0)) (dupAlg_scale2 (2) (dupAlg_mul2 (dupAlg_mul2 dupAlg_v3_0
            dupAlg_v2_0) dupAlg_b02_0))) dupAlg_p32_0) = true := rfl
        have he := hev2_zero _ hc
        simp only [hev2_sub, hev2_add, hev2_scale, hev2_mul] at he
        push_cast at he
        linarith only [he]
      have h1 : 2 * (ev dupAlg_u3_0 * ev dupAlg_u2_0 * ev dupAlg_b20_1 +
          (ev dupAlg_u3_0 * ev dupAlg_u2_1 + ev dupAlg_u3_1 * ev dupAlg_u2_0) * ev dupAlg_b20_0) +
          ((ev dupAlg_u3_0 * ev dupAlg_v2_0 + ev dupAlg_v3_0 * ev dupAlg_u2_0) * ev dupAlg_b11_1 +
          (ev dupAlg_u3_0 * ev dupAlg_v2_1 + ev dupAlg_u3_1 * ev dupAlg_v2_0 +
          ev dupAlg_v3_0 * ev dupAlg_u2_1 + ev dupAlg_v3_1 * ev dupAlg_u2_0) * ev dupAlg_b11_0) +
          2 * (ev dupAlg_v3_0 * ev dupAlg_v2_0 * ev dupAlg_b02_1 +
          (ev dupAlg_v3_0 * ev dupAlg_v2_1 + ev dupAlg_v3_1 * ev dupAlg_v2_0) * ev dupAlg_b02_0) =
          ev dupAlg_p32_1 := by
        have hc : dupAlg_zero2 (dupAlg_sub2 (dupAlg_add2 (dupAlg_add2 (dupAlg_scale2 (2)
            (dupAlg_add2 (dupAlg_mul2 (dupAlg_mul2 dupAlg_u3_0 dupAlg_u2_0) dupAlg_b20_1)
            (dupAlg_mul2 (dupAlg_add2 (dupAlg_mul2 dupAlg_u3_0 dupAlg_u2_1) (dupAlg_mul2 dupAlg_u3_1
            dupAlg_u2_0)) dupAlg_b20_0))) (dupAlg_add2 (dupAlg_mul2 (dupAlg_add2 (dupAlg_mul2
            dupAlg_u3_0 dupAlg_v2_0) (dupAlg_mul2 dupAlg_v3_0 dupAlg_u2_0)) dupAlg_b11_1)
            (dupAlg_mul2 (dupAlg_add2 (dupAlg_add2 (dupAlg_mul2 dupAlg_u3_0 dupAlg_v2_1)
            (dupAlg_mul2 dupAlg_u3_1 dupAlg_v2_0)) (dupAlg_add2 (dupAlg_mul2 dupAlg_v3_0
            dupAlg_u2_1) (dupAlg_mul2 dupAlg_v3_1 dupAlg_u2_0))) dupAlg_b11_0))) (dupAlg_scale2 (2)
            (dupAlg_add2 (dupAlg_mul2 (dupAlg_mul2 dupAlg_v3_0 dupAlg_v2_0) dupAlg_b02_1)
            (dupAlg_mul2 (dupAlg_add2 (dupAlg_mul2 dupAlg_v3_0 dupAlg_v2_1) (dupAlg_mul2 dupAlg_v3_1
            dupAlg_v2_0)) dupAlg_b02_0)))) dupAlg_p32_1) = true := rfl
        have he := hev2_zero _ hc
        simp only [hev2_sub, hev2_add, hev2_scale, hev2_mul] at he
        push_cast at he
        linarith only [he]
      have h2 : 2 * ((ev dupAlg_u3_0 * ev dupAlg_u2_1 + ev dupAlg_u3_1 * ev dupAlg_u2_0) *
          ev dupAlg_b20_1 + ev dupAlg_u3_1 * ev dupAlg_u2_1 * ev dupAlg_b20_0) +
          ((ev dupAlg_u3_0 * ev dupAlg_v2_1 + ev dupAlg_u3_1 * ev dupAlg_v2_0 +
          ev dupAlg_v3_0 * ev dupAlg_u2_1 + ev dupAlg_v3_1 * ev dupAlg_u2_0) * ev dupAlg_b11_1 +
          (ev dupAlg_u3_1 * ev dupAlg_v2_1 + ev dupAlg_v3_1 * ev dupAlg_u2_1) * ev dupAlg_b11_0) +
          2 * ((ev dupAlg_v3_0 * ev dupAlg_v2_1 + ev dupAlg_v3_1 * ev dupAlg_v2_0) *
          ev dupAlg_b02_1 + ev dupAlg_v3_1 * ev dupAlg_v2_1 * ev dupAlg_b02_0) = ev dupAlg_p32_2 :=
          by
        have hc : dupAlg_zero2 (dupAlg_sub2 (dupAlg_add2 (dupAlg_add2 (dupAlg_scale2 (2)
            (dupAlg_add2 (dupAlg_mul2 (dupAlg_add2 (dupAlg_mul2 dupAlg_u3_0 dupAlg_u2_1)
            (dupAlg_mul2 dupAlg_u3_1 dupAlg_u2_0)) dupAlg_b20_1) (dupAlg_mul2 (dupAlg_mul2
            dupAlg_u3_1 dupAlg_u2_1) dupAlg_b20_0))) (dupAlg_add2 (dupAlg_mul2 (dupAlg_add2
            (dupAlg_add2 (dupAlg_mul2 dupAlg_u3_0 dupAlg_v2_1) (dupAlg_mul2 dupAlg_u3_1
            dupAlg_v2_0)) (dupAlg_add2 (dupAlg_mul2 dupAlg_v3_0 dupAlg_u2_1) (dupAlg_mul2
            dupAlg_v3_1 dupAlg_u2_0))) dupAlg_b11_1) (dupAlg_mul2 (dupAlg_add2 (dupAlg_mul2
            dupAlg_u3_1 dupAlg_v2_1) (dupAlg_mul2 dupAlg_v3_1 dupAlg_u2_1)) dupAlg_b11_0)))
            (dupAlg_scale2 (2) (dupAlg_add2 (dupAlg_mul2 (dupAlg_add2 (dupAlg_mul2 dupAlg_v3_0
            dupAlg_v2_1) (dupAlg_mul2 dupAlg_v3_1 dupAlg_v2_0)) dupAlg_b02_1) (dupAlg_mul2
            (dupAlg_mul2 dupAlg_v3_1 dupAlg_v2_1) dupAlg_b02_0)))) dupAlg_p32_2) = true := rfl
        have he := hev2_zero _ hc
        simp only [hev2_sub, hev2_add, hev2_scale, hev2_mul] at he
        push_cast at he
        linarith only [he]
      have h3 : 2 * ev dupAlg_u3_1 * ev dupAlg_u2_1 * ev dupAlg_b20_1 +
          (ev dupAlg_u3_1 * ev dupAlg_v2_1 + ev dupAlg_v3_1 * ev dupAlg_u2_1) * ev dupAlg_b11_1 +
          2 * ev dupAlg_v3_1 * ev dupAlg_v2_1 * ev dupAlg_b02_1 = ev dupAlg_p32_3 := by
        have hc : dupAlg_zero2 (dupAlg_sub2 (dupAlg_add2 (dupAlg_add2 (dupAlg_scale2 (2)
            (dupAlg_mul2 (dupAlg_mul2 dupAlg_u3_1 dupAlg_u2_1) dupAlg_b20_1)) (dupAlg_mul2
            (dupAlg_add2 (dupAlg_mul2 dupAlg_u3_1 dupAlg_v2_1) (dupAlg_mul2 dupAlg_v3_1
            dupAlg_u2_1)) dupAlg_b11_1)) (dupAlg_scale2 (2) (dupAlg_mul2 (dupAlg_mul2 dupAlg_v3_1
            dupAlg_v2_1) dupAlg_b02_1))) dupAlg_p32_3) = true := rfl
        have he := hev2_zero _ hc
        simp only [hev2_sub, hev2_add, hev2_scale, hev2_mul] at he
        push_cast at he
        linarith only [he]
      have hraw : p₃₂ =
          (2 * ev dupAlg_u3_0 * ev dupAlg_u2_0 * ev dupAlg_b20_0 +
            (ev dupAlg_u3_0 * ev dupAlg_v2_0 + ev dupAlg_v3_0 * ev dupAlg_u2_0) * ev dupAlg_b11_0 +
            2 * ev dupAlg_v3_0 * ev dupAlg_v2_0 * ev dupAlg_b02_0) +
          (2 * (ev dupAlg_u3_0 * ev dupAlg_u2_0 * ev dupAlg_b20_1 +
            (ev dupAlg_u3_0 * ev dupAlg_u2_1 + ev dupAlg_u3_1 * ev dupAlg_u2_0) * ev dupAlg_b20_0) +
            ((ev dupAlg_u3_0 * ev dupAlg_v2_0 + ev dupAlg_v3_0 * ev dupAlg_u2_0) *
              ev dupAlg_b11_1 + (ev dupAlg_u3_0 * ev dupAlg_v2_1 +
              ev dupAlg_u3_1 * ev dupAlg_v2_0 + ev dupAlg_v3_0 * ev dupAlg_u2_1 +
              ev dupAlg_v3_1 * ev dupAlg_u2_0) * ev dupAlg_b11_0) +
            2 * (ev dupAlg_v3_0 * ev dupAlg_v2_0 * ev dupAlg_b02_1 +
              (ev dupAlg_v3_0 * ev dupAlg_v2_1 + ev dupAlg_v3_1 * ev dupAlg_v2_0) *
              ev dupAlg_b02_0)) * x₄ +
          (2 * ((ev dupAlg_u3_0 * ev dupAlg_u2_1 + ev dupAlg_u3_1 * ev dupAlg_u2_0) *
            ev dupAlg_b20_1 + ev dupAlg_u3_1 * ev dupAlg_u2_1 * ev dupAlg_b20_0) +
            ((ev dupAlg_u3_0 * ev dupAlg_v2_1 + ev dupAlg_u3_1 * ev dupAlg_v2_0 +
              ev dupAlg_v3_0 * ev dupAlg_u2_1 + ev dupAlg_v3_1 * ev dupAlg_u2_0) *
              ev dupAlg_b11_1 + (ev dupAlg_u3_1 * ev dupAlg_v2_1 +
              ev dupAlg_v3_1 * ev dupAlg_u2_1) * ev dupAlg_b11_0) +
            2 * ((ev dupAlg_v3_0 * ev dupAlg_v2_1 + ev dupAlg_v3_1 * ev dupAlg_v2_0) *
              ev dupAlg_b02_1 + ev dupAlg_v3_1 * ev dupAlg_v2_1 * ev dupAlg_b02_0)) * x₄ ^ 2 +
          (2 * ev dupAlg_u3_1 * ev dupAlg_u2_1 * ev dupAlg_b20_1 +
            (ev dupAlg_u3_1 * ev dupAlg_v2_1 + ev dupAlg_v3_1 * ev dupAlg_u2_1) * ev dupAlg_b11_1 +
            2 * ev dupAlg_v3_1 * ev dupAlg_v2_1 * ev dupAlg_b02_1) * x₄ ^ 3 := by
        dsimp only [p₃₂]
        rw [hB20, hB11, hB02, hu3, hv3, hu2, hv2]
        exact hpair_x4_id _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      rw [hraw, h0, h1, h2, h3]
    have h_p22_split : p₂₂ = ev dupAlg_p22_0 + ev dupAlg_p22_1 * x₄ + ev dupAlg_p22_2 * x₄ ^ 2 +
        ev dupAlg_p22_3 * x₄ ^ 3 := by
      have h0 : 2 * ev dupAlg_u2_0 * ev dupAlg_u2_0 * ev dupAlg_b20_0 +
          (ev dupAlg_u2_0 * ev dupAlg_v2_0 + ev dupAlg_v2_0 * ev dupAlg_u2_0) * ev dupAlg_b11_0 +
          2 * ev dupAlg_v2_0 * ev dupAlg_v2_0 * ev dupAlg_b02_0 = ev dupAlg_p22_0 := by
        have hc : dupAlg_zero2 (dupAlg_sub2 (dupAlg_add2 (dupAlg_add2 (dupAlg_scale2 (2)
            (dupAlg_mul2 (dupAlg_mul2 dupAlg_u2_0 dupAlg_u2_0) dupAlg_b20_0)) (dupAlg_mul2
            (dupAlg_add2 (dupAlg_mul2 dupAlg_u2_0 dupAlg_v2_0) (dupAlg_mul2 dupAlg_v2_0
            dupAlg_u2_0)) dupAlg_b11_0)) (dupAlg_scale2 (2) (dupAlg_mul2 (dupAlg_mul2 dupAlg_v2_0
            dupAlg_v2_0) dupAlg_b02_0))) dupAlg_p22_0) = true := rfl
        have he := hev2_zero _ hc
        simp only [hev2_sub, hev2_add, hev2_scale, hev2_mul] at he
        push_cast at he
        linarith only [he]
      have h1 : 2 * (ev dupAlg_u2_0 * ev dupAlg_u2_0 * ev dupAlg_b20_1 +
          (ev dupAlg_u2_0 * ev dupAlg_u2_1 + ev dupAlg_u2_1 * ev dupAlg_u2_0) * ev dupAlg_b20_0) +
          ((ev dupAlg_u2_0 * ev dupAlg_v2_0 + ev dupAlg_v2_0 * ev dupAlg_u2_0) * ev dupAlg_b11_1 +
          (ev dupAlg_u2_0 * ev dupAlg_v2_1 + ev dupAlg_u2_1 * ev dupAlg_v2_0 +
          ev dupAlg_v2_0 * ev dupAlg_u2_1 + ev dupAlg_v2_1 * ev dupAlg_u2_0) * ev dupAlg_b11_0) +
          2 * (ev dupAlg_v2_0 * ev dupAlg_v2_0 * ev dupAlg_b02_1 +
          (ev dupAlg_v2_0 * ev dupAlg_v2_1 + ev dupAlg_v2_1 * ev dupAlg_v2_0) * ev dupAlg_b02_0) =
          ev dupAlg_p22_1 := by
        have hc : dupAlg_zero2 (dupAlg_sub2 (dupAlg_add2 (dupAlg_add2 (dupAlg_scale2 (2)
            (dupAlg_add2 (dupAlg_mul2 (dupAlg_mul2 dupAlg_u2_0 dupAlg_u2_0) dupAlg_b20_1)
            (dupAlg_mul2 (dupAlg_add2 (dupAlg_mul2 dupAlg_u2_0 dupAlg_u2_1) (dupAlg_mul2 dupAlg_u2_1
            dupAlg_u2_0)) dupAlg_b20_0))) (dupAlg_add2 (dupAlg_mul2 (dupAlg_add2 (dupAlg_mul2
            dupAlg_u2_0 dupAlg_v2_0) (dupAlg_mul2 dupAlg_v2_0 dupAlg_u2_0)) dupAlg_b11_1)
            (dupAlg_mul2 (dupAlg_add2 (dupAlg_add2 (dupAlg_mul2 dupAlg_u2_0 dupAlg_v2_1)
            (dupAlg_mul2 dupAlg_u2_1 dupAlg_v2_0)) (dupAlg_add2 (dupAlg_mul2 dupAlg_v2_0
            dupAlg_u2_1) (dupAlg_mul2 dupAlg_v2_1 dupAlg_u2_0))) dupAlg_b11_0))) (dupAlg_scale2 (2)
            (dupAlg_add2 (dupAlg_mul2 (dupAlg_mul2 dupAlg_v2_0 dupAlg_v2_0) dupAlg_b02_1)
            (dupAlg_mul2 (dupAlg_add2 (dupAlg_mul2 dupAlg_v2_0 dupAlg_v2_1) (dupAlg_mul2 dupAlg_v2_1
            dupAlg_v2_0)) dupAlg_b02_0)))) dupAlg_p22_1) = true := rfl
        have he := hev2_zero _ hc
        simp only [hev2_sub, hev2_add, hev2_scale, hev2_mul] at he
        push_cast at he
        linarith only [he]
      have h2 : 2 * ((ev dupAlg_u2_0 * ev dupAlg_u2_1 + ev dupAlg_u2_1 * ev dupAlg_u2_0) *
          ev dupAlg_b20_1 + ev dupAlg_u2_1 * ev dupAlg_u2_1 * ev dupAlg_b20_0) +
          ((ev dupAlg_u2_0 * ev dupAlg_v2_1 + ev dupAlg_u2_1 * ev dupAlg_v2_0 +
          ev dupAlg_v2_0 * ev dupAlg_u2_1 + ev dupAlg_v2_1 * ev dupAlg_u2_0) * ev dupAlg_b11_1 +
          (ev dupAlg_u2_1 * ev dupAlg_v2_1 + ev dupAlg_v2_1 * ev dupAlg_u2_1) * ev dupAlg_b11_0) +
          2 * ((ev dupAlg_v2_0 * ev dupAlg_v2_1 + ev dupAlg_v2_1 * ev dupAlg_v2_0) *
          ev dupAlg_b02_1 + ev dupAlg_v2_1 * ev dupAlg_v2_1 * ev dupAlg_b02_0) = ev dupAlg_p22_2 :=
          by
        have hc : dupAlg_zero2 (dupAlg_sub2 (dupAlg_add2 (dupAlg_add2 (dupAlg_scale2 (2)
            (dupAlg_add2 (dupAlg_mul2 (dupAlg_add2 (dupAlg_mul2 dupAlg_u2_0 dupAlg_u2_1)
            (dupAlg_mul2 dupAlg_u2_1 dupAlg_u2_0)) dupAlg_b20_1) (dupAlg_mul2 (dupAlg_mul2
            dupAlg_u2_1 dupAlg_u2_1) dupAlg_b20_0))) (dupAlg_add2 (dupAlg_mul2 (dupAlg_add2
            (dupAlg_add2 (dupAlg_mul2 dupAlg_u2_0 dupAlg_v2_1) (dupAlg_mul2 dupAlg_u2_1
            dupAlg_v2_0)) (dupAlg_add2 (dupAlg_mul2 dupAlg_v2_0 dupAlg_u2_1) (dupAlg_mul2
            dupAlg_v2_1 dupAlg_u2_0))) dupAlg_b11_1) (dupAlg_mul2 (dupAlg_add2 (dupAlg_mul2
            dupAlg_u2_1 dupAlg_v2_1) (dupAlg_mul2 dupAlg_v2_1 dupAlg_u2_1)) dupAlg_b11_0)))
            (dupAlg_scale2 (2) (dupAlg_add2 (dupAlg_mul2 (dupAlg_add2 (dupAlg_mul2 dupAlg_v2_0
            dupAlg_v2_1) (dupAlg_mul2 dupAlg_v2_1 dupAlg_v2_0)) dupAlg_b02_1) (dupAlg_mul2
            (dupAlg_mul2 dupAlg_v2_1 dupAlg_v2_1) dupAlg_b02_0)))) dupAlg_p22_2) = true := rfl
        have he := hev2_zero _ hc
        simp only [hev2_sub, hev2_add, hev2_scale, hev2_mul] at he
        push_cast at he
        linarith only [he]
      have h3 : 2 * ev dupAlg_u2_1 * ev dupAlg_u2_1 * ev dupAlg_b20_1 +
          (ev dupAlg_u2_1 * ev dupAlg_v2_1 + ev dupAlg_v2_1 * ev dupAlg_u2_1) * ev dupAlg_b11_1 +
          2 * ev dupAlg_v2_1 * ev dupAlg_v2_1 * ev dupAlg_b02_1 = ev dupAlg_p22_3 := by
        have hc : dupAlg_zero2 (dupAlg_sub2 (dupAlg_add2 (dupAlg_add2 (dupAlg_scale2 (2)
            (dupAlg_mul2 (dupAlg_mul2 dupAlg_u2_1 dupAlg_u2_1) dupAlg_b20_1)) (dupAlg_mul2
            (dupAlg_add2 (dupAlg_mul2 dupAlg_u2_1 dupAlg_v2_1) (dupAlg_mul2 dupAlg_v2_1
            dupAlg_u2_1)) dupAlg_b11_1)) (dupAlg_scale2 (2) (dupAlg_mul2 (dupAlg_mul2 dupAlg_v2_1
            dupAlg_v2_1) dupAlg_b02_1))) dupAlg_p22_3) = true := rfl
        have he := hev2_zero _ hc
        simp only [hev2_sub, hev2_add, hev2_scale, hev2_mul] at he
        push_cast at he
        linarith only [he]
      have hraw : p₂₂ =
          (2 * ev dupAlg_u2_0 * ev dupAlg_u2_0 * ev dupAlg_b20_0 +
            (ev dupAlg_u2_0 * ev dupAlg_v2_0 + ev dupAlg_v2_0 * ev dupAlg_u2_0) * ev dupAlg_b11_0 +
            2 * ev dupAlg_v2_0 * ev dupAlg_v2_0 * ev dupAlg_b02_0) +
          (2 * (ev dupAlg_u2_0 * ev dupAlg_u2_0 * ev dupAlg_b20_1 +
            (ev dupAlg_u2_0 * ev dupAlg_u2_1 + ev dupAlg_u2_1 * ev dupAlg_u2_0) * ev dupAlg_b20_0) +
            ((ev dupAlg_u2_0 * ev dupAlg_v2_0 + ev dupAlg_v2_0 * ev dupAlg_u2_0) *
              ev dupAlg_b11_1 + (ev dupAlg_u2_0 * ev dupAlg_v2_1 +
              ev dupAlg_u2_1 * ev dupAlg_v2_0 + ev dupAlg_v2_0 * ev dupAlg_u2_1 +
              ev dupAlg_v2_1 * ev dupAlg_u2_0) * ev dupAlg_b11_0) +
            2 * (ev dupAlg_v2_0 * ev dupAlg_v2_0 * ev dupAlg_b02_1 +
              (ev dupAlg_v2_0 * ev dupAlg_v2_1 + ev dupAlg_v2_1 * ev dupAlg_v2_0) *
              ev dupAlg_b02_0)) * x₄ +
          (2 * ((ev dupAlg_u2_0 * ev dupAlg_u2_1 + ev dupAlg_u2_1 * ev dupAlg_u2_0) *
            ev dupAlg_b20_1 + ev dupAlg_u2_1 * ev dupAlg_u2_1 * ev dupAlg_b20_0) +
            ((ev dupAlg_u2_0 * ev dupAlg_v2_1 + ev dupAlg_u2_1 * ev dupAlg_v2_0 +
              ev dupAlg_v2_0 * ev dupAlg_u2_1 + ev dupAlg_v2_1 * ev dupAlg_u2_0) *
              ev dupAlg_b11_1 + (ev dupAlg_u2_1 * ev dupAlg_v2_1 +
              ev dupAlg_v2_1 * ev dupAlg_u2_1) * ev dupAlg_b11_0) +
            2 * ((ev dupAlg_v2_0 * ev dupAlg_v2_1 + ev dupAlg_v2_1 * ev dupAlg_v2_0) *
              ev dupAlg_b02_1 + ev dupAlg_v2_1 * ev dupAlg_v2_1 * ev dupAlg_b02_0)) * x₄ ^ 2 +
          (2 * ev dupAlg_u2_1 * ev dupAlg_u2_1 * ev dupAlg_b20_1 +
            (ev dupAlg_u2_1 * ev dupAlg_v2_1 + ev dupAlg_v2_1 * ev dupAlg_u2_1) * ev dupAlg_b11_1 +
            2 * ev dupAlg_v2_1 * ev dupAlg_v2_1 * ev dupAlg_b02_1) * x₄ ^ 3 := by
        dsimp only [p₂₂]
        rw [hB20, hB11, hB02, hu2, hv2]
        exact hpair_x4_id _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      rw [hraw, h0, h1, h2, h3]
    have h_p31_split : p₃₁ = ev dupAlg_p31_0 + ev dupAlg_p31_1 * x₄ + ev dupAlg_p31_2 * x₄ ^ 2 +
        ev dupAlg_p31_3 * x₄ ^ 3 := by
      have h0 : 2 * ev dupAlg_u3_0 * ev dupAlg_u1_0 * ev dupAlg_b20_0 +
          (ev dupAlg_u3_0 * ev dupAlg_v1_0 + ev dupAlg_v3_0 * ev dupAlg_u1_0) * ev dupAlg_b11_0 +
          2 * ev dupAlg_v3_0 * ev dupAlg_v1_0 * ev dupAlg_b02_0 = ev dupAlg_p31_0 := by
        have hc : dupAlg_zero2 (dupAlg_sub2 (dupAlg_add2 (dupAlg_add2 (dupAlg_scale2 (2)
            (dupAlg_mul2 (dupAlg_mul2 dupAlg_u3_0 dupAlg_u1_0) dupAlg_b20_0)) (dupAlg_mul2
            (dupAlg_add2 (dupAlg_mul2 dupAlg_u3_0 dupAlg_v1_0) (dupAlg_mul2 dupAlg_v3_0
            dupAlg_u1_0)) dupAlg_b11_0)) (dupAlg_scale2 (2) (dupAlg_mul2 (dupAlg_mul2 dupAlg_v3_0
            dupAlg_v1_0) dupAlg_b02_0))) dupAlg_p31_0) = true := rfl
        have he := hev2_zero _ hc
        simp only [hev2_sub, hev2_add, hev2_scale, hev2_mul] at he
        push_cast at he
        linarith only [he]
      have h1 : 2 * (ev dupAlg_u3_0 * ev dupAlg_u1_0 * ev dupAlg_b20_1 +
          (ev dupAlg_u3_0 * ev dupAlg_u1_1 + ev dupAlg_u3_1 * ev dupAlg_u1_0) * ev dupAlg_b20_0) +
          ((ev dupAlg_u3_0 * ev dupAlg_v1_0 + ev dupAlg_v3_0 * ev dupAlg_u1_0) * ev dupAlg_b11_1 +
          (ev dupAlg_u3_0 * ev dupAlg_v1_1 + ev dupAlg_u3_1 * ev dupAlg_v1_0 +
          ev dupAlg_v3_0 * ev dupAlg_u1_1 + ev dupAlg_v3_1 * ev dupAlg_u1_0) * ev dupAlg_b11_0) +
          2 * (ev dupAlg_v3_0 * ev dupAlg_v1_0 * ev dupAlg_b02_1 +
          (ev dupAlg_v3_0 * ev dupAlg_v1_1 + ev dupAlg_v3_1 * ev dupAlg_v1_0) * ev dupAlg_b02_0) =
          ev dupAlg_p31_1 := by
        have hc : dupAlg_zero2 (dupAlg_sub2 (dupAlg_add2 (dupAlg_add2 (dupAlg_scale2 (2)
            (dupAlg_add2 (dupAlg_mul2 (dupAlg_mul2 dupAlg_u3_0 dupAlg_u1_0) dupAlg_b20_1)
            (dupAlg_mul2 (dupAlg_add2 (dupAlg_mul2 dupAlg_u3_0 dupAlg_u1_1) (dupAlg_mul2 dupAlg_u3_1
            dupAlg_u1_0)) dupAlg_b20_0))) (dupAlg_add2 (dupAlg_mul2 (dupAlg_add2 (dupAlg_mul2
            dupAlg_u3_0 dupAlg_v1_0) (dupAlg_mul2 dupAlg_v3_0 dupAlg_u1_0)) dupAlg_b11_1)
            (dupAlg_mul2 (dupAlg_add2 (dupAlg_add2 (dupAlg_mul2 dupAlg_u3_0 dupAlg_v1_1)
            (dupAlg_mul2 dupAlg_u3_1 dupAlg_v1_0)) (dupAlg_add2 (dupAlg_mul2 dupAlg_v3_0
            dupAlg_u1_1) (dupAlg_mul2 dupAlg_v3_1 dupAlg_u1_0))) dupAlg_b11_0))) (dupAlg_scale2 (2)
            (dupAlg_add2 (dupAlg_mul2 (dupAlg_mul2 dupAlg_v3_0 dupAlg_v1_0) dupAlg_b02_1)
            (dupAlg_mul2 (dupAlg_add2 (dupAlg_mul2 dupAlg_v3_0 dupAlg_v1_1) (dupAlg_mul2 dupAlg_v3_1
            dupAlg_v1_0)) dupAlg_b02_0)))) dupAlg_p31_1) = true := rfl
        have he := hev2_zero _ hc
        simp only [hev2_sub, hev2_add, hev2_scale, hev2_mul] at he
        push_cast at he
        linarith only [he]
      have h2 : 2 * ((ev dupAlg_u3_0 * ev dupAlg_u1_1 + ev dupAlg_u3_1 * ev dupAlg_u1_0) *
          ev dupAlg_b20_1 + ev dupAlg_u3_1 * ev dupAlg_u1_1 * ev dupAlg_b20_0) +
          ((ev dupAlg_u3_0 * ev dupAlg_v1_1 + ev dupAlg_u3_1 * ev dupAlg_v1_0 +
          ev dupAlg_v3_0 * ev dupAlg_u1_1 + ev dupAlg_v3_1 * ev dupAlg_u1_0) * ev dupAlg_b11_1 +
          (ev dupAlg_u3_1 * ev dupAlg_v1_1 + ev dupAlg_v3_1 * ev dupAlg_u1_1) * ev dupAlg_b11_0) +
          2 * ((ev dupAlg_v3_0 * ev dupAlg_v1_1 + ev dupAlg_v3_1 * ev dupAlg_v1_0) *
          ev dupAlg_b02_1 + ev dupAlg_v3_1 * ev dupAlg_v1_1 * ev dupAlg_b02_0) = ev dupAlg_p31_2 :=
          by
        have hc : dupAlg_zero2 (dupAlg_sub2 (dupAlg_add2 (dupAlg_add2 (dupAlg_scale2 (2)
            (dupAlg_add2 (dupAlg_mul2 (dupAlg_add2 (dupAlg_mul2 dupAlg_u3_0 dupAlg_u1_1)
            (dupAlg_mul2 dupAlg_u3_1 dupAlg_u1_0)) dupAlg_b20_1) (dupAlg_mul2 (dupAlg_mul2
            dupAlg_u3_1 dupAlg_u1_1) dupAlg_b20_0))) (dupAlg_add2 (dupAlg_mul2 (dupAlg_add2
            (dupAlg_add2 (dupAlg_mul2 dupAlg_u3_0 dupAlg_v1_1) (dupAlg_mul2 dupAlg_u3_1
            dupAlg_v1_0)) (dupAlg_add2 (dupAlg_mul2 dupAlg_v3_0 dupAlg_u1_1) (dupAlg_mul2
            dupAlg_v3_1 dupAlg_u1_0))) dupAlg_b11_1) (dupAlg_mul2 (dupAlg_add2 (dupAlg_mul2
            dupAlg_u3_1 dupAlg_v1_1) (dupAlg_mul2 dupAlg_v3_1 dupAlg_u1_1)) dupAlg_b11_0)))
            (dupAlg_scale2 (2) (dupAlg_add2 (dupAlg_mul2 (dupAlg_add2 (dupAlg_mul2 dupAlg_v3_0
            dupAlg_v1_1) (dupAlg_mul2 dupAlg_v3_1 dupAlg_v1_0)) dupAlg_b02_1) (dupAlg_mul2
            (dupAlg_mul2 dupAlg_v3_1 dupAlg_v1_1) dupAlg_b02_0)))) dupAlg_p31_2) = true := rfl
        have he := hev2_zero _ hc
        simp only [hev2_sub, hev2_add, hev2_scale, hev2_mul] at he
        push_cast at he
        linarith only [he]
      have h3 : 2 * ev dupAlg_u3_1 * ev dupAlg_u1_1 * ev dupAlg_b20_1 +
          (ev dupAlg_u3_1 * ev dupAlg_v1_1 + ev dupAlg_v3_1 * ev dupAlg_u1_1) * ev dupAlg_b11_1 +
          2 * ev dupAlg_v3_1 * ev dupAlg_v1_1 * ev dupAlg_b02_1 = ev dupAlg_p31_3 := by
        have hc : dupAlg_zero2 (dupAlg_sub2 (dupAlg_add2 (dupAlg_add2 (dupAlg_scale2 (2)
            (dupAlg_mul2 (dupAlg_mul2 dupAlg_u3_1 dupAlg_u1_1) dupAlg_b20_1)) (dupAlg_mul2
            (dupAlg_add2 (dupAlg_mul2 dupAlg_u3_1 dupAlg_v1_1) (dupAlg_mul2 dupAlg_v3_1
            dupAlg_u1_1)) dupAlg_b11_1)) (dupAlg_scale2 (2) (dupAlg_mul2 (dupAlg_mul2 dupAlg_v3_1
            dupAlg_v1_1) dupAlg_b02_1))) dupAlg_p31_3) = true := rfl
        have he := hev2_zero _ hc
        simp only [hev2_sub, hev2_add, hev2_scale, hev2_mul] at he
        push_cast at he
        linarith only [he]
      have hraw : p₃₁ =
          (2 * ev dupAlg_u3_0 * ev dupAlg_u1_0 * ev dupAlg_b20_0 +
            (ev dupAlg_u3_0 * ev dupAlg_v1_0 + ev dupAlg_v3_0 * ev dupAlg_u1_0) * ev dupAlg_b11_0 +
            2 * ev dupAlg_v3_0 * ev dupAlg_v1_0 * ev dupAlg_b02_0) +
          (2 * (ev dupAlg_u3_0 * ev dupAlg_u1_0 * ev dupAlg_b20_1 +
            (ev dupAlg_u3_0 * ev dupAlg_u1_1 + ev dupAlg_u3_1 * ev dupAlg_u1_0) * ev dupAlg_b20_0) +
            ((ev dupAlg_u3_0 * ev dupAlg_v1_0 + ev dupAlg_v3_0 * ev dupAlg_u1_0) *
              ev dupAlg_b11_1 + (ev dupAlg_u3_0 * ev dupAlg_v1_1 +
              ev dupAlg_u3_1 * ev dupAlg_v1_0 + ev dupAlg_v3_0 * ev dupAlg_u1_1 +
              ev dupAlg_v3_1 * ev dupAlg_u1_0) * ev dupAlg_b11_0) +
            2 * (ev dupAlg_v3_0 * ev dupAlg_v1_0 * ev dupAlg_b02_1 +
              (ev dupAlg_v3_0 * ev dupAlg_v1_1 + ev dupAlg_v3_1 * ev dupAlg_v1_0) *
              ev dupAlg_b02_0)) * x₄ +
          (2 * ((ev dupAlg_u3_0 * ev dupAlg_u1_1 + ev dupAlg_u3_1 * ev dupAlg_u1_0) *
            ev dupAlg_b20_1 + ev dupAlg_u3_1 * ev dupAlg_u1_1 * ev dupAlg_b20_0) +
            ((ev dupAlg_u3_0 * ev dupAlg_v1_1 + ev dupAlg_u3_1 * ev dupAlg_v1_0 +
              ev dupAlg_v3_0 * ev dupAlg_u1_1 + ev dupAlg_v3_1 * ev dupAlg_u1_0) *
              ev dupAlg_b11_1 + (ev dupAlg_u3_1 * ev dupAlg_v1_1 +
              ev dupAlg_v3_1 * ev dupAlg_u1_1) * ev dupAlg_b11_0) +
            2 * ((ev dupAlg_v3_0 * ev dupAlg_v1_1 + ev dupAlg_v3_1 * ev dupAlg_v1_0) *
              ev dupAlg_b02_1 + ev dupAlg_v3_1 * ev dupAlg_v1_1 * ev dupAlg_b02_0)) * x₄ ^ 2 +
          (2 * ev dupAlg_u3_1 * ev dupAlg_u1_1 * ev dupAlg_b20_1 +
            (ev dupAlg_u3_1 * ev dupAlg_v1_1 + ev dupAlg_v3_1 * ev dupAlg_u1_1) * ev dupAlg_b11_1 +
            2 * ev dupAlg_v3_1 * ev dupAlg_v1_1 * ev dupAlg_b02_1) * x₄ ^ 3 := by
        dsimp only [p₃₁]
        rw [hB20, hB11, hB02, hu3, hv3, hu1, hv1]
        exact hpair_x4_id _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      rw [hraw, h0, h1, h2, h3]
    have h_p21_split : p₂₁ = ev dupAlg_p21_0 + ev dupAlg_p21_1 * x₄ + ev dupAlg_p21_2 * x₄ ^ 2 +
        ev dupAlg_p21_3 * x₄ ^ 3 := by
      have h0 : 2 * ev dupAlg_u2_0 * ev dupAlg_u1_0 * ev dupAlg_b20_0 +
          (ev dupAlg_u2_0 * ev dupAlg_v1_0 + ev dupAlg_v2_0 * ev dupAlg_u1_0) * ev dupAlg_b11_0 +
          2 * ev dupAlg_v2_0 * ev dupAlg_v1_0 * ev dupAlg_b02_0 = ev dupAlg_p21_0 := by
        have hc : dupAlg_zero2 (dupAlg_sub2 (dupAlg_add2 (dupAlg_add2 (dupAlg_scale2 (2)
            (dupAlg_mul2 (dupAlg_mul2 dupAlg_u2_0 dupAlg_u1_0) dupAlg_b20_0)) (dupAlg_mul2
            (dupAlg_add2 (dupAlg_mul2 dupAlg_u2_0 dupAlg_v1_0) (dupAlg_mul2 dupAlg_v2_0
            dupAlg_u1_0)) dupAlg_b11_0)) (dupAlg_scale2 (2) (dupAlg_mul2 (dupAlg_mul2 dupAlg_v2_0
            dupAlg_v1_0) dupAlg_b02_0))) dupAlg_p21_0) = true := rfl
        have he := hev2_zero _ hc
        simp only [hev2_sub, hev2_add, hev2_scale, hev2_mul] at he
        push_cast at he
        linarith only [he]
      have h1 : 2 * (ev dupAlg_u2_0 * ev dupAlg_u1_0 * ev dupAlg_b20_1 +
          (ev dupAlg_u2_0 * ev dupAlg_u1_1 + ev dupAlg_u2_1 * ev dupAlg_u1_0) * ev dupAlg_b20_0) +
          ((ev dupAlg_u2_0 * ev dupAlg_v1_0 + ev dupAlg_v2_0 * ev dupAlg_u1_0) * ev dupAlg_b11_1 +
          (ev dupAlg_u2_0 * ev dupAlg_v1_1 + ev dupAlg_u2_1 * ev dupAlg_v1_0 +
          ev dupAlg_v2_0 * ev dupAlg_u1_1 + ev dupAlg_v2_1 * ev dupAlg_u1_0) * ev dupAlg_b11_0) +
          2 * (ev dupAlg_v2_0 * ev dupAlg_v1_0 * ev dupAlg_b02_1 +
          (ev dupAlg_v2_0 * ev dupAlg_v1_1 + ev dupAlg_v2_1 * ev dupAlg_v1_0) * ev dupAlg_b02_0) =
          ev dupAlg_p21_1 := by
        have hc : dupAlg_zero2 (dupAlg_sub2 (dupAlg_add2 (dupAlg_add2 (dupAlg_scale2 (2)
            (dupAlg_add2 (dupAlg_mul2 (dupAlg_mul2 dupAlg_u2_0 dupAlg_u1_0) dupAlg_b20_1)
            (dupAlg_mul2 (dupAlg_add2 (dupAlg_mul2 dupAlg_u2_0 dupAlg_u1_1) (dupAlg_mul2 dupAlg_u2_1
            dupAlg_u1_0)) dupAlg_b20_0))) (dupAlg_add2 (dupAlg_mul2 (dupAlg_add2 (dupAlg_mul2
            dupAlg_u2_0 dupAlg_v1_0) (dupAlg_mul2 dupAlg_v2_0 dupAlg_u1_0)) dupAlg_b11_1)
            (dupAlg_mul2 (dupAlg_add2 (dupAlg_add2 (dupAlg_mul2 dupAlg_u2_0 dupAlg_v1_1)
            (dupAlg_mul2 dupAlg_u2_1 dupAlg_v1_0)) (dupAlg_add2 (dupAlg_mul2 dupAlg_v2_0
            dupAlg_u1_1) (dupAlg_mul2 dupAlg_v2_1 dupAlg_u1_0))) dupAlg_b11_0))) (dupAlg_scale2 (2)
            (dupAlg_add2 (dupAlg_mul2 (dupAlg_mul2 dupAlg_v2_0 dupAlg_v1_0) dupAlg_b02_1)
            (dupAlg_mul2 (dupAlg_add2 (dupAlg_mul2 dupAlg_v2_0 dupAlg_v1_1) (dupAlg_mul2 dupAlg_v2_1
            dupAlg_v1_0)) dupAlg_b02_0)))) dupAlg_p21_1) = true := rfl
        have he := hev2_zero _ hc
        simp only [hev2_sub, hev2_add, hev2_scale, hev2_mul] at he
        push_cast at he
        linarith only [he]
      have h2 : 2 * ((ev dupAlg_u2_0 * ev dupAlg_u1_1 + ev dupAlg_u2_1 * ev dupAlg_u1_0) *
          ev dupAlg_b20_1 + ev dupAlg_u2_1 * ev dupAlg_u1_1 * ev dupAlg_b20_0) +
          ((ev dupAlg_u2_0 * ev dupAlg_v1_1 + ev dupAlg_u2_1 * ev dupAlg_v1_0 +
          ev dupAlg_v2_0 * ev dupAlg_u1_1 + ev dupAlg_v2_1 * ev dupAlg_u1_0) * ev dupAlg_b11_1 +
          (ev dupAlg_u2_1 * ev dupAlg_v1_1 + ev dupAlg_v2_1 * ev dupAlg_u1_1) * ev dupAlg_b11_0) +
          2 * ((ev dupAlg_v2_0 * ev dupAlg_v1_1 + ev dupAlg_v2_1 * ev dupAlg_v1_0) *
          ev dupAlg_b02_1 + ev dupAlg_v2_1 * ev dupAlg_v1_1 * ev dupAlg_b02_0) = ev dupAlg_p21_2 :=
          by
        have hc : dupAlg_zero2 (dupAlg_sub2 (dupAlg_add2 (dupAlg_add2 (dupAlg_scale2 (2)
            (dupAlg_add2 (dupAlg_mul2 (dupAlg_add2 (dupAlg_mul2 dupAlg_u2_0 dupAlg_u1_1)
            (dupAlg_mul2 dupAlg_u2_1 dupAlg_u1_0)) dupAlg_b20_1) (dupAlg_mul2 (dupAlg_mul2
            dupAlg_u2_1 dupAlg_u1_1) dupAlg_b20_0))) (dupAlg_add2 (dupAlg_mul2 (dupAlg_add2
            (dupAlg_add2 (dupAlg_mul2 dupAlg_u2_0 dupAlg_v1_1) (dupAlg_mul2 dupAlg_u2_1
            dupAlg_v1_0)) (dupAlg_add2 (dupAlg_mul2 dupAlg_v2_0 dupAlg_u1_1) (dupAlg_mul2
            dupAlg_v2_1 dupAlg_u1_0))) dupAlg_b11_1) (dupAlg_mul2 (dupAlg_add2 (dupAlg_mul2
            dupAlg_u2_1 dupAlg_v1_1) (dupAlg_mul2 dupAlg_v2_1 dupAlg_u1_1)) dupAlg_b11_0)))
            (dupAlg_scale2 (2) (dupAlg_add2 (dupAlg_mul2 (dupAlg_add2 (dupAlg_mul2 dupAlg_v2_0
            dupAlg_v1_1) (dupAlg_mul2 dupAlg_v2_1 dupAlg_v1_0)) dupAlg_b02_1) (dupAlg_mul2
            (dupAlg_mul2 dupAlg_v2_1 dupAlg_v1_1) dupAlg_b02_0)))) dupAlg_p21_2) = true := rfl
        have he := hev2_zero _ hc
        simp only [hev2_sub, hev2_add, hev2_scale, hev2_mul] at he
        push_cast at he
        linarith only [he]
      have h3 : 2 * ev dupAlg_u2_1 * ev dupAlg_u1_1 * ev dupAlg_b20_1 +
          (ev dupAlg_u2_1 * ev dupAlg_v1_1 + ev dupAlg_v2_1 * ev dupAlg_u1_1) * ev dupAlg_b11_1 +
          2 * ev dupAlg_v2_1 * ev dupAlg_v1_1 * ev dupAlg_b02_1 = ev dupAlg_p21_3 := by
        have hc : dupAlg_zero2 (dupAlg_sub2 (dupAlg_add2 (dupAlg_add2 (dupAlg_scale2 (2)
            (dupAlg_mul2 (dupAlg_mul2 dupAlg_u2_1 dupAlg_u1_1) dupAlg_b20_1)) (dupAlg_mul2
            (dupAlg_add2 (dupAlg_mul2 dupAlg_u2_1 dupAlg_v1_1) (dupAlg_mul2 dupAlg_v2_1
            dupAlg_u1_1)) dupAlg_b11_1)) (dupAlg_scale2 (2) (dupAlg_mul2 (dupAlg_mul2 dupAlg_v2_1
            dupAlg_v1_1) dupAlg_b02_1))) dupAlg_p21_3) = true := rfl
        have he := hev2_zero _ hc
        simp only [hev2_sub, hev2_add, hev2_scale, hev2_mul] at he
        push_cast at he
        linarith only [he]
      have hraw : p₂₁ =
          (2 * ev dupAlg_u2_0 * ev dupAlg_u1_0 * ev dupAlg_b20_0 +
            (ev dupAlg_u2_0 * ev dupAlg_v1_0 + ev dupAlg_v2_0 * ev dupAlg_u1_0) * ev dupAlg_b11_0 +
            2 * ev dupAlg_v2_0 * ev dupAlg_v1_0 * ev dupAlg_b02_0) +
          (2 * (ev dupAlg_u2_0 * ev dupAlg_u1_0 * ev dupAlg_b20_1 +
            (ev dupAlg_u2_0 * ev dupAlg_u1_1 + ev dupAlg_u2_1 * ev dupAlg_u1_0) * ev dupAlg_b20_0) +
            ((ev dupAlg_u2_0 * ev dupAlg_v1_0 + ev dupAlg_v2_0 * ev dupAlg_u1_0) *
              ev dupAlg_b11_1 + (ev dupAlg_u2_0 * ev dupAlg_v1_1 +
              ev dupAlg_u2_1 * ev dupAlg_v1_0 + ev dupAlg_v2_0 * ev dupAlg_u1_1 +
              ev dupAlg_v2_1 * ev dupAlg_u1_0) * ev dupAlg_b11_0) +
            2 * (ev dupAlg_v2_0 * ev dupAlg_v1_0 * ev dupAlg_b02_1 +
              (ev dupAlg_v2_0 * ev dupAlg_v1_1 + ev dupAlg_v2_1 * ev dupAlg_v1_0) *
              ev dupAlg_b02_0)) * x₄ +
          (2 * ((ev dupAlg_u2_0 * ev dupAlg_u1_1 + ev dupAlg_u2_1 * ev dupAlg_u1_0) *
            ev dupAlg_b20_1 + ev dupAlg_u2_1 * ev dupAlg_u1_1 * ev dupAlg_b20_0) +
            ((ev dupAlg_u2_0 * ev dupAlg_v1_1 + ev dupAlg_u2_1 * ev dupAlg_v1_0 +
              ev dupAlg_v2_0 * ev dupAlg_u1_1 + ev dupAlg_v2_1 * ev dupAlg_u1_0) *
              ev dupAlg_b11_1 + (ev dupAlg_u2_1 * ev dupAlg_v1_1 +
              ev dupAlg_v2_1 * ev dupAlg_u1_1) * ev dupAlg_b11_0) +
            2 * ((ev dupAlg_v2_0 * ev dupAlg_v1_1 + ev dupAlg_v2_1 * ev dupAlg_v1_0) *
              ev dupAlg_b02_1 + ev dupAlg_v2_1 * ev dupAlg_v1_1 * ev dupAlg_b02_0)) * x₄ ^ 2 +
          (2 * ev dupAlg_u2_1 * ev dupAlg_u1_1 * ev dupAlg_b20_1 +
            (ev dupAlg_u2_1 * ev dupAlg_v1_1 + ev dupAlg_v2_1 * ev dupAlg_u1_1) * ev dupAlg_b11_1 +
            2 * ev dupAlg_v2_1 * ev dupAlg_v1_1 * ev dupAlg_b02_1) * x₄ ^ 3 := by
        dsimp only [p₂₁]
        rw [hB20, hB11, hB02, hu2, hv2, hu1, hv1]
        exact hpair_x4_id _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      rw [hraw, h0, h1, h2, h3]
    have hDh_split : Dh_small = ev dupAlg_Dh_0 + ev dupAlg_Dh_1 * x₄ := by
      dsimp only [Dh_small, ev, dupAlg_Dh_0, dupAlg_Dh_1, dupAlg_ev2, dupAlg_ev1]; push_cast; ring
    have hWq_split : W_quot = ev dupAlg_Wq_0 + ev dupAlg_Wq_1 * x₄ + ev dupAlg_Wq_2 * x₄ ^ 2 := by
      dsimp only [W_quot, ev, dupAlg_Wq_0, dupAlg_Wq_1, dupAlg_Wq_2, dupAlg_ev2,
        dupAlg_ev1]; push_cast; ring
    have hq1_split : (-40 * s₁) = ev dupAlg_q1_0 := by
      dsimp only [ev, dupAlg_q1_0, dupAlg_ev2, dupAlg_ev1]; push_cast; ring
    have hq2_split : (-80 * s₂ - 100) = ev dupAlg_q2_0 := by
      dsimp only [ev, dupAlg_q2_0, dupAlg_ev2, dupAlg_ev1]; push_cast; ring
    have hq3_split : (-60 * s₁ ^ 3 + 40 * s₁ * s₂ + 100 * s₁ - 40 * x₄) =
        ev dupAlg_q3_0 + ev dupAlg_q3_1 * x₄ := by
      dsimp only [ev, dupAlg_q3_0, dupAlg_q3_1, dupAlg_ev2, dupAlg_ev1]; push_cast; ring
    have hqW_split : (5 * s₁ * (3 * s₁ ^ 2 - 2 * s₂ - 5)) = ev dupAlg_qW_0 := by
      dsimp only [ev, dupAlg_qW_0, dupAlg_ev2, dupAlg_ev1]; push_cast; ring
    have hq4_split : (3 * s₁ ^ 4 + s₁ ^ 2 * s₂ - 5 * s₁ ^ 2 + 4 * s₁ * x₄ - 3 * s₂ ^ 2 - 5 * s₂ +
        2) = ev dupAlg_q4_0 + ev dupAlg_q4_1 * x₄ := by
      dsimp only [ev, dupAlg_q4_0, dupAlg_q4_1, dupAlg_ev2, dupAlg_ev1]; push_cast; ring
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · dsimp only [D₁_red, K_red]; rw [h_p33_split, hq1_split]
      have h0 : 2 * ev dupAlg_p33_0 - 5 * ev dupAlg_D1_0 - ev dupAlg_q1_0 * ev dupAlg_K_0 = 0 := by
        have hc : dupAlg_zero2 (dupAlg_sub2 (dupAlg_sub2 (dupAlg_scale2 (2) dupAlg_p33_0)
            (dupAlg_scale2 (5) dupAlg_D1_0)) (dupAlg_mul2 dupAlg_q1_0 dupAlg_K_0)) = true := rfl
        have he := hev2_zero _ hc
        simp only [hev2_sub, hev2_scale, hev2_mul] at he
        push_cast at he
        linarith only [he]
      have h1 : 2 * ev dupAlg_p33_1 - 5 * ev dupAlg_D1_1 - ev dupAlg_q1_0 * ev dupAlg_K_1 = 0 := by
        have hc : dupAlg_zero2 (dupAlg_sub2 (dupAlg_sub2 (dupAlg_scale2 (2) dupAlg_p33_1)
            (dupAlg_scale2 (5) dupAlg_D1_1)) (dupAlg_mul2 dupAlg_q1_0 dupAlg_K_1)) = true := rfl
        have he := hev2_zero _ hc
        simp only [hev2_sub, hev2_scale, hev2_mul] at he
        push_cast at he
        linarith only [he]
      have h2 : 2 * ev dupAlg_p33_2 - 5 * ev dupAlg_D1_2 - ev dupAlg_q1_0 * ev dupAlg_K_2 = 0 := by
        have hc : dupAlg_zero2 (dupAlg_sub2 (dupAlg_sub2 (dupAlg_scale2 (2) dupAlg_p33_2)
            (dupAlg_scale2 (5) dupAlg_D1_2)) (dupAlg_mul2 dupAlg_q1_0 dupAlg_K_2)) = true := rfl
        have he := hev2_zero _ hc
        simp only [hev2_sub, hev2_scale, hev2_mul] at he
        push_cast at he
        linarith only [he]
      have h3 : 2 * ev dupAlg_p33_3 - 5 * ev dupAlg_D1_3 = 0 := by
        have hc : dupAlg_zero2 (dupAlg_sub2 (dupAlg_scale2 (2) dupAlg_p33_3) (dupAlg_scale2 (5)
            dupAlg_D1_3)) = true := rfl
        have he := hev2_zero _ hc
        simp only [hev2_sub, hev2_scale] at he
        push_cast at he
        linarith only [he]
      linear_combination h0 + x₄ * h1 + x₄ ^ 2 * h2 + x₄ ^ 3 * h3
    · dsimp only [D₂_red, K_red]; rw [h_p33_split, h_p32_split, hDh_split, hE1_ev, hq2_split]
      have h0 : 2 * (10 * (ev dupAlg_Dh_0 * ev dupAlg_Dh_0) - 2 * ev dupAlg_p32_0 -
          ev dupAlg_E1 * ev dupAlg_p33_0) - 5 * ev dupAlg_D2_0 - ev dupAlg_q2_0 * ev dupAlg_K_0 =
          0 := by
        have hc : dupAlg_zero2 (dupAlg_sub2 (dupAlg_sub2 (dupAlg_scale2 (2) (dupAlg_sub2
            (dupAlg_sub2 (dupAlg_scale2 (10) (dupAlg_mul2 dupAlg_Dh_0 dupAlg_Dh_0)) (dupAlg_scale2
            (2) dupAlg_p32_0)) (dupAlg_mul2 dupAlg_E1 dupAlg_p33_0))) (dupAlg_scale2 (5)
            dupAlg_D2_0)) (dupAlg_mul2 dupAlg_q2_0 dupAlg_K_0)) = true := rfl
        have he := hev2_zero _ hc
        simp only [hev2_sub, hev2_scale, hev2_mul] at he
        push_cast at he
        linarith only [he]
      have h1 : 2 * (20 * (ev dupAlg_Dh_0 * ev dupAlg_Dh_1) - 2 * ev dupAlg_p32_1 -
          ev dupAlg_E1 * ev dupAlg_p33_1) - 5 * ev dupAlg_D2_1 - ev dupAlg_q2_0 * ev dupAlg_K_1 =
          0 := by
        have hc : dupAlg_zero2 (dupAlg_sub2 (dupAlg_sub2 (dupAlg_scale2 (2) (dupAlg_sub2
            (dupAlg_sub2 (dupAlg_scale2 (20) (dupAlg_mul2 dupAlg_Dh_0 dupAlg_Dh_1)) (dupAlg_scale2
            (2) dupAlg_p32_1)) (dupAlg_mul2 dupAlg_E1 dupAlg_p33_1))) (dupAlg_scale2 (5)
            dupAlg_D2_1)) (dupAlg_mul2 dupAlg_q2_0 dupAlg_K_1)) = true := rfl
        have he := hev2_zero _ hc
        simp only [hev2_sub, hev2_scale, hev2_mul] at he
        push_cast at he
        linarith only [he]
      have h2 : 2 * (10 * (ev dupAlg_Dh_1 * ev dupAlg_Dh_1) - 2 * ev dupAlg_p32_2 -
          ev dupAlg_E1 * ev dupAlg_p33_2) - 5 * ev dupAlg_D2_2 - ev dupAlg_q2_0 * ev dupAlg_K_2 =
          0 := by
        have hc : dupAlg_zero2 (dupAlg_sub2 (dupAlg_sub2 (dupAlg_scale2 (2) (dupAlg_sub2
            (dupAlg_sub2 (dupAlg_scale2 (10) (dupAlg_mul2 dupAlg_Dh_1 dupAlg_Dh_1)) (dupAlg_scale2
            (2) dupAlg_p32_2)) (dupAlg_mul2 dupAlg_E1 dupAlg_p33_2))) (dupAlg_scale2 (5)
            dupAlg_D2_2)) (dupAlg_mul2 dupAlg_q2_0 dupAlg_K_2)) = true := rfl
        have he := hev2_zero _ hc
        simp only [hev2_sub, hev2_scale, hev2_mul] at he
        push_cast at he
        linarith only [he]
      have h3 : 2 * ((-2) * ev dupAlg_p32_3 - ev dupAlg_E1 * ev dupAlg_p33_3) -
          5 * ev dupAlg_D2_3 = 0 := by
        have hc : dupAlg_zero2 (dupAlg_sub2 (dupAlg_scale2 (2) (dupAlg_sub2 (dupAlg_scale2 (-2)
            dupAlg_p32_3) (dupAlg_mul2 dupAlg_E1 dupAlg_p33_3))) (dupAlg_scale2 (5) dupAlg_D2_3)) =
            true := rfl
        have he := hev2_zero _ hc
        simp only [hev2_sub, hev2_scale, hev2_mul] at he
        push_cast at he
        linarith only [he]
      linear_combination h0 + x₄ * h1 + x₄ ^ 2 * h2 + x₄ ^ 3 * h3
    · dsimp only [D₃_red, K_red]; rw [h_p33_split, h_p32_split, h_p22_split, h_p31_split,
        hDh_split, hE1_ev, hE2_ev, hq3_split]
      have h0 : 2 * (ev dupAlg_p22_0 + 2 * ev dupAlg_p31_0 - ev dupAlg_E1 * (10 * (ev dupAlg_Dh_0 *
          ev dupAlg_Dh_0) - 2 * ev dupAlg_p32_0 - ev dupAlg_E1 * ev dupAlg_p33_0) -
          ev dupAlg_E2 * ev dupAlg_p33_0) - 5 * ev dupAlg_D3_0 - ev dupAlg_q3_0 * ev dupAlg_K_0 =
          0 := by
        have hc : dupAlg_zero2 (dupAlg_sub2 (dupAlg_sub2 (dupAlg_scale2 (2) (dupAlg_sub2
            (dupAlg_sub2 (dupAlg_add2 dupAlg_p22_0 (dupAlg_scale2 (2) dupAlg_p31_0)) (dupAlg_mul2
            dupAlg_E1 (dupAlg_sub2 (dupAlg_sub2 (dupAlg_scale2 (10) (dupAlg_mul2 dupAlg_Dh_0
            dupAlg_Dh_0)) (dupAlg_scale2 (2) dupAlg_p32_0)) (dupAlg_mul2 dupAlg_E1 dupAlg_p33_0))))
            (dupAlg_mul2 dupAlg_E2 dupAlg_p33_0))) (dupAlg_scale2 (5) dupAlg_D3_0)) (dupAlg_mul2
            dupAlg_q3_0 dupAlg_K_0)) = true := rfl
        have he := hev2_zero _ hc
        simp only [hev2_sub, hev2_add, hev2_scale, hev2_mul] at he
        push_cast at he
        linarith only [he]
      have h1 : 2 * (ev dupAlg_p22_1 + 2 * ev dupAlg_p31_1 - ev dupAlg_E1 * (20 * (ev dupAlg_Dh_0 *
          ev dupAlg_Dh_1) - 2 * ev dupAlg_p32_1 - ev dupAlg_E1 * ev dupAlg_p33_1) -
          ev dupAlg_E2 * ev dupAlg_p33_1) - 5 * ev dupAlg_D3_1 - (ev dupAlg_q3_0 * ev dupAlg_K_1 +
          ev dupAlg_q3_1 * ev dupAlg_K_0) = 0 := by
        have hc : dupAlg_zero2 (dupAlg_sub2 (dupAlg_sub2 (dupAlg_scale2 (2) (dupAlg_sub2
            (dupAlg_sub2 (dupAlg_add2 dupAlg_p22_1 (dupAlg_scale2 (2) dupAlg_p31_1)) (dupAlg_mul2
            dupAlg_E1 (dupAlg_sub2 (dupAlg_sub2 (dupAlg_scale2 (20) (dupAlg_mul2 dupAlg_Dh_0
            dupAlg_Dh_1)) (dupAlg_scale2 (2) dupAlg_p32_1)) (dupAlg_mul2 dupAlg_E1 dupAlg_p33_1))))
            (dupAlg_mul2 dupAlg_E2 dupAlg_p33_1))) (dupAlg_scale2 (5) dupAlg_D3_1)) (dupAlg_add2
            (dupAlg_mul2 dupAlg_q3_0 dupAlg_K_1) (dupAlg_mul2 dupAlg_q3_1 dupAlg_K_0))) = true :=
            rfl
        have he := hev2_zero _ hc
        simp only [hev2_sub, hev2_add, hev2_scale, hev2_mul] at he
        push_cast at he
        linarith only [he]
      have h2 : 2 * (ev dupAlg_p22_2 + 2 * ev dupAlg_p31_2 - ev dupAlg_E1 * (10 * (ev dupAlg_Dh_1 *
          ev dupAlg_Dh_1) - 2 * ev dupAlg_p32_2 - ev dupAlg_E1 * ev dupAlg_p33_2) -
          ev dupAlg_E2 * ev dupAlg_p33_2) - 5 * ev dupAlg_D3_2 - (ev dupAlg_q3_0 * ev dupAlg_K_2 +
          ev dupAlg_q3_1 * ev dupAlg_K_1) = 0 := by
        have hc : dupAlg_zero2 (dupAlg_sub2 (dupAlg_sub2 (dupAlg_scale2 (2) (dupAlg_sub2
            (dupAlg_sub2 (dupAlg_add2 dupAlg_p22_2 (dupAlg_scale2 (2) dupAlg_p31_2)) (dupAlg_mul2
            dupAlg_E1 (dupAlg_sub2 (dupAlg_sub2 (dupAlg_scale2 (10) (dupAlg_mul2 dupAlg_Dh_1
            dupAlg_Dh_1)) (dupAlg_scale2 (2) dupAlg_p32_2)) (dupAlg_mul2 dupAlg_E1 dupAlg_p33_2))))
            (dupAlg_mul2 dupAlg_E2 dupAlg_p33_2))) (dupAlg_scale2 (5) dupAlg_D3_2)) (dupAlg_add2
            (dupAlg_mul2 dupAlg_q3_0 dupAlg_K_2) (dupAlg_mul2 dupAlg_q3_1 dupAlg_K_1))) = true :=
            rfl
        have he := hev2_zero _ hc
        simp only [hev2_sub, hev2_add, hev2_scale, hev2_mul] at he
        push_cast at he
        linarith only [he]
      have h3 : 2 * (ev dupAlg_p22_3 + 2 * ev dupAlg_p31_3 - ev dupAlg_E1 * ((-2) *
          ev dupAlg_p32_3 - ev dupAlg_E1 * ev dupAlg_p33_3) - ev dupAlg_E2 * ev dupAlg_p33_3) -
          5 * ev dupAlg_D3_3 - ev dupAlg_q3_1 * ev dupAlg_K_2 = 0 := by
        have hc : dupAlg_zero2 (dupAlg_sub2 (dupAlg_sub2 (dupAlg_scale2 (2) (dupAlg_sub2
            (dupAlg_sub2 (dupAlg_add2 dupAlg_p22_3 (dupAlg_scale2 (2) dupAlg_p31_3)) (dupAlg_mul2
            dupAlg_E1 (dupAlg_sub2 (dupAlg_scale2 (-2) dupAlg_p32_3) (dupAlg_mul2 dupAlg_E1
            dupAlg_p33_3)))) (dupAlg_mul2 dupAlg_E2 dupAlg_p33_3))) (dupAlg_scale2 (5) dupAlg_D3_3))
            (dupAlg_mul2 dupAlg_q3_1 dupAlg_K_2)) = true := rfl
        have he := hev2_zero _ hc
        simp only [hev2_sub, hev2_add, hev2_scale, hev2_mul] at he
        push_cast at he
        linarith only [he]
      linear_combination h0 + x₄ * h1 + x₄ ^ 2 * h2 + x₄ ^ 3 * h3
    · dsimp only [K_red]; rw [h_p33_split, h_p32_split, h_p22_split, h_p31_split, hDh_split,
        hWq_split, hE1_ev, hE2_ev, hqW_split]
      have h0 : (ev dupAlg_E1 * ev dupAlg_p32_0 + ev dupAlg_E2 * ev dupAlg_p33_0 -
          ev dupAlg_p31_0 + ev dupAlg_p22_0) - 5 * (ev dupAlg_Dh_0 * ev dupAlg_Wq_0) -
          ev dupAlg_qW_0 * ev dupAlg_K_0 = 0 := by
        have hc : dupAlg_zero2 (dupAlg_sub2 (dupAlg_sub2 (dupAlg_add2 (dupAlg_sub2 (dupAlg_add2
            (dupAlg_mul2 dupAlg_E1 dupAlg_p32_0) (dupAlg_mul2 dupAlg_E2 dupAlg_p33_0)) dupAlg_p31_0)
            dupAlg_p22_0) (dupAlg_scale2 (5) (dupAlg_mul2 dupAlg_Dh_0 dupAlg_Wq_0))) (dupAlg_mul2
            dupAlg_qW_0 dupAlg_K_0)) = true := rfl
        have he := hev2_zero _ hc
        simp only [hev2_sub, hev2_add, hev2_scale, hev2_mul] at he
        push_cast at he
        linarith only [he]
      have h1 : (ev dupAlg_E1 * ev dupAlg_p32_1 + ev dupAlg_E2 * ev dupAlg_p33_1 -
          ev dupAlg_p31_1 + ev dupAlg_p22_1) - 5 * (ev dupAlg_Dh_0 * ev dupAlg_Wq_1 +
          ev dupAlg_Dh_1 * ev dupAlg_Wq_0) - ev dupAlg_qW_0 * ev dupAlg_K_1 = 0 := by
        have hc : dupAlg_zero2 (dupAlg_sub2 (dupAlg_sub2 (dupAlg_add2 (dupAlg_sub2 (dupAlg_add2
            (dupAlg_mul2 dupAlg_E1 dupAlg_p32_1) (dupAlg_mul2 dupAlg_E2 dupAlg_p33_1)) dupAlg_p31_1)
            dupAlg_p22_1) (dupAlg_scale2 (5) (dupAlg_add2 (dupAlg_mul2 dupAlg_Dh_0 dupAlg_Wq_1)
            (dupAlg_mul2 dupAlg_Dh_1 dupAlg_Wq_0)))) (dupAlg_mul2 dupAlg_qW_0 dupAlg_K_1)) =
            true := rfl
        have he := hev2_zero _ hc
        simp only [hev2_sub, hev2_add, hev2_scale, hev2_mul] at he
        push_cast at he
        linarith only [he]
      have h2 : (ev dupAlg_E1 * ev dupAlg_p32_2 + ev dupAlg_E2 * ev dupAlg_p33_2 -
          ev dupAlg_p31_2 + ev dupAlg_p22_2) - 5 * (ev dupAlg_Dh_0 * ev dupAlg_Wq_2 +
          ev dupAlg_Dh_1 * ev dupAlg_Wq_1) - ev dupAlg_qW_0 * ev dupAlg_K_2 = 0 := by
        have hc : dupAlg_zero2 (dupAlg_sub2 (dupAlg_sub2 (dupAlg_add2 (dupAlg_sub2 (dupAlg_add2
            (dupAlg_mul2 dupAlg_E1 dupAlg_p32_2) (dupAlg_mul2 dupAlg_E2 dupAlg_p33_2)) dupAlg_p31_2)
            dupAlg_p22_2) (dupAlg_scale2 (5) (dupAlg_add2 (dupAlg_mul2 dupAlg_Dh_0 dupAlg_Wq_2)
            (dupAlg_mul2 dupAlg_Dh_1 dupAlg_Wq_1)))) (dupAlg_mul2 dupAlg_qW_0 dupAlg_K_2)) =
            true := rfl
        have he := hev2_zero _ hc
        simp only [hev2_sub, hev2_add, hev2_scale, hev2_mul] at he
        push_cast at he
        linarith only [he]
      have h3 : (ev dupAlg_E1 * ev dupAlg_p32_3 + ev dupAlg_E2 * ev dupAlg_p33_3 -
          ev dupAlg_p31_3 + ev dupAlg_p22_3) - 5 * (ev dupAlg_Dh_1 * ev dupAlg_Wq_2) = 0 := by
        have hc : dupAlg_zero2 (dupAlg_sub2 (dupAlg_add2 (dupAlg_sub2 (dupAlg_add2 (dupAlg_mul2
            dupAlg_E1 dupAlg_p32_3) (dupAlg_mul2 dupAlg_E2 dupAlg_p33_3)) dupAlg_p31_3)
            dupAlg_p22_3) (dupAlg_scale2 (5) (dupAlg_mul2 dupAlg_Dh_1 dupAlg_Wq_2))) = true := rfl
        have he := hev2_zero _ hc
        simp only [hev2_sub, hev2_add, hev2_scale, hev2_mul] at he
        push_cast at he
        linarith only [he]
      linear_combination h0 + x₄ * h1 + x₄ ^ 2 * h2 + x₄ ^ 3 * h3
    · dsimp only [R_elim, D₄_red, K_red]
      rw [h_p33_split, h_p32_split, h_p22_split, h_p21_split, hDh_split, hWq_split, hE1_ev, hE2_ev,
          hq4_split]
      have h0 : 2 * ((-1) * (ev dupAlg_E1 * ev dupAlg_E2 * ev dupAlg_p33_0) -
          ev dupAlg_E1 * ev dupAlg_p22_0 - 5 * (ev dupAlg_E1 * ev dupAlg_p33_0) +
          2 * ev dupAlg_p21_0 - 4 * (ev dupAlg_E2 * ev dupAlg_p32_0) + (-10) * ev dupAlg_p32_0 +
          (10 * (ev dupAlg_E2 * (ev dupAlg_Dh_0 * ev dupAlg_Dh_0)) +
          50 * (ev dupAlg_Dh_0 * ev dupAlg_Dh_0))) - 5 * (ev dupAlg_D4_0 -
          ev dupAlg_Wq_0 * ev dupAlg_Wq_0) - 20 * (ev dupAlg_q4_0 * ev dupAlg_K_0) = 0 := by
        have hc : dupAlg_zero2 (dupAlg_sub2 (dupAlg_sub2 (dupAlg_scale2 (2) (dupAlg_add2
            (dupAlg_add2 (dupAlg_sub2 (dupAlg_add2 (dupAlg_sub2 (dupAlg_sub2 (dupAlg_scale2 (-1)
            (dupAlg_mul2 (dupAlg_mul2 dupAlg_E1 dupAlg_E2) dupAlg_p33_0)) (dupAlg_mul2 dupAlg_E1
            dupAlg_p22_0)) (dupAlg_scale2 (5) (dupAlg_mul2 dupAlg_E1 dupAlg_p33_0))) (dupAlg_scale2
            (2) dupAlg_p21_0)) (dupAlg_scale2 (4) (dupAlg_mul2 dupAlg_E2 dupAlg_p32_0)))
            (dupAlg_scale2 (-10) dupAlg_p32_0)) (dupAlg_add2 (dupAlg_scale2 (10) (dupAlg_mul2
            dupAlg_E2 (dupAlg_mul2 dupAlg_Dh_0 dupAlg_Dh_0))) (dupAlg_scale2 (50) (dupAlg_mul2
            dupAlg_Dh_0 dupAlg_Dh_0))))) (dupAlg_scale2 (5) (dupAlg_sub2 dupAlg_D4_0 (dupAlg_mul2
            dupAlg_Wq_0 dupAlg_Wq_0)))) (dupAlg_scale2 (20) (dupAlg_mul2 dupAlg_q4_0 dupAlg_K_0))) =
            true := rfl
        have he := hev2_zero _ hc
        simp only [hev2_sub, hev2_add, hev2_scale, hev2_mul] at he
        push_cast at he
        linarith only [he]
      have h1 : 2 * ((-1) * (ev dupAlg_E1 * ev dupAlg_E2 * ev dupAlg_p33_1) -
          ev dupAlg_E1 * ev dupAlg_p22_1 - 5 * (ev dupAlg_E1 * ev dupAlg_p33_1) +
          2 * ev dupAlg_p21_1 - 4 * (ev dupAlg_E2 * ev dupAlg_p32_1) + (-10) * ev dupAlg_p32_1 +
          (10 * (ev dupAlg_E2 * (2 * (ev dupAlg_Dh_0 * ev dupAlg_Dh_1))) +
          50 * (2 * (ev dupAlg_Dh_0 * ev dupAlg_Dh_1)))) - 5 * (ev dupAlg_D4_1 -
          2 * (ev dupAlg_Wq_0 * ev dupAlg_Wq_1)) - 20 * (ev dupAlg_q4_0 * ev dupAlg_K_1 +
          ev dupAlg_q4_1 * ev dupAlg_K_0) = 0 := by
        have hc : dupAlg_zero2 (dupAlg_sub2 (dupAlg_sub2 (dupAlg_scale2 (2) (dupAlg_add2
            (dupAlg_add2 (dupAlg_sub2 (dupAlg_add2 (dupAlg_sub2 (dupAlg_sub2 (dupAlg_scale2 (-1)
            (dupAlg_mul2 (dupAlg_mul2 dupAlg_E1 dupAlg_E2) dupAlg_p33_1)) (dupAlg_mul2 dupAlg_E1
            dupAlg_p22_1)) (dupAlg_scale2 (5) (dupAlg_mul2 dupAlg_E1 dupAlg_p33_1))) (dupAlg_scale2
            (2) dupAlg_p21_1)) (dupAlg_scale2 (4) (dupAlg_mul2 dupAlg_E2 dupAlg_p32_1)))
            (dupAlg_scale2 (-10) dupAlg_p32_1)) (dupAlg_add2 (dupAlg_scale2 (10) (dupAlg_mul2
            dupAlg_E2 (dupAlg_scale2 (2) (dupAlg_mul2 dupAlg_Dh_0 dupAlg_Dh_1)))) (dupAlg_scale2
            (50) (dupAlg_scale2 (2) (dupAlg_mul2 dupAlg_Dh_0 dupAlg_Dh_1)))))) (dupAlg_scale2 (5)
            (dupAlg_sub2 dupAlg_D4_1 (dupAlg_scale2 (2) (dupAlg_mul2 dupAlg_Wq_0 dupAlg_Wq_1)))))
            (dupAlg_scale2 (20) (dupAlg_add2 (dupAlg_mul2 dupAlg_q4_0 dupAlg_K_1) (dupAlg_mul2
            dupAlg_q4_1 dupAlg_K_0)))) = true := rfl
        have he := hev2_zero _ hc
        simp only [hev2_sub, hev2_add, hev2_scale, hev2_mul] at he
        push_cast at he
        linarith only [he]
      have h2 : 2 * ((-1) * (ev dupAlg_E1 * ev dupAlg_E2 * ev dupAlg_p33_2) -
          ev dupAlg_E1 * ev dupAlg_p22_2 - 5 * (ev dupAlg_E1 * ev dupAlg_p33_2) +
          2 * ev dupAlg_p21_2 - 4 * (ev dupAlg_E2 * ev dupAlg_p32_2) + (-10) * ev dupAlg_p32_2 +
          (10 * (ev dupAlg_E2 * (ev dupAlg_Dh_1 * ev dupAlg_Dh_1)) +
          50 * (ev dupAlg_Dh_1 * ev dupAlg_Dh_1))) - 5 * (ev dupAlg_D4_2 -
          (ev dupAlg_Wq_1 * ev dupAlg_Wq_1 + 2 * (ev dupAlg_Wq_0 * ev dupAlg_Wq_2))) -
          20 * (ev dupAlg_q4_0 * ev dupAlg_K_2 + ev dupAlg_q4_1 * ev dupAlg_K_1) = 0 := by
        have hc : dupAlg_zero2 (dupAlg_sub2 (dupAlg_sub2 (dupAlg_scale2 (2) (dupAlg_add2
            (dupAlg_add2 (dupAlg_sub2 (dupAlg_add2 (dupAlg_sub2 (dupAlg_sub2 (dupAlg_scale2 (-1)
            (dupAlg_mul2 (dupAlg_mul2 dupAlg_E1 dupAlg_E2) dupAlg_p33_2)) (dupAlg_mul2 dupAlg_E1
            dupAlg_p22_2)) (dupAlg_scale2 (5) (dupAlg_mul2 dupAlg_E1 dupAlg_p33_2))) (dupAlg_scale2
            (2) dupAlg_p21_2)) (dupAlg_scale2 (4) (dupAlg_mul2 dupAlg_E2 dupAlg_p32_2)))
            (dupAlg_scale2 (-10) dupAlg_p32_2)) (dupAlg_add2 (dupAlg_scale2 (10) (dupAlg_mul2
            dupAlg_E2 (dupAlg_mul2 dupAlg_Dh_1 dupAlg_Dh_1))) (dupAlg_scale2 (50) (dupAlg_mul2
            dupAlg_Dh_1 dupAlg_Dh_1))))) (dupAlg_scale2 (5) (dupAlg_sub2 dupAlg_D4_2 (dupAlg_add2
            (dupAlg_mul2 dupAlg_Wq_1 dupAlg_Wq_1) (dupAlg_scale2 (2) (dupAlg_mul2 dupAlg_Wq_0
            dupAlg_Wq_2)))))) (dupAlg_scale2 (20) (dupAlg_add2 (dupAlg_mul2 dupAlg_q4_0 dupAlg_K_2)
            (dupAlg_mul2 dupAlg_q4_1 dupAlg_K_1)))) = true := rfl
        have he := hev2_zero _ hc
        simp only [hev2_sub, hev2_add, hev2_scale, hev2_mul] at he
        push_cast at he
        linarith only [he]
      have h3 : 2 * ((-1) * (ev dupAlg_E1 * ev dupAlg_E2 * ev dupAlg_p33_3) -
          ev dupAlg_E1 * ev dupAlg_p22_3 - 5 * (ev dupAlg_E1 * ev dupAlg_p33_3) +
          2 * ev dupAlg_p21_3 - 4 * (ev dupAlg_E2 * ev dupAlg_p32_3) +
          (-10) * ev dupAlg_p32_3) - (-10) * (ev dupAlg_Wq_1 * ev dupAlg_Wq_2) -
          20 * (ev dupAlg_q4_1 * ev dupAlg_K_2) = 0 := by
        have hc : dupAlg_zero2 (dupAlg_sub2 (dupAlg_sub2 (dupAlg_scale2 (2) (dupAlg_add2
            (dupAlg_sub2 (dupAlg_add2 (dupAlg_sub2 (dupAlg_sub2 (dupAlg_scale2 (-1) (dupAlg_mul2
            (dupAlg_mul2 dupAlg_E1 dupAlg_E2) dupAlg_p33_3)) (dupAlg_mul2 dupAlg_E1 dupAlg_p22_3))
            (dupAlg_scale2 (5) (dupAlg_mul2 dupAlg_E1 dupAlg_p33_3))) (dupAlg_scale2 (2)
            dupAlg_p21_3)) (dupAlg_scale2 (4) (dupAlg_mul2 dupAlg_E2 dupAlg_p32_3))) (dupAlg_scale2
            (-10) dupAlg_p32_3))) (dupAlg_scale2 (-10) (dupAlg_mul2 dupAlg_Wq_1 dupAlg_Wq_2)))
            (dupAlg_scale2 (20) (dupAlg_mul2 dupAlg_q4_1 dupAlg_K_2))) = true := rfl
        have he := hev2_zero _ hc
        simp only [hev2_sub, hev2_add, hev2_scale, hev2_mul] at he
        push_cast at he
        linarith only [he]
      have h4 : (-5) * (ev dupAlg_D4_4 - ev dupAlg_Wq_2 * ev dupAlg_Wq_2) = 0 := by
        have hc : dupAlg_zero2 (dupAlg_scale2 (-5) (dupAlg_sub2 dupAlg_D4_4 (dupAlg_mul2 dupAlg_Wq_2
            dupAlg_Wq_2))) = true := rfl
        have he := hev2_zero _ hc
        simp only [hev2_sub, hev2_scale, hev2_mul] at he
        push_cast at he
        linarith only [he]
      linear_combination h0 + x₄ * h1 + x₄ ^ 2 * h2 + x₄ ^ 3 * h3 + x₄ ^ 4 * h4
  rcases h_poly_ids with ⟨hk1, hk2, hk3, hkW, hquot⟩
  refine ⟨hDh, ?_, ?_, ?_, ?_, ?_⟩
  · linear_combination hz1_red + 25 * hk1 + 25 * (-40 * s₁) * hKr - hD1_br
  · linear_combination hz2_red + 25 * hk2 + 25 * (-80 * s₂ - 100) * hKr - hD2_eq
  · linear_combination hz3_red + 25 * hk3 + 25 * (-60 * s₁ ^ 3 + 40 * s₁ * s₂ +
      100 * s₁ - 40 * x₄) * hKr - hD3_br
  · linear_combination hW_red + 25 * hkW + 25 * (5 * s₁ * (3 * s₁ ^ 2 - 2 * s₂ - 5)) * hKr
  · have h_final : 2 * R_elim = 5 * (D₄_red - W_quot ^ 2) := by
      linear_combination hquot +
        20 * (3 * s₁ ^ 4 + s₁ ^ 2 * s₂ - 5 * s₁ ^ 2 + 4 * s₁ * x₄ - 3 * s₂ ^ 2 - 5 * s₂ + 2) * hKr
    linear_combination 20 * hrest_scale + 250 * hrest_elim + 125 * h_final - hD4_br

end SingmastersConjecture
