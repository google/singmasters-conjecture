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
public import SingmastersConjecture.FourFive.Jacobian.Kummer.Defs
public import SingmastersConjecture.FourFive.Jacobian.Kummer.CoprimeDeg2.Defs
public import SingmastersConjecture.FourFive.Jacobian.Kummer.KronPoly

@[expose] public section

namespace SingmastersConjecture

open KronPoly

def cd2_pR : PQ3 :=
  [(0,[(0,[544]),(16,[1296,514]),(32,[512]),(1,[785]),(17,[769]),(2,[528])])]
def cd2_pKx : PQ3 :=
  [(0,[(0,[8192]),(16,[20480]),(32,[16896]),(48,[5120]),(64,[512]),(1,[51200]),(17,[10240]),(18,
  [8448]),(3,[10496])]),(1,[(0,[10496]),(1,[4352]),(17,[5120]),(33,[1280])]),(2,[(16,[2304]),(2,
  [512])])]
def cd2_twoM1 : PQ3 :=
  [(0,[(0,[40977,51202]),(16,[41217,51217,5153]),(32,[51457,5123]),(48,[5377]),(1,[41232,51488,
  5424,102657]),(17,[40960,51216,10514]),(33,[5136,5122]),(2,[51200,5153]),(18,[10513]),(3,
  [5152])]),(16,[(0,[5152]),(16,[10512,5122]),(32,[5120]),(1,[5393]),(17,[5377]),(2,[5136])]),(1,
  [(0,[5152]),(16,[10512,5122]),(32,[5120]),(1,[5393]),(17,[5377]),(2,[5136])])]
def cd2_twoM2 : PQ3 :=
  [(0,[(0,[41248,25904,102673,40978,51203]),(16,[81936,25632,10544,102401,25618]),(32,[41216,
  25616,20512,25602]),(48,[25856,10512,10242]),(1,[102416,41233,25889,51458]),(17,[102656,41217,
  51473,10529]),(33,[25857,10513]),(2,[25632,10288,51457]),(18,[40960,25616]),(3,[51200])]),(16,
  [(1,[5152]),(17,[10512,5122]),(33,[5120]),(2,[5393]),(18,[5377]),(3,[5136])]),(1,[(0,[5153]),
  (16,[10513,5123]),(32,[5121]),(1,[5394]),(17,[5378]),(2,[5137])])]
def cd2_twoM3 : PQ3 :=
  [(0,[(0,[51232,20769,51474]),(16,[102672,51489,51202,20483]),(32,[51200,20481,51217,10529]),(48,
  [10257]),(1,[20512,20498,51203]),(17,[51232,10288,41218]),(33,[20736,51472,10528]),(2,[51216,
  41233,102658]),(18,[51456,20481]),(3,[20496,51201])]),(16,[(16,[5152]),(32,[10512,5122]),(48,
  [5120]),(17,[5393]),(33,[5377]),(18,[5136])]),(1,[(0,[5168]),(16,[10528,5138]),(32,[5136]),(1,
  [5409]),(17,[5393]),(2,[5152])])]
def cd2_N1_1 : PQ3 :=
  [(0,[(0,[1312]),(16,[2064]),(32,[1280])])]
def cd2_N1_2 : PQ3 :=
  [(0,[(0,[1297]),(16,[1025]),(1,[1040]),(17,[1280])])]
def cd2_N1_4 : PQ3 :=
  [(0,[(0,[1282]),(1,[2049]),(2,[1280])])]
def cd2_N2_1 : PQ3 :=
  [(0,[(0,[1313]),(32,[1025]),(1,[1056]),(33,[1280])])]
def cd2_N2_2 : PQ3 :=
  [(0,[(0,[1056,1298]),(16,[2320]),(32,[1024]),(1,[1041]),(17,[1025]),(18,[1280])])]
def cd2_N2_4 : PQ3 :=
  [(0,[(0,[2065,1283]),(16,[2305]),(1,[2320,1026]),(17,[2048]),(2,[1025]),(3,[1280])])]
def cd2_N3_1 : PQ3 :=
  [(0,[(16,[1298]),(17,[2065]),(18,[1296])])]
def cd2_N3_2 : PQ3 :=
  [(0,[(16,[1041,1283]),(32,[1281]),(17,[1296,2050]),(33,[1024]),(18,[1281])])]
def cd2_N3_3 : PQ3 :=
  [(0,[(0,[1057]),(16,[1297]),(1,[1312,1298]),(17,[1040]),(2,[2065]),(3,[1296])])]
def cd2_N3_4 : PQ3 :=
  [(0,[(0,[1312,1042]),(16,[2064,1282]),(32,[1280]),(1,[1283]),(2,[1296,2050]),(18,[1024]),(3,
  [1281])])]

/-- Evaluates a `PQ3` literal at `(x4, y4, s1, s2, t1, t2)` given `d` pushed `letC` bindings
    above `[s1, t1, s2, t2, x4, y4]`. -/
def cd2Lit (d : ℕ) (p : PQ3) : PExpr :=
  .pq3 (d + 4) (d + 5) d (d + 2) (d + 1) (d + 3) p

/-- Evaluates a `PQ3` literal at swapped `(y4, x4, t1, t2, s1, s2)`. -/
def cd2LitSw (d : ℕ) (p : PQ3) : PExpr :=
  .pq3 (d + 5) (d + 4) (d + 1) (d + 3) d (d + 2) p

def cd2BDataE (k4 k2 k3 : PExpr) : PExpr × PExpr × PExpr :=
  let sq1 := 5 * (k4 + k2 * (k2 ^ 2 - k3 - 5))
  let mid2 := 5 * k2 ^ 4 - (15 * k3 + 25) * k2 ^ 2 + 5 * k3 ^ 2 + 25 * k3 + 20 - k2 * sq1
  let sq0 := (-5) * k3 * k2 ^ 3 + (10 * k3 ^ 2 + 25 * k3) * k2 + 25 + k3 * sq1
  (sq1, mid2, sq0)

def cd2TwoElimE (bd : PExpr × PExpr × PExpr) (A1 A0 C1 C0 : PExpr) : PExpr :=
  2 * (A1 * C1) * bd.1 + (A1 * C0 + A0 * C1) * bd.2.1 + 2 * (A0 * C0) * bd.2.2

def cd2FelE (bd dd : PExpr × PExpr × PExpr)
    (P Q : PExpr × PExpr × PExpr × PExpr) : PExpr :=
  let b11 := 2 * bd.1; let b10 := bd.2.1; let b00 := 2 * bd.2.2
  let d11 := 2 * dd.1; let d10 := dd.2.1; let d00 := 2 * dd.2.2
  let (p11, p10, p01, p00) := P; let (q11, q10, q01, q00) := Q
  b11 * (d11 * (p11 * q11) + d10 * (p11 * q10 + p10 * q11) + d00 * (p10 * q10)) +
  b10 * (d11 * (p11 * q01 + p01 * q11) +
    d10 * (p11 * q00 + p10 * q01 + p01 * q10 + p00 * q11) + d00 * (p10 * q00 + p00 * q10)) +
  b00 * (d11 * (p01 * q01) + d10 * (p01 * q00 + p00 * q01) + d00 * (p00 * q00))

def cd2Eval4 (b1 b0 d1 d0 : ℚ) (p : ℚ × ℚ × ℚ × ℚ) : ℚ :=
  p.1 * (b1 * d1) + p.2.1 * (b1 * d0) + p.2.2.1 * (b0 * d1) + p.2.2.2 * (b0 * d0)

def cd2BDataR (k4 k2 k3 : ℚ) : ℚ × ℚ × ℚ :=
  let sq1 := 5 * (k4 + k2 * (k2 ^ 2 - k3 - 5))
  let mid2 := 5 * k2 ^ 4 - (15 * k3 + 25) * k2 ^ 2 + 5 * k3 ^ 2 + 25 * k3 + 20 - k2 * sq1
  let sq0 := (-5) * k3 * k2 ^ 3 + (10 * k3 ^ 2 + 25 * k3) * k2 + 25 + k3 * sq1
  (sq1, mid2, sq0)

def cd2FelR (bd dd : ℚ × ℚ × ℚ) (P Q : ℚ × ℚ × ℚ × ℚ) : ℚ :=
  let b11 := 2 * bd.1; let b10 := bd.2.1; let b00 := 2 * bd.2.2
  let d11 := 2 * dd.1; let d10 := dd.2.1; let d00 := 2 * dd.2.2
  let (p11, p10, p01, p00) := P; let (q11, q10, q01, q00) := Q
  b11 * (d11 * (p11 * q11) + d10 * (p11 * q10 + p10 * q11) + d00 * (p10 * q10)) +
  b10 * (d11 * (p11 * q01 + p01 * q11) +
    d10 * (p11 * q00 + p10 * q01 + p01 * q10 + p00 * q11) + d00 * (p10 * q00 + p00 * q10)) +
  b00 * (d11 * (p01 * q01) + d10 * (p01 * q00 + p00 * q01) + d00 * (p00 * q00))

theorem evalR_cd2FelE (env : List ℚ) (bd dd : PExpr × PExpr × PExpr)
    (P Q : PExpr × PExpr × PExpr × PExpr) :
    evalR env (cd2FelE bd dd P Q) =
      cd2FelR (evalR env bd.1, evalR env bd.2.1, evalR env bd.2.2)
        (evalR env dd.1, evalR env dd.2.1, evalR env dd.2.2)
        (evalR env P.1, evalR env P.2.1, evalR env P.2.2.1, evalR env P.2.2.2)
        (evalR env Q.1, evalR env Q.2.1, evalR env Q.2.2.1, evalR env Q.2.2.2) := by
  simp only [cd2FelE, cd2FelR, evalR_add, evalR_mul, evalR_ofNat, Nat.cast_ofNat]

private def cd2BaseProg : PCheck :=
  let v (k : ℕ) := PExpr.var k
  let s1 := v 0; let t1 := v 1; let s2 := v 2; let t2 := v 3; let x4 := v 4; let y4 := v 5
  let al1 := s1 - t1; let al0 := t2 - s2
  let R := al1 ^ 2 * s2 + al1 * al0 * s1 + al0 ^ 2
  let E1 := s1 + t1; let E2 := s2 + t2 + s1 * t1
  let bd := cd2BDataE x4 s1 s2; let dd := cd2BDataE y4 t1 t2
  let c3b1 := al0; let c3b0 := -al1
  let cu0b1 := al1 * s2; let cu0b0 := al1 * s1 + al0
  let c2b1 := cu0b1 - t1 * c3b1; let c2b0 := cu0b0 - t1 * c3b0
  let c1b1 := t2 * c3b1 - t1 * cu0b1; let c1b0 := t2 * c3b0 - t1 * cu0b0
  let c3d1 := -al0; let c3d0 := al1
  let cu0d1 := -(al1 * t2); let cu0d0 := -(al1 * t1 + al0)
  let c2d1 := cu0d1 - s1 * c3d1; let c2d0 := cu0d0 - s1 * c3d0
  let c1d1 := s2 * c3d1 - s1 * cu0d1; let c1d0 := s2 * c3d0 - s1 * cu0d0
  let lR := cd2Lit 0 cd2_pR
  let lm1 := cd2Lit 0 cd2_twoM1; let lm2 := cd2Lit 0 cd2_twoM2; let lm3 := cd2Lit 0 cd2_twoM3
  let ln11 := cd2Lit 0 cd2_N1_1; let ln12 := cd2Lit 0 cd2_N1_2; let ln14 := cd2Lit 0 cd2_N1_4
  let ln21 := cd2Lit 0 cd2_N2_1; let ln22 := cd2Lit 0 cd2_N2_2; let ln24 := cd2Lit 0 cd2_N2_4
  let ln31 := cd2Lit 0 cd2_N3_1; let ln32 := cd2Lit 0 cd2_N3_2
  let ln33 := cd2Lit 0 cd2_N3_3; let ln34 := cd2Lit 0 cd2_N3_4
  .eqC R lR <|
  .eqC (quarticE ![1, s1, s2, x4]) (cd2Lit 0 cd2_pKx) <|
  .eqC (quarticE ![1, t1, t2, y4]) (cd2LitSw 0 cd2_pKx) <|
  .eqC (cd2TwoElimE bd c3b1 c3b0 c3b1 c3b0 + cd2TwoElimE dd c3d1 c3d0 c3d1 c3d0) lm1 <|
  .eqC (10 * lR ^ 2 - 2 * (cd2TwoElimE bd c3b1 c3b0 c2b1 c2b0 +
        cd2TwoElimE dd c3d1 c3d0 c2d1 c2d0) - E1 * lm1) lm2 <|
  .eqC (2 * (cd2TwoElimE bd c3b1 c3b0 c1b1 c1b0 + cd2TwoElimE dd c3d1 c3d0 c1d1 c1d0) +
        (cd2TwoElimE bd c2b1 c2b0 c2b1 c2b0 + cd2TwoElimE dd c2d1 c2d0 c2d1 c2d0) -
        (E1 * lm2 + E2 * lm1)) lm3 <|
  .eqC (2 * (c3b1 * c3d1)) ln11 <| .eqC (2 * (c3b1 * c3d0)) ln12 <|
  .eqC (2 * (c3b0 * c3d1)) ln12 <| .eqC (2 * (c3b0 * c3d0)) ln14 <|
  .eqC (-(2 * (c3b1 * c2d1 + c2b1 * c3d1)) - E1 * ln11) ln21 <|
  .eqC (-(2 * (c3b1 * c2d0 + c2b1 * c3d0)) - E1 * ln12) ln22 <|
  .eqC (-(2 * (c3b0 * c2d1 + c2b0 * c3d1)) - E1 * ln12) ln22 <|
  .eqC (-(2 * (c3b0 * c2d0 + c2b0 * c3d0)) - E1 * ln14) ln24 <|
  .eqC (2 * (c3b1 * c1d1 + c1b1 * c3d1) + 2 * (c2b1 * c2d1) - (E1 * ln21 + E2 * ln11)) ln31 <|
  .eqC (2 * (c3b1 * c1d0 + c1b1 * c3d0) + 2 * (c2b1 * c2d0) - (E1 * ln22 + E2 * ln12)) ln32 <|
  .eqC (2 * (c3b0 * c1d1 + c1b0 * c3d1) + 2 * (c2b0 * c2d1) - (E1 * ln22 + E2 * ln12)) ln33 <|
  .eqC (2 * (c3b0 * c1d0 + c1b0 * c3d0) + 2 * (c2b0 * c2d0) - (E1 * ln24 + E2 * ln14)) ln34 .nil

private theorem cd2Base_chk : checkPCheck 24 [8, 8, 5, 5, 2, 2] cd2BaseProg = true := by
  decide +kernel

theorem cd2_bdata_eq (s₁ s₂ b₁ b₀ : ℚ)
    (hb1 : 2 * b₁ * b₀ = 5 * (s₁ ^ 4 - 3 * s₁ ^ 2 * s₂ + s₂ ^ 2 - 5 * s₁ ^ 2 + 5 * s₂ + 4) -
      s₁ * b₁ ^ 2)
    (hb0 : b₀ ^ 2 = 5 * (-s₁ ^ 3 * s₂ + 2 * s₁ * s₂ ^ 2 + 5 * s₁ * s₂ + 5) + s₂ * b₁ ^ 2) :
    let x₄ : ℚ := (1 / 5 : ℚ) * b₁ ^ 2 - s₁ * (s₁ ^ 2 - s₂ - 5)
    cd2BDataR x₄ s₁ s₂ = (b₁ ^ 2, 2 * b₁ * b₀, b₀ ^ 2) ∧
    rkummerQuarticR45 ![1, s₁, s₂, x₄] = 0 := by
  intro x₄
  have h1 : 5 * (x₄ + s₁ * (s₁ ^ 2 - s₂ - 5)) = b₁ ^ 2 := by dsimp only [x₄]; ring
  refine ⟨?_, ?_⟩
  · ext1
    · exact h1
    · ext1
      · dsimp only [cd2BDataR]; rw [h1]; linear_combination -hb1
      · dsimp only [cd2BDataR]; rw [h1]; linear_combination -hb0
  · have hq : 25 * rkummerQuarticR45 ![1, s₁, s₂, x₄] =
        (2 * b₁ * b₀) ^ 2 - 4 * b₁ ^ 2 * b₀ ^ 2 +
        (25 * rkummerQuarticR45 ![1, s₁, s₂, x₄] - (2 * b₁ * b₀) ^ 2 + 4 * b₁ ^ 2 * b₀ ^ 2) := by
      ring
    have hzero : 25 * rkummerQuarticR45 ![1, s₁, s₂, x₄] = 0 := by
      have hsub : 4 * b₁ ^ 2 * b₀ ^ 2 - (2 * b₁ * b₀) ^ 2 = 0 := by ring
      have hpol : 25 * rkummerQuarticR45 ![1, s₁, s₂, x₄] =
          (2 * b₁ * b₀) ^ 2 - 4 * b₁ ^ 2 * b₀ ^ 2 := by
        rw [hb1, hb0]
        simp only [rkummerQuarticR45, x₄, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
        ring
      linarith
    linarith

theorem cd2_felR_eq (b₁ b₀ d₁ d₀ : ℚ) (P Q : ℚ × ℚ × ℚ × ℚ) :
    cd2FelR (b₁ ^ 2, 2 * b₁ * b₀, b₀ ^ 2) (d₁ ^ 2, 2 * d₁ * d₀, d₀ ^ 2) P Q =
      4 * cd2Eval4 b₁ b₀ d₁ d₀ P * cd2Eval4 b₁ b₀ d₁ d₀ Q := by
  rcases P with ⟨p11, p10, p01, p00⟩; rcases Q with ⟨q11, q10, q01, q00⟩
  simp only [cd2FelR, cd2Eval4]; ring

theorem cd2_base_identities (s₁ s₂ b₁ b₀ t₁ t₂ d₁ d₀ : ℚ)
    (hb1 : 2 * b₁ * b₀ = 5 * (s₁ ^ 4 - 3 * s₁ ^ 2 * s₂ + s₂ ^ 2 - 5 * s₁ ^ 2 + 5 * s₂ + 4) -
      s₁ * b₁ ^ 2)
    (hb0 : b₀ ^ 2 = 5 * (-s₁ ^ 3 * s₂ + 2 * s₁ * s₂ ^ 2 + 5 * s₁ * s₂ + 5) + s₂ * b₁ ^ 2)
    (hd1 : 2 * d₁ * d₀ = 5 * (t₁ ^ 4 - 3 * t₁ ^ 2 * t₂ + t₂ ^ 2 - 5 * t₁ ^ 2 + 5 * t₂ + 4) -
      t₁ * d₁ ^ 2)
    (hd0 : d₀ ^ 2 = 5 * (-t₁ ^ 3 * t₂ + 2 * t₁ * t₂ ^ 2 + 5 * t₁ * t₂ + 5) + t₂ * d₁ ^ 2) :
    let x₄ : ℚ := (1 / 5 : ℚ) * b₁ ^ 2 - s₁ * (s₁ ^ 2 - s₂ - 5)
    let y₄ : ℚ := (1 / 5 : ℚ) * d₁ ^ 2 - t₁ * (t₁ ^ 2 - t₂ - 5)
    let R : ℚ := (s₁ - t₁) ^ 2 * s₂ + (s₁ - t₁) * (t₂ - s₂) * s₁ + (t₂ - s₂) ^ 2
    let ev (p : PQ3) : ℚ := evalPQ3R x₄ y₄ s₁ s₂ t₁ t₂ p
    let U4p := j45CoprimeU4 s₁ s₂ b₁ b₀ t₁ t₂ d₁ d₀ 1
    let U4m := j45CoprimeU4 s₁ s₂ b₁ b₀ t₁ t₂ d₁ d₀ (-1)
    let N1 := cd2Eval4 b₁ b₀ d₁ d₀ (ev cd2_N1_1, ev cd2_N1_2, ev cd2_N1_2, ev cd2_N1_4)
    let N2 := cd2Eval4 b₁ b₀ d₁ d₀ (ev cd2_N2_1, ev cd2_N2_2, ev cd2_N2_2, ev cd2_N2_4)
    let N3 := cd2Eval4 b₁ b₀ d₁ d₀ (ev cd2_N3_1, ev cd2_N3_2, ev cd2_N3_3, ev cd2_N3_4)
    ev cd2_pR = R ∧
    ev cd2_pKx = 0 ∧ evalPQ3R y₄ x₄ t₁ t₂ s₁ s₂ cd2_pKx = 0 ∧
    (2 * U4p 0 = ev cd2_twoM1 + 2 * N1 ∧ 2 * U4m 0 = ev cd2_twoM1 - 2 * N1) ∧
    (2 * U4p 1 = ev cd2_twoM2 + 2 * N2 ∧ 2 * U4m 1 = ev cd2_twoM2 - 2 * N2) ∧
    (2 * U4p 2 = ev cd2_twoM3 + 2 * N3 ∧ 2 * U4m 2 = ev cd2_twoM3 - 2 * N3) := by
  dsimp only
  set x₄ : ℚ := (1 / 5 : ℚ) * b₁ ^ 2 - s₁ * (s₁ ^ 2 - s₂ - 5)
  set y₄ : ℚ := (1 / 5 : ℚ) * d₁ ^ 2 - t₁ * (t₁ ^ 2 - t₂ - 5)
  obtain ⟨hbd, hkx0⟩ := cd2_bdata_eq s₁ s₂ b₁ b₀ hb1 hb0
  obtain ⟨hdd, hky0⟩ := cd2_bdata_eq t₁ t₂ d₁ d₀ hd1 hd0
  have hof : List.ofFn ![s₁, t₁, s₂, t₂, x₄, y₄] = [s₁, t₁, s₂, t₂, x₄, y₄] := rfl
  have hbase := checkPCheck_sound (R := ℚ) 24 [8, 8, 5, 5, 2, 2] rfl (by omega)
    cd2BaseProg cd2Base_chk ![s₁, t₁, s₂, t₂, x₄, y₄]
  rw [hof] at hbase
  dsimp only [cd2BaseProg, evalPCheckR] at hbase
  rcases hbase with ⟨hR, hKx, hKy, hM1, hM2, hM3, hN11, hN12, hN13, hN14,
    hN21, hN22, hN23, hN24, hN31, hN32, hN33, hN34, _⟩
  have hL : ∀ p : PQ3, evalR [s₁, t₁, s₂, t₂, x₄, y₄] (cd2Lit 0 p) =
      evalPQ3R x₄ y₄ s₁ s₂ t₁ t₂ p := fun _ => rfl
  have hLsw : ∀ p : PQ3, evalR [s₁, t₁, s₂, t₂, x₄, y₄] (cd2LitSw 0 p) =
      evalPQ3R y₄ x₄ t₁ t₂ s₁ s₂ p := fun _ => rfl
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
  have hb1_e : evalR [s₁, t₁, s₂, t₂, x₄, y₄] (cd2BDataE (.var 4) (.var 0) (.var 2)).1 = b₁ ^ 2 :=
    congrArg Prod.fst hbdE
  have hb2_e : evalR [s₁, t₁, s₂, t₂, x₄, y₄] (cd2BDataE (.var 4) (.var 0) (.var 2)).2.1 =
      2 * b₁ * b₀ := congrArg (fun x => x.2.1) hbdE
  have hb3_e : evalR [s₁, t₁, s₂, t₂, x₄, y₄] (cd2BDataE (.var 4) (.var 0) (.var 2)).2.2 = b₀ ^ 2 :=
    congrArg (fun x => x.2.2) hbdE
  have hd1_e : evalR [s₁, t₁, s₂, t₂, x₄, y₄] (cd2BDataE (.var 5) (.var 1) (.var 3)).1 = d₁ ^ 2 :=
    congrArg Prod.fst hddE
  have hd2_e : evalR [s₁, t₁, s₂, t₂, x₄, y₄] (cd2BDataE (.var 5) (.var 1) (.var 3)).2.1 =
      2 * d₁ * d₀ := congrArg (fun x => x.2.1) hddE
  have hd3_e : evalR [s₁, t₁, s₂, t₂, x₄, y₄] (cd2BDataE (.var 5) (.var 1) (.var 3)).2.2 = d₀ ^ 2 :=
    congrArg (fun x => x.2.2) hddE
  have hTE_b : ∀ A1 A0 C1 C0 : PExpr,
      evalR [s₁, t₁, s₂, t₂, x₄, y₄]
        (cd2TwoElimE (cd2BDataE (.var 4) (.var 0) (.var 2)) A1 A0 C1 C0) =
      2 * (evalR [s₁, t₁, s₂, t₂, x₄, y₄] A1 * b₁ + evalR [s₁, t₁, s₂, t₂, x₄, y₄] A0 * b₀) *
          (evalR [s₁, t₁, s₂, t₂, x₄, y₄] C1 * b₁ + evalR [s₁, t₁, s₂, t₂, x₄, y₄] C0 * b₀) := by
    intro A1 A0 C1 C0
    simp only [cd2TwoElimE, evalR_add, evalR_mul, evalR_ofNat, hb1_e, hb2_e, hb3_e, Nat.cast_ofNat]
    ring
  have hTE_d : ∀ A1 A0 C1 C0 : PExpr,
      evalR [s₁, t₁, s₂, t₂, x₄, y₄]
        (cd2TwoElimE (cd2BDataE (.var 5) (.var 1) (.var 3)) A1 A0 C1 C0) =
      2 * (evalR [s₁, t₁, s₂, t₂, x₄, y₄] A1 * d₁ + evalR [s₁, t₁, s₂, t₂, x₄, y₄] A0 * d₀) *
          (evalR [s₁, t₁, s₂, t₂, x₄, y₄] C1 * d₁ + evalR [s₁, t₁, s₂, t₂, x₄, y₄] C0 * d₀) := by
    intro A1 A0 C1 C0
    simp only [cd2TwoElimE, evalR_add, evalR_mul, evalR_ofNat, hd1_e, hd2_e, hd3_e, Nat.cast_ofNat]
    ring
  simp only [hL, hLsw, hTE_b, hTE_d, evalR_quarticE, evalR_add, evalR_sub, evalR_mul, evalR_neg,
    evalR_pow, evalR_var, evalR_ofNat, List.getD_cons_zero, List.getD_cons_succ, Nat.cast_ofNat]
    at hR hKx hKy hM1 hM2 hM3 hN11 hN12 hN13 hN14 hN21 hN22 hN23 hN24 hN31 hN32 hN33 hN34
  have hKx_eq : evalPQ3R x₄ y₄ s₁ s₂ t₁ t₂ cd2_pKx = 0 := by
    rw [← hKx]; convert hkx0 using 1; congr 1; funext i; fin_cases i <;> simp [x₄]
  have hKy_eq : evalPQ3R y₄ x₄ t₁ t₂ s₁ s₂ cd2_pKx = 0 := by
    rw [← hKy]; convert hky0 using 1; congr 1; funext i; fin_cases i <;> simp [y₄]
  set al1 := s₁ - t₁; set al0 := t₂ - s₂
  set C3b := al0 * b₁ + (-al1) * b₀
  set C2b := (al1 * s₂ - t₁ * al0) * b₁ + (al1 * s₁ + al0 - t₁ * (-al1)) * b₀
  set C1b := (t₂ * al0 - t₁ * (al1 * s₂)) * b₁ + (t₂ * (-al1) - t₁ * (al1 * s₁ + al0)) * b₀
  set C3d := (-al0) * d₁ + al1 * d₀
  set C2d := (-(al1 * t₂) - s₁ * (-al0)) * d₁ + (-(al1 * t₁ + al0) - s₁ * al1) * d₀
  set C1d := (s₂ * (-al0) - s₁ * (-(al1 * t₂))) * d₁ + (s₂ * al1 - s₁ * (-(al1 * t₁ + al0))) * d₀
  set m1 := evalPQ3R x₄ y₄ s₁ s₂ t₁ t₂ cd2_twoM1
  set m2 := evalPQ3R x₄ y₄ s₁ s₂ t₁ t₂ cd2_twoM2
  set m3 := evalPQ3R x₄ y₄ s₁ s₂ t₁ t₂ cd2_twoM3
  set Rl := evalPQ3R x₄ y₄ s₁ s₂ t₁ t₂ cd2_pR
  set E1 := s₁ + t₁; set E2 := s₂ + t₂ + s₁ * t₁
  set N1 := cd2Eval4 b₁ b₀ d₁ d₀ (evalPQ3R x₄ y₄ s₁ s₂ t₁ t₂ cd2_N1_1,
      evalPQ3R x₄ y₄ s₁ s₂ t₁ t₂ cd2_N1_2, evalPQ3R x₄ y₄ s₁ s₂ t₁ t₂ cd2_N1_2,
      evalPQ3R x₄ y₄ s₁ s₂ t₁ t₂ cd2_N1_4)
  set N2 := cd2Eval4 b₁ b₀ d₁ d₀ (evalPQ3R x₄ y₄ s₁ s₂ t₁ t₂ cd2_N2_1,
      evalPQ3R x₄ y₄ s₁ s₂ t₁ t₂ cd2_N2_2, evalPQ3R x₄ y₄ s₁ s₂ t₁ t₂ cd2_N2_2,
      evalPQ3R x₄ y₄ s₁ s₂ t₁ t₂ cd2_N2_4)
  set N3 := cd2Eval4 b₁ b₀ d₁ d₀ (evalPQ3R x₄ y₄ s₁ s₂ t₁ t₂ cd2_N3_1,
      evalPQ3R x₄ y₄ s₁ s₂ t₁ t₂ cd2_N3_2, evalPQ3R x₄ y₄ s₁ s₂ t₁ t₂ cd2_N3_3,
      evalPQ3R x₄ y₄ s₁ s₂ t₁ t₂ cd2_N3_4)
  have hm1_e : m1 = 2 * (C3b ^ 2 + C3d ^ 2) := by rw [← hM1]; dsimp only [C3b, C3d, al1, al0]; ring
  have hm2_e : m2 = 10 * Rl ^ 2 - 4 * (C3b * C2b + C3d * C2d) - E1 * m1 := by
    rw [← hM2]; dsimp only [C3b, C2b, C3d, C2d, E1, al1, al0]; ring
  have hm3_e : m3 = 4 * (C3b * C1b + C3d * C1d) + 2 * (C2b ^ 2 + C2d ^ 2) -
      (E1 * m2 + E2 * m1) := by
    rw [← hM3]; dsimp only [C3b, C2b, C1b, C3d, C2d, C1d, E1, E2, al1, al0]; ring
  have hn1_e : N1 = 2 * C3b * C3d := by
    dsimp only [N1, cd2Eval4]; rw [← hN11, ← hN12, ← hN14]; dsimp only [C3b, C3d, al1, al0]; ring
  have hn2_e : N2 = -2 * (C3b * C2d + C2b * C3d) - E1 * N1 := by
    dsimp only [N2, N1, cd2Eval4]; rw [← hN21, ← hN22, ← hN24]
    dsimp only [C3b, C2b, C3d, C2d, E1, al1, al0]; ring
  have hn3_e : N3 = 2 * (C3b * C1d + C1b * C3d) + 2 * C2b * C2d - (E1 * N2 + E2 * N1) := by
    dsimp only [N3, N2, N1, cd2Eval4]; rw [← hN31, ← hN32, ← hN33, ← hN34]
    dsimp only [C3b, C2b, C1b, C3d, C2d, C1d, E1, E2, al1, al0]; ring
  have hU_eq : ∀ eps : ℚ,
      j45CoprimeU4 s₁ s₂ b₁ b₀ t₁ t₂ d₁ d₀ eps 0 = (C3b + eps * C3d) ^ 2 ∧
      j45CoprimeU4 s₁ s₂ b₁ b₀ t₁ t₂ d₁ d₀ eps 1 =
        5 * Rl ^ 2 - 2 * (C3b + eps * C3d) * (C2b + eps * C2d) - E1 * (C3b + eps * C3d) ^ 2 ∧
      j45CoprimeU4 s₁ s₂ b₁ b₀ t₁ t₂ d₁ d₀ eps 2 =
        (C2b + eps * C2d) ^ 2 + 2 * (C3b + eps * C3d) * (C1b + eps * C1d) -
          E1 * (5 * Rl ^ 2 - 2 * (C3b + eps * C3d) * (C2b + eps * C2d) -
            E1 * (C3b + eps * C3d) ^ 2) - E2 * (C3b + eps * C3d) ^ 2 := by
    intro eps
    have hC3 : b₁ * al0 - b₀ * al1 + eps * (-d₁ * al0 + d₀ * al1) = C3b + eps * C3d := by
      dsimp only [C3b, C3d]; ring
    have hC2 : (b₁ * al1 * s₂ + b₀ * (al1 * s₁ + al0) - t₁ * (b₁ * al0 - b₀ * al1)) +
        eps * (-d₁ * al1 * t₂ - d₀ * (al1 * t₁ + al0) - s₁ * (-d₁ * al0 + d₀ * al1)) =
        C2b + eps * C2d := by dsimp only [C2b, C2d]; ring
    have hC1 : (t₂ * (b₁ * al0 - b₀ * al1) - t₁ * (b₁ * al1 * s₂ + b₀ * (al1 * s₁ + al0))) +
        eps * (s₂ * (-d₁ * al0 + d₀ * al1) - s₁ * (-d₁ * al1 * t₂ - d₀ * (al1 * t₁ + al0))) =
        C1b + eps * C1d := by dsimp only [C1b, C1d]; ring
    have hRl : al1 ^ 2 * s₂ + al1 * al0 * s₁ + al0 ^ 2 = Rl := hR
    refine ⟨?_, ?_, ?_⟩
    · simp only [j45CoprimeU4, Matrix.cons_val_zero]; rw [hC3]
    · simp only [j45CoprimeU4, Matrix.cons_val_one]
      change 5 * _ ^ 2 - 2 * _ * _ - E1 * _ ^ 2 = _; rw [hRl, hC3, hC2]
    · simp only [j45CoprimeU4, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
      change _ ^ 2 + 2 * _ * _ - E1 * (5 * _ ^ 2 - 2 * _ * _ - E1 * _ ^ 2) - E2 * _ ^ 2 = _
      rw [hRl, hC3, hC2, hC1]
  refine ⟨hR.symm, hKx_eq, hKy_eq, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [(hU_eq 1).1, hm1_e, hn1_e]; ring
  · rw [(hU_eq (-1)).1, hm1_e, hn1_e]; ring
  · rw [(hU_eq 1).2.1, hm2_e, hm1_e, hn2_e, hn1_e]; ring
  · rw [(hU_eq (-1)).2.1, hm2_e, hm1_e, hn2_e, hn1_e]; ring
  · rw [(hU_eq 1).2.2, hm3_e, hm2_e, hm1_e, hn3_e, hn2_e, hn1_e]; ring
  · rw [(hU_eq (-1)).2.2, hm3_e, hm2_e, hm1_e, hn3_e, hn2_e, hn1_e]; ring

end SingmastersConjecture
