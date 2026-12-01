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
public import SingmastersConjecture.FourFive.Jacobian.Kummer.KronPoly

@[expose] public section

namespace SingmastersConjecture

open KronPoly

private abbrev QExpr := PExpr × PExpr

private def qAdd (x y : QExpr) : QExpr := (x.1 + y.1, x.2 + y.2)
private def qSub (x y : QExpr) : QExpr := (x.1 - y.1, x.2 - y.2)
private def qNeg (x : QExpr) : QExpr := (-x.1, -x.2)
private def qSc (c : ℤ) (x : QExpr) : QExpr := (.sc c x.1, .sc c x.2)

private def qMul (p2 : PExpr) (x y : QExpr) : QExpr :=
  match x.2, y.2 with
  | .cst 0, .cst 0 => (x.1 * y.1, .cst 0)
  | .cst 0, _ => (x.1 * y.1, x.1 * y.2)
  | _, .cst 0 => (x.1 * y.1, x.2 * y.1)
  | _, _ => (x.1 * y.1 + x.2 * y.2 * p2, x.1 * y.2 + x.2 * y.1)

private def noPQ3 : PExpr → Bool
  | .var _ | .cst _ => true
  | .neg a | .sc _ a | .pow a _ => noPQ3 a
  | .add a b | .sub a b | .mul a b => noPQ3 a && noPQ3 b
  | .letE _ _ | .pq3 .. => false

private def qPow (p2 : PExpr) (x : QExpr) : ℕ → QExpr
  | 0 => (.cst 1, .cst 0)
  | n + 1 => qMul p2 x (qPow p2 x n)

private def reduceQuad (p2 : PExpr) : PExpr → QExpr
  | .var 0 => (.cst 0, .cst 1)
  | .var (k + 1) => (.var k, .cst 0)
  | .cst c => (.cst c, .cst 0)
  | .neg a => qNeg (reduceQuad p2 a)
  | .add a b => qAdd (reduceQuad p2 a) (reduceQuad p2 b)
  | .sub a b => qSub (reduceQuad p2 a) (reduceQuad p2 b)
  | .mul a b => qMul p2 (reduceQuad p2 a) (reduceQuad p2 b)
  | .sc c a => qSc c (reduceQuad p2 a)
  | .pow a n => qPow p2 (reduceQuad p2 a) n
  | .letE _ _ | .pq3 .. => (.cst 0, .cst 0)

private def evalQR (env : List ℚ) (p : ℚ) (q : QExpr) : ℚ :=
  evalR env q.1 + evalR env q.2 * p

private theorem evalQR_qAdd (env : List ℚ) (p : ℚ) (x y : QExpr) :
    evalQR env p (qAdd x y) = evalQR env p x + evalQR env p y := by
  simp only [evalQR, qAdd, evalR_add]; ring

private theorem evalQR_qSub (env : List ℚ) (p : ℚ) (x y : QExpr) :
    evalQR env p (qSub x y) = evalQR env p x - evalQR env p y := by
  simp only [evalQR, qSub, evalR_sub]; ring

private theorem evalQR_qNeg (env : List ℚ) (p : ℚ) (x : QExpr) :
    evalQR env p (qNeg x) = -evalQR env p x := by
  simp only [evalQR, qNeg, evalR_neg]; ring

private theorem evalQR_qSc (env : List ℚ) (p : ℚ) (c : ℤ) (x : QExpr) :
    evalQR env p (qSc c x) = (c : ℚ) * evalQR env p x := by
  simp only [evalQR, qSc, evalR_sc]; ring

private theorem evalQR_qMul (env : List ℚ) (p : ℚ) (p2 : PExpr)
    (hp2 : p ^ 2 = evalR env p2) (x y : QExpr) :
    evalQR env p (qMul p2 x y) = evalQR env p x * evalQR env p y := by
  rcases x with ⟨a, b⟩; rcases y with ⟨c, d⟩
  unfold qMul; dsimp only
  split
  · simp only [evalQR, evalR_mul, evalR_cst, Int.cast_zero, zero_mul, add_zero]
  · simp only [evalQR, evalR_mul, evalR_cst, Int.cast_zero, zero_mul, add_zero]; ring
  · simp only [evalQR, evalR_mul, evalR_cst, Int.cast_zero, zero_mul, add_zero]; ring
  · simp only [evalQR, evalR_add, evalR_mul]
    linear_combination -(evalR env b * evalR env d) * hp2

private theorem evalQR_qPow (env : List ℚ) (p : ℚ) (p2 : PExpr)
    (hp2 : p ^ 2 = evalR env p2) (x : QExpr) :
    ∀ n : ℕ, evalQR env p (qPow p2 x n) = evalQR env p x ^ n
  | 0 => by simp [qPow, evalQR, evalR_cst]
  | n + 1 => by
    rw [qPow, evalQR_qMul _ _ _ hp2, evalQR_qPow _ _ _ hp2 x n, pow_succ']

private theorem evalQR_reduceQuad (env : List ℚ) (p : ℚ) (p2 : PExpr)
    (hp2 : p ^ 2 = evalR env p2) :
    ∀ e : PExpr, noPQ3 e = true → evalQR env p (reduceQuad p2 e) = evalR (p :: env) e := by
  intro e he
  induction e with
  | var k => cases k <;> simp [reduceQuad, evalQR, evalR]
  | cst c => simp [reduceQuad, evalQR, evalR]
  | neg a ih => simp only [reduceQuad, evalQR_qNeg, evalR, ih he]
  | add a b iha ihb =>
    simp only [noPQ3, Bool.and_eq_true] at he
    simp only [reduceQuad, evalQR_qAdd, evalR, iha he.1, ihb he.2]
  | sub a b iha ihb =>
    simp only [noPQ3, Bool.and_eq_true] at he
    simp only [reduceQuad, evalQR_qSub, evalR, iha he.1, ihb he.2]
  | mul a b iha ihb =>
    simp only [noPQ3, Bool.and_eq_true] at he
    simp only [reduceQuad, evalQR_qMul _ _ _ hp2, evalR, iha he.1, ihb he.2]
  | sc c a ih => simp only [reduceQuad, evalQR_qSc, evalR, ih he]
  | pow a n ih => simp only [reduceQuad, evalQR_qPow _ _ _ hp2, evalR, ih he]
  | letE _ _ => simp [noPQ3] at he
  | pq3 _ _ _ _ _ _ _ => simp [noPQ3] at he

private theorem noPQ3_biquadE (i j : Fin 4) (X Y : Fin 4 → PExpr)
    (hX : ∀ k, noPQ3 (X k) = true) (hY : ∀ k, noPQ3 (Y k) = true) :
    noPQ3 (biquadE i j X Y) = true := by
  have hadd : ∀ a b, noPQ3 (a + b) = (noPQ3 a && noPQ3 b) := fun _ _ => rfl
  have hsub : ∀ a b, noPQ3 (a - b) = (noPQ3 a && noPQ3 b) := fun _ _ => rfl
  have hmul : ∀ a b, noPQ3 (a * b) = (noPQ3 a && noPQ3 b) := fun _ _ => rfl
  have hneg : ∀ a, noPQ3 (-a) = noPQ3 a := fun _ => rfl
  have hnat : ∀ n : ℕ, noPQ3 (no_index (OfNat.ofNat n) : PExpr) = true := fun _ => rfl
  have hS : ∀ a b c d, noPQ3 (symPairE X Y a b c d) = true := fun a b c d => by
    simp only [symPairE, hadd, hmul, hX, hY, Bool.and_self]
  have hD : ∀ a b, noPQ3 (diagPairE X Y a b) = true := fun a b => by
    simp only [diagPairE, hmul, hX, hY, Bool.and_self]
  fin_cases i <;> fin_cases j <;>
    simp only [biquadE, hadd, hsub, hmul, hneg, hnat, hS, hD, Bool.and_self]

private def hornerE (x : PExpr) : List ℤ → PExpr
  | [] => .cst 0
  | c :: cs => .cst c + x * hornerE x cs

private def eqQC (a b : QExpr) (rest : PCheck) : PCheck :=
  .eqC a.1 b.1 (.eqC a.2 b.2 rest)

private theorem evalPCheckR_eqQC {env : List ℚ} {p : ℚ} {a b : QExpr} {rest : PCheck}
    (h : evalPCheckR env (eqQC a b rest)) :
    evalQR env p a = evalQR env p b ∧ evalPCheckR env rest :=
  ⟨by dsimp only [evalQR]; rw [h.1, h.2.1], h.2.2⟩

private def bindList (d : ℕ) : List ((ℕ → PExpr) → PExpr) → ((ℕ → PExpr) → PCheck) → PCheck
  | [], body => body (fun l => .var (d - 1 - l))
  | f :: fs, body => .letC (f (fun l => .var (d - 1 - l))) (bindList (d + 1) fs body)

private def BindOk (d : ℕ) : List ℚ → List ((ℕ → PExpr) → PExpr) → List ℚ → Prop
  | _, [], [] => True
  | env, f :: fs, v :: vs =>
    v = evalR env (f (fun l => .var (d - 1 - l))) ∧ BindOk (d + 1) (v :: env) fs vs
  | _, _, _ => False

private theorem evalPCheckR_bindList (d : ℕ) (env : List ℚ) (fs : List ((ℕ → PExpr) → PExpr))
    (vs : List ℚ) (body : (ℕ → PExpr) → PCheck)
    (hok : BindOk d env fs vs) (h : evalPCheckR env (bindList d fs body)) :
    evalPCheckR (vs.reverse ++ env) (body (fun l => .var (d + vs.length - 1 - l))) := by
  induction fs generalizing d env vs with
  | nil => cases vs with | nil => simpa [bindList] using h | cons _ _ => cases hok
  | cons f fs ih =>
    cases vs with
    | nil => cases hok
    | cons v vs =>
      have h1 := ih (d + 1) (v :: env) vs hok.2 (h v hok.1)
      have hlen : d + 1 + vs.length - 1 = d + (v :: vs).length - 1 := by
        simp only [List.length_cons]; omega
      simpa only [List.reverse_cons, List.append_assoc, List.singleton_append, hlen] using h1

private def prod125a (frfu ai Bi aj Bj : PExpr) : PExpr :=
  5 * (ai * aj + Bi * Bj * frfu)

private def prod125b (ai Bi aj Bj : PExpr) : PExpr :=
  ai * Bj + aj * Bi

-- Levels in case2aDefs (initial env = [r, t], depth 2: 0=t, 1=r):
--  2:u, 3:fr, 4:fu, 5:fpr, 6:fppr, 7:frfu, 8:p2, 9:q2, 10:l2u,
-- 11:a3, 12:B3, 13:a2, 14:B2, 15:a1, 16:B1, 17:E1, 18:E2, 19:wqYr, 20:wqYu,
-- 21..30: c33a,c33b, c32a,c32b, c22a,c22b, c31a,c31b, c12a,c12b,
-- 31:d64, 32..37: z1a,z1b, z2a,z2b, z3a,z3b,
-- 38..41: y0,y1,y2,y3A, 42..45: x0,x1,x2,x3, 46:fac.
private def case2aDefs : List ((ℕ → PExpr) → PExpr) :=
  [ fun v => v 1 + v 0,
    fun v => v 1 ^ 5 - 5 * v 1 ^ 3 + 4 * v 1 + 5,
    fun v => v 2 ^ 5 - 5 * v 2 ^ 3 + 4 * v 2 + 5,
    fun v => 5 * v 1 ^ 4 - 15 * v 1 ^ 2 + 4,
    fun v => 20 * v 1 ^ 3 - 30 * v 1,
    fun v => v 3 * v 4,
    fun v => 25 * v 7,
    fun v => 2 * (v 3 * v 6) - v 5 ^ 2,
    fun v => 8 * v 3 ^ 2 + 4 * (v 3 * v 5 * v 0) + v 9 * v 0 ^ 2,
    fun v => -v 10,
    fun v => 8 * v 3,
    fun v => v 0 ^ 3 * v 9 + 3 * (v 1 * v 10),
    fun v => -(24 * (v 1 * v 3)),
    fun v => 4 * (v 0 ^ 3 * v 3 * v 5) - 2 * (v 0 ^ 3 * v 1 * v 9) - 3 * (v 1 ^ 2 * v 10),
    fun v => 24 * (v 1 ^ 2 * v 3),
    fun v => 3 * v 1 + v 2,
    fun v => 3 * v 1 ^ 2 + 3 * (v 1 * v 2),
    fun v => hornerE (v 1) [80, 16, -600, -200, 300, 61, 0, 30, 0, -15] +
      v 2 * hornerE (v 1) [48, 300, -120, -200, 335, 0, -190, 0, 35],
    fun v => hornerE (v 1) [-80, -48, 600, 440, -300, -591, 0, 270, 0, -35] +
      v 2 * hornerE (v 1) [-16, -300, -120, 200, 195, 0, -110, 0, 15],
    fun v => prod125a (v 7) (v 11) (v 12) (v 11) (v 12),
    fun v => prod125b (v 11) (v 12) (v 11) (v 12),
    fun v => prod125a (v 7) (v 11) (v 12) (v 13) (v 14),
    fun v => prod125b (v 11) (v 12) (v 13) (v 14),
    fun v => prod125a (v 7) (v 13) (v 14) (v 13) (v 14),
    fun v => prod125b (v 13) (v 14) (v 13) (v 14),
    fun v => prod125a (v 7) (v 11) (v 12) (v 15) (v 16),
    fun v => prod125b (v 11) (v 12) (v 15) (v 16),
    fun v => prod125a (v 7) (v 15) (v 16) (v 13) (v 14),
    fun v => prod125b (v 15) (v 16) (v 13) (v 14),
    fun v => 64 * (v 3 ^ 3 * v 0 ^ 6),
    fun v => 5 * v 31 - 2 * v 23 - v 17 * v 21,
    fun v => -(2 * v 24) - v 17 * v 22,
    fun v => v 25 + 2 * v 27 - v 17 * v 32 - v 18 * v 21,
    fun v => v 26 + 2 * v 28 - v 17 * v 33 - v 18 * v 22,
    fun v => 5 * (v 19 ^ 2 * v 3) + 5 * (v 20 ^ 2 * v 4) - v 17 * v 18 * v 21 - v 17 * v 25 -
      5 * (v 17 * v 21) + 5 * (v 18 * v 31) - 4 * (v 18 * v 23) + 25 * v 31 - 10 * v 23 +
      2 * v 29,
    fun v => 2 * (v 19 * v 20) - v 17 * v 18 * v 22 - v 17 * v 26 - 5 * (v 17 * v 22) -
      4 * (v 18 * v 24) - 10 * v 24 + 2 * v 30,
    fun v => 5 * v 0 ^ 2,
    fun v => 5 * (v 0 ^ 2 * (v 1 + v 2)),
    fun v => 5 * (v 0 ^ 2 * (v 1 * v 2)),
    fun v => 5 * v 4 + 5 * v 3 - 5 * (v 0 ^ 2 * (v 1 + v 2) * ((v 1 + v 2) ^ 2 - v 1 * v 2 - 5)),
    fun v => 4 * v 1 ^ 5 - 20 * v 1 ^ 3 + 16 * v 1 + 20,
    fun v => 8 * v 1 ^ 6 - 40 * v 1 ^ 4 + 32 * v 1 ^ 2 + 40 * v 1,
    fun v => 4 * v 1 ^ 7 - 20 * v 1 ^ 5 + 16 * v 1 ^ 3 + 20 * v 1 ^ 2,
    fun v => v 1 ^ 8 + 10 * v 1 ^ 6 - 31 * v 1 ^ 4 - 120 * v 1 ^ 3 + 40 * v 1 ^ 2 + 200 * v 1 + 16,
    fun v => 2 * v 0 ^ 2 ]

private def case2aBody (v : ℕ → PExpr) : PCheck :=
  let vs (l : ℕ) := PExpr.var (47 - l)
  let p2 := v 8
  let Z : Fin 4 → QExpr := ![(v 21, v 22), (v 32, v 33), (v 34, v 35), (v 36, v 37)]
  let Ym : Fin 4 → QExpr := ![(v 38, .cst 0), (v 39, .cst 0), (v 40, .cst 0), (v 41, .cst 2)]
  let Xp : Fin 4 → PExpr := ![vs 42, vs 43, vs 44, vs 45]
  let Yp : Fin 4 → PExpr := ![vs 38, vs 39, vs 40, vs 41 - 2 * .var 0]
  let fac : QExpr := (v 46, .cst 0)
  let mkP (i j : Fin 4) (rest : PCheck) : PCheck :=
    eqQC (qAdd (qMul p2 (Z i) (Ym j)) (qMul p2 (Z j) (Ym i)))
         (qMul p2 fac (reduceQuad p2 (biquadE i j Xp Yp))) rest
  eqQC (v 17 * v 23 + v 18 * v 21 - v 27 + v 25, v 17 * v 24 + v 18 * v 22 - v 28 + v 26)
       (40 * (v 3 ^ 2 * v 0 ^ 3 * v 19), 8 * (v 3 * v 0 ^ 3 * v 20)) <|
  mkP 0 0 <| mkP 0 1 <| mkP 0 2 <| mkP 0 3 <|
  mkP 1 1 <| mkP 1 2 <| mkP 1 3 <|
  mkP 2 2 <| mkP 2 3 <| mkP 3 3 .nil

private def case2aProg : PCheck := bindList 2 case2aDefs case2aBody

private theorem case2a_chk : checkPCheck 50 [35, 17] case2aProg = true := by
  decide +kernel

set_option maxHeartbeats 2000000 in
-- Kronecker polynomial soundness + rational curve algebra for Case 2a
theorem j45_shared_root_deg2_case2a_alg (r u yr yu : ℚ) (hru : u ≠ r)
    (hyr : yr ≠ 0) (hyu : yu ≠ 0)
    (hFr : yr ^ 2 = (curvePoly45 ℚ).eval r) (hFu : yu ^ 2 = (curvePoly45 ℚ).eval u) :
    j45Sr2aDE2 r u yr ≠ 0 ∧
    j45Sr2aAE2 r u = Polynomial.X ^ 4 - Polynomial.C (3 * r + u) * Polynomial.X ^ 3 +
      Polynomial.C (3 * r ^ 2 + 3 * r * u) * Polynomial.X ^ 2 -
      Polynomial.C (r ^ 3 + 3 * r ^ 2 * u) * Polynomial.X + Polynomial.C (r ^ 3 * u) ∧
    j45Sr2aHE2 r u yr yu =
      Polynomial.C ((j45Sr2aHE2 r u yr yu).coeff 3) * Polynomial.X ^ 3 +
      Polynomial.C ((j45Sr2aHE2 r u yr yu).coeff 2) * Polynomial.X ^ 2 +
      Polynomial.C ((j45Sr2aHE2 r u yr yu).coeff 1) * Polynomial.X +
      Polynomial.C ((j45Sr2aHE2 r u yr yu).coeff 0) ∧
    j45Sr2aHE2 r u yr yu ^ 2 - Polynomial.C (j45Sr2aDE2 r u yr) ^ 2 * curvePoly45 ℚ =
      j45Sr2aAE2 r u *
        (Polynomial.C (j45Sr2aZE2 r u yr yu 0) * Polynomial.X ^ 2 -
         Polynomial.C (j45Sr2aZE2 r u yr yu 1) * Polynomial.X +
         Polynomial.C (j45Sr2aZE2 r u yr yu 2)) ∧
    ((Polynomial.X - Polynomial.C r) ^ 2 ∣
       j45Sr2aHE2 r u yr yu - Polynomial.C (j45Sr2aDE2 r u yr) *
         (Polynomial.C ((curvePoly45 ℚ).derivative.eval r / (2 * yr)) * (Polynomial.X -
           Polynomial.C r) + Polynomial.C yr) ∧
     (Polynomial.X - Polynomial.C r) * (Polynomial.X - Polynomial.C u) ∣
       j45Sr2aHE2 r u yr yu - Polynomial.C (j45Sr2aDE2 r u yr) *
         (Polynomial.C ((yu - yr) / (u - r)) * (Polynomial.X - Polynomial.C r) +
           Polynomial.C yr)) ∧
    (∀ i j : Fin 4,
      (j45Sr2aZE2 r u yr yu i / 125) * j45Sr2aYUs r u yr (-yu) j +
      (j45Sr2aZE2 r u yr yu j / 125) * j45Sr2aYUs r u yr (-yu) i =
        2 * (u - r) ^ 2 * rkummerBiquad45 i j (rkummerDeltaR45 ![0, 1, r,
          r ^ 2]) (j45Sr2aYUs r u yr yu)) := by
  have _ := hyu
  have hF_poly : curvePoly45 ℚ = Polynomial.C 5 * Polynomial.X ^ 5 -
      Polynomial.C 25 * Polynomial.X ^ 3 + Polynomial.C 20 * Polynomial.X + Polynomial.C 25 := by
    simp only [curvePoly45, polyF45, map_ofNat]; ring
  have hFp_poly : (curvePoly45 ℚ).derivative = Polynomial.C 25 * Polynomial.X ^ 4 -
      Polynomial.C 75 * Polynomial.X ^ 2 + Polynomial.C 20 := by
    rw [hF_poly]; simp only [Polynomial.derivative_add, Polynomial.derivative_sub,
      Polynomial.derivative_mul, Polynomial.derivative_pow, Polynomial.derivative_X,
      Polynomial.derivative_C, Nat.cast_ofNat]; simp only [map_ofNat]; ring
  have hFpp_poly : (curvePoly45 ℚ).derivative.derivative =
      Polynomial.C 100 * Polynomial.X ^ 3 - Polynomial.C 150 * Polynomial.X := by
    rw [hFp_poly]; simp only [Polynomial.derivative_add, Polynomial.derivative_sub,
      Polynomial.derivative_mul, Polynomial.derivative_pow, Polynomial.derivative_X,
      Polynomial.derivative_C, Nat.cast_ofNat]; simp only [map_ofNat]; ring
  obtain ⟨t, ht⟩ : ∃ x : ℚ, x = u - r := ⟨_, rfl⟩
  obtain ⟨p, hp⟩ : ∃ x : ℚ, x = yr * yu := ⟨_, rfl⟩
  obtain ⟨fr, hfr⟩ : ∃ x : ℚ, x = r ^ 5 - 5 * r ^ 3 + 4 * r + 5 := ⟨_, rfl⟩
  obtain ⟨fu, hfu⟩ : ∃ x : ℚ, x = u ^ 5 - 5 * u ^ 3 + 4 * u + 5 := ⟨_, rfl⟩
  obtain ⟨fpr, hfpr⟩ : ∃ x : ℚ, x = 5 * r ^ 4 - 15 * r ^ 2 + 4 := ⟨_, rfl⟩
  obtain ⟨fppr, hfppr⟩ : ∃ x : ℚ, x = 20 * r ^ 3 - 30 * r := ⟨_, rfl⟩
  obtain ⟨frfu, hfrfu⟩ : ∃ x : ℚ, x = fr * fu := ⟨_, rfl⟩
  obtain ⟨p2v, hp2v⟩ : ∃ x : ℚ, x = 25 * frfu := ⟨_, rfl⟩
  obtain ⟨q2, hq2⟩ : ∃ x : ℚ, x = 2 * (fr * fppr) - fpr ^ 2 := ⟨_, rfl⟩
  obtain ⟨l2u, hl2u⟩ : ∃ x : ℚ, x = 8 * fr ^ 2 + 4 * (fr * fpr * t) + q2 * t ^ 2 := ⟨_, rfl⟩
  have ht_ne : t ≠ 0 := by rw [ht]; exact sub_ne_zero.mpr hru
  have hu_rt : r + t = u := by rw [ht]; ring
  have hFr_val : (curvePoly45 ℚ).eval r = 5 * fr := by
    rw [hF_poly, hfr]; simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
      Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X]; ring
  have hFu_val : (curvePoly45 ℚ).eval u = 5 * fu := by
    rw [hF_poly, hfu]; simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
      Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X]; ring
  have hFpr_val : (curvePoly45 ℚ).derivative.eval r = 5 * fpr := by
    rw [hFp_poly, hfpr]; simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
      Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X]; ring
  have hFppr_val : (curvePoly45 ℚ).derivative.derivative.eval r = 5 * fppr := by
    rw [hFpp_poly, hfppr]; simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_C, Polynomial.eval_X]; ring
  have hyr2 : yr ^ 2 = 5 * fr := hFr.trans hFr_val
  have hyu2 : yu ^ 2 = 5 * fu := hFu.trans hFu_val
  have hp2 : p ^ 2 = p2v := by
    rw [hp, hp2v, hfrfu]; linear_combination yu ^ 2 * hyr2 + 5 * fr * hyu2
  have hDE2_ne : j45Sr2aDE2 r u yr ≠ 0 := by
    dsimp only [j45Sr2aDE2]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 3 hyr))
      (pow_ne_zero 3 (sub_ne_zero.mpr hru))
  have hDE2_sq : j45Sr2aDE2 r u yr ^ 2 = 8000 * fr ^ 3 * t ^ 6 := by
    dsimp only [j45Sr2aDE2]; rw [ht]
    have hyr6 : yr ^ 6 = 125 * fr ^ 3 := by
      linear_combination (yr ^ 4 + 5 * fr * yr ^ 2 + 25 * fr ^ 2) * hyr2
    linear_combination 64 * (u - r) ^ 6 * hyr6
  have hAE2 : j45Sr2aAE2 r u =
      Polynomial.X ^ 4 - Polynomial.C (3 * r + u) * Polynomial.X ^ 3 +
      Polynomial.C (3 * r ^ 2 + 3 * r * u) * Polynomial.X ^ 2 -
      Polynomial.C (r ^ 3 + 3 * r ^ 2 * u) * Polynomial.X + Polynomial.C (r ^ 3 * u) := by
    simp only [j45Sr2aAE2, map_add, map_mul, map_pow, map_ofNat]; ring
  obtain ⟨a3, ha3⟩ : ∃ x : ℚ, x = -l2u := ⟨_, rfl⟩
  obtain ⟨B3, hB3⟩ : ∃ x : ℚ, x = 8 * fr := ⟨_, rfl⟩
  obtain ⟨a2, ha2⟩ : ∃ x : ℚ, x = t ^ 3 * q2 + 3 * (r * l2u) := ⟨_, rfl⟩
  obtain ⟨B2, hB2⟩ : ∃ x : ℚ, x = -(24 * (r * fr)) := ⟨_, rfl⟩
  obtain ⟨a1, ha1⟩ : ∃ x : ℚ, x = 4 * (t ^ 3 * fr * fpr) - 2 * (t ^ 3 * r * q2) -
      3 * (r ^ 2 * l2u) := ⟨_, rfl⟩
  obtain ⟨B1, hB1⟩ : ∃ x : ℚ, x = 24 * (r ^ 2 * fr) := ⟨_, rfl⟩
  obtain ⟨a0, ha0⟩ : ∃ x : ℚ, x = 8 * t ^ 3 * fr ^ 2 - 4 * t ^ 3 * r * fr * fpr +
      t ^ 3 * r ^ 2 * q2 + r ^ 3 * l2u := ⟨_, rfl⟩
  obtain ⟨B0, hB0⟩ : ∃ x : ℚ, x = -8 * r ^ 3 * fr := ⟨_, rfl⟩
  obtain ⟨E1, hE1⟩ : ∃ x : ℚ, x = 3 * r + u := ⟨_, rfl⟩
  obtain ⟨E2, hE2⟩ : ∃ x : ℚ, x = 3 * r ^ 2 + 3 * (r * u) := ⟨_, rfl⟩
  let T : Polynomial ℚ := Polynomial.X - Polynomial.C r
  let L2p : Polynomial ℚ := Polynomial.C (200 * fr ^ 2) +
    Polynomial.C (100 * fr * fpr) * T + Polynomial.C (25 * q2) * T ^ 2
  have hHE2_L2 : j45Sr2aHE2 r u yr yu =
      Polynomial.C (t ^ 3) * L2p + Polynomial.C (40 * fr * p - 25 * l2u) * T ^ 3 := by
    dsimp only [j45Sr2aHE2, L2p, T]; rw [hFr_val, hFpr_val, hFppr_val]
    have h1 : 8 * (5 * fr) ^ 2 = 200 * fr ^ 2 := by ring
    have h2 : 4 * (5 * fr) * (5 * fpr) = 100 * fr * fpr := by ring
    have h3 : 2 * (5 * fr) * (5 * fppr) - (5 * fpr) ^ 2 = 25 * q2 := by rw [hq2]; ring
    have h4 : (Polynomial.C (200 * fr ^ 2) + Polynomial.C (100 * fr * fpr) *
        (Polynomial.X - Polynomial.C r) +
        Polynomial.C (25 * q2) * (Polynomial.X - Polynomial.C r) ^ 2).eval u = 25 * l2u := by
      simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
        Polynomial.eval_C, Polynomial.eval_X]; rw [hl2u, ht]; ring
    have h5 : 8 * (5 * fr) * yr * yu - 25 * l2u = 40 * fr * p - 25 * l2u := by rw [hp]; ring
    rw [h1, h2, h3, h4, h5, ht]
  have hHE2_exp : j45Sr2aHE2 r u yr yu =
      Polynomial.C (25 * a3 + 5 * B3 * p) * Polynomial.X ^ 3 +
      Polynomial.C (25 * a2 + 5 * B2 * p) * Polynomial.X ^ 2 +
      Polynomial.C (25 * a1 + 5 * B1 * p) * Polynomial.X +
      Polynomial.C (25 * a0 + 5 * B0 * p) := by
    rw [hHE2_L2]; dsimp only [L2p, T]
    rw [ha3, hB3, ha2, hB2, ha1, hB1, ha0, hB0]
    simp only [map_add, map_sub, map_neg, map_mul, map_pow, map_ofNat]; ring
  have hcoeff_cub : ∀ d₃ d₂ d₁ d₀ : ℚ,
      let P : Polynomial ℚ := Polynomial.C d₃ * Polynomial.X ^ 3 +
        Polynomial.C d₂ * Polynomial.X ^ 2 + Polynomial.C d₁ * Polynomial.X + Polynomial.C d₀
      P.coeff 3 = d₃ ∧ P.coeff 2 = d₂ ∧ P.coeff 1 = d₁ ∧ P.coeff 0 = d₀ := fun d₃ d₂ d₁ d₀ =>
    ⟨by simp [Polynomial.coeff_X_pow], by simp [Polynomial.coeff_X_pow],
     by simp [Polynomial.coeff_X_pow], by simp [Polynomial.coeff_X_pow]⟩
  have hc3 : (j45Sr2aHE2 r u yr yu).coeff 3 = 25 * a3 + 5 * B3 * p := by
    rw [hHE2_exp]; exact (hcoeff_cub _ _ _ _).1
  have hc2 : (j45Sr2aHE2 r u yr yu).coeff 2 = 25 * a2 + 5 * B2 * p := by
    rw [hHE2_exp]; exact (hcoeff_cub _ _ _ _).2.1
  have hc1 : (j45Sr2aHE2 r u yr yu).coeff 1 = 25 * a1 + 5 * B1 * p := by
    rw [hHE2_exp]; exact (hcoeff_cub _ _ _ _).2.2.1
  have hc0 : (j45Sr2aHE2 r u yr yu).coeff 0 = 25 * a0 + 5 * B0 * p := by
    rw [hHE2_exp]; exact (hcoeff_cub _ _ _ _).2.2.2
  have hHE2_canon : j45Sr2aHE2 r u yr yu =
      Polynomial.C ((j45Sr2aHE2 r u yr yu).coeff 3) * Polynomial.X ^ 3 +
      Polynomial.C ((j45Sr2aHE2 r u yr yu).coeff 2) * Polynomial.X ^ 2 +
      Polynomial.C ((j45Sr2aHE2 r u yr yu).coeff 1) * Polynomial.X +
      Polynomial.C ((j45Sr2aHE2 r u yr yu).coeff 0) := by
    rw [hc3, hc2, hc1, hc0]; exact hHE2_exp
  have hcop_ru : IsCoprime (Polynomial.X - Polynomial.C r) (Polynomial.X - Polynomial.C u) :=
    ⟨Polynomial.C t⁻¹, -Polynomial.C t⁻¹, by
      have : Polynomial.C t⁻¹ * Polynomial.C t = (1 : Polynomial ℚ) := by
        rw [← map_mul, inv_mul_cancel₀ ht_ne, map_one]
      calc Polynomial.C t⁻¹ * (Polynomial.X - Polynomial.C r) +
            -Polynomial.C t⁻¹ * (Polynomial.X - Polynomial.C u)
          = Polynomial.C t⁻¹ * Polynomial.C t := by rw [ht]; simp only [map_sub]; ring
        _ = 1 := this⟩
  have hHE2_eval_r : (j45Sr2aHE2 r u yr yu).eval r = j45Sr2aDE2 r u yr * yr := by
    dsimp only [j45Sr2aHE2, j45Sr2aDE2]; rw [hFr_val]
    simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_C, Polynomial.eval_X, sub_self, zero_pow (by norm_num : 2 ≠ 0),
      zero_pow (by norm_num : 3 ≠ 0), mul_zero, add_zero]
    linear_combination -8 * (u - r) ^ 3 * (yr ^ 2 + 5 * fr) * hyr2
  have hHE2_eval_u : (j45Sr2aHE2 r u yr yu).eval u = j45Sr2aDE2 r u yr * yu := by
    dsimp only [j45Sr2aHE2, j45Sr2aDE2]; rw [hFr_val]
    simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_C, Polynomial.eval_X]
    linear_combination -8 * (u - r) ^ 3 * yr * yu * hyr2
  have hdiv5a : (Polynomial.X - Polynomial.C r) ^ 2 ∣
      j45Sr2aHE2 r u yr yu - Polynomial.C (j45Sr2aDE2 r u yr) *
        (Polynomial.C ((curvePoly45 ℚ).derivative.eval r / (2 * yr)) * (Polynomial.X -
          Polynomial.C r) + Polynomial.C yr) := by
    refine ⟨Polynomial.C (t ^ 3 * (25 * q2)) +
      Polynomial.C (40 * fr * p - 25 * l2u) * (Polynomial.X - Polynomial.C r), ?_⟩
    have hD1 : j45Sr2aDE2 r u yr * ((curvePoly45 ℚ).derivative.eval r / (2 * yr)) =
        100 * fr * fpr * t ^ 3 := by
      rw [hFpr_val]; dsimp only [j45Sr2aDE2]; rw [ht]
      calc 8 * yr ^ 3 * (u - r) ^ 3 * (5 * fpr / (2 * yr))
          = 20 * yr ^ 2 * fpr * (u - r) ^ 3 := by field_simp [hyr]; ring
        _ = 100 * fr * fpr * (u - r) ^ 3 := by rw [hyr2]; ring
    have hD2 : j45Sr2aDE2 r u yr * yr = 200 * fr ^ 2 * t ^ 3 := by
      dsimp only [j45Sr2aDE2]; rw [ht]
      linear_combination 8 * (u - r) ^ 3 * (yr ^ 2 + 5 * fr) * hyr2
    have hrhs : Polynomial.C (j45Sr2aDE2 r u yr) *
        (Polynomial.C ((curvePoly45 ℚ).derivative.eval r / (2 * yr)) * (Polynomial.X -
          Polynomial.C r) + Polynomial.C yr) =
        Polynomial.C (100 * fr * fpr * t ^ 3) * T + Polynomial.C (200 * fr ^ 2 * t ^ 3) := by
      dsimp only [T]
      rw [mul_add, ← mul_assoc, ← Polynomial.C_mul, ← Polynomial.C_mul, hD1, hD2]
    rw [hrhs, hHE2_L2]; dsimp only [L2p, T]; simp only [map_mul, map_pow, map_ofNat]; ring
  have hdiv5b : (Polynomial.X - Polynomial.C r) * (Polynomial.X - Polynomial.C u) ∣
      j45Sr2aHE2 r u yr yu - Polynomial.C (j45Sr2aDE2 r u yr) *
        (Polynomial.C ((yu - yr) / (u - r)) * (Polynomial.X - Polynomial.C r) +
          Polynomial.C yr) := by
    apply IsCoprime.mul_dvd hcop_ru
    · rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def]
      simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_add,
        Polynomial.eval_C, Polynomial.eval_X, sub_self, mul_zero, zero_add, hHE2_eval_r]
    · rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def]
      simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_add,
        Polynomial.eval_C, Polynomial.eval_X, hHE2_eval_u]
      have hne : u - r ≠ 0 := sub_ne_zero.mpr hru
      have : (yu - yr) / (u - r) * (u - r) + yr = yu := by field_simp [hne]; ring
      rw [this, sub_self]
  have hconj4 : j45Sr2aHE2 r u yr yu ^ 2 - Polynomial.C (j45Sr2aDE2 r u yr) ^ 2 * curvePoly45 ℚ =
      j45Sr2aAE2 r u *
        (Polynomial.C (j45Sr2aZE2 r u yr yu 0) * Polynomial.X ^ 2 -
         Polynomial.C (j45Sr2aZE2 r u yr yu 1) * Polynomial.X +
         Polynomial.C (j45Sr2aZE2 r u yr yu 2)) := by
    set LHS := j45Sr2aHE2 r u yr yu ^ 2 - Polynomial.C (j45Sr2aDE2 r u yr) ^ 2 * curvePoly45 ℚ
    set RHS := j45Sr2aAE2 r u *
      (Polynomial.C (j45Sr2aZE2 r u yr yu 0) * Polynomial.X ^ 2 -
       Polynomial.C (j45Sr2aZE2 r u yr yu 1) * Polynomial.X +
       Polynomial.C (j45Sr2aZE2 r u yr yu 2))
    have hdvd_r3 : T ^ 3 ∣ LHS := by
      dsimp only [LHS]
      have hfppr_half : 5 * fppr / 2 = 50 * r ^ 3 - 75 * r := by rw [hfppr]; ring
      have hT_tay : curvePoly45 ℚ = Polynomial.C (5 * fr) + Polynomial.C (5 * fpr) * T +
          Polynomial.C (5 * fppr / 2) * T ^ 2 +
          T ^ 3 * (Polynomial.C (50 * r ^ 2 - 25) + Polynomial.C (25 * r) * T +
            Polynomial.C 5 * T ^ 2) := by
        dsimp only [T]; rw [hF_poly, hfppr_half, hfr, hfpr]
        simp only [map_add, map_sub, map_mul, map_pow, map_ofNat]; ring
      rw [← Polynomial.C_pow, hDE2_sq, hT_tay, hHE2_L2]; dsimp only [L2p]
      refine ⟨Polynomial.C (5000 * fr * fpr * q2 * t ^ 6) +
        Polynomial.C (625 * q2 ^ 2 * t ^ 6) * T +
        2 * (Polynomial.C (200 * fr ^ 2 * t ^ 3) + Polynomial.C (100 * fr * fpr * t ^ 3) * T +
          Polynomial.C (25 * q2 * t ^ 3) * T ^ 2) * Polynomial.C (40 * fr * p - 25 * l2u) +
        Polynomial.C (40 * fr * p - 25 * l2u) ^ 2 * T ^ 3 -
        Polynomial.C (8000 * fr ^ 3 * t ^ 6) *
          (Polynomial.C (50 * r ^ 2 - 25) + Polynomial.C (25 * r) * T + Polynomial.C 5 * T ^ 2), ?_⟩
      have hq2' : Polynomial.C (2 * (fr * fppr) - fpr ^ 2) = Polynomial.C q2 := by rw [hq2]
      have hfppr_c : Polynomial.C (8000 * fr ^ 3 * t ^ 6) * Polynomial.C (5 * fppr / 2) =
          Polynomial.C (20000 * fr ^ 3 * t ^ 6 * fppr) := by rw [← map_mul]; congr 1; ring
      have hsplit : Polynomial.C (8000 * fr ^ 3 * t ^ 6) *
          (Polynomial.C (5 * fr) + Polynomial.C (5 * fpr) * T +
            Polynomial.C (5 * fppr / 2) * T ^ 2 +
            T ^ 3 * (Polynomial.C (50 * r ^ 2 - 25) + Polynomial.C (25 * r) * T +
              Polynomial.C 5 * T ^ 2)) =
          Polynomial.C (8000 * fr ^ 3 * t ^ 6) * Polynomial.C (5 * fr) +
          Polynomial.C (8000 * fr ^ 3 * t ^ 6) * Polynomial.C (5 * fpr) * T +
          Polynomial.C (20000 * fr ^ 3 * t ^ 6 * fppr) * T ^ 2 +
          Polynomial.C (8000 * fr ^ 3 * t ^ 6) * (T ^ 3 *
            (Polynomial.C (50 * r ^ 2 - 25) + Polynomial.C (25 * r) * T +
              Polynomial.C 5 * T ^ 2)) := by
        rw [← hfppr_c]; ring
      rw [hsplit]
      simp only [map_sub, map_mul, map_pow, map_ofNat] at hq2' ⊢
      linear_combination -10000 * Polynomial.C fr ^ 2 * Polynomial.C t ^ 6 * T ^ 2 * hq2'
    have hdvd_u : Polynomial.X - Polynomial.C u ∣ LHS := by
      rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def]; dsimp only [LHS]
      rw [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_mul, Polynomial.eval_pow,
        Polynomial.eval_C, hHE2_eval_u, ← hFu]; ring
    have hdvd_A : j45Sr2aAE2 r u ∣ LHS - RHS :=
      dvd_sub (IsCoprime.mul_dvd hcop_ru.pow_left hdvd_r3 hdvd_u) (dvd_mul_right _ _)
    have hdeg_A : (j45Sr2aAE2 r u).degree = (4 : ℕ) := by
      have hm : (j45Sr2aAE2 r u).Monic :=
        ((Polynomial.monic_X_sub_C r).pow 3).mul (Polynomial.monic_X_sub_C u)
      have hnd : (j45Sr2aAE2 r u).natDegree = 4 := by
        dsimp only [j45Sr2aAE2]
        rw [Polynomial.natDegree_mul (pow_ne_zero 3 (Polynomial.X_sub_C_ne_zero r))
          (Polynomial.X_sub_C_ne_zero u), Polynomial.natDegree_pow,
          Polynomial.natDegree_X_sub_C, Polynomial.natDegree_X_sub_C]
      rw [Polynomial.degree_eq_natDegree hm.ne_zero, hnd]
    have hdeg_lt : (LHS - RHS).degree < (j45Sr2aAE2 r u).degree := by
      rw [hdeg_A, Polynomial.degree_lt_iff_coeff_zero]; intro n hn
      obtain ⟨c₃', hc₃'⟩ : ∃ x, x = (j45Sr2aHE2 r u yr yu).coeff 3 := ⟨_, rfl⟩
      obtain ⟨c₂', hc₂'⟩ : ∃ x, x = (j45Sr2aHE2 r u yr yu).coeff 2 := ⟨_, rfl⟩
      obtain ⟨c₁', hc₁'⟩ : ∃ x, x = (j45Sr2aHE2 r u yr yu).coeff 1 := ⟨_, rfl⟩
      obtain ⟨c₀', hc₀'⟩ : ∃ x, x = (j45Sr2aHE2 r u yr yu).coeff 0 := ⟨_, rfl⟩
      obtain ⟨D', hD'⟩ : ∃ x, x = j45Sr2aDE2 r u yr := ⟨_, rfl⟩
      obtain ⟨e₃, he₃⟩ : ∃ x, x = r ^ 3 + 3 * r ^ 2 * u := ⟨_, rfl⟩
      obtain ⟨e₄, he₄⟩ : ∃ x, x = r ^ 3 * u := ⟨_, rfl⟩
      obtain ⟨z₀', hz₀'⟩ : ∃ x, x = j45Sr2aZE2 r u yr yu 0 := ⟨_, rfl⟩
      obtain ⟨z₁', hz₁'⟩ : ∃ x, x = j45Sr2aZE2 r u yr yu 1 := ⟨_, rfl⟩
      obtain ⟨z₂', hz₂'⟩ : ∃ x, x = j45Sr2aZE2 r u yr yu 2 := ⟨_, rfl⟩
      have hdiff : LHS - RHS =
          Polynomial.C (c₃' ^ 2 - z₀') * Polynomial.X ^ 6 +
          Polynomial.C (2 * c₃' * c₂' - 5 * D' ^ 2 + z₁' + E1 * z₀') * Polynomial.X ^ 5 +
          Polynomial.C (c₂' ^ 2 + 2 * c₃' * c₁' - z₂' - E1 * z₁' - E2 * z₀') * Polynomial.X ^ 4 +
          Polynomial.C (2 * c₃' * c₀' + 2 * c₂' * c₁' + 25 * D' ^ 2 + E1 * z₂' + E2 * z₁' +
            e₃ * z₀') * Polynomial.X ^ 3 +
          Polynomial.C (c₁' ^ 2 + 2 * c₂' * c₀' - E2 * z₂' - e₃ * z₁' - e₄ * z₀') *
            Polynomial.X ^ 2 +
          Polynomial.C (2 * c₁' * c₀' - 20 * D' ^ 2 + e₃ * z₂' + e₄ * z₁') * Polynomial.X +
          Polynomial.C (c₀' ^ 2 - 25 * D' ^ 2 - e₄ * z₂') := by
        dsimp only [LHS, RHS]; rw [hHE2_canon, hF_poly, hAE2]
        have hE2' : 3 * r ^ 2 + 3 * r * u = E2 := by rw [hE2]; ring
        rw [← hc₃', ← hc₂', ← hc₁', ← hc₀', ← hD', ← hE1, hE2', ← he₃, ← he₄, ← hz₀', ← hz₁',
          ← hz₂']
        simp only [map_add, map_sub, map_mul, map_pow, map_ofNat]; ring
      have h6 : c₃' ^ 2 - z₀' = 0 := by
        rw [hz₀']; simp only [j45Sr2aZE2, Matrix.cons_val_zero, ← hc₃']; ring
      have h5 : 2 * c₃' * c₂' - 5 * D' ^ 2 + z₁' + E1 * z₀' = 0 := by
        rw [hz₁', hz₀']
        simp only [j45Sr2aZE2, Matrix.cons_val_one, Matrix.cons_val_zero, ← hc₃', ← hc₂', ← hD',
          ← hE1]; ring
      have h4 : c₂' ^ 2 + 2 * c₃' * c₁' - z₂' - E1 * z₁' - E2 * z₀' = 0 := by
        rw [hz₂', hz₁', hz₀']
        have hE2' : 3 * r ^ 2 + 3 * r * u = E2 := by rw [hE2]; ring
        simp only [j45Sr2aZE2, Matrix.cons_val_two, Matrix.cons_val_one, Matrix.cons_val_zero,
          Matrix.tail_cons, Matrix.head_cons, ← hc₃', ← hc₂', ← hc₁', ← hD', ← hE1, hE2']; ring
      rw [hdiff, h6, h5, h4]
      simp only [map_zero, zero_mul, zero_add, Polynomial.coeff_add, Polynomial.coeff_C_mul,
        Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C,
        show n ≠ 3 by omega, show n ≠ 2 by omega, show (1 : ℕ) ≠ n by omega,
        show n ≠ 0 by omega, ↓reduceIte, mul_zero, add_zero]
    exact sub_eq_zero.mp (Polynomial.eq_zero_of_dvd_of_degree_lt hdvd_A hdeg_lt)
  -- Conj 6 via Kronecker PCheck
  have hS := checkPCheck_sound (R := ℚ) 50 [35, 17] rfl (by omega) case2aProg case2a_chk ![r, t]
  have hof : List.ofFn ![r, t] = [r, t] := rfl
  rw [hof] at hS
  obtain ⟨wqYr, hwqYr⟩ : ∃ x : ℚ, x = evalR [r, t] (hornerE (.var 0)
      [80, 16, -600, -200, 300, 61, 0, 30, 0, -15] + (.var 0 + .var 1) *
      hornerE (.var 0) [48, 300, -120, -200, 335, 0, -190, 0, 35]) := ⟨_, rfl⟩
  obtain ⟨wqYu, hwqYu⟩ : ∃ x : ℚ, x = evalR [r, t] (hornerE (.var 0)
      [-80, -48, 600, 440, -300, -591, 0, 270, 0, -35] + (.var 0 + .var 1) *
      hornerE (.var 0) [-16, -300, -120, 200, 195, 0, -110, 0, 15]) := ⟨_, rfl⟩
  obtain ⟨c33a, hc33a⟩ : ∃ x : ℚ, x = 5 * (a3 * a3 + B3 * B3 * frfu) := ⟨_, rfl⟩
  obtain ⟨c33b, hc33b⟩ : ∃ x : ℚ, x = a3 * B3 + a3 * B3 := ⟨_, rfl⟩
  obtain ⟨c32a, hc32a⟩ : ∃ x : ℚ, x = 5 * (a3 * a2 + B3 * B2 * frfu) := ⟨_, rfl⟩
  obtain ⟨c32b, hc32b⟩ : ∃ x : ℚ, x = a3 * B2 + a2 * B3 := ⟨_, rfl⟩
  obtain ⟨c22a, hc22a⟩ : ∃ x : ℚ, x = 5 * (a2 * a2 + B2 * B2 * frfu) := ⟨_, rfl⟩
  obtain ⟨c22b, hc22b⟩ : ∃ x : ℚ, x = a2 * B2 + a2 * B2 := ⟨_, rfl⟩
  obtain ⟨c31a, hc31a⟩ : ∃ x : ℚ, x = 5 * (a3 * a1 + B3 * B1 * frfu) := ⟨_, rfl⟩
  obtain ⟨c31b, hc31b⟩ : ∃ x : ℚ, x = a3 * B1 + a1 * B3 := ⟨_, rfl⟩
  obtain ⟨c12a, hc12a⟩ : ∃ x : ℚ, x = 5 * (a1 * a2 + B1 * B2 * frfu) := ⟨_, rfl⟩
  obtain ⟨c12b, hc12b⟩ : ∃ x : ℚ, x = a1 * B2 + a2 * B1 := ⟨_, rfl⟩
  obtain ⟨d64, hd64⟩ : ∃ x : ℚ, x = 64 * (fr ^ 3 * t ^ 6) := ⟨_, rfl⟩
  obtain ⟨z1a, hz1a⟩ : ∃ x : ℚ, x = 5 * d64 - 2 * c32a - E1 * c33a := ⟨_, rfl⟩
  obtain ⟨z1b, hz1b⟩ : ∃ x : ℚ, x = -(2 * c32b) - E1 * c33b := ⟨_, rfl⟩
  obtain ⟨z2a, hz2a⟩ : ∃ x : ℚ, x = c22a + 2 * c31a - E1 * z1a - E2 * c33a := ⟨_, rfl⟩
  obtain ⟨z2b, hz2b⟩ : ∃ x : ℚ, x = c22b + 2 * c31b - E1 * z1b - E2 * c33b := ⟨_, rfl⟩
  obtain ⟨z3a, hz3a⟩ : ∃ x : ℚ, x = 5 * (wqYr ^ 2 * fr) + 5 * (wqYu ^ 2 * fu) - E1 * E2 * c33a -
      E1 * c22a - 5 * (E1 * c33a) + 5 * (E2 * d64) - 4 * (E2 * c32a) + 25 * d64 - 10 * c32a +
      2 * c12a := ⟨_, rfl⟩
  obtain ⟨z3b, hz3b⟩ : ∃ x : ℚ, x = 2 * (wqYr * wqYu) - E1 * E2 * c33b - E1 * c22b -
      5 * (E1 * c33b) - 4 * (E2 * c32b) - 10 * c32b + 2 * c12b := ⟨_, rfl⟩
  obtain ⟨y0, hy0⟩ : ∃ x : ℚ, x = 5 * t ^ 2 := ⟨_, rfl⟩
  obtain ⟨y1, hy1⟩ : ∃ x : ℚ, x = 5 * (t ^ 2 * (r + u)) := ⟨_, rfl⟩
  obtain ⟨y2, hy2⟩ : ∃ x : ℚ, x = 5 * (t ^ 2 * (r * u)) := ⟨_, rfl⟩
  obtain ⟨y3A, hy3A⟩ : ∃ x : ℚ, x = 5 * fu + 5 * fr -
      5 * (t ^ 2 * (r + u) * ((r + u) ^ 2 - r * u - 5)) := ⟨_, rfl⟩
  obtain ⟨x0, hx0⟩ : ∃ x : ℚ, x = 4 * r ^ 5 - 20 * r ^ 3 + 16 * r + 20 := ⟨_, rfl⟩
  obtain ⟨x1, hx1⟩ : ∃ x : ℚ, x = 8 * r ^ 6 - 40 * r ^ 4 + 32 * r ^ 2 + 40 * r := ⟨_, rfl⟩
  obtain ⟨x2, hx2⟩ : ∃ x : ℚ, x = 4 * r ^ 7 - 20 * r ^ 5 + 16 * r ^ 3 + 20 * r ^ 2 := ⟨_, rfl⟩
  obtain ⟨x3, hx3⟩ : ∃ x : ℚ, x = r ^ 8 + 10 * r ^ 6 - 31 * r ^ 4 - 120 * r ^ 3 + 40 * r ^ 2 +
      200 * r + 16 := ⟨_, rfl⟩
  obtain ⟨fac, hfac⟩ : ∃ x : ℚ, x = 2 * t ^ 2 := ⟨_, rfl⟩
  let vs : List ℚ := [u, fr, fu, fpr, fppr, frfu, p2v, q2, l2u, a3, B3, a2, B2, a1, B1, E1, E2,
    wqYr, wqYu, c33a, c33b, c32a, c32b, c22a, c22b, c31a, c31b, c12a, c12b, d64,
    z1a, z1b, z2a, z2b, z3a, z3b, y0, y1, y2, y3A, x0, x1, x2, x3, fac]
  have hok : BindOk 2 [r, t] case2aDefs vs := by
    dsimp only [BindOk, case2aDefs, vs, prod125a, prod125b]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, trivial⟩
    · simp only [evalR_add, evalR_var, Nat.reduceSub, List.getD_cons_zero, List.getD_cons_succ,
        hu_rt.symm]
    · simp only [evalR_add, evalR_sub, evalR_mul, evalR_pow, evalR_var, evalR_ofNat, Nat.reduceAdd,
        Nat.reduceSub, List.getD_cons_zero, List.getD_cons_succ, Nat.cast_ofNat, hfr]
    · simp only [evalR_add, evalR_sub, evalR_mul, evalR_pow, evalR_var, evalR_ofNat, Nat.reduceAdd,
        Nat.reduceSub, List.getD_cons_zero, List.getD_cons_succ, Nat.cast_ofNat, hfu]
    · simp only [evalR_add, evalR_sub, evalR_mul, evalR_pow, evalR_var, evalR_ofNat, Nat.reduceAdd,
        Nat.reduceSub, List.getD_cons_zero, List.getD_cons_succ, Nat.cast_ofNat, hfpr]
    · simp only [evalR_sub, evalR_mul, evalR_pow, evalR_var, evalR_ofNat, Nat.reduceAdd,
        Nat.reduceSub, List.getD_cons_zero, List.getD_cons_succ, Nat.cast_ofNat, hfppr]
    · simp only [evalR_mul, evalR_var, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_zero,
        List.getD_cons_succ, hfrfu]
    · simp only [evalR_mul, evalR_var, evalR_ofNat, Nat.reduceAdd, Nat.reduceSub,
        List.getD_cons_zero, Nat.cast_ofNat, hp2v]
    · simp only [evalR_sub, evalR_mul, evalR_pow, evalR_var, evalR_ofNat, Nat.reduceAdd,
        Nat.reduceSub, List.getD_cons_zero, List.getD_cons_succ, Nat.cast_ofNat, hq2]
    · simp only [evalR_add, evalR_mul, evalR_pow, evalR_var, evalR_ofNat, Nat.reduceAdd,
        Nat.reduceSub, List.getD_cons_zero, List.getD_cons_succ, Nat.cast_ofNat, hl2u]
    · simp only [evalR_neg, evalR_var, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_zero, ha3]
    · simp only [evalR_mul, evalR_var, evalR_ofNat, Nat.reduceAdd, Nat.reduceSub,
        List.getD_cons_zero, List.getD_cons_succ, Nat.cast_ofNat, hB3]
    · simp only [evalR_add, evalR_mul, evalR_pow, evalR_var, evalR_ofNat, Nat.reduceAdd,
        Nat.reduceSub, List.getD_cons_zero, List.getD_cons_succ, Nat.cast_ofNat, ha2]
    · simp only [evalR_neg, evalR_mul, evalR_var, evalR_ofNat, Nat.reduceAdd, Nat.reduceSub,
        List.getD_cons_zero, List.getD_cons_succ, Nat.cast_ofNat, hB2]
    · simp only [evalR_sub, evalR_mul, evalR_pow, evalR_var, evalR_ofNat, Nat.reduceAdd,
        Nat.reduceSub, List.getD_cons_zero, List.getD_cons_succ, Nat.cast_ofNat, ha1]
    · simp only [evalR_mul, evalR_pow, evalR_var, evalR_ofNat, Nat.reduceAdd, Nat.reduceSub,
        List.getD_cons_zero, List.getD_cons_succ, Nat.cast_ofNat, hB1]
    · simp only [evalR_add, evalR_mul, evalR_var, evalR_ofNat, Nat.reduceAdd, Nat.reduceSub,
        List.getD_cons_zero, List.getD_cons_succ, Nat.cast_ofNat, hE1]
    · simp only [evalR_add, evalR_mul, evalR_pow, evalR_var, evalR_ofNat, Nat.reduceAdd,
        Nat.reduceSub, List.getD_cons_zero, List.getD_cons_succ, Nat.cast_ofNat, hE2]
    · rw [hwqYr]; simp only [hornerE, evalR_add, evalR_mul, evalR_var, evalR_cst, Nat.reduceAdd,
        Nat.reduceSub, List.getD_cons_zero, List.getD_cons_succ, hu_rt]
    · rw [hwqYu]; simp only [hornerE, evalR_add, evalR_mul, evalR_var, evalR_cst, Nat.reduceAdd,
        Nat.reduceSub, List.getD_cons_zero, List.getD_cons_succ, hu_rt]
    · simp only [evalR_add, evalR_mul, evalR_var, evalR_ofNat, Nat.reduceAdd, Nat.reduceSub,
        List.getD_cons_zero, List.getD_cons_succ, Nat.cast_ofNat, hc33a]
    · simp only [evalR_add, evalR_mul, evalR_var, Nat.reduceAdd, Nat.reduceSub,
        List.getD_cons_zero, List.getD_cons_succ, hc33b]
    · simp only [evalR_add, evalR_mul, evalR_var, evalR_ofNat, Nat.reduceAdd, Nat.reduceSub,
        List.getD_cons_zero, List.getD_cons_succ, Nat.cast_ofNat, hc32a]
    · simp only [evalR_add, evalR_mul, evalR_var, Nat.reduceAdd, Nat.reduceSub,
        List.getD_cons_zero, List.getD_cons_succ, hc32b]
    · simp only [evalR_add, evalR_mul, evalR_var, evalR_ofNat, Nat.reduceAdd, Nat.reduceSub,
        List.getD_cons_zero, List.getD_cons_succ, Nat.cast_ofNat, hc22a]
    · simp only [evalR_add, evalR_mul, evalR_var, Nat.reduceAdd, Nat.reduceSub,
        List.getD_cons_zero, List.getD_cons_succ, hc22b]
    · simp only [evalR_add, evalR_mul, evalR_var, evalR_ofNat, Nat.reduceAdd, Nat.reduceSub,
        List.getD_cons_zero, List.getD_cons_succ, Nat.cast_ofNat, hc31a]
    · simp only [evalR_add, evalR_mul, evalR_var, Nat.reduceAdd, Nat.reduceSub,
        List.getD_cons_zero, List.getD_cons_succ, hc31b]
    · simp only [evalR_add, evalR_mul, evalR_var, evalR_ofNat, Nat.reduceAdd, Nat.reduceSub,
        List.getD_cons_zero, List.getD_cons_succ, Nat.cast_ofNat, hc12a]
    · simp only [evalR_add, evalR_mul, evalR_var, Nat.reduceAdd, Nat.reduceSub,
        List.getD_cons_zero, List.getD_cons_succ, hc12b]
    · simp only [evalR_mul, evalR_pow, evalR_var, evalR_ofNat, Nat.reduceAdd, Nat.reduceSub,
        List.getD_cons_zero, List.getD_cons_succ, Nat.cast_ofNat, hd64]
    · simp only [evalR_sub, evalR_mul, evalR_var, evalR_ofNat, Nat.reduceAdd, Nat.reduceSub,
        List.getD_cons_zero, List.getD_cons_succ, Nat.cast_ofNat, hz1a]
    · simp only [evalR_sub, evalR_neg, evalR_mul, evalR_var, evalR_ofNat, Nat.reduceAdd,
        Nat.reduceSub, List.getD_cons_zero, List.getD_cons_succ, Nat.cast_ofNat, hz1b]
    · simp only [evalR_add, evalR_sub, evalR_mul, evalR_var, evalR_ofNat, Nat.reduceAdd,
        Nat.reduceSub, List.getD_cons_zero, List.getD_cons_succ, Nat.cast_ofNat, hz2a]
    · simp only [evalR_add, evalR_sub, evalR_mul, evalR_var, evalR_ofNat, Nat.reduceAdd,
        Nat.reduceSub, List.getD_cons_zero, List.getD_cons_succ, Nat.cast_ofNat, hz2b]
    · simp only [evalR_add, evalR_sub, evalR_mul, evalR_pow, evalR_var, evalR_ofNat, Nat.reduceAdd,
        Nat.reduceSub, List.getD_cons_zero, List.getD_cons_succ, Nat.cast_ofNat, hz3a]
    · simp only [evalR_add, evalR_sub, evalR_mul, evalR_var, evalR_ofNat, Nat.reduceAdd,
        Nat.reduceSub, List.getD_cons_zero, List.getD_cons_succ, Nat.cast_ofNat, hz3b]
    · simp only [evalR_mul, evalR_pow, evalR_var, evalR_ofNat, Nat.reduceAdd, Nat.reduceSub,
        List.getD_cons_zero, List.getD_cons_succ, Nat.cast_ofNat, hy0]
    · simp only [evalR_add, evalR_mul, evalR_pow, evalR_var, evalR_ofNat, Nat.reduceAdd,
        Nat.reduceSub, List.getD_cons_zero, List.getD_cons_succ, Nat.cast_ofNat, hy1]
    · simp only [evalR_mul, evalR_pow, evalR_var, evalR_ofNat, Nat.reduceAdd, Nat.reduceSub,
        List.getD_cons_zero, List.getD_cons_succ, Nat.cast_ofNat, hy2]
    · simp only [evalR_add, evalR_sub, evalR_mul, evalR_pow, evalR_var, evalR_ofNat, Nat.reduceAdd,
        Nat.reduceSub, List.getD_cons_zero, List.getD_cons_succ, Nat.cast_ofNat, hy3A]
    · simp only [evalR_add, evalR_sub, evalR_mul, evalR_pow, evalR_var, evalR_ofNat, Nat.reduceAdd,
        Nat.reduceSub, List.getD_cons_zero, List.getD_cons_succ, Nat.cast_ofNat, hx0]
    · simp only [evalR_add, evalR_sub, evalR_mul, evalR_pow, evalR_var, evalR_ofNat, Nat.reduceAdd,
        Nat.reduceSub, List.getD_cons_zero, List.getD_cons_succ, Nat.cast_ofNat, hx1]
    · simp only [evalR_add, evalR_sub, evalR_mul, evalR_pow, evalR_var, evalR_ofNat, Nat.reduceAdd,
        Nat.reduceSub, List.getD_cons_zero, List.getD_cons_succ, Nat.cast_ofNat, hx2]
    · simp only [evalR_add, evalR_sub, evalR_mul, evalR_pow, evalR_var, evalR_ofNat, Nat.reduceAdd,
        Nat.reduceSub, List.getD_cons_zero, List.getD_cons_succ, Nat.cast_ofNat, hx3]
    · simp only [evalR_mul, evalR_pow, evalR_var, evalR_ofNat, Nat.reduceAdd, Nat.reduceSub,
        List.getD_cons_zero, List.getD_cons_succ, Nat.cast_ofNat, hfac]
  have hB := evalPCheckR_bindList 2 [r, t] case2aDefs vs case2aBody hok hS
  have hlen47 : 2 + vs.length = 47 := rfl
  rw [hlen47] at hB
  set env := vs.reverse ++ [r, t]
  have hp2E : p ^ 2 = evalR env (.var (47 - 1 - 8)) := hp2
  dsimp only [case2aBody] at hB
  obtain ⟨hW_q, hB⟩ := evalPCheckR_eqQC (p := p) hB
  obtain ⟨h00_q, hB⟩ := evalPCheckR_eqQC (p := p) hB
  obtain ⟨h01_q, hB⟩ := evalPCheckR_eqQC (p := p) hB
  obtain ⟨h02_q, hB⟩ := evalPCheckR_eqQC (p := p) hB
  obtain ⟨h03_q, hB⟩ := evalPCheckR_eqQC (p := p) hB
  obtain ⟨h11_q, hB⟩ := evalPCheckR_eqQC (p := p) hB
  obtain ⟨h12_q, hB⟩ := evalPCheckR_eqQC (p := p) hB
  obtain ⟨h13_q, hB⟩ := evalPCheckR_eqQC (p := p) hB
  obtain ⟨h22_q, hB⟩ := evalPCheckR_eqQC (p := p) hB
  obtain ⟨h23_q, hB⟩ := evalPCheckR_eqQC (p := p) hB
  obtain ⟨h33_q, _⟩ := evalPCheckR_eqQC (p := p) hB
  have hprod125 : ∀ ai Bi aj Bj : ℚ,
      125 * (5 * (ai * aj + Bi * Bj * frfu) + (ai * Bj + aj * Bi) * p) =
      (25 * ai + 5 * Bi * p) * (25 * aj + 5 * Bj * p) := fun ai Bi aj Bj => by
    have : p ^ 2 = 25 * frfu := hp2.trans hp2v
    linear_combination -25 * Bi * Bj * this
  have hc33 : 125 * (c33a + c33b * p) = (j45Sr2aHE2 r u yr yu).coeff 3 ^ 2 := by
    rw [hc33a, hc33b, hprod125, hc3, sq]
  have hc32 : 125 * (c32a + c32b * p) =
      (j45Sr2aHE2 r u yr yu).coeff 3 * (j45Sr2aHE2 r u yr yu).coeff 2 := by
    rw [hc32a, hc32b, hprod125, hc3, hc2]
  have hc22 : 125 * (c22a + c22b * p) = (j45Sr2aHE2 r u yr yu).coeff 2 ^ 2 := by
    rw [hc22a, hc22b, hprod125, hc2, sq]
  have hc31 : 125 * (c31a + c31b * p) =
      (j45Sr2aHE2 r u yr yu).coeff 3 * (j45Sr2aHE2 r u yr yu).coeff 1 := by
    rw [hc31a, hc31b, hprod125, hc3, hc1]
  have hc12 : 125 * (c12a + c12b * p) =
      (j45Sr2aHE2 r u yr yu).coeff 1 * (j45Sr2aHE2 r u yr yu).coeff 2 := by
    rw [hc12a, hc12b, hprod125, hc1, hc2]
  have hd64' : 125 * d64 = j45Sr2aDE2 r u yr ^ 2 := by rw [hd64, hDE2_sq]; ring
  have hW_eq : E1 * (j45Sr2aHE2 r u yr yu).coeff 2 * (j45Sr2aHE2 r u yr yu).coeff 3 +
      E2 * (j45Sr2aHE2 r u yr yu).coeff 3 ^ 2 -
      (j45Sr2aHE2 r u yr yu).coeff 1 * (j45Sr2aHE2 r u yr yu).coeff 3 +
      (j45Sr2aHE2 r u yr yu).coeff 2 ^ 2 = j45Sr2aDE2 r u yr * 25 * (wqYr * yr + wqYu * yu) := by
    have hW_q' : E1 * c32a + E2 * c33a - c31a + c22a +
        (E1 * c32b + E2 * c33b - c31b + c22b) * p =
        40 * (fr ^ 2 * t ^ 3 * wqYr) + 8 * (fr * t ^ 3 * wqYu) * p := by
      simpa only [evalQR, evalR_add, evalR_sub, evalR_mul, evalR_pow, evalR_var, evalR_ofNat,
        Nat.reduceSub, Nat.cast_ofNat, env, vs, List.reverse_cons, List.reverse_nil,
        List.nil_append, List.cons_append, List.getD_cons_zero, List.getD_cons_succ] using hW_q
    have hR_p : j45Sr2aDE2 r u yr * 25 * (wqYr * yr + wqYu * yu) =
        125 * (40 * (fr ^ 2 * t ^ 3 * wqYr) + 8 * (fr * t ^ 3 * wqYu) * p) := by
      dsimp only [j45Sr2aDE2]; rw [ht, hp]
      linear_combination 200 * (u - r) ^ 3 * wqYr * (yr ^ 2 + 5 * fr) * hyr2 +
        200 * (u - r) ^ 3 * wqYu * yr * yu * hyr2
    rw [hR_p]
    linear_combination 125 * hW_q' - E1 * hc32 - E2 * hc33 + hc31 - hc22
  have hZeq : ∀ k : Fin 4, evalQR env p
      ((![(.var (47 - 1 - 21), .var (47 - 1 - 22)), (.var (47 - 1 - 32), .var (47 - 1 - 33)),
          (.var (47 - 1 - 34), .var (47 - 1 - 35)), (.var (47 - 1 - 36), .var (47 - 1 - 37))] :
        Fin 4 → QExpr) k) = j45Sr2aZE2 r u yr yu k / 125 := by
    have hE2' : 3 * r ^ 2 + 3 * r * u = E2 := by rw [hE2]; ring
    intro k; fin_cases k
    · change c33a + c33b * p = (j45Sr2aHE2 r u yr yu).coeff 3 ^ 2 / 125; linarith [hc33]
    · change z1a + z1b * p = (5 * j45Sr2aDE2 r u yr ^ 2 -
        2 * (j45Sr2aHE2 r u yr yu).coeff 3 * (j45Sr2aHE2 r u yr yu).coeff 2 -
        (3 * r + u) * (j45Sr2aHE2 r u yr yu).coeff 3 ^ 2) / 125
      rw [hz1a, hz1b, ← hE1]; linear_combination 5 / 125 * hd64' - 2 / 125 * hc32 - E1 / 125 * hc33
    · change z2a + z2b * p = ((j45Sr2aHE2 r u yr yu).coeff 2 ^ 2 +
        2 * (j45Sr2aHE2 r u yr yu).coeff 3 * (j45Sr2aHE2 r u yr yu).coeff 1 -
        (3 * r + u) * (5 * j45Sr2aDE2 r u yr ^ 2 -
          2 * (j45Sr2aHE2 r u yr yu).coeff 3 * (j45Sr2aHE2 r u yr yu).coeff 2 -
          (3 * r + u) * (j45Sr2aHE2 r u yr yu).coeff 3 ^ 2) -
        (3 * r ^ 2 + 3 * r * u) * (j45Sr2aHE2 r u yr yu).coeff 3 ^ 2) / 125
      rw [hz2a, hz2b, hz1a, hz1b, ← hE1, hE2']
      linear_combination 1 / 125 * hc22 + 2 / 125 * hc31 - 5 * E1 / 125 * hd64' +
        2 * E1 / 125 * hc32 - (E2 - E1 ^ 2) / 125 * hc33
    · change z3a + z3b * p = (((3 * r + u) * (j45Sr2aHE2 r u yr yu).coeff 2 *
          (j45Sr2aHE2 r u yr yu).coeff 3 +
        (3 * r ^ 2 + 3 * r * u) * (j45Sr2aHE2 r u yr yu).coeff 3 ^ 2 -
        (j45Sr2aHE2 r u yr yu).coeff 1 * (j45Sr2aHE2 r u yr yu).coeff 3 +
        (j45Sr2aHE2 r u yr yu).coeff 2 ^ 2) ^ 2 / (5 * j45Sr2aDE2 r u yr ^ 2) +
        (-(3 * r + u) * (3 * r ^ 2 + 3 * r * u) * (j45Sr2aHE2 r u yr yu).coeff 3 ^ 2 -
        (3 * r + u) * (j45Sr2aHE2 r u yr yu).coeff 2 ^ 2 -
        5 * (3 * r + u) * (j45Sr2aHE2 r u yr yu).coeff 3 ^ 2 +
        5 * (3 * r ^ 2 + 3 * r * u) * j45Sr2aDE2 r u yr ^ 2 -
        4 * (3 * r ^ 2 + 3 * r * u) * (j45Sr2aHE2 r u yr yu).coeff 2 *
          (j45Sr2aHE2 r u yr yu).coeff 3 +
        25 * j45Sr2aDE2 r u yr ^ 2 +
        2 * (j45Sr2aHE2 r u yr yu).coeff 1 * (j45Sr2aHE2 r u yr yu).coeff 2 -
        10 * (j45Sr2aHE2 r u yr yu).coeff 2 * (j45Sr2aHE2 r u yr yu).coeff 3)) / 125
      rw [← hE1, hE2', hW_eq]
      have hWsq : (j45Sr2aDE2 r u yr * 25 * (wqYr * yr + wqYu * yu)) ^ 2 /
          (5 * j45Sr2aDE2 r u yr ^ 2) =
          125 * (5 * (wqYr ^ 2 * fr) + 5 * (wqYu ^ 2 * fu) + 2 * (wqYr * wqYu) * p) := by
        have : (j45Sr2aDE2 r u yr * 25 * (wqYr * yr + wqYu * yu)) ^ 2 /
            (5 * j45Sr2aDE2 r u yr ^ 2) = 125 * (wqYr * yr + wqYu * yu) ^ 2 := by
          field_simp [hDE2_ne]; ring
        rw [this, hp]; linear_combination 125 * wqYr ^ 2 * hyr2 + 125 * wqYu ^ 2 * hyu2
      rw [hWsq, hz3a, hz3b]
      linear_combination -(E1 * E2 + 5 * E1) / 125 * hc33 - E1 / 125 * hc22 +
        (5 * E2 + 25) / 125 * hd64' - (4 * E2 + 10) / 125 * hc32 + 2 / 125 * hc12
  have hYUs : ∀ y' : ℚ, j45Sr2aYUs r u yr y' =
      ![y0, y1, y2, (y' - yr) ^ 2 - 5 * t ^ 2 * (r + u) * ((r + u) ^ 2 - r * u - 5)] := by
    intro y'
    have ha_eq : (Polynomial.X - Polynomial.C r) * (Polynomial.X - Polynomial.C u) =
        Polynomial.X ^ 2 - Polynomial.C (r + u) * Polynomial.X + Polynomial.C (r * u) := by
      simp only [map_add, map_mul]; ring
    have ha_deg : ((Polynomial.X - Polynomial.C r) * (Polynomial.X - Polynomial.C u)).natDegree =
        2 := by
      rw [Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero r) (Polynomial.X_sub_C_ne_zero u),
        Polynomial.natDegree_X_sub_C, Polynomial.natDegree_X_sub_C]
    have ha_c1 : ((Polynomial.X - Polynomial.C r) * (Polynomial.X - Polynomial.C u)).coeff 1 =
        -(r + u) := by rw [ha_eq]; simp [Polynomial.coeff_X_pow]
    have ha_c0 : ((Polynomial.X - Polynomial.C r) * (Polynomial.X - Polynomial.C u)).coeff 0 =
        r * u := by rw [ha_eq]; simp [Polynomial.coeff_X_pow]
    have hb_c1 : (Polynomial.C ((y' - yr) / (u - r)) * (Polynomial.X - Polynomial.C r) +
        Polynomial.C yr).coeff 1 = (y' - yr) / (u - r) := by
      have hlin : Polynomial.C ((y' - yr) / (u - r)) * (Polynomial.X - Polynomial.C r) +
          Polynomial.C yr = Polynomial.C ((y' - yr) / (u - r)) * Polynomial.X +
          Polynomial.C (yr - r * ((y' - yr) / (u - r))) := by simp only [map_sub, map_mul]; ring
      rw [hlin]; simp
    ext k; fin_cases k
    · change 5 * (u - r) ^ 2 * rkummerRat45 _ _ 0 = y0
      simp only [rkummerRat45, ha_deg, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide,
        ↓reduceIte, Matrix.cons_val_zero, hy0, ht]; ring
    · change 5 * (u - r) ^ 2 * rkummerRat45 _ _ 1 = y1
      simp only [rkummerRat45, ha_deg, ha_c1, show (2 : ℕ) ≠ 0 by decide,
        show (2 : ℕ) ≠ 1 by decide, ↓reduceIte, Matrix.cons_val_one, Matrix.cons_val_zero,
        hy1, ht]; ring
    · change 5 * (u - r) ^ 2 * rkummerRat45 _ _ 2 = y2
      simp only [rkummerRat45, ha_deg, ha_c0, show (2 : ℕ) ≠ 0 by decide,
        show (2 : ℕ) ≠ 1 by decide, ↓reduceIte, Matrix.cons_val_two, Matrix.tail_cons,
        Matrix.head_cons, hy2, ht]; ring
    · change 5 * (u - r) ^ 2 * rkummerRat45 _ _ 3 =
        (y' - yr) ^ 2 - 5 * t ^ 2 * (r + u) * ((r + u) ^ 2 - r * u - 5)
      simp only [rkummerRat45, ha_deg, ha_c1, ha_c0, hb_c1, show (2 : ℕ) ≠ 0 by decide,
        show (2 : ℕ) ≠ 1 by decide, ↓reduceIte, Matrix.cons_val_three, Matrix.tail_cons,
        Matrix.head_cons, ht]
      have hur : u - r ≠ 0 := sub_ne_zero.mpr hru; field_simp [hur]
  have hYmeq : ∀ k : Fin 4, evalQR env p
      ((![(.var (47 - 1 - 38), .cst 0), (.var (47 - 1 - 39), .cst 0),
          (.var (47 - 1 - 40), .cst 0), (.var (47 - 1 - 41), .cst 2)] : Fin 4 → QExpr) k) =
      j45Sr2aYUs r u yr (-yu) k := by
    rw [hYUs (-yu)]; intro k; fin_cases k
    · change y0 + (0 : ℤ) * p = y0; simp
    · change y1 + (0 : ℤ) * p = y1; simp
    · change y2 + (0 : ℤ) * p = y2; simp
    · change y3A + (2 : ℤ) * p = (-yu - yr) ^ 2 - 5 * t ^ 2 * (r + u) * ((r + u) ^ 2 - r * u - 5)
      rw [hy3A, hp]; simp only [Int.cast_ofNat]; linear_combination -hyu2 - hyr2
  have hYpeq : (fun k : Fin 4 => evalR (p :: env)
      ((![.var (47 - 38), .var (47 - 39), .var (47 - 40), .var (47 - 41) - 2 * .var 0] :
        Fin 4 → PExpr) k)) = j45Sr2aYUs r u yr yu := by
    rw [hYUs yu]; funext k; fin_cases k
    · rfl
    · rfl
    · rfl
    · change y3A - (2 : ℕ) * p = (yu - yr) ^ 2 - 5 * t ^ 2 * (r + u) * ((r + u) ^ 2 - r * u - 5)
      rw [hy3A, hp]; simp only [Nat.cast_ofNat]; linear_combination -hyu2 - hyr2
  have hXpeq : (fun k : Fin 4 => evalR (p :: env)
      ((![.var (47 - 42), .var (47 - 43), .var (47 - 44), .var (47 - 45)] :
        Fin 4 → PExpr) k)) = rkummerDeltaR45 ![0, 1, r, r ^ 2] := by
    funext k; fin_cases k
    · change x0 = rkummerDelta1R45 ![0, 1, r, r ^ 2]
      simp only [rkummerDelta1R45, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, hx0]; ring
    · change x1 = rkummerDelta2R45 ![0, 1, r, r ^ 2]
      simp only [rkummerDelta2R45, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, hx1]; ring
    · change x2 = rkummerDelta3R45 ![0, 1, r, r ^ 2]
      simp only [rkummerDelta3R45, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, hx2]; ring
    · change x3 = rkummerDelta4R45 ![0, 1, r, r ^ 2]
      simp only [rkummerDelta4R45, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, hx3]; ring
  have hfacE : evalQR env p (.var (47 - 1 - 46), .cst 0) = 2 * (u - r) ^ 2 := by
    change fac + (0 : ℤ) * p = 2 * (u - r) ^ 2; rw [hfac, ht]; simp
  have hbr : ∀ i j : Fin 4,
      evalQR env p (qAdd
        (qMul (.var (47 - 1 - 8))
          ((![(.var (47 - 1 - 21), .var (47 - 1 - 22)), (.var (47 - 1 - 32), .var (47 - 1 - 33)),
              (.var (47 - 1 - 34), .var (47 - 1 - 35)), (.var (47 - 1 - 36), .var (47 - 1 - 37))] :
            Fin 4 → QExpr) i)
          ((![(.var (47 - 1 - 38), .cst 0), (.var (47 - 1 - 39), .cst 0),
              (.var (47 - 1 - 40), .cst 0), (.var (47 - 1 - 41), .cst 2)] : Fin 4 → QExpr) j))
        (qMul (.var (47 - 1 - 8))
          ((![(.var (47 - 1 - 21), .var (47 - 1 - 22)), (.var (47 - 1 - 32), .var (47 - 1 - 33)),
              (.var (47 - 1 - 34), .var (47 - 1 - 35)), (.var (47 - 1 - 36), .var (47 - 1 - 37))] :
            Fin 4 → QExpr) j)
          ((![(.var (47 - 1 - 38), .cst 0), (.var (47 - 1 - 39), .cst 0),
              (.var (47 - 1 - 40), .cst 0), (.var (47 - 1 - 41), .cst 2)] : Fin 4 → QExpr) i))) =
      evalQR env p (qMul (.var (47 - 1 - 8)) (.var (47 - 1 - 46), .cst 0)
        (reduceQuad (.var (47 - 1 - 8)) (biquadE i j
          ![.var (47 - 42), .var (47 - 43), .var (47 - 44), .var (47 - 45)]
          ![.var (47 - 38), .var (47 - 39), .var (47 - 40), .var (47 - 41) - 2 * .var 0]))) →
      (j45Sr2aZE2 r u yr yu i / 125) * j45Sr2aYUs r u yr (-yu) j +
      (j45Sr2aZE2 r u yr yu j / 125) * j45Sr2aYUs r u yr (-yu) i =
        2 * (u - r) ^ 2 * rkummerBiquad45 i j (rkummerDeltaR45 ![0, 1, r,
          r ^ 2]) (j45Sr2aYUs r u yr yu) := by
    intro i j h
    have hno : noPQ3 (biquadE i j
        ![.var (47 - 42), .var (47 - 43), .var (47 - 44), .var (47 - 45)]
        ![.var (47 - 38), .var (47 - 39), .var (47 - 40), .var (47 - 41) - 2 * .var 0]) = true :=
      noPQ3_biquadE i j _ _ (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl)
    rw [evalQR_qAdd, evalQR_qMul _ _ _ hp2E, evalQR_qMul _ _ _ hp2E, evalQR_qMul _ _ _ hp2E,
      hZeq, hZeq, hYmeq, hYmeq, hfacE, evalQR_reduceQuad _ _ _ hp2E _ hno, evalR_biquadE,
      hXpeq, hYpeq] at h
    exact h
  refine ⟨hDE2_ne, hAE2, hHE2_canon, hconj4, ⟨hdiv5a, hdiv5b⟩, fun i j => ?_⟩
  fin_cases i <;> fin_cases j
  · exact hbr 0 0 h00_q
  · exact hbr 0 1 h01_q
  · exact hbr 0 2 h02_q
  · exact hbr 0 3 h03_q
  · rw [add_comm]; exact hbr 0 1 h01_q
  · exact hbr 1 1 h11_q
  · exact hbr 1 2 h12_q
  · exact hbr 1 3 h13_q
  · rw [add_comm]; exact hbr 0 2 h02_q
  · rw [add_comm]; exact hbr 1 2 h12_q
  · exact hbr 2 2 h22_q
  · exact hbr 2 3 h23_q
  · rw [add_comm]; exact hbr 0 3 h03_q
  · rw [add_comm]; exact hbr 1 3 h13_q
  · rw [add_comm]; exact hbr 2 3 h23_q
  · exact hbr 3 3 h33_q

end SingmastersConjecture
