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
public import SingmastersConjecture.FourFive.HPolyDefs

/-!
# Kummer Height Bounds and Degree-8 Nullstellensatz Certificates (Pillar 5)

Proves `kummer_height_bounds_and_nullstellensatz`: scale invariance, biquadratic parallelogram
upper bound, duplication upper/lower height bounds,
  and coordinate lower bound on `naiveKummerHeight45`.
-/

@[expose] public section

namespace SingmastersConjecture

def hEval1Z : ℕ → List ℤ → ℤ → ℤ → ℤ
  | _, [], _, _ => 0
  | 0, c :: _, _, _ => c
  | d + 1, c :: cs, x, y => c * y ^ (d + 1) + x * hEval1Z d cs x y

def layerEvalZ {α : Type*} (evalSub : ℕ → α → ℤ) (x : ℤ) : ℕ → List α → ℤ
  | _, [] => 0
  | 0, p :: _ => evalSub 0 p
  | d + 1, p :: ps => evalSub (d + 1) p + x * layerEvalZ evalSub x d ps

def hEval2Z (d : ℕ) (p : HPoly2) (x1 x2 x3 : ℤ) : ℤ :=
  layerEvalZ (fun d1 cs => hEval1Z d1 cs x2 x3) x1 d p

def hEval3Z (d : ℕ) (p : HPoly3) (k : Fin 4 → ℤ) : ℤ :=
  layerEvalZ (fun d2 q => hEval2Z d2 q (k 1) (k 2) (k 3)) (k 0) d p

def hL1Norm1 : List ℤ → ℕ
  | [] => 0
  | c :: cs => c.natAbs + hL1Norm1 cs

def hL1Norm2 : HPoly2 → ℕ
  | [] => 0
  | p :: ps => hL1Norm1 p + hL1Norm2 ps

def hL1Norm3 : HPoly3 → ℕ
  | [] => 0
  | p :: ps => hL1Norm2 p + hL1Norm3 ps

def hIsZero1 : List ℤ → Bool
  | [] => true
  | c :: cs => decide (c = 0) && hIsZero1 cs

def hIsZero2 : HPoly2 → Bool
  | [] => true
  | p :: ps => hIsZero1 p && hIsZero2 ps

def hIsZero3 : HPoly3 → Bool
  | [] => true
  | p :: ps => hIsZero2 p && hIsZero3 ps

private abbrev BiqTerm := ℤ × Fin 4 × Fin 4 × Fin 4 × Fin 4

private def biqEval {R : Type*} [CommRing R] (k l : Fin 4 → R) (t : BiqTerm) : R :=
  (t.1 : R) * k t.2.1 * k t.2.2.1 * l t.2.2.2.1 * l t.2.2.2.2

private def biqListEval {R : Type*} [CommRing R] (k l : Fin 4 → R) : List BiqTerm → R
  | [] => 0
  | t :: ts => biqEval k l t + biqListEval k l ts

private def biqL1 : List BiqTerm → ℕ
  | [] => 0
  | t :: ts => t.1.natAbs + biqL1 ts

private def biqM11 : List BiqTerm := [(1, 0, 0, 3, 3), (-10, 0, 1, 2, 3), (10, 0, 2, 1, 3),
  (-2, 0, 3, 0, 3), (25, 1, 1, 2, 2), (-50, 1, 2, 1, 2), (10, 1, 3, 0, 2), (25, 2, 2, 1, 1),
  (-10, 2, 3, 0, 1), (1, 3, 3, 0, 0)]
private def biqM12 : List BiqTerm := [(500, 0, 0, 1, 1), (400, 0, 0, 1, 2), (-50, 0, 0, 2, 3),
  (-1000, 0, 1, 0, 1), (-400, 0, 1, 0, 2), (-250, 0, 1, 2, 2), (2, 0, 1, 3, 3), (-400, 0, 2, 0, 1),
  (50, 0, 2, 0, 3), (250, 0, 2, 1, 2), (-20, 0, 2, 2, 3), (50, 0, 3, 0, 2), (-2, 0, 3, 1, 3),
  (20, 0, 3, 2, 2), (500, 1, 1, 0, 0), (10, 1, 1, 2, 3), (400, 1, 2, 0, 0), (250, 1, 2, 0, 2),
  (-10, 1, 2, 1, 3), (-2, 1, 3, 0, 3), (-10, 1, 3, 1, 2), (-250, 2, 2, 0, 1), (20, 2, 2, 0, 3),
  (-50, 2, 3, 0, 0), (-20, 2, 3, 0, 2), (10, 2, 3, 1, 1), (2, 3, 3, 0, 1)]
private def biqM13 : List BiqTerm := [(-800, 0, 0, 0, 0), (-2500, 0, 0, 0, 1), (-1000, 0, 0, 0, 2),
  (100, 0, 0, 0, 3), (-500, 0, 0, 1, 2), (-200, 0, 0, 2, 2), (-2500, 0, 1, 0, 0), (40, 0, 1, 0, 3),
  (500, 0, 1, 1, 1), (200, 0, 1, 1, 2), (-1000, 0, 2, 0, 0), (-1250, 0, 2, 0, 2), (200, 0, 2, 1, 1),
  (-50, 0, 2, 1, 3), (-250, 0, 2, 2, 2), (2, 0, 2, 3, 3), (100, 0, 3, 0, 0), (40, 0, 3, 0, 1),
  (2, 0, 3, 2, 3), (500, 1, 1, 0, 1), (200, 1, 1, 0, 2), (-500, 1, 2, 0, 0), (200, 1, 2, 0, 1),
  (10, 1, 2, 2, 3), (-50, 1, 3, 0, 2), (-2, 1, 3, 1, 3), (-200, 2, 2, 0, 0), (-250, 2, 2, 0, 2),
  (-50, 2, 2, 2, 2), (2, 2, 3, 0, 3), (10, 2, 3, 1, 2), (2, 3, 3, 0, 2)]
private def biqM14 : List BiqTerm := [(62500, 0, 0, 0, 0), (8000, 0, 0, 0, 1), (25000, 0, 0, 0, 2),
  (-1000, 0, 0, 0, 3), (-500, 0, 0, 1, 3), (2500, 0, 0, 2, 2), (8000, 0, 1, 0, 0),
  (25000, 0, 1, 0, 1), (5000, 0, 1, 0, 2), (-1500, 0, 1, 0, 3), (-2500, 0, 1, 1, 2),
  (-200, 0, 1, 1, 3), (25000, 0, 2, 0, 0), (5000, 0, 2, 0, 1), (5000, 0, 2, 0, 2),
  (-400, 0, 2, 0, 3), (-2500, 0, 2, 1, 1), (-2000, 0, 2, 1, 2), (250, 0, 2, 2, 3),
  (-1000, 0, 3, 0, 0), (-1500, 0, 3, 0, 1), (-400, 0, 3, 0, 2), (2, 0, 3, 3, 3),
  (-2500, 1, 1, 0, 2), (2500, 1, 1, 1, 1), (1000, 1, 1, 1, 2), (-2500, 1, 2, 0, 1),
  (-2000, 1, 2, 0, 2), (1000, 1, 2, 1, 1), (-1250, 1, 2, 2, 2), (-500, 1, 3, 0, 0),
  (-200, 1, 3, 0, 1), (-10, 1, 3, 2, 3), (2500, 2, 2, 0, 0), (-1250, 2, 2, 1, 2), (100, 2, 2, 2, 3),
  (250, 2, 3, 0, 2), (-10, 2, 3, 1, 3), (100, 2, 3, 2, 2), (2, 3, 3, 0, 3)]
private def biqM22 : List BiqTerm := [(800, 0, 0, 0, 0), (2500, 0, 0, 0, 1), (1000, 0, 0, 0, 2),
  (-100, 0, 0, 0, 3), (-500, 0, 0, 1, 2), (-40, 0, 0, 1, 3), (425, 0, 0, 2, 2), (2500, 0, 1, 0, 0),
  (1000, 0, 1, 0, 2), (-500, 0, 1, 1, 1), (-400, 0, 1, 1, 2), (50, 0, 1, 2, 3), (1000, 0, 2, 0, 0),
  (1000, 0, 2, 0, 1), (800, 0, 2, 0, 2), (-50, 0, 2, 1, 3), (250, 0, 2, 2, 2), (-100, 0, 3, 0, 0),
  (50, 0, 3, 1, 2), (-4, 0, 3, 2, 3), (-500, 1, 1, 0, 1), (1, 1, 1, 3, 3), (-500, 1, 2, 0, 0),
  (-400, 1, 2, 0, 1), (50, 1, 2, 0, 3), (-40, 1, 3, 0, 0), (-50, 1, 3, 0, 2), (-10, 1, 3, 2, 2),
  (425, 2, 2, 0, 0), (250, 2, 2, 0, 2), (-10, 2, 2, 1, 3), (50, 2, 2, 2, 2), (50, 2, 3, 0, 1),
  (-4, 2, 3, 0, 3), (1, 3, 3, 1, 1)]
private def biqM23 : List BiqTerm := [(-2500, 0, 0, 1, 1), (-1000, 0, 0, 1, 2), (100, 0, 0, 1, 3),
  (500, 0, 0, 2, 2), (80, 0, 0, 2, 3), (5000, 0, 1, 0, 1), (1000, 0, 1, 0, 2), (-100, 0, 1, 0, 3),
  (500, 0, 1, 1, 2), (-40, 0, 1, 1, 3), (400, 0, 1, 2, 2), (1000, 0, 2, 0, 1), (-1000, 0, 2, 0, 2),
  (-80, 0, 2, 0, 3), (-500, 0, 2, 1, 1), (-400, 0, 2, 1, 2), (50, 0, 2, 2, 3), (-100, 0, 3, 0, 1),
  (-80, 0, 3, 0, 2), (40, 0, 3, 1, 1), (-50, 0, 3, 2, 2), (-2500, 1, 1, 0, 0), (-500, 1, 1, 0, 2),
  (40, 1, 1, 0, 3), (-1000, 1, 2, 0, 0), (500, 1, 2, 0, 1), (-400, 1, 2, 0, 2), (2, 1, 2, 3, 3),
  (100, 1, 3, 0, 0), (-40, 1, 3, 0, 1), (-2, 1, 3, 2, 3), (500, 2, 2, 0, 0), (400, 2, 2, 0, 1),
  (-50, 2, 2, 0, 3), (80, 2, 3, 0, 0), (50, 2, 3, 0, 2), (-2, 2, 3, 1, 3), (2, 3, 3, 1, 2)]
private def biqM24 : List BiqTerm := [(70000, 0, 0, 0, 0), (82500, 0, 0, 0, 1), (16000, 0, 0, 0, 2),
  (-5000, 0, 0, 0, 3), (-1000, 0, 0, 1, 3), (5000, 0, 0, 2, 2), (82500, 0, 1, 0, 0),
  (8000, 0, 1, 0, 1), (50000, 0, 1, 0, 2), (-1000, 0, 1, 0, 3), (-12500, 0, 1, 1, 1),
  (-5000, 0, 1, 1, 2), (5000, 0, 1, 2, 2), (400, 0, 1, 2, 3), (16000, 0, 2, 0, 0),
  (50000, 0, 2, 0, 1), (8750, 0, 2, 0, 2), (-1000, 0, 2, 0, 3), (5000, 0, 2, 1, 2),
  (-1250, 0, 2, 1, 3), (4000, 0, 2, 2, 2), (-5000, 0, 3, 0, 0), (-1000, 0, 3, 0, 1),
  (-1000, 0, 3, 0, 2), (80, 0, 3, 0, 3), (500, 0, 3, 1, 1), (400, 0, 3, 1, 2), (-50, 0, 3, 2, 3),
  (-12500, 1, 1, 0, 1), (500, 1, 1, 0, 3), (2500, 1, 1, 1, 2), (200, 1, 1, 1, 3),
  (-5000, 1, 2, 0, 1), (5000, 1, 2, 0, 2), (400, 1, 2, 0, 3), (2500, 1, 2, 1, 1),
  (2000, 1, 2, 1, 2), (-250, 1, 2, 2, 3), (-1000, 1, 3, 0, 0), (-1250, 1, 3, 0, 2),
  (200, 1, 3, 1, 1), (-50, 1, 3, 1, 3), (-250, 1, 3, 2, 2), (2, 1, 3, 3, 3), (5000, 2, 2, 0, 0),
  (5000, 2, 2, 0, 1), (4000, 2, 2, 0, 2), (-250, 2, 2, 1, 3), (1250, 2, 2, 2, 2), (400, 2, 3, 0, 1),
  (-50, 2, 3, 0, 3), (-250, 2, 3, 1, 2), (20, 2, 3, 2, 3), (2, 3, 3, 1, 3)]
private def biqM33 : List BiqTerm := [(400, 0, 0, 1, 1), (2500, 0, 0, 1, 2), (-100, 0, 0, 2, 3),
  (-800, 0, 1, 0, 1), (-2500, 0, 1, 0, 2), (100, 0, 1, 1, 3), (-500, 0, 1, 2, 2),
  (-2500, 0, 2, 0, 1), (100, 0, 2, 0, 3), (500, 0, 2, 1, 2), (40, 0, 2, 1, 3), (100, 0, 3, 0, 2),
  (-100, 0, 3, 1, 1), (-40, 0, 3, 1, 2), (400, 1, 1, 0, 0), (-100, 1, 1, 0, 3), (2500, 1, 2, 0, 0),
  (500, 1, 2, 0, 2), (-40, 1, 2, 0, 3), (100, 1, 3, 0, 1), (40, 1, 3, 0, 2), (-500, 2, 2, 0, 1),
  (1, 2, 2, 3, 3), (-100, 2, 3, 0, 0), (-2, 2, 3, 2, 3), (1, 3, 3, 2, 2)]
private def biqM34 : List BiqTerm := [(-100000, 0, 0, 0, 0), (-70000, 0, 0, 0, 1),
  (-82500, 0, 0, 0, 2), (1600, 0, 0, 0, 3), (2500, 0, 0, 1, 3), (-12500, 0, 0, 2, 2),
  (-70000, 0, 1, 0, 0), (-20000, 0, 1, 0, 1), (-8000, 0, 1, 0, 2), (5000, 0, 1, 0, 3),
  (4000, 0, 1, 1, 1), (25000, 0, 1, 1, 2), (-1000, 0, 1, 2, 3), (-82500, 0, 2, 0, 0),
  (-8000, 0, 2, 0, 1), (-50000, 0, 2, 0, 2), (1000, 0, 2, 0, 3), (12500, 0, 2, 1, 1),
  (5000, 0, 2, 1, 2), (-5000, 0, 2, 2, 2), (-400, 0, 2, 2, 3), (1600, 0, 3, 0, 0),
  (5000, 0, 3, 0, 1), (1000, 0, 3, 0, 2), (-300, 0, 3, 0, 3), (-500, 0, 3, 1, 2), (-40, 0, 3, 1, 3),
  (4000, 1, 1, 0, 1), (12500, 1, 1, 0, 2), (-500, 1, 1, 1, 3), (2500, 1, 1, 2, 2),
  (25000, 1, 2, 0, 1), (5000, 1, 2, 0, 2), (-500, 1, 2, 0, 3), (2500, 1, 2, 1, 2),
  (-200, 1, 2, 1, 3), (2000, 1, 2, 2, 2), (2500, 1, 3, 0, 0), (-40, 1, 3, 0, 3), (-500, 1, 3, 1, 1),
  (-200, 1, 3, 1, 2), (-12500, 2, 2, 0, 0), (-5000, 2, 2, 0, 2), (2500, 2, 2, 1, 1),
  (2000, 2, 2, 1, 2), (-250, 2, 2, 2, 3), (-1000, 2, 3, 0, 1), (-400, 2, 3, 0, 2),
  (-250, 2, 3, 2, 2), (2, 2, 3, 3, 3), (2, 3, 3, 2, 3)]
private def biqM44 : List BiqTerm := [(1420000, 0, 0, 0, 0), (500000, 0, 0, 0, 1),
  (350000, 0, 0, 0, 2), (-62500, 0, 0, 0, 3), (-4000, 0, 0, 1, 3), (20000, 0, 0, 2, 2),
  (500000, 0, 1, 0, 0), (350000, 0, 1, 0, 1), (412500, 0, 1, 0, 2), (-8000, 0, 1, 0, 3),
  (-12500, 0, 1, 1, 3), (62500, 0, 1, 2, 2), (350000, 0, 2, 0, 0), (412500, 0, 2, 0, 1),
  (80000, 0, 2, 0, 2), (-25000, 0, 2, 0, 3), (-5000, 0, 2, 1, 3), (25000, 0, 2, 2, 2),
  (-62500, 0, 3, 0, 0), (-8000, 0, 3, 0, 1), (-25000, 0, 3, 0, 2), (1000, 0, 3, 0, 3),
  (500, 0, 3, 1, 3), (-2500, 0, 3, 2, 2), (10000, 1, 1, 1, 1), (62500, 1, 1, 1, 2),
  (-2500, 1, 1, 2, 3), (62500, 1, 2, 1, 1), (25000, 1, 2, 1, 2), (-2500, 1, 2, 1, 3),
  (-12500, 1, 2, 2, 2), (-2000, 1, 2, 2, 3), (-4000, 1, 3, 0, 0), (-12500, 1, 3, 0, 1),
  (-5000, 1, 3, 0, 2), (500, 1, 3, 0, 3), (-2500, 1, 3, 1, 2), (-1000, 1, 3, 2, 2),
  (20000, 2, 2, 0, 0), (62500, 2, 2, 0, 1), (25000, 2, 2, 0, 2), (-2500, 2, 2, 0, 3),
  (-12500, 2, 2, 1, 2), (-1000, 2, 2, 1, 3), (10625, 2, 2, 2, 2), (-2500, 2, 3, 1, 1),
  (-2000, 2, 3, 1, 2), (250, 2, 3, 2, 3), (1, 3, 3, 3, 3)]

private def biqTable (i j : Fin 4) : List BiqTerm :=
  match i, j with
  | 0, 0 => biqM11 | 0, 1 | 1, 0 => biqM12 | 0, 2 | 2, 0 => biqM13 | 0, 3 | 3, 0 => biqM14
  | 1, 1 => biqM22 | 1, 2 | 2, 1 => biqM23 | 1, 3 | 3, 1 => biqM24
  | 2, 2 => biqM33 | 2, 3 | 3, 2 => biqM34 | 3, 3 => biqM44

private lemma kummerBiquad45_eq_biq (i j : Fin 4) {R : Type*} [CommRing R] (k l : Fin 4 → R) :
    kummerBiquad45 i j k l = biqListEval k l (biqTable i j) := by
  fin_cases i <;> fin_cases j <;>
    dsimp [kummerBiquad45, kummerM11_45, kummerM12_45, kummerM13_45, kummerM14_45, kummerM22_45,
      kummerM23_45, kummerM24_45, kummerM33_45, kummerM34_45, kummerM44_45, biqTable, biqM11,
      biqM12, biqM13, biqM14, biqM22, biqM23, biqM24, biqM33, biqM34, biqM44, biqListEval,
      biqEval] <;> ring

private lemma biqListEval_homog (a b : ℚ) (k l : Fin 4 → ℚ) : ∀ ts : List BiqTerm,
    biqListEval (fun r => a * k r) (fun r => b * l r) ts = a ^ 2 * b ^ 2 * biqListEval k l ts
  | [] => by simp [biqListEval]
  | t :: ts => by dsimp [biqListEval, biqEval]; rw [biqListEval_homog a b k l ts]; ring

private lemma biqListEval_cast (k l : Fin 4 → ℤ) : ∀ ts : List BiqTerm,
    biqListEval (fun r => (k r : ℚ)) (fun r => (l r : ℚ)) ts = ((biqListEval k l ts : ℤ) : ℚ)
  | [] => by simp [biqListEval]
  | t :: ts => by simp only [biqListEval, biqEval, biqListEval_cast k l ts]; push_cast; rfl

private lemma biqListEval_abs_le (k l : Fin 4 → ℤ) (Mk Ml : ℤ)
    (hMkn : 0 ≤ Mk) (hMln : 0 ≤ Ml) (hMk : ∀ r, |k r| ≤ Mk) (hMl : ∀ r, |l r| ≤ Ml) :
    ∀ ts : List BiqTerm, |biqListEval k l ts| ≤ (biqL1 ts : ℤ) * (Mk ^ 2 * Ml ^ 2)
  | [] => by simp [biqListEval, biqL1]
  | t :: ts => by
    have ih := biqListEval_abs_le k l Mk Ml hMkn hMln hMk hMl ts
    have ht : |biqEval k l t| ≤ (t.1.natAbs : ℤ) * (Mk ^ 2 * Ml ^ 2) := by
      dsimp [biqEval]
      rw [show (t.1 : ℤ) * k t.2.1 * k t.2.2.1 * l t.2.2.2.1 * l t.2.2.2.2 =
          t.1 * ((k t.2.1 * k t.2.2.1) * (l t.2.2.2.1 * l t.2.2.2.2)) by ring,
        abs_mul, abs_mul, abs_mul, abs_mul, Int.abs_eq_natAbs]
      have hk2 : |k t.2.1| * |k t.2.2.1| ≤ Mk ^ 2 := by
        rw [sq]; exact mul_le_mul (hMk _) (hMk _) (abs_nonneg _) hMkn
      have hl2 : |l t.2.2.2.1| * |l t.2.2.2.2| ≤ Ml ^ 2 := by
        rw [sq]; exact mul_le_mul (hMl _) (hMl _) (abs_nonneg _) hMln
      exact mul_le_mul_of_nonneg_left (mul_le_mul hk2 hl2 (by positivity) (by positivity))
        (by positivity)
    simp only [biqListEval, biqL1, Nat.cast_add]; exact (abs_add_le _ _).trans (by linarith)

private lemma biqTable_l1_le (i j : Fin 4) : biqL1 (biqTable i j) ≤ 5042876 := by
  fin_cases i <;> fin_cases j <;> decide

private lemma hEval1Z_of_isZero : ∀ d p x y, hIsZero1 p = true → hEval1Z d p x y = 0
  | _, [], _, _, _ => by simp [hEval1Z]
  | 0, c :: _, _, _, hz => by simp [hIsZero1] at hz; simp [hEval1Z, hz.1]
  | d + 1, c :: cs, x, y, hz => by
    simp only [hIsZero1, Bool.and_eq_true, decide_eq_true_eq] at hz
    simp [hEval1Z, hz.1, hEval1Z_of_isZero d cs x y hz.2]

private lemma hLayerEvalZ_of_isZero {α : Type*} (evalSub : ℕ → α → ℤ) (zeroB : α → Bool)
    (allZ : List α → Bool) (h0 : ∀ d a, zeroB a = true → evalSub d a = 0)
    (hall : ∀ (q : α) (qs : List α), allZ (q :: qs) = true → zeroB q = true ∧ allZ qs = true)
    (x : ℤ) : ∀ d p, allZ p = true → layerEvalZ evalSub x d p = 0
  | _, [], _ => by simp [layerEvalZ]
  | 0, q :: qs, hz => by simp [layerEvalZ, h0 0 q (hall q qs hz).1]
  | d + 1, q :: qs, hz => by
    have ⟨hq, hqs⟩ := hall q qs hz
    simp [layerEvalZ, h0 (d + 1) q hq, hLayerEvalZ_of_isZero evalSub zeroB allZ h0 hall x d qs hqs]

private lemma hEval2Z_of_isZero (d : ℕ) (p : HPoly2) (x1 x2 x3 : ℤ) (hz : hIsZero2 p = true) :
    hEval2Z d p x1 x2 x3 = 0 :=
  hLayerEvalZ_of_isZero _ hIsZero1 hIsZero2 (fun d a h => hEval1Z_of_isZero d a x2 x3 h)
    (fun _ _ h => by simpa [hIsZero2] using h) x1 d p hz

private lemma hEval3Z_of_isZero (d : ℕ) (p : HPoly3) (k : Fin 4 → ℤ) (hz : hIsZero3 p = true) :
    hEval3Z d p k = 0 :=
  hLayerEvalZ_of_isZero _ hIsZero2 hIsZero3
    (fun d a h => hEval2Z_of_isZero d a (k 1) (k 2) (k 3) h)
    (fun _ _ h => by simpa [hIsZero3] using h) (k 0) d p hz

private lemma hEval1Z_add : ∀ d p q x y,
    hEval1Z d (hAdd1 p q) x y = hEval1Z d p x y + hEval1Z d q x y
  | 0, p, q, _, _ => by cases p <;> cases q <;> simp [hAdd1, hEval1Z]
  | d + 1, p, q, x, y => by
    cases p <;> cases q <;> (simp [hAdd1, hEval1Z, hEval1Z_add d]; try ring)

private lemma hEval1Z_scale : ∀ d c p x y, hEval1Z d (hScale1 c p) x y = c * hEval1Z d p x y
  | 0, _, p, _, _ => by cases p <;> simp [hScale1, hEval1Z]
  | d + 1, c, p, x, y => by
    cases p with
    | nil => simp [hScale1, hEval1Z]
    | cons a as =>
      simp only [hScale1, List.map_cons, hEval1Z]
      change c * a * y ^ (d + 1) + x * hEval1Z d (hScale1 c as) x y = _
      rw [hEval1Z_scale d]; ring

private lemma hEval1Z_shift (k : ℕ) : ∀ d q x y, hShape1b d q = true →
    hEval1Z (k + d) q x y = y ^ k * hEval1Z d q x y
  | _, [], _, _, _ => by simp [hEval1Z]
  | 0, c :: cs, x, y, hsh => by
    cases cs with
    | nil => cases k <;> (simp [hEval1Z]; try ring)
    | cons _ _ => simp [hShape1b] at hsh
  | d + 1, c :: cs, x, y, hsh => by
    simp only [hShape1b] at hsh; rw [show k + (d + 1) = (k + d) + 1 by omega]
    simp only [hEval1Z, hEval1Z_shift k d cs x y hsh]; ring

private lemma hEval1Z_mul : ∀ d₁ d₂ p q x y, hShape1b d₁ p = true → hShape1b d₂ q = true →
    hEval1Z (d₁ + d₂) (hMul1 p q) x y = hEval1Z d₁ p x y * hEval1Z d₂ q x y
  | _, _, [], _, _, _, _, _ => by simp [hMul1, hEval1Z]
  | 0, d₂, a :: as, q, x, y, hp, _ => by
    cases as with
    | nil => cases q <;> simp [hMul1, hEval1Z, hEval1Z_scale]
    | cons _ _ => simp [hShape1b] at hp
  | d₁ + 1, d₂, a :: as, q, x, y, hp, hq => by
    cases as with
    | nil => cases q with
      | nil => simp [hMul1, hEval1Z]
      | cons _ _ =>
        simp only [hMul1, hEval1Z_scale, hEval1Z_shift (d₁ + 1) d₂ _ x y hq, hEval1Z]; ring
    | cons a' as' => cases q with
      | nil => simp [hMul1, hEval1Z]
      | cons b bs =>
        simp only [hShape1b] at hp; simp only [hMul1, hEval1Z_add, hEval1Z_scale]
        rw [hEval1Z_shift (d₁ + 1) d₂ (b :: bs) x y hq, show (d₁ + 1) + d₂ = (d₁ + d₂) + 1 by omega]
        simp only [hEval1Z]; rw [hEval1Z_mul d₁ d₂ (a' :: as') (b :: bs) x y hp hq]; ring

private lemma hLayerEvalZ_add {α : Type*} (evalSub : ℕ → α → ℤ) (addSub : α → α → α)
    (hadd : ∀ d a b, evalSub d (addSub a b) = evalSub d a + evalSub d b) (x : ℤ) :
    ∀ d p q, layerEvalZ evalSub x d (layerAdd addSub p q) =
      layerEvalZ evalSub x d p + layerEvalZ evalSub x d q
  | 0, p, q => by cases p <;> cases q <;> simp [layerAdd, layerEvalZ, hadd]
  | d + 1, p, q => by
    cases p <;> cases q <;>
      (simp [layerAdd, layerEvalZ, hadd, hLayerEvalZ_add evalSub addSub hadd x d]; try ring)

private lemma hLayerEvalZ_map {α : Type*} (evalSub : ℕ → α → ℤ) (shapeSub : ℕ → α → Bool)
    (mulSub : α → α → α)
    (hmul : ∀ d₁ d₂ a b, shapeSub d₁ a = true → shapeSub d₂ b = true →
      evalSub (d₁ + d₂) (mulSub a b) = evalSub d₁ a * evalSub d₂ b)
    (x : ℤ) (k : ℕ) : ∀ d₂ a q, shapeSub k a = true → layerShapeb shapeSub d₂ q = true →
    layerEvalZ evalSub x (k + d₂) (q.map (mulSub a)) = evalSub k a * layerEvalZ evalSub x d₂ q
  | _, _, [], _, _ => by simp [layerEvalZ]
  | 0, a, b :: bs, ha, hq => by
    cases bs with
    | nil =>
      simp only [layerShapeb] at hq
      have hs : ∀ m r, layerEvalZ evalSub x m [r] = evalSub m r := fun m r => by
        cases m <;> simp [layerEvalZ]
      simp only [Nat.add_zero, List.map_cons, List.map_nil, hs, layerEvalZ]
      exact hmul k 0 a b ha hq
    | cons _ _ => simp [layerShapeb] at hq
  | d₂ + 1, a, b :: bs, ha, hq => by
    simp only [layerShapeb, Bool.and_eq_true] at hq
    have hidx : k + (d₂ + 1) = (k + d₂) + 1 := by omega
    rw [hidx]; simp only [List.map_cons, layerEvalZ]
    rw [← hidx, hmul k (d₂ + 1) a b ha hq.1,
      hLayerEvalZ_map evalSub shapeSub mulSub hmul x k d₂ a bs ha hq.2]; ring

private lemma hLayerEvalZ_mul {α : Type*} (evalSub : ℕ → α → ℤ) (shapeSub : ℕ → α → Bool)
    (zSub : α) (addSub : α → α → α) (mulSub : α → α → α)
    (hz : ∀ d, evalSub d zSub = 0)
    (hadd : ∀ d a b, evalSub d (addSub a b) = evalSub d a + evalSub d b)
    (hmul : ∀ d₁ d₂ a b, shapeSub d₁ a = true → shapeSub d₂ b = true →
      evalSub (d₁ + d₂) (mulSub a b) = evalSub d₁ a * evalSub d₂ b)
    (x : ℤ) : ∀ d₁ d₂ p q, layerShapeb shapeSub d₁ p = true → layerShapeb shapeSub d₂ q = true →
    layerEvalZ evalSub x (d₁ + d₂) (layerMul zSub addSub mulSub p q) =
      layerEvalZ evalSub x d₁ p * layerEvalZ evalSub x d₂ q
  | _, _, [], _, _, _ => by simp [layerMul, layerEvalZ]
  | 0, d₂, a :: as, q, hp, hq => by
    cases as with
    | nil => cases q with
      | nil => simp [layerMul, layerEvalZ]
      | cons b bs =>
        simp only [layerShapeb] at hp; simp only [layerMul, layerEvalZ]
        exact hLayerEvalZ_map evalSub shapeSub mulSub hmul x 0 d₂ a (b :: bs) hp hq
    | cons _ _ => simp [layerShapeb] at hp
  | d₁ + 1, d₂, a :: as, q, hp, hq => by
    cases as with
    | nil => cases q with
      | nil => simp [layerMul, layerEvalZ]
      | cons b bs =>
        simp only [layerShapeb, Bool.and_eq_true] at hp; simp only [layerMul, layerEvalZ, mul_zero,
          add_zero]
        exact hLayerEvalZ_map evalSub shapeSub mulSub hmul x (d₁ + 1) d₂ a (b :: bs) hp.1 hq
    | cons a' as' => cases q with
      | nil => simp [layerMul, layerEvalZ]
      | cons b bs =>
        simp only [layerShapeb, Bool.and_eq_true] at hp; simp only [layerMul]
        rw [hLayerEvalZ_add evalSub addSub hadd x ((d₁ + 1) + d₂),
          hLayerEvalZ_map evalSub shapeSub mulSub hmul x (d₁ + 1) d₂ a (b :: bs) hp.1 hq,
          show (d₁ + 1) + d₂ = (d₁ + d₂) + 1 by omega]
        simp only [layerEvalZ, hz, zero_add]
        rw [hLayerEvalZ_mul evalSub shapeSub zSub addSub mulSub hz hadd hmul x d₁ d₂
          (a' :: as') (b :: bs) hp.2 hq]; ring

private lemma hEval2Z_add (d : ℕ) (p q : HPoly2) (x1 x2 x3 : ℤ) :
    hEval2Z d (hAdd2 p q) x1 x2 x3 = hEval2Z d p x1 x2 x3 + hEval2Z d q x1 x2 x3 :=
  hLayerEvalZ_add _ hAdd1 (fun d a b => hEval1Z_add d a b x2 x3) x1 d p q

private lemma hEval2Z_mul (d₁ d₂ : ℕ) (p q : HPoly2) (x1 x2 x3 : ℤ)
    (hp : hShape2b d₁ p = true) (hq : hShape2b d₂ q = true) :
    hEval2Z (d₁ + d₂) (hMul2 p q) x1 x2 x3 = hEval2Z d₁ p x1 x2 x3 * hEval2Z d₂ q x1 x2 x3 :=
  hLayerEvalZ_mul _ hShape1b [] hAdd1 hMul1 (fun d => by cases d <;> rfl)
    (fun d a b => hEval1Z_add d a b x2 x3)
    (fun d₁ d₂ a b ha hb => hEval1Z_mul d₁ d₂ a b x2 x3 ha hb) x1 d₁ d₂ p q hp hq

private lemma hEval3Z_add (d : ℕ) (p q : HPoly3) (k : Fin 4 → ℤ) :
    hEval3Z d (hAdd3 p q) k = hEval3Z d p k + hEval3Z d q k :=
  hLayerEvalZ_add _ hAdd2 (fun d a b => hEval2Z_add d a b (k 1) (k 2) (k 3)) (k 0) d p q

private lemma hEval3Z_mul (d₁ d₂ : ℕ) (p q : HPoly3) (k : Fin 4 → ℤ)
    (hp : hShape3b d₁ p = true) (hq : hShape3b d₂ q = true) :
    hEval3Z (d₁ + d₂) (hMul3 p q) k = hEval3Z d₁ p k * hEval3Z d₂ q k :=
  hLayerEvalZ_mul _ hShape2b [] hAdd2 hMul2 (fun d => by cases d <;> rfl)
    (fun d a b => hEval2Z_add d a b (k 1) (k 2) (k 3))
    (fun d₁ d₂ a b ha hb => hEval2Z_mul d₁ d₂ a b (k 1) (k 2) (k 3) ha hb) (k 0) d₁ d₂ p q hp hq

private lemma hEval1Z_abs_le : ∀ d p x y M, 0 ≤ M → |x| ≤ M → |y| ≤ M → hShape1b d p = true →
    |hEval1Z d p x y| ≤ (hL1Norm1 p : ℤ) * M ^ d
  | _, [], _, _, _, _, _, _, _ => by simp [hEval1Z, hL1Norm1]
  | 0, c :: cs, _, _, _, _, _, _, hp => by
    cases cs with
    | nil => simp only [hEval1Z, hL1Norm1, add_zero, pow_zero, mul_one, Int.abs_eq_natAbs]
             exact le_refl _
    | cons _ _ => simp [hShape1b] at hp
  | d + 1, c :: cs, x, y, M, hM, hx, hy, hp => by
    simp only [hShape1b] at hp; simp only [hEval1Z, hL1Norm1, Nat.cast_add]
    have h1 : |c * y ^ (d + 1)| ≤ (c.natAbs : ℤ) * M ^ (d + 1) := by
      rw [abs_mul, abs_pow, Int.abs_eq_natAbs]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hy _) (by positivity)
    have h2 : |x * hEval1Z d cs x y| ≤ (hL1Norm1 cs : ℤ) * M ^ (d + 1) := by
      rw [abs_mul]
      exact (mul_le_mul hx (hEval1Z_abs_le d cs x y M hM hx hy hp) (abs_nonneg _) hM).trans_eq
        (by ring)
    exact (abs_add_le _ _).trans (by linarith only [h1, h2])

private lemma hLayerEvalZ_abs_le {α : Type*} (evalSub : ℕ → α → ℤ) (shapeSub : ℕ → α → Bool)
    (normSub : α → ℕ) (normList : List α → ℕ) (hnl0 : normList [] = 0)
    (hnls : ∀ q qs, normList (q :: qs) = normSub q + normList qs) (M : ℤ) (hM : 0 ≤ M) (x : ℤ)
    (hx : |x| ≤ M) (hsub : ∀ d a, shapeSub d a = true → |evalSub d a| ≤ (normSub a : ℤ) * M ^ d) :
    ∀ d p, layerShapeb shapeSub d p = true → |layerEvalZ evalSub x d p| ≤ (normList p : ℤ) * M ^ d
  | _, [], _ => by simp [layerEvalZ, hnl0]
  | 0, q :: qs, hp => by
    cases qs with
    | nil => simp only [layerShapeb, layerEvalZ, hnls, hnl0, add_zero] at hp ⊢; exact hsub 0 q hp
    | cons _ _ => simp [layerShapeb] at hp
  | d + 1, q :: qs, hp => by
    simp only [layerShapeb, Bool.and_eq_true] at hp; simp only [layerEvalZ, hnls, Nat.cast_add]
    have ha := hsub (d + 1) q hp.1
    have hb : |x * layerEvalZ evalSub x d qs| ≤ (normList qs : ℤ) * M ^ (d + 1) := by
      rw [abs_mul]
      have ih :=
        hLayerEvalZ_abs_le evalSub shapeSub normSub normList hnl0 hnls M hM x hx hsub d qs hp.2
      exact (mul_le_mul hx ih (abs_nonneg _) hM).trans_eq (by ring)
    exact (abs_add_le _ _).trans (by linarith only [ha, hb])

private lemma hEval2Z_abs_le (d : ℕ) (p : HPoly2) (x1 x2 x3 M : ℤ)
    (hM : 0 ≤ M) (h1 : |x1| ≤ M) (h2 : |x2| ≤ M) (h3 : |x3| ≤ M) (hp : hShape2b d p = true) :
    |hEval2Z d p x1 x2 x3| ≤ (hL1Norm2 p : ℤ) * M ^ d :=
  hLayerEvalZ_abs_le _ hShape1b hL1Norm1 hL1Norm2 rfl (fun _ _ => rfl) M hM x1 h1
    (fun d q hq => hEval1Z_abs_le d q x2 x3 M hM h2 h3 hq) d p hp

private lemma hEval3Z_abs_le (d : ℕ) (p : HPoly3) (k : Fin 4 → ℤ) (M : ℤ)
    (hM : 0 ≤ M) (hk : ∀ r, |k r| ≤ M) (hp : hShape3b d p = true) :
    |hEval3Z d p k| ≤ (hL1Norm3 p : ℤ) * M ^ d :=
  hLayerEvalZ_abs_le _ hShape2b hL1Norm2 hL1Norm3 rfl (fun _ _ => rfl) M hM (k 0) (hk 0)
    (fun d q hq => hEval2Z_abs_le d q (k 1) (k 2) (k 3) M hM (hk 1) (hk 2) (hk 3) hq) d p hp

private def hpK_45 : HPoly3 := [[[0,0,0,0,25],[0,0,-10],[1]],[[0,-4,0,250],[0,50],[0,-400],[-500]],
  [[0,0,825],[-40,500]],[[-100,1000],[2500]],[[400]]]
private def hpD0_45 : HPoly3 := [[[0,0,0,200],[0,-20,0,-2500],[],[0,2000],[2500]],[[4,0,500],[0,0,
  -4000],[-400,-10000]],[[0,-800,10000],[-4000,10000],[25000]],[[-2000,50000],[16000]],[[62500]]]
private def hpD1_45 : HPoly3 := [[[0,0,20,0,1250],[4,0,-1000],[-50,0,2000],[400,5000]],[[0,-100,0,
  8000],[0,-900,20000],[1000,-10000],[-25000]],[[80,-2000,18750],[-4000,100000],[8000]],[[-10000,
  32000],[165000]],[[70000]]]
private def hpD2_45 : HPoly3 := [[[0,4,0,-500],[0,0,0,4000],[0,-400,7500],[-1000]],[[0,0,-800,
  -10000],[-80,-3000,10000],[0,75000],[8000]],[[-300,2000,-75000],[15000,-16000],[-20000]],[[3200,
  -165000],[-140000]],[[-100000]]]
private def hpD3_45 : HPoly3 := [[[1,0,250,0,10625],[0,0,-6000,-25000],[0,-10000,25000],[0,125000],
  [10000]],[[0,0,-5000,50000],[1000,-10000,125000],[-25000]],[[1000,-50000,120000],[-24000,825000],
  [350000]],[[-125000,700000],[1000000]],[[1420000]]]

private lemma hbridge_K_45 (k : Fin 4 → ℤ) : hEval3Z 4 hpK_45 k = kummerQuartic45 k := by
  simp only [hpK_45, hEval3Z, hEval2Z, hEval1Z, layerEvalZ, kummerQuartic45]; ring

private lemma hbridge_D0_45 (k : Fin 4 → ℤ) : hEval3Z 4 hpD0_45 k = kummerDup45 k 0 := by
  simp only [hpD0_45, hEval3Z, hEval2Z, hEval1Z, layerEvalZ, kummerDup45, kummerBiquad45,
    kummerM14_45]; ring

private lemma hbridge_D1_45 (k : Fin 4 → ℤ) : hEval3Z 4 hpD1_45 k = kummerDup45 k 1 := by
  simp only [hpD1_45, hEval3Z, hEval2Z, hEval1Z, layerEvalZ, kummerDup45, kummerBiquad45,
    kummerM24_45]; ring

private lemma hbridge_D2_45 (k : Fin 4 → ℤ) : hEval3Z 4 hpD2_45 k = kummerDup45 k 2 := by
  simp only [hpD2_45, hEval3Z, hEval2Z, hEval1Z, layerEvalZ, kummerDup45, kummerBiquad45,
    kummerM34_45]; ring

private lemma hbridge_D3_45 (k : Fin 4 → ℤ) : hEval3Z 4 hpD3_45 k = kummerDup45 k 3 := by
  simp only [hpD3_45, hEval3Z, hEval2Z, hEval1Z, layerEvalZ, kummerDup45, kummerBiquad45,
    kummerM44_45]; ring

private def c0_hpC : HPoly3 := [[[0,0,0,0,3333750],[-3360,0,-493500,4200000],[49350,-840000],
  [-336000,-2100000]],[[0,166440,-600000,13237500],[552000,-2908500,89400000],[-8820000,16644000],
  [33405000]],[[230400,-13040000,24297750],[-4610800,185815000],[89040000]],[[-9827000,23990000],
  [212575000]],[[-1063304000]]]
private def c0_hpA0 : HPoly3 := [[[0,0,0,-25200],[0,5040,0,336000],[0,-67200,630000],[-126000]],
  [[384,0,26640,-240000],[-10368,-288000,1464000],[-72000,7110000],[768000]],[[-18400,286400,
  -270000],[1062000,539200],[6636000]],[[435200,-4022000],[-6008000]],[[-39080000]]]
private def c0_hpA1 : HPoly3 := [[[0,0,1470,0,-102375],[-42,0,-12600],[315,0,147000],[-4200,
  157500]],[[0,-1710,0,-311700],[0,2790,-690000],[-88500,-171000],[247500]],[[5368,209000,557875],
  [-37600,2115000],[536800]],[[-36000,622000],[4686500]],[[11939000]]]
private def c0_hpA2 : HPoly3 := [[[0,0,0,-8400],[0,-840,0,189000],[0,25200],[0,-252000],[-315000]],
  [[-120,0,10200],[-3600,0,637200],[-1440,1020000],[192000]],[[0,127760,-80000],[356000,172000],
  [150000]],[[221600,-2960000],[160000]],[[-16363000]]]
private def c0_hpA3 : HPoly3 := [[[0,0,0,0,4200],[0,0,-1680],[168]],[[0,480,0,-15600],[0,-8880],[0,
  48000],[60000]],[[-1536,0,-251800],[13760,-444000],[-153600]],[[37600,-369600],[-1068000]],
  [[517760]]]
private def c0_hpNegT : HPoly3 := [[],[],[],[],[],[],[],[],[[-339427600000]]]
private def c1_hpC : HPoly3 := [[[0,0,0,0,-655331250],[-3463200,-3840000,2104060500,-782400000],
  [29157150,194720000,1536000000],[-720240000,-23411500000],[-8726820000]],[[3360000,204813000,
  -114240000,-17803012500],[1296000,2326657500,-10632000000],[-5019100000,39493140000],
  [6698625000]],[[302400000,-3481800000,-38583431250],[4084242000,-68875125000],[34094000000]],
  [[-12000135000,44539950000],[-196711125000]],[[187124700000]]]
private def c1_hpA0 : HPoly3 := [[[0,0,0,-17430000,-27825000],[113280,3075600,-5070000,504540000],
  [-271000,-2537600,120870000],[-34262000,-459920000],[714900000]],[[191520,-84000,54894000,
  -278250000],[-7236480,-181470000,1609320000],[24040000,2678750000],[304780000]],[[4082400,
  340872000,-109725000],[20550000,487812000],[-2426700000]],[[49476000,-2723910000],[2007420000]],
  [[-1064700000]]]
private def c1_hpA1 : HPoly3 := [[[0,0,-160650,-8820000,-1351875],[2862,550800,-37575000,159150000],
  [1880775,10660000,-649000],[19387000,-44072500],[153520000]],[[-129360,-2586150,-14910000,
  757417500],[-3372000,-41530050,-249990000],[35009500,-168175000],[395837500]],[[1877400,93849000,
  3154449375],[-82620000,-1382925000],[-1416096000]],[[252840000,1622670000],[4643152500]],
  [[-3883005000]]]
private def c1_hpA2 : HPoly3 := [[[0,-15120,-168000,-5292000,-18900000],[4800,508680,5280000,
  188895000],[-40000,26630000,-25350000],[-9440000,-367460000],[-63415000]],[[-7560,369600,25053000,
  -113400000],[-2384400,-30300000,366138000],[48618400,251340000],[162480000]],[[462000,167706000,
  -238140000],[13236000,-673980000],[-1790450000]],[[175980000,-2074800000],[-382080000]],
  [[-2546775000]]]
private def c1_hpA3 : HPoly3 := [[[0,0,60480,672000,1701000],[0,-19200,-1449360,-12312000],[-11448,
  222400,24688000],[-3916800,7880000],[-9011200]],[[0,30240,1108800,-56574000],[64320,-3366000,
  22680000],[5128000,54659200],[-78004000]],[[-766080,-5544000,-345387000],[22042560,180684000],
  [79712000]],[[-8248800,-424536000],[-410460000]],[[6216000]]]
private def c1_hpNegT : HPoly3 := [[[],[],[],[],[],[],[],[],[-1697138000000]]]
private def c2_hpC : HPoly3 := [[[0,0,0,0,993485500],[1576960,-27791000,-81506600,-1740135000],
  [-12250700,586290000,-2273600000],[201016000,-227900000],[518500000]],[[1657000,-32014480,
  436297000,2011885000],[-111874800,211833000,-4025050000],[1330620000,-11411948000],[-9004930000]],
  [[-35945200,424790000,10644194500],[1325668000,8663510000],[-29103720000]],[[-3383790000,
  63123520000],[11127250000]],[[103118420000]]]
private def c2_hpA0 : HPoly3 := [[[0,0,0,-4132800,102221250],[83552,345600,-21944500,28380000],
  [-654350,9432480,-113664000],[14912000,81016000],[-5250000]],[[0,-891400,4130080,25792500],
  [529920,-104143100,928976000],[11110400,28220000],[-638169000]],[[3658240,-52093600,-201278750],
  [-186922000,3288575400],[444988000]],[[-244352200,381066000],[4904477000]],[[1717570000]]]
private def c2_hpA1 : HPoly3 := [[[0,0,-126264,-6666200,13360500],[3864,544120,4192400,92585000],
  [-350140,4641000,-28376400],[-993600,-109138000],[-82932500]],[[-83552,1405960,-23446000,
  -78446000],[-1332600,-3810680,209407000],[24844400,417696000],[178550000]],[[494040,1324600,
  -628756500],[121903200,-763360000],[-310421000]],[[131564000,-2775634400],[-1123122000]],
  [[-4203400500]]]
private def c2_hpA2 : HPoly3 := [[[0,-9237,-19800,-2104775,25906000],[4140,200064,1157600,-1949000],
  [-12210,1738500,-51609375],[2477250,-12519000],[4275000]],[[11040,475860,-6046200,1817500],
  [-486780,-9828750,54375900],[1703400,-3531750],[-45855000]],[[-327225,-14377380,4032500],[9468450,
  37602000],[-135345000]],[[-10802400,307436250],[-20388000]],[[454470000]]]
private def c2_hpA3 : HPoly3 := [[[0,0,36948,79200,-2911120],[0,-16560,-372480,651600],[-15456,
  -456600,3680800],[16800,5856000],[1312500]],[[0,-44160,-232400,9140800],[0,896160,1260000],
  [2444400,-26376000],[-25284000]],[[0,376200,38165600],[-2279760,61002000],[-36351000]],[[-4636800,
  72022800],[72492000]],[[134570100]]]
private def c2_hpNegT : HPoly3 := [[[0,0,0,0,0,0,0,0,-10607112500]]]
private def c3_hpC : HPoly3 := [[[0,0,0,0,-16303709187500],[-99762250000,-717690375000,
  15483720575000,-49417729375000],[794566367500,-14487600750000,-8139168750000],[-7976153500000,
  113789150000000],[-1764448500000]],[[-12181775000,1977719280000,7197342625000,-187959844375000],
  [518542650000,29927013875000,-411147106250000],[-57586655000000,361690560000000],
  [659137166250000]],[[-2988540000000,-13210551250000,-742404013562500],[158359969800000,
  -1123109281250000],[27707075000000]],[[35382311250000,-171341577500000],[-1667083056250000]],
  [[672149340500000]]]
private def c3_hpA0 : HPoly3 := [[[0,0,0,-88825700000,-343814218750],[-1541186000,2252800000,
  127167937500,77678500000],[15196631250,-57061180000,1765541500000],[-344609600000,-817920500000],
  [-165776250000]],[[-2186268000,23062325000,-227416280000,-5168518437500],[792556000,
  -1167682037500,-1383215500000],[543383900000,24976147500000],[-7968196625000]],[[-57040960000,
  -1848049700000,-21700856718750],[3697536750000,20561191125000],[-7243634500000]],[[-1182291625000,
  -14331916750000],[15121293125000]],[[-16867708750000]]]
private def c3_hpA1 : HPoly3 := [[[0,0,-3998273000,40417525000,431244875000],[603949000,8882755000,
  -111401525000,190493125000],[28318885000,79947625000,-877369875000],[66160990000,-2127429250000],
  [-817231812500]],[[968436000,-100884495000,-311431250000,5818661625000],[13736425000,
  1027475740000,1557314875000],[-99882850000,-14422076250000],[-13624927500000]],[[-12627092000,
  -722262925000,27495346000000],[-2419709850000,17106086250000],[-272395125000]],[[-1351914750000,
  36675652750000],[54926324000000]],[[-3999927312500]]]
private def c3_hpA2 : HPoly3 := [[[0,-259997625,360012500,-30394971875,-67082937500],[-39767500,
  6291044000,-3748175000,392991875000],[-7078541250,-65908587500,-94063671875],[79395156250,
  686692375000],[-1021575125000]],[[-1509956000,-6265542500,-10985175000,-1006667187500],
  [19705512500,-170618343750,1577957687500],[39566295000,3899547031250],[-2643852375000]],
  [[-13272503125,-276412892500,-5833413812500],[856313656250,10841942000000],[-3318510625000]],
  [[-494934550000,-6627157968750],[17771090000000]],[[-3377295750000]]]
private def c3_hpA3 : HPoly3 := [[[3394276,0,191421500,-1440050000,-12373022500],[0,159070000,
  -884408000,9110350000],[-2415796000,-4097815000,9424650000],[16684160000,128200500000],
  [41444062500]],[[0,6039824000,22664830000,-188286200000],[-1103276000,-53531780000,117877000000],
  [26546850000,116732860000],[678007300000]],[[5350796000,100671725000,-1013117430000],
  [-52241882000,-976941450000],[395063725000]],[[121986660000,-2029890550000],[-2874454500000]],
  [[512420702500]]]
private def c3_hpNegT : HPoly3 := [[[-3394276]]]

private lemma nullstCert_45 {hpC hpA0 hpA1 hpA2 hpA3 hpT : HPoly3} {c L : ℤ} {i : Fin 4}
    (hz : hIsZero3 (hAdd3 hpT (hAdd3 (hMul3 hpC hpK_45) (hAdd3 (hMul3 hpA0 hpD0_45)
      (hAdd3 (hMul3 hpA1 hpD1_45) (hAdd3 (hMul3 hpA2 hpD2_45)
        (hMul3 hpA3 hpD3_45)))))) = true)
    (hS : hShape3b 4 hpC = true ∧ hShape3b 4 hpA0 = true ∧ hShape3b 4 hpA1 = true ∧
      hShape3b 4 hpA2 = true ∧ hShape3b 4 hpA3 = true)
    (hL : hL1Norm3 hpA0 + hL1Norm3 hpA1 + hL1Norm3 hpA2 + hL1Norm3 hpA3 ≤ L.natAbs)
    (hLn : 0 ≤ L) (ht : ∀ k, hEval3Z 8 hpT k = -c * (k i) ^ 8)
    (k : Fin 4 → ℤ) (M : ℤ) (hM : 0 ≤ M) (hk : ∀ r, |k r| ≤ M) :
    ∃ C A0 A1 A2 A3 : ℤ,
      c * (k i) ^ 8 = C * kummerQuartic45 k + A0 * kummerDup45 k 0 + A1 * kummerDup45 k 1 +
        A2 * kummerDup45 k 2 + A3 * kummerDup45 k 3 ∧ |A0| + |A1| + |A2| + |A3| ≤ L * M ^ 4 := by
  have hev := hEval3Z_of_isZero 8 _ k hz
  rw [hEval3Z_add, hEval3Z_add, hEval3Z_add, hEval3Z_add, hEval3Z_add, ht,
    hEval3Z_mul 4 4 hpC hpK_45 k hS.1 rfl, hEval3Z_mul 4 4 hpA0 hpD0_45 k hS.2.1 rfl,
    hEval3Z_mul 4 4 hpA1 hpD1_45 k hS.2.2.1 rfl, hEval3Z_mul 4 4 hpA2 hpD2_45 k hS.2.2.2.1 rfl,
    hEval3Z_mul 4 4 hpA3 hpD3_45 k hS.2.2.2.2 rfl, hbridge_K_45 k, hbridge_D0_45 k,
    hbridge_D1_45 k, hbridge_D2_45 k, hbridge_D3_45 k] at hev
  have hB0 := hEval3Z_abs_le 4 hpA0 k M hM hk hS.2.1
  have hB1 := hEval3Z_abs_le 4 hpA1 k M hM hk hS.2.2.1
  have hB2 := hEval3Z_abs_le 4 hpA2 k M hM hk hS.2.2.2.1
  have hB3 := hEval3Z_abs_le 4 hpA3 k M hM hk hS.2.2.2.2
  have hLz : ((hL1Norm3 hpA0 + hL1Norm3 hpA1 + hL1Norm3 hpA2 + hL1Norm3 hpA3 : ℕ) : ℤ) ≤ L := by
    have : ((hL1Norm3 hpA0 + hL1Norm3 hpA1 + hL1Norm3 hpA2 + hL1Norm3 hpA3 : ℕ) : ℤ) ≤
        (L.natAbs : ℤ) := by exact_mod_cast hL
    rwa [← Int.abs_eq_natAbs, abs_of_nonneg hLn] at this
  refine ⟨hEval3Z 4 hpC k, hEval3Z 4 hpA0 k, hEval3Z 4 hpA1 k, hEval3Z 4 hpA2 k, hEval3Z 4 hpA3 k,
    by linarith only [hev], ?_⟩
  have hsum : |hEval3Z 4 hpA0 k| + |hEval3Z 4 hpA1 k| + |hEval3Z 4 hpA2 k| + |hEval3Z 4 hpA3 k| ≤
      ((hL1Norm3 hpA0 + hL1Norm3 hpA1 + hL1Norm3 hpA2 + hL1Norm3 hpA3 : ℕ) : ℤ) * M ^ 4 := by
    push_cast; linarith only [hB0, hB1, hB2, hB3]
  exact hsum.trans (mul_le_mul_of_nonneg_right hLz (pow_nonneg hM 4))

set_option maxHeartbeats 1500000 in
-- Degree-8 Nullstellensatz rfl certificate requires >200k heartbeats
private lemma hnullst_0_45 (k : Fin 4 → ℤ) (M : ℤ) (hM : 0 ≤ M) (hk : ∀ r, |k r| ≤ M) :
    ∃ C A0 A1 A2 A3 : ℤ, (339427600000 : ℤ) * (k 0) ^ 8 = C * kummerQuartic45 k +
        A0 * kummerDup45 k 0 + A1 * kummerDup45 k 1 + A2 * kummerDup45 k 2 +
        A3 * kummerDup45 k 3 ∧ |A0| + |A1| + |A2| + |A3| ≤ (118451901 : ℤ) * M ^ 4 :=
  nullstCert_45 (i := 0) (c := 339427600000) (L := 118451901) (hpC := c0_hpC)
    (hpA0 := c0_hpA0) (hpA1 := c0_hpA1) (hpA2 := c0_hpA2) (hpA3 := c0_hpA3)
    (hpT := c0_hpNegT) rfl (by decide) (by decide) (by norm_num)
    (fun _ => by simp only [c0_hpNegT, hEval3Z, hEval2Z, hEval1Z, layerEvalZ]; ring)
    k M hM hk
set_option maxHeartbeats 1500000 in
-- Degree-8 Nullstellensatz rfl certificate requires >200k heartbeats
private lemma hnullst_1_45 (k : Fin 4 → ℤ) (M : ℤ) (hM : 0 ≤ M) (hk : ∀ r, |k r| ≤ M) :
    ∃ C A0 A1 A2 A3 : ℤ, (1697138000000 : ℤ) * (k 1) ^ 8 = C * kummerQuartic45 k +
        A0 * kummerDup45 k 0 + A1 * kummerDup45 k 1 + A2 * kummerDup45 k 2 +
        A3 * kummerDup45 k 3 ∧ |A0| + |A1| + |A2| + |A3| ≤ (46447553125 : ℤ) * M ^ 4 :=
  nullstCert_45 (i := 1) (c := 1697138000000) (L := 46447553125) (hpC := c1_hpC)
    (hpA0 := c1_hpA0) (hpA1 := c1_hpA1) (hpA2 := c1_hpA2) (hpA3 := c1_hpA3)
    (hpT := c1_hpNegT) rfl (by decide) (by decide) (by norm_num)
    (fun _ => by simp only [c1_hpNegT, hEval3Z, hEval2Z, hEval1Z, layerEvalZ]; ring)
    k M hM hk
set_option maxHeartbeats 1500000 in
-- Degree-8 Nullstellensatz rfl certificate requires >200k heartbeats
private lemma hnullst_2_45 (k : Fin 4 → ℤ) (M : ℤ) (hM : 0 ≤ M) (hk : ∀ r, |k r| ≤ M) :
    ∃ C A0 A1 A2 A3 : ℤ, (10607112500 : ℤ) * (k 2) ^ 8 = C * kummerQuartic45 k +
        A0 * kummerDup45 k 0 + A1 * kummerDup45 k 1 + A2 * kummerDup45 k 2 +
        A3 * kummerDup45 k 3 ∧ |A0| + |A1| + |A2| + |A3| ≤ (26617236122 : ℤ) * M ^ 4 :=
  nullstCert_45 (i := 2) (c := 10607112500) (L := 26617236122) (hpC := c2_hpC)
    (hpA0 := c2_hpA0) (hpA1 := c2_hpA1) (hpA2 := c2_hpA2) (hpA3 := c2_hpA3)
    (hpT := c2_hpNegT) rfl (by decide) (by decide) (by norm_num)
    (fun _ => by simp only [c2_hpNegT, hEval3Z, hEval2Z, hEval1Z, layerEvalZ]; ring)
    k M hM hk
set_option maxHeartbeats 1500000 in
-- Degree-8 Nullstellensatz rfl certificate requires >200k heartbeats
private lemma hnullst_3_45 (k : Fin 4 → ℤ) (M : ℤ) (hM : 0 ≤ M) (hk : ∀ r, |k r| ≤ M) :
    ∃ C A0 A1 A2 A3 : ℤ, (3394276 : ℤ) * (k 3) ^ 8 = C * kummerQuartic45 k +
        A0 * kummerDup45 k 0 + A1 * kummerDup45 k 1 + A2 * kummerDup45 k 2 +
        A3 * kummerDup45 k 3 ∧ |A0| + |A1| + |A2| + |A3| ≤ (405384872543526 : ℤ) * M ^ 4 :=
  nullstCert_45 (i := 3) (c := 3394276) (L := 405384872543526) (hpC := c3_hpC)
    (hpA0 := c3_hpA0) (hpA1 := c3_hpA1) (hpA2 := c3_hpA2) (hpA3 := c3_hpA3)
    (hpT := c3_hpNegT) rfl (by decide) (by decide) (by norm_num)
    (fun _ => by simp only [c3_hpNegT, hEval3Z, hEval2Z, hEval1Z, layerEvalZ]; ring)
    k M hM hk

private def nullstC45 : Fin 4 → ℕ := ![339427600000, 1697138000000, 10607112500, 3394276]
private def nullstL45 : Fin 4 → ℤ := ![118451901, 46447553125, 26617236122, 405384872543526]

private lemma hnullst_all_45 (i : Fin 4) (k : Fin 4 → ℤ) (M : ℤ) (hM : 0 ≤ M)
    (hk : ∀ r, |k r| ≤ M) :
    ∃ C A0 A1 A2 A3 : ℤ, (nullstC45 i : ℤ) * (k i) ^ 8 = C * kummerQuartic45 k +
        A0 * kummerDup45 k 0 + A1 * kummerDup45 k 1 + A2 * kummerDup45 k 2 +
        A3 * kummerDup45 k 3 ∧ |A0| + |A1| + |A2| + |A3| ≤ nullstL45 i * M ^ 4 := by
  fin_cases i
  · exact hnullst_0_45 k M hM hk
  · exact hnullst_1_45 k M hM hk
  · exact hnullst_2_45 k M hM hk
  · exact hnullst_3_45 k M hM hk

private lemma vec4Div_scale45 (m : ℤ) (z : Fin 4 → ℤ) (hm : m ≠ 0) :
    vec4MaxNatAbs45 (fun i => m * z i) / vec4Gcd45 (fun i => m * z i) =
    vec4MaxNatAbs45 z / vec4Gcd45 z := by
  simp only [vec4MaxNatAbs45, vec4Gcd45, Int.natAbs_mul, Nat.mul_max_mul_left, Nat.gcd_mul_left]
  exact Nat.mul_div_mul_left _ _ (Int.natAbs_pos.mpr hm)

private lemma kummerClearDen45_eq (k : Fin 4 → ℚ) :
    let L := Nat.lcm (Nat.lcm (k 0).den (k 1).den) (Nat.lcm (k 2).den (k 3).den)
    0 < L ∧ ∀ i : Fin 4, ((kummerClearDen45 k i : ℤ) : ℚ) = (L : ℚ) * k i := by
  set L := Nat.lcm (Nat.lcm (k 0).den (k 1).den) (Nat.lcm (k 2).den (k 3).den)
  refine ⟨Nat.lcm_pos (Nat.lcm_pos (Rat.den_pos _) (Rat.den_pos _))
    (Nat.lcm_pos (Rat.den_pos _) (Rat.den_pos _)), fun i => ?_⟩
  have hdvd : (k i).den ∣ L := by
    fin_cases i
    · exact (Nat.dvd_lcm_left _ _).trans (Nat.dvd_lcm_left _ _)
    · exact (Nat.dvd_lcm_right _ _).trans (Nat.dvd_lcm_left _ _)
    · exact (Nat.dvd_lcm_left _ _).trans (Nat.dvd_lcm_right _ _)
    · exact (Nat.dvd_lcm_right _ _).trans (Nat.dvd_lcm_right _ _)
  have hmul : ((L / (k i).den : ℕ) : ℚ) * ((k i).den : ℚ) = (L : ℚ) := by
    exact_mod_cast Nat.div_mul_cancel hdvd
  simp only [kummerClearDen45, Int.cast_mul, Int.cast_natCast]
  apply mul_right_cancel₀ (Nat.cast_ne_zero.mpr (Rat.den_pos (k i)).ne')
  rw [mul_assoc, hmul, show (L : ℚ) * k i * ((k i).den : ℚ) = (L : ℚ) * (k i * ((k i).den : ℚ))
    by ring, Rat.mul_den_eq_num, mul_comm]

private lemma kummer_prim_rep45 (k : Fin 4 → ℚ) (hk : k ≠ 0) :
    ∃ (p : Fin 4 → ℤ) (α : ℚ), α ≠ 0 ∧ vec4Gcd45 p = 1 ∧ 1 ≤ vec4MaxNatAbs45 p ∧
      (∀ i : Fin 4, k i = α * (p i : ℚ)) ∧
      naiveKummerHeight45 k = Real.log ((vec4MaxNatAbs45 p : ℕ) : ℝ) := by
  obtain ⟨hL_pos, hL_eq⟩ := kummerClearDen45_eq k
  set L := Nat.lcm (Nat.lcm (k 0).den (k 1).den) (Nat.lcm (k 2).den (k 3).den)
  set z := kummerClearDen45 k
  have hz_ne : z ≠ 0 := fun hz0 => hk <| funext fun i => by
    have h1 := hL_eq i; rw [show (z i : ℚ) = 0 from by exact_mod_cast congrFun hz0 i] at h1
    exact (mul_eq_zero.mp h1.symm).resolve_left (Nat.cast_ne_zero.mpr hL_pos.ne')
  set g := vec4Gcd45 z
  have hg_pos : 0 < g := Nat.pos_of_ne_zero fun hg0 => hz_ne <| funext fun i => by
    simp only [g, vec4Gcd45, Nat.gcd_eq_zero_iff] at hg0
    fin_cases i <;> exact Int.natAbs_eq_zero.mp (by tauto)
  have hg_dvd : ∀ i : Fin 4, (g : ℤ) ∣ z i := fun i => Int.ofNat_dvd_left.mpr <| by
    fin_cases i
    · exact (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _)
    · exact (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_right _ _)
    · exact (Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_left _ _)
    · exact (Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_right _ _)
  set p : Fin 4 → ℤ := fun i => z i / (g : ℤ)
  have hzp : ∀ i : Fin 4, (g : ℤ) * p i = z i := fun i => Int.mul_ediv_cancel' (hg_dvd i)
  have hpgcd : vec4Gcd45 p = 1 := Nat.mul_left_cancel hg_pos <| by
    have hmul : vec4Gcd45 (fun i => (g : ℤ) * p i) = (g : ℤ).natAbs * vec4Gcd45 p := by
      simp only [vec4Gcd45, Int.natAbs_mul, Nat.gcd_mul_left]
    rw [funext hzp, Int.natAbs_natCast] at hmul; linarith
  have hpmax_pos : 1 ≤ vec4MaxNatAbs45 p := by
    by_contra hlt; have h0 : vec4MaxNatAbs45 p = 0 := by omega
    have hgcd0 : vec4Gcd45 p = 0 := by simp [vec4Gcd45, vec4MaxNatAbs45] at h0 ⊢; simp [h0]
    omega
  have hht : naiveKummerHeight45 k = Real.log ((vec4MaxNatAbs45 p : ℕ) : ℝ) := by
    dsimp only [naiveKummerHeight45]
    change Real.log ((vec4MaxNatAbs45 z / vec4Gcd45 z : ℕ) : ℝ) = _
    rw [← funext hzp, vec4Div_scale45 (g : ℤ) p (Int.ofNat_ne_zero.mpr hg_pos.ne'), hpgcd,
      Nat.div_one]
  refine ⟨p, (g : ℚ) / (L : ℚ), div_ne_zero (Nat.cast_ne_zero.mpr hg_pos.ne')
    (Nat.cast_ne_zero.mpr hL_pos.ne'), hpgcd, hpmax_pos, fun i => ?_, hht⟩
  have h1 := hL_eq i; have h2 : (z i : ℚ) = (g : ℚ) * (p i : ℚ) := by exact_mod_cast (hzp i).symm
  change (z i : ℚ) = (L : ℚ) * k i at h1; rw [h2] at h1
  field_simp [Nat.cast_ne_zero.mpr hL_pos.ne']; linarith only [h1]

private lemma vec4_coord_le45 (z : Fin 4 → ℤ) (i : Fin 4) : |z i| ≤ (vec4MaxNatAbs45 z : ℤ) := by
  rw [Int.abs_eq_natAbs]; exact_mod_cast (by fin_cases i <;> simp [vec4MaxNatAbs45] :
    (z i).natAbs ≤ vec4MaxNatAbs45 z)

private lemma vec4_ex_max45 (z : Fin 4 → ℤ) : ∃ i : Fin 4, |z i| = (vec4MaxNatAbs45 z : ℤ) := by
  have hcas : vec4MaxNatAbs45 z = (z 0).natAbs ∨ vec4MaxNatAbs45 z = (z 1).natAbs ∨
      vec4MaxNatAbs45 z = (z 2).natAbs ∨ vec4MaxNatAbs45 z = (z 3).natAbs := by
    simp only [vec4MaxNatAbs45]; omega
  rcases hcas with h | h | h | h
  · exact ⟨0, by rw [Int.abs_eq_natAbs, h]⟩
  · exact ⟨1, by rw [Int.abs_eq_natAbs, h]⟩
  · exact ⟨2, by rw [Int.abs_eq_natAbs, h]⟩
  · exact ⟨3, by rw [Int.abs_eq_natAbs, h]⟩

private lemma vec4_prime_not_dvd_all45 (z : Fin 4 → ℤ) {q : ℕ} (hq : q.Prime)
    (hgcd : vec4Gcd45 z = 1) : ∃ i : Fin 4, ¬ ((q : ℤ) ∣ z i) := by
  by_contra hall; push Not at hall
  have hd : ∀ i, q ∣ (z i).natAbs := fun i => Int.ofNat_dvd_left.mp (hall i)
  exact hq.not_dvd_one (hgcd ▸ Nat.dvd_gcd (Nat.dvd_gcd (hd 0) (hd 1)) (Nat.dvd_gcd (hd 2) (hd 3)))

private lemma prime_dvd_of_mul_dvd45 {μ : ℚ} {q : ℕ} (hq : q.Prime) (hqd : q ∣ μ.den)
    {x : ℤ} (hx : q ∣ (μ.num * x).natAbs) : (q : ℤ) ∣ x := by
  have hqn : ¬ q ∣ μ.num.natAbs := fun hn => hq.not_dvd_one <| by
    simpa [Nat.Coprime.gcd_eq_one (Rat.reduced μ)] using Nat.dvd_gcd hn hqd
  exact Int.ofNat_dvd_left.mpr ((hq.dvd_mul.mp (Int.natAbs_mul _ _ ▸ hx)).resolve_left hqn)

private lemma kummerBiquad45_homog (i j : Fin 4) (a b : ℚ) (k l : Fin 4 → ℚ) :
    kummerBiquad45 i j (fun r => a * k r) (fun r => b * l r) =
    a ^ 2 * b ^ 2 * kummerBiquad45 i j k l := by
  simp only [kummerBiquad45_eq_biq]; exact biqListEval_homog a b k l _

private lemma kummerBiquad45_cast (i j : Fin 4) (k l : Fin 4 → ℤ) :
    kummerBiquad45 i j (fun r => (k r : ℚ)) (fun r => (l r : ℚ)) =
    ((kummerBiquad45 i j k l : ℤ) : ℚ) := by
  simp only [kummerBiquad45_eq_biq]; exact biqListEval_cast k l _

private lemma kummerBiquad45_abs_le (i j : Fin 4) (k l : Fin 4 → ℤ) (Mk Ml : ℤ)
    (hMkn : 0 ≤ Mk) (hMln : 0 ≤ Ml) (hMk : ∀ r, |k r| ≤ Mk) (hMl : ∀ r, |l r| ≤ Ml) :
    |kummerBiquad45 i j k l| ≤ 5042876 * (Mk ^ 2 * Ml ^ 2) := by
  rw [kummerBiquad45_eq_biq]
  exact (biqListEval_abs_le k l Mk Ml hMkn hMln hMk hMl (biqTable i j)).trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast biqTable_l1_le i j) (by positivity))

private lemma dup_prim_int45 (k w : Fin 4 → ℚ) (hk : k ≠ 0) (hw : w ≠ 0)
    (hdup_ex : ∃ lam : ℚ, lam ≠ 0 ∧ kummerDup45 k = fun i => lam * w i) :
    ∃ (kp wp : Fin 4 → ℤ) (g : ℤ), g ≠ 0 ∧ vec4Gcd45 kp = 1 ∧ vec4Gcd45 wp = 1 ∧
      1 ≤ vec4MaxNatAbs45 kp ∧ 1 ≤ vec4MaxNatAbs45 wp ∧
      (∀ i : Fin 4, kummerDup45 kp i = g * wp i) ∧
      (kummerQuartic45 k = 0 → kummerQuartic45 kp = 0) ∧
      naiveKummerHeight45 k = Real.log ((vec4MaxNatAbs45 kp : ℕ) : ℝ) ∧
      naiveKummerHeight45 w = Real.log ((vec4MaxNatAbs45 wp : ℕ) : ℝ) := by
  rcases hdup_ex with ⟨lam, hlam, hdup⟩
  obtain ⟨kp, αk, hαk, hkgcd, hkmax_pos, hkeq, hkht⟩ := kummer_prim_rep45 k hk
  obtain ⟨wp, αw, hαw, hwgcd, hwmax_pos, hweq, hwht⟩ := kummer_prim_rep45 w hw
  set μ := lam * αw / αk ^ 4
  have hμ_ne : μ ≠ 0 := div_ne_zero (mul_ne_zero hlam hαw) (pow_ne_zero 4 hαk)
  have hdup_int : ∀ i : Fin 4, (μ.den : ℤ) * kummerDup45 kp i = μ.num * wp i := fun i =>
    Int.cast_injective (α := ℚ) <| by
      push_cast; have h1 := congrFun hdup i; simp only [kummerDup45] at h1 ⊢
      rw [show k = fun r => αk * (kp r : ℚ) from funext hkeq, kummerBiquad45_homog, hweq i] at h1
      rw [← kummerBiquad45_cast i 3 kp kp]
      have hα4 : αk ^ 4 ≠ 0 := pow_ne_zero 4 hαk
      have hq : kummerBiquad45 i 3 (fun r => (kp r : ℚ)) (fun r => (kp r : ℚ)) = μ * (wp i : ℚ) :=
        by simp only [μ]; field_simp [hα4]; linarith only [h1]
      rw [hq, show (μ.den : ℚ) * (μ * (wp i : ℚ)) = (μ * (μ.den : ℚ)) * (wp i : ℚ) by ring,
        Rat.mul_den_eq_num]
  have hμ_den1 : μ.den = 1 := by
    by_contra hne1; obtain ⟨q, hq, hqd⟩ := Nat.exists_prime_and_dvd hne1
    obtain ⟨i₀, hi₀⟩ := vec4_prime_not_dvd_all45 wp hq hwgcd
    exact hi₀ (prime_dvd_of_mul_dvd45 hq hqd (by
      rw [← hdup_int i₀, Int.natAbs_mul, Int.natAbs_natCast]; exact dvd_mul_of_dvd_left hqd _))
  refine ⟨kp, wp, μ.num, Rat.num_ne_zero.mpr hμ_ne, hkgcd, hwgcd, hkmax_pos, hwmax_pos,
    fun i => by have := hdup_int i; rw [hμ_den1] at this; simpa using this, fun hK0 => ?_,
    hkht, hwht⟩
  have hKh : kummerQuartic45 (fun r => αk * (kp r : ℚ)) =
      αk ^ 4 * kummerQuartic45 (fun r => (kp r : ℚ)) := by simp only [kummerQuartic45]; ring
  have hKc : kummerQuartic45 (fun r => (kp r : ℚ)) = ((kummerQuartic45 kp : ℤ) : ℚ) := by
    simp only [kummerQuartic45]; push_cast; rfl
  rw [show k = fun r => αk * (kp r : ℚ) from funext hkeq, hKh, hKc] at hK0
  exact Int.cast_injective (α := ℚ)
    (by simpa using (mul_eq_zero.mp hK0).resolve_left (pow_ne_zero 4 hαk))

/-- Scale invariance, parallelogram, duplication,
  and coordinate bounds for `naiveKummerHeight45`. -/
theorem kummer_height_bounds_and_nullstellensatz :
    (∀ (c : ℚ) (k : Fin 4 → ℚ), c ≠ 0 →
      naiveKummerHeight45 (fun i => c * k i) = naiveKummerHeight45 k) ∧
    (∀ (k l u v : Fin 4 → ℚ), k ≠ 0 → l ≠ 0 → u ≠ 0 → v ≠ 0 →
      (∃ lam : ℚ, lam ≠ 0 ∧
        ∀ i j : Fin 4,
          kummerBiquad45 i j k l =
            lam * (if i = j then u i * v i else u i * v j + u j * v i)) →
      naiveKummerHeight45 u + naiveKummerHeight45 v ≤
        2 * naiveKummerHeight45 k + 2 * naiveKummerHeight45 l + 24 * Real.log 2) ∧
    (∀ (k w : Fin 4 → ℚ), k ≠ 0 → w ≠ 0 →
      (∃ lam : ℚ, lam ≠ 0 ∧ kummerDup45 k = fun i => lam * w i) →
      naiveKummerHeight45 w ≤ 4 * naiveKummerHeight45 k + 23 * Real.log 2) ∧
    (∀ (k w : Fin 4 → ℚ), k ≠ 0 → w ≠ 0 →
      kummerQuartic45 k = 0 →
      (∃ lam : ℚ, lam ≠ 0 ∧ kummerDup45 k = fun i => lam * w i) →
      4 * naiveKummerHeight45 k - naiveKummerHeight45 w ≤ 68 * Real.log 2) :=
by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro c k hc; set k' : Fin 4 → ℚ := fun i => c * k i
    obtain ⟨hL_pos, hL_eq⟩ := kummerClearDen45_eq k
    obtain ⟨hL'_pos, hL'_eq⟩ := kummerClearDen45_eq k'
    set L := Nat.lcm (Nat.lcm (k 0).den (k 1).den) (Nat.lcm (k 2).den (k 3).den)
    set L' := Nat.lcm (Nat.lcm (k' 0).den (k' 1).den) (Nat.lcm (k' 2).den (k' 3).den)
    have hprop_z : ∀ i, ((L * c.den : ℕ) : ℤ) * kummerClearDen45 k' i =
        ((L' : ℤ) * c.num) * kummerClearDen45 k i := fun i => Int.cast_injective (α := ℚ) <| by
      push_cast; rw [hL'_eq i, hL_eq i]; simp only [k']
      rw [show (L : ℚ) * (c.den : ℚ) * ((L' : ℚ) * (c * k i)) =
          (L : ℚ) * (L' : ℚ) * (c * (c.den : ℚ)) * k i by ring, Rat.mul_den_eq_num]; ring
    have hm1 : ((L * c.den : ℕ) : ℤ) ≠ 0 :=
      Int.ofNat_ne_zero.mpr (Nat.mul_ne_zero hL_pos.ne' (Rat.den_pos c).ne')
    have hm2 : (L' : ℤ) * c.num ≠ 0 :=
      mul_ne_zero (Int.ofNat_ne_zero.mpr hL'_pos.ne') (Rat.num_ne_zero.mpr hc)
    simp only [naiveKummerHeight45]
    rw [← vec4Div_scale45 _ _ hm1, funext hprop_z, vec4Div_scale45 _ _ hm2]
  · intro k l u v hk hl hu hv ⟨lam, hlam, hbi⟩
    obtain ⟨kp, αk, hαk, _, hkmax_pos, hkeq, hkht⟩ := kummer_prim_rep45 k hk
    obtain ⟨lp, αl, hαl, _, hlmax_pos, hleq, hlht⟩ := kummer_prim_rep45 l hl
    obtain ⟨up, αu, hαu, hugcd, humax_pos, hueq, huht⟩ := kummer_prim_rep45 u hu
    obtain ⟨vp, αv, hαv, hvgcd, hvmax_pos, hveq, hvht⟩ := kummer_prim_rep45 v hv
    set μ := lam * αu * αv / (αk ^ 2 * αl ^ 2)
    have hμ_ne : μ ≠ 0 := div_ne_zero (mul_ne_zero (mul_ne_zero hlam hαu) hαv)
      (mul_ne_zero (pow_ne_zero 2 hαk) (pow_ne_zero 2 hαl))
    let symZ : Fin 4 → Fin 4 → ℤ := fun i j =>
      if i = j then up i * vp i else up i * vp j + up j * vp i
    have hbi_int : ∀ i j : Fin 4, (μ.den : ℤ) * kummerBiquad45 i j kp lp = μ.num * symZ i j :=
      fun i j => Int.cast_injective (α := ℚ) <| by
        push_cast; rw [← kummerBiquad45_cast i j kp lp]
        have h1 := hbi i j
        rw [show k = fun r => αk * (kp r : ℚ) from funext hkeq,
          show l = fun r => αl * (lp r : ℚ) from funext hleq, kummerBiquad45_homog] at h1
        have hsym : (if i = j then u i * v i else u i * v j + u j * v i) =
            αu * αv * (symZ i j : ℚ) := by
          by_cases hij : i = j <;> simp [hij, symZ, hueq, hveq] <;> ring
        rw [hsym] at h1
        have hden_ne := mul_ne_zero (pow_ne_zero 2 hαk) (pow_ne_zero 2 hαl)
        have hq : kummerBiquad45 i j (fun r => (kp r : ℚ)) (fun r => (lp r : ℚ)) =
            μ * (symZ i j : ℚ) := by simp only [μ]; field_simp [hden_ne]; linarith only [h1]
        rw [hq, show (μ.den : ℚ) * (μ * (symZ i j : ℚ)) = (μ * (μ.den : ℚ)) * (symZ i j : ℚ) by
          ring, Rat.mul_den_eq_num]
    have hμ_den1 : μ.den = 1 := by
      by_contra hne1; obtain ⟨q, hq, hqd⟩ := Nat.exists_prime_and_dvd hne1
      have hq_sym : ∀ i j : Fin 4, (q : ℤ) ∣ symZ i j := fun i j =>
        prime_dvd_of_mul_dvd45 hq hqd (by
          rw [← hbi_int i j, Int.natAbs_mul, Int.natAbs_natCast]; exact dvd_mul_of_dvd_left hqd _)
      obtain ⟨i₀, hi₀⟩ := vec4_prime_not_dvd_all45 up hq hugcd
      obtain ⟨j₀, hj₀⟩ := vec4_prime_not_dvd_all45 vp hq hvgcd
      have hqvi0 : (q : ℤ) ∣ vp i₀ := Int.ofNat_dvd_left.mpr <|
        (hq.dvd_mul.mp (Int.natAbs_mul _ _ ▸ Int.ofNat_dvd_left.mp (by
          simpa [symZ] using hq_sym i₀ i₀))).resolve_left fun h => hi₀ (Int.ofNat_dvd_left.mpr h)
      by_cases hij : i₀ = j₀
      · exact hj₀ (hij ▸ hqvi0)
      · have hoff : (q : ℤ) ∣ up i₀ * vp j₀ + up j₀ * vp i₀ := by
          simpa [symZ, hij] using hq_sym i₀ j₀
        have hq_p := dvd_sub hoff (dvd_mul_of_dvd_right hqvi0 (up j₀))
        simp only [add_sub_cancel_right] at hq_p
        rcases hq.dvd_mul.mp (Int.natAbs_mul _ _ ▸ Int.ofNat_dvd_left.mp hq_p) with h1 | h2
        · exact hi₀ (Int.ofNat_dvd_left.mpr h1)
        · exact hj₀ (Int.ofNat_dvd_left.mpr h2)
    have hμ_abs : 1 ≤ |μ.num| := by
      rw [Int.abs_eq_natAbs]; exact_mod_cast Int.natAbs_pos.mpr (Rat.num_ne_zero.mpr hμ_ne)
    set Mu : ℤ := (vec4MaxNatAbs45 up : ℤ); set Mv : ℤ := (vec4MaxNatAbs45 vp : ℤ)
    set Mk : ℤ := (vec4MaxNatAbs45 kp : ℤ); set Ml : ℤ := (vec4MaxNatAbs45 lp : ℤ)
    obtain ⟨i₀, hi₀⟩ := vec4_ex_max45 up; obtain ⟨j₀, hj₀⟩ := vec4_ex_max45 vp
    have harch : ∃ i j : Fin 4, Mu * Mv ≤ 2 * |symZ i j| := by
      by_cases hij : i₀ = j₀
      · refine ⟨i₀, i₀, ?_⟩; simp only [symZ, ↓reduceIte, abs_mul]; rw [hi₀, hij, hj₀]
        linarith only [show (0 : ℤ) ≤ Mu * Mv by positivity]
      · by_cases hsmall : 2 * |up j₀ * vp i₀| ≤ Mu * Mv
        · refine ⟨i₀, j₀, ?_⟩; simp only [symZ, hij, ↓reduceIte]
          have htri := abs_sub_abs_le_abs_sub (up i₀ * vp j₀) (-(up j₀ * vp i₀))
          simp only [sub_neg_eq_add, abs_neg] at htri
          have hprod : |up i₀ * vp j₀| = Mu * Mv := by rw [abs_mul, hi₀, hj₀]
          linarith only [htri, hprod, hsmall]
        · push Not at hsmall
          by_cases hc1 : Mu * Mv ≤ 2 * (|up j₀| * Mv)
          · exact ⟨j₀, j₀, by simpa [symZ, abs_mul, hj₀] using hc1⟩
          · push Not at hc1; refine ⟨i₀, i₀, ?_⟩; simp only [symZ, ↓reduceIte, abs_mul, hi₀]
            by_contra hc2; push Not at hc2
            have h3 := mul_lt_mul'' hc1 hc2 (by positivity) (by positivity)
            have h4 : 2 * (|up j₀| * Mv) * (2 * (Mu * |vp i₀|)) =
                2 * (2 * |up j₀ * vp i₀|) * (Mu * Mv) := by rw [abs_mul]; ring
            have hpos : 0 < Mu * Mv :=
              mul_pos (Nat.cast_pos.mpr humax_pos) (Nat.cast_pos.mpr hvmax_pos)
            nlinarith only [h3, h4, hsmall, hpos]
    obtain ⟨ib, jb, hib⟩ := harch
    have hbi_lo : Mu * Mv ≤ 2 * |kummerBiquad45 ib jb kp lp| := by
      have hbi_eq : kummerBiquad45 ib jb kp lp = μ.num * symZ ib jb := by
        simpa [hμ_den1] using hbi_int ib jb
      rw [hbi_eq, abs_mul]
      linarith only [hib, le_mul_of_one_le_left (abs_nonneg (symZ ib jb)) hμ_abs]
    have hbi_hi := kummerBiquad45_abs_le ib jb kp lp Mk Ml (by positivity) (by positivity)
      (vec4_coord_le45 kp) (vec4_coord_le45 lp)
    have hmain_int : Mu * Mv ≤ (2 : ℤ) ^ 24 * Mk ^ 2 * Ml ^ 2 := by
      have hnn : 0 ≤ Mk ^ 2 * Ml ^ 2 := by positivity
      nlinarith only [hbi_lo, hbi_hi, hnn]
    have hmain_real : ((vec4MaxNatAbs45 up : ℝ) * (vec4MaxNatAbs45 vp : ℝ)) ≤
        (2 : ℝ) ^ 24 * (vec4MaxNatAbs45 kp : ℝ) ^ 2 * (vec4MaxNatAbs45 lp : ℝ) ^ 2 := by
      dsimp only [Mu, Mv, Mk, Ml] at hmain_int; exact_mod_cast hmain_int
    have hu_pos : (0 : ℝ) < vec4MaxNatAbs45 up := by exact_mod_cast humax_pos
    have hv_pos : (0 : ℝ) < vec4MaxNatAbs45 vp := by exact_mod_cast hvmax_pos
    have hk_pos : (0 : ℝ) < vec4MaxNatAbs45 kp := by exact_mod_cast hkmax_pos
    have hl_pos : (0 : ℝ) < vec4MaxNatAbs45 lp := by exact_mod_cast hlmax_pos
    have hlog := Real.log_le_log (mul_pos hu_pos hv_pos) hmain_real
    rw [Real.log_mul hu_pos.ne' hv_pos.ne',
      Real.log_mul (mul_ne_zero (pow_ne_zero 24 (by norm_num)) (pow_ne_zero 2 hk_pos.ne'))
        (pow_ne_zero 2 hl_pos.ne'),
      Real.log_mul (pow_ne_zero 24 (by norm_num)) (pow_ne_zero 2 hk_pos.ne'),
      Real.log_pow, Real.log_pow, Real.log_pow, ← huht, ← hvht, ← hkht, ← hlht] at hlog
    push_cast at hlog; linarith only [hlog]
  · intro k w hk hw hdup
    obtain ⟨kp, wp, g, hg_ne, _, _, hkmax_pos, hwmax_pos, hgw, _, hkht, hwht⟩ :=
      dup_prim_int45 k w hk hw hdup
    set Mk : ℤ := (vec4MaxNatAbs45 kp : ℤ); set Mw : ℤ := (vec4MaxNatAbs45 wp : ℤ)
    obtain ⟨iw, hiw⟩ := vec4_ex_max45 wp
    have hg_abs : 1 ≤ |g| := by rw [Int.abs_eq_natAbs]; exact_mod_cast Int.natAbs_pos.mpr hg_ne
    have hlo : Mw ≤ |kummerDup45 kp iw| := by
      rw [hgw iw, abs_mul, hiw]; exact le_mul_of_one_le_left (by positivity) hg_abs
    have hhi := kummerBiquad45_abs_le iw 3 kp kp Mk Mk (by positivity) (by positivity)
      (vec4_coord_le45 kp) (vec4_coord_le45 kp)
    have hmain_int : Mw ≤ (2 : ℤ) ^ 23 * Mk ^ 4 := by
      have hnn : 0 ≤ Mk ^ 4 := by positivity
      dsimp only [kummerDup45] at hlo
      rw [show Mk ^ 2 * Mk ^ 2 = Mk ^ 4 by ring] at hhi; nlinarith only [hlo, hhi, hnn]
    have hw_pos : (0 : ℝ) < vec4MaxNatAbs45 wp := by exact_mod_cast hwmax_pos
    have hk_pos : (0 : ℝ) < vec4MaxNatAbs45 kp := by exact_mod_cast hkmax_pos
    have hlog := Real.log_le_log hw_pos (by
      dsimp only [Mw, Mk] at hmain_int
      exact_mod_cast hmain_int : (vec4MaxNatAbs45 wp : ℝ) ≤
        (2 : ℝ) ^ 23 * (vec4MaxNatAbs45 kp : ℝ) ^ 4)
    rw [Real.log_mul (pow_ne_zero 23 (by norm_num)) (pow_ne_zero 4 hk_pos.ne'),
      Real.log_pow, Real.log_pow, ← hwht, ← hkht] at hlog
    push_cast at hlog; linarith only [hlog]
  · intro k w hk hw hK0 hdup
    obtain ⟨kp, wp, g, hg_ne, hkgcd, _, hkmax_pos, hwmax_pos, hgw, hK_imp, hkht, hwht⟩ :=
      dup_prim_int45 k w hk hw hdup
    have hKp0 : kummerQuartic45 kp = 0 := hK_imp hK0
    set N1 : ℕ := 1697138000000
    set Mk : ℤ := (vec4MaxNatAbs45 kp : ℤ); set Mw : ℤ := (vec4MaxNatAbs45 wp : ℤ)
    have hMk_nn : 0 ≤ Mk := by positivity
    have hg_dvd_coord : ∀ i : Fin 4, g.natAbs ∣ N1 * (kp i).natAbs ^ 8 := fun i => by
      obtain ⟨_, A0, A1, A2, A3, hid, _⟩ := hnullst_all_45 i kp Mk hMk_nn (vec4_coord_le45 kp)
      rw [hKp0, mul_zero, zero_add] at hid
      have hgd : g ∣ (nullstC45 i : ℤ) * (kp i) ^ 8 :=
        ⟨A0 * wp 0 + A1 * wp 1 + A2 * wp 2 + A3 * wp 3,
          by rw [hid, hgw 0, hgw 1, hgw 2, hgw 3]; ring⟩
      have hgnat : g.natAbs ∣ nullstC45 i * (kp i).natAbs ^ 8 := by
        simpa [Int.natAbs_mul, Int.natAbs_pow] using Int.natAbs_dvd_natAbs.mpr hgd
      exact hgnat.trans (Nat.mul_dvd_mul_right (by fin_cases i <;> decide) _)
    have hgcd_pow8 : vec4Gcd45 (fun i => (kp i) ^ 8) = 1 := by
      by_contra hne1; obtain ⟨q, hq, hqd⟩ := Nat.exists_prime_and_dvd hne1
      have hq_i : ∀ i : Fin 4, q ∣ (kp i).natAbs := fun i => by
        have hq8 : q ∣ ((kp i) ^ 8).natAbs := by
          fin_cases i
          · exact hqd.trans ((Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _))
          · exact hqd.trans ((Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_right _ _))
          · exact hqd.trans ((Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_left _ _))
          · exact hqd.trans ((Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_right _ _))
        exact hq.dvd_of_dvd_pow (Int.natAbs_pow (kp i) 8 ▸ hq8)
      exact hq.not_dvd_one (hkgcd ▸ Nat.dvd_gcd (Nat.dvd_gcd (hq_i 0) (hq_i 1))
        (Nat.dvd_gcd (hq_i 2) (hq_i 3)))
    have hg_le_N1 : |g| ≤ (N1 : ℤ) := by
      have hdvd_gcd := Nat.dvd_gcd (Nat.dvd_gcd (hg_dvd_coord 0) (hg_dvd_coord 1))
        (Nat.dvd_gcd (hg_dvd_coord 2) (hg_dvd_coord 3))
      have heq_gcd : Nat.gcd (Nat.gcd (N1 * (kp 0).natAbs ^ 8) (N1 * (kp 1).natAbs ^ 8))
          (Nat.gcd (N1 * (kp 2).natAbs ^ 8) (N1 * (kp 3).natAbs ^ 8)) = N1 := by
        simp only [Nat.gcd_mul_left]
        rw [show Nat.gcd (Nat.gcd ((kp 0).natAbs ^ 8) ((kp 1).natAbs ^ 8))
          (Nat.gcd ((kp 2).natAbs ^ 8) ((kp 3).natAbs ^ 8)) = 1 by
            simpa [vec4Gcd45, Int.natAbs_pow] using hgcd_pow8, mul_one]
      rw [heq_gcd] at hdvd_gcd; rw [Int.abs_eq_natAbs]
      exact_mod_cast Nat.le_of_dvd (by norm_num) hdvd_gcd
    have hdup_le : ∀ j : Fin 4, |kummerDup45 kp j| ≤ (N1 : ℤ) * Mw := fun j => by
      rw [hgw j, abs_mul]; exact mul_le_mul hg_le_N1 (vec4_coord_le45 wp j) (abs_nonneg _)
        (by positivity)
    obtain ⟨ik, hik⟩ := vec4_ex_max45 kp
    obtain ⟨_, A0, A1, A2, A3, hid, hAsum⟩ := hnullst_all_45 ik kp Mk hMk_nn (vec4_coord_le45 kp)
    rw [hKp0, mul_zero, zero_add] at hid
    have hNi_pos : (0 : ℤ) < (nullstC45 ik : ℤ) := by fin_cases ik <;> norm_num [nullstC45]
    have hconst : nullstL45 ik * (N1 : ℤ) ≤ (nullstC45 ik : ℤ) * (2 : ℤ) ^ 68 := by
      fin_cases ik <;> norm_num [nullstL45, nullstC45]
    have hmul_le : ∀ (A : ℤ) (j : Fin 4), |A * kummerDup45 kp j| ≤ |A| * ((N1 : ℤ) * Mw) :=
      fun A j => by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hdup_le j) (abs_nonneg _)
    have hlhs : (nullstC45 ik : ℤ) * Mk ^ 8 = |(nullstC45 ik : ℤ) * (kp ik) ^ 8| := by
      rw [abs_mul, abs_pow, hik, abs_of_pos hNi_pos]
    have hsum_le1 : (nullstC45 ik : ℤ) * Mk ^ 8 ≤ (|A0| + |A1| + |A2| + |A3|) * ((N1 : ℤ) * Mw) :=
      by rw [hlhs, hid]
         have ht1 := abs_add_le
           (A0 * kummerDup45 kp 0 + A1 * kummerDup45 kp 1 + A2 * kummerDup45 kp 2)
           (A3 * kummerDup45 kp 3)
         have ht2 := abs_add_le (A0 * kummerDup45 kp 0 + A1 * kummerDup45 kp 1)
           (A2 * kummerDup45 kp 2)
         have ht3 := abs_add_le (A0 * kummerDup45 kp 0) (A1 * kummerDup45 kp 1)
         linarith only [ht1, ht2, ht3, hmul_le A0 0, hmul_le A1 1, hmul_le A2 2, hmul_le A3 3]
    have hsum_le2 : (nullstC45 ik : ℤ) * Mk ^ 8 ≤ nullstL45 ik * (N1 : ℤ) * (Mk ^ 4 * Mw) := by
      have hmul := mul_le_mul_of_nonneg_right hAsum (show (0 : ℤ) ≤ (N1 : ℤ) * Mw by positivity)
      linarith only [hsum_le1, hmul]
    have hMk4_pos : 0 < Mk ^ 4 := pow_pos (Nat.cast_pos.mpr hkmax_pos) 4
    have hstep1 := hsum_le2.trans (mul_le_mul_of_nonneg_right hconst (by positivity))
    have hmain_int : Mk ^ 4 ≤ (2 : ℤ) ^ 68 * Mw := le_of_mul_le_mul_left (by
      linarith only [hstep1] : ((nullstC45 ik : ℤ) * Mk ^ 4) * Mk ^ 4 ≤
        ((nullstC45 ik : ℤ) * Mk ^ 4) * ((2 : ℤ) ^ 68 * Mw)) (mul_pos hNi_pos hMk4_pos)
    have hk_pos : (0 : ℝ) < vec4MaxNatAbs45 kp := by exact_mod_cast hkmax_pos
    have hw_pos : (0 : ℝ) < vec4MaxNatAbs45 wp := by exact_mod_cast hwmax_pos
    have hmain_real : (vec4MaxNatAbs45 kp : ℝ) ^ 4 ≤ (2 : ℝ) ^ 68 * (vec4MaxNatAbs45 wp : ℝ) := by
      dsimp only [Mk, Mw] at hmain_int; exact_mod_cast hmain_int
    have hlog := Real.log_le_log (pow_pos hk_pos 4) hmain_real
    rw [Real.log_pow, Real.log_mul (pow_ne_zero 68 (by norm_num)) hw_pos.ne', Real.log_pow,
      ← hkht, ← hwht] at hlog
    push_cast at hlog; linarith only [hlog]

end SingmastersConjecture
