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

@[expose] public section

namespace SingmastersConjecture

abbrev C21P1 := List ℤ
abbrev C21P2 := List C21P1
abbrev C21P3 := List C21P2
abbrev C21P4 := List C21P3

def c21Cons {α : Type} (iz : α → Bool) (x : α) (xs : List α) : List α :=
  match xs with
  | [] => if iz x then [] else [x]
  | _ => x :: xs

def c21AddL {α : Type} (iz : α → Bool) (add : α → α → α) : List α → List α → List α
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => c21Cons iz (add x y) (c21AddL iz add xs ys)

def c21NegL {α : Type} (iz : α → Bool) (neg : α → α) : List α → List α
  | [] => []
  | x :: xs => c21Cons iz (neg x) (c21NegL iz neg xs)

def c21ScaleL {α : Type} (iz : α → Bool) (mul : α → α → α) (c : α) : List α → List α
  | [] => []
  | x :: xs => c21Cons iz (mul c x) (c21ScaleL iz mul c xs)

def c21MulL {α : Type} (zero : α) (iz : α → Bool) (add : α → α → α) (mul : α → α → α) :
    List α → List α → List α
  | [], _ => []
  | x :: xs, ys =>
    match ys with
    | [] => []
    | _ =>
      let tail := c21Cons iz zero (c21MulL zero iz add mul xs ys)
      if iz x then tail else c21AddL iz add (c21ScaleL iz mul x ys) tail

def c21IsEmpty {α : Type} : List α → Bool
  | [] => true
  | _ :: _ => false

def c21EvalL {α : Type} (ev : α → ℚ) (t : ℚ) : List α → ℚ
  | [] => 0
  | x :: xs => ev x + t * c21EvalL ev t xs

def c21Iz0 (k : ℤ) : Bool := k == 0
def c21Add1 : C21P1 → C21P1 → C21P1 := c21AddL c21Iz0 (· + ·)
def c21Neg1 : C21P1 → C21P1 := c21NegL c21Iz0 (- ·)
def c21Mul1 : C21P1 → C21P1 → C21P1 := c21MulL 0 c21Iz0 (· + ·) (· * ·)

def c21Add2 : C21P2 → C21P2 → C21P2 := c21AddL c21IsEmpty c21Add1
def c21Neg2 : C21P2 → C21P2 := c21NegL c21IsEmpty c21Neg1
def c21Mul2 : C21P2 → C21P2 → C21P2 := c21MulL [] c21IsEmpty c21Add1 c21Mul1

def c21Add3 : C21P3 → C21P3 → C21P3 := c21AddL c21IsEmpty c21Add2
def c21Neg3 : C21P3 → C21P3 := c21NegL c21IsEmpty c21Neg2
def c21Mul3 : C21P3 → C21P3 → C21P3 := c21MulL [] c21IsEmpty c21Add2 c21Mul2

def c21Add4 : C21P4 → C21P4 → C21P4 := c21AddL c21IsEmpty c21Add3
def c21Neg4 : C21P4 → C21P4 := c21NegL c21IsEmpty c21Neg3
def c21Sub4 (p q : C21P4) : C21P4 := c21Add4 p (c21Neg4 q)
def c21Mul4 : C21P4 → C21P4 → C21P4 := c21MulL [] c21IsEmpty c21Add3 c21Mul3

def c21Eval1 (s₂ : ℚ) : C21P1 → ℚ := c21EvalL (fun k : ℤ => (k : ℚ)) s₂
def c21Eval2 (s₁ s₂ : ℚ) : C21P2 → ℚ := c21EvalL (c21Eval1 s₂) s₁
def c21Eval3 (v s₁ s₂ : ℚ) : C21P3 → ℚ := c21EvalL (c21Eval2 s₁ s₂) v
def c21Eval4 (q v s₁ s₂ : ℚ) : C21P4 → ℚ := c21EvalL (c21Eval3 v s₁ s₂) q

def c21C (k : ℤ) : C21P4 := if k == 0 then [] else [[[[k]]]]
def c21S2 : C21P4 := [[[[0, 1]]]]
def c21S1 : C21P4 := [[[[], [1]]]]
def c21V : C21P4 := [[[], [[1]]]]
def c21Q : C21P4 := [[], [[[1]]]]

def c21Sq (p : C21P4) : C21P4 := c21Mul4 p p
def c21Pow (p : C21P4) : ℕ → C21P4
  | 0 => c21C 1
  | n + 1 => c21Mul4 p (c21Pow p n)

def c21Av : C21P4 := c21Add4 (c21Sub4 (c21Sq c21V) (c21Mul4 c21S1 c21V)) c21S2
def c21E1 : C21P4 := c21Add4 c21S1 c21V
def c21E2 : C21P4 := c21Add4 c21S2 (c21Mul4 c21S1 c21V)
def c21Fv5 : C21P4 :=
  c21Add4 (c21Add4 (c21Sub4 (c21Pow c21V 5) (c21Mul4 (c21C 5) (c21Pow c21V 3)))
    (c21Mul4 (c21C 4) c21V)) (c21C 5)
def c21A1_5 : C21P4 :=
  c21Add4 (c21Add4 (c21Add4
    (c21Sub4 (c21Sub4 (c21Pow c21S1 4) (c21Mul4 (c21C 3) (c21Mul4 (c21Sq c21S1) c21S2)))
      (c21Mul4 (c21C 5) (c21Sq c21S1)))
    (c21Sq c21S2)) (c21Mul4 (c21C 5) c21S2)) (c21C 4)
def c21A0_5 : C21P4 :=
  c21Add4 (c21Add4 (c21Add4
    (c21Neg4 (c21Mul4 (c21Pow c21S1 3) c21S2))
    (c21Mul4 (c21C 2) (c21Mul4 c21S1 (c21Sq c21S2))))
    (c21Mul4 (c21C 5) (c21Mul4 c21S1 c21S2))) (c21C 5)
def c21Q11_5 : C21P4 := c21Sub4 c21A1_5 (c21Mul4 c21S1 c21Q)
def c21Q02_5 : C21P4 := c21Add4 c21A0_5 (c21Mul4 c21S2 c21Q)
def c21X4 : C21P4 := c21Sub4 c21Q (c21Mul4 c21S1 (c21Sub4 (c21Sub4 (c21Sq c21S1) c21S2) (c21C 5)))

def c21U2_5 : C21P4 :=
  c21Add4 (c21Add4 (c21Mul4 (c21Sq c21V) c21Q) (c21Mul4 c21V c21Q11_5)) c21Q02_5
def c21TwoUV_5 : C21P4 :=
  let vs := c21Add4 (c21Sq c21V) c21S2
  c21Add4 (c21Add4 (c21Mul4 (c21C 2) (c21Mul4 c21V (c21Mul4 vs c21Q)))
    (c21Mul4 (c21Add4 vs (c21Mul4 c21S1 c21V)) c21Q11_5))
    (c21Mul4 (c21C 2) (c21Mul4 c21S1 c21Q02_5))
def c21V2_5 : C21P4 :=
  let vs := c21Add4 (c21Sq c21V) c21S2
  c21Add4 (c21Add4 (c21Mul4 (c21Sq vs) c21Q)
    (c21Mul4 (c21Mul4 c21S1 vs) c21Q11_5))
    (c21Mul4 (c21Sq c21S1) c21Q02_5)

def c21A5 (a : Fin 4) : C21P4 :=
  match a with
  | 0 => c21Sq c21Av
  | 1 => c21Sub4 (c21Add4 c21U2_5 c21Fv5) (c21Mul4 (c21Sq c21Av) c21E1)
  | 2 => c21Sub4 (c21Sub4 (c21Add4 (c21Add4 (c21Mul4 (c21C (-5)) (c21Sq c21Av)) c21TwoUV_5)
      (c21Mul4 (c21Sub4 (c21Mul4 (c21C 2) c21S1) c21E1) c21Fv5))
      (c21Mul4 c21E1 (c21Sub4 c21U2_5 (c21Mul4 (c21Sq c21Av) c21E1))))
      (c21Mul4 (c21Sq c21Av) c21E2)
  | 3 => c21Add4 (c21Add4 (c21Sub4 (c21Mul4 (c21Mul4 c21E1 c21E2) (c21Sq c21Av))
      (c21Mul4 c21E2 c21U2_5)) c21V2_5)
      (c21Mul4 (c21Sub4 (c21Sq c21S1) c21E2) c21Fv5)

def c21Alpha (a : Fin 4) : C21P4 :=
  match a with
  | 0 => c21C 0
  | 1 => c21V
  | 2 => c21S2
  | 3 => c21Mul4 c21S2 (c21Sub4 c21S1 c21V)

def c21Gamma (a : Fin 4) : C21P4 :=
  match a with
  | 0 => c21C 0
  | 1 => c21C 1
  | 2 => c21Sub4 c21S1 c21V
  | 3 => c21Sub4 (c21Sub4 (c21Sq c21S1) (c21Mul4 c21S1 c21V)) c21S2

def c21BB5 (a b : Fin 4) : C21P4 :=
  c21Add4 (c21Add4
    (c21Mul4 (c21C 4) (c21Mul4 (c21Mul4 (c21Alpha a) (c21Alpha b)) c21Q))
    (c21Mul4 (c21C 2) (c21Mul4 (c21Add4 (c21Mul4 (c21Alpha a) (c21Gamma b))
      (c21Mul4 (c21Alpha b) (c21Gamma a))) c21Q11_5)))
    (c21Mul4 (c21C 4) (c21Mul4 (c21Mul4 (c21Gamma a) (c21Gamma b)) c21Q02_5))

def c21X (a : Fin 4) : C21P4 :=
  match a with | 0 => c21C 1 | 1 => c21S1 | 2 => c21S2 | 3 => c21X4

def c21Y (a : Fin 4) : C21P4 :=
  match a with | 0 => c21C 0 | 1 => c21C 1 | 2 => c21V | 3 => c21Sq c21V

def c21SymPair (a b c d : Fin 4) : C21P4 :=
  c21Add4 (c21Mul4 (c21Mul4 (c21X a) (c21X b)) (c21Mul4 (c21Y c) (c21Y d)))
    (c21Mul4 (c21Mul4 (c21X c) (c21X d)) (c21Mul4 (c21Y a) (c21Y b)))

def c21DiagPair (a b : Fin 4) : C21P4 :=
  c21Mul4 (c21Mul4 (c21X a) (c21X b)) (c21Mul4 (c21Y a) (c21Y b))

def c21B11 : C21P4 :=
  let S := c21SymPair; let D := c21DiagPair
  (c21Sub4 (c21Add4 (c21Sub4 (c21Add4 (c21Sub4 (S 0 0 3 3) (c21Mul4 (c21C (2)) (S 0 1 2 3)))
    (c21Mul4 (c21C (2)) (S 0 2 1 3))) (c21Mul4 (c21C (2)) (D 0 3))) (S 1 1 2 2)) (c21Mul4 (c21C (2))
    (D 1 2)))

def c21B12 : C21P4 :=
  let S := c21SymPair; let D := c21DiagPair
  (c21Sub4 (c21Add4 (c21Add4 (c21Sub4 (c21Sub4 (c21Add4 (c21Add4 (c21Add4 (c21Sub4 (c21Sub4 (c21Sub4
    (c21Sub4 (c21Add4 (c21Mul4 (c21C (10)) (S 0 0 1 1)) (c21Mul4 (c21C (8)) (S 0 0 1 2))) (c21Mul4
    (c21C (5)) (S 0 0 2 3))) (c21Mul4 (c21C (20)) (D 0 1))) (c21Mul4 (c21C (8)) (S 0 1 0 2)))
    (c21Mul4 (c21C (5)) (S 0 1 2 2))) (S 0 1 3 3)) (c21Mul4 (c21C (5)) (S 0 2 0 3))) (c21Mul4 (c21C
    (5)) (S 0 2 1 2))) (c21Mul4 (c21C (2)) (S 0 2 2 3))) (S 0 3 1 3)) (c21Mul4 (c21C (2)) (S 0 3 2
    2))) (S 1 1 2 3)) (S 1 2 1 3))

def c21B13 : C21P4 :=
  let S := c21SymPair; let D := c21DiagPair
  (c21Sub4 (c21Sub4 (c21Add4 (c21Add4 (c21Add4 (c21Sub4 (c21Sub4 (c21Add4 (c21Sub4 (c21Add4 (c21Add4
    (c21Add4 (c21Sub4 (c21Sub4 (c21Add4 (c21Sub4 (c21Sub4 (c21Mul4 (c21C (-16)) (D 0 0)) (c21Mul4
    (c21C (50)) (S 0 0 0 1))) (c21Mul4 (c21C (20)) (S 0 0 0 2))) (c21Mul4 (c21C (10)) (S 0 0 0 3)))
    (c21Mul4 (c21C (10)) (S 0 0 1 2))) (c21Mul4 (c21C (4)) (S 0 0 2 2))) (c21Mul4 (c21C (4)) (S 0 1
    0 3))) (c21Mul4 (c21C (10)) (S 0 1 1 1))) (c21Mul4 (c21C (4)) (S 0 1 1 2))) (c21Mul4 (c21C (25))
    (D 0 2))) (c21Mul4 (c21C (4)) (S 0 2 1 1))) (c21Mul4 (c21C (5)) (S 0 2 1 3))) (c21Mul4 (c21C
    (5)) (S 0 2 2 2))) (S 0 2 3 3)) (S 0 3 2 3)) (S 1 2 2 3)) (D 1 3)) (D 2 2))

def c21B14 : C21P4 :=
  let S := c21SymPair; let D := c21DiagPair
  (c21Add4 (c21Sub4 (c21Sub4 (c21Add4 (c21Add4 (c21Add4 (c21Add4 (c21Sub4 (c21Sub4 (c21Sub4 (c21Add4
    (c21Sub4 (c21Sub4 (c21Sub4 (c21Add4 (c21Add4 (c21Add4 (c21Sub4 (c21Sub4 (c21Add4 (c21Add4
    (c21Mul4 (c21C (250)) (D 0 0)) (c21Mul4 (c21C (32)) (S 0 0 0 1))) (c21Mul4 (c21C (100)) (S 0 0 0
    2))) (c21Mul4 (c21C (20)) (S 0 0 0 3))) (c21Mul4 (c21C (10)) (S 0 0 1 3))) (c21Mul4 (c21C (10))
    (S 0 0 2 2))) (c21Mul4 (c21C (100)) (D 0 1))) (c21Mul4 (c21C (20)) (S 0 1 0 2))) (c21Mul4 (c21C
    (30)) (S 0 1 0 3))) (c21Mul4 (c21C (10)) (S 0 1 1 2))) (c21Mul4 (c21C (4)) (S 0 1 1 3)))
    (c21Mul4 (c21C (20)) (D 0 2))) (c21Mul4 (c21C (8)) (S 0 2 0 3))) (c21Mul4 (c21C (10)) (S 0 2 1
    1))) (c21Mul4 (c21C (8)) (S 0 2 1 2))) (c21Mul4 (c21C (5)) (S 0 2 2 3))) (S 0 3 3 3)) (c21Mul4
    (c21C (10)) (D 1 1))) (c21Mul4 (c21C (4)) (S 1 1 1 2))) (c21Mul4 (c21C (5)) (S 1 2 2 2))) (S 1 3
    2 3)) (c21Mul4 (c21C (2)) (S 2 2 2 3)))

def c21B22 : C21P4 :=
  let S := c21SymPair; let D := c21DiagPair
  (c21Add4 (c21Sub4 (c21Add4 (c21Sub4 (c21Add4 (c21Add4 (c21Sub4 (c21Add4 (c21Add4 (c21Sub4 (c21Sub4
    (c21Add4 (c21Add4 (c21Sub4 (c21Sub4 (c21Sub4 (c21Add4 (c21Add4 (c21Mul4 (c21C (32)) (D 0 0))
    (c21Mul4 (c21C (100)) (S 0 0 0 1))) (c21Mul4 (c21C (40)) (S 0 0 0 2))) (c21Mul4 (c21C (20)) (S 0
    0 0 3))) (c21Mul4 (c21C (20)) (S 0 0 1 2))) (c21Mul4 (c21C (8)) (S 0 0 1 3))) (c21Mul4 (c21C
    (17)) (S 0 0 2 2))) (c21Mul4 (c21C (40)) (S 0 1 0 2))) (c21Mul4 (c21C (20)) (S 0 1 1 1)))
    (c21Mul4 (c21C (16)) (S 0 1 1 2))) (c21Mul4 (c21C (10)) (S 0 1 2 3))) (c21Mul4 (c21C (32)) (D 0
    2))) (c21Mul4 (c21C (10)) (S 0 2 1 3))) (c21Mul4 (c21C (10)) (S 0 2 2 2))) (c21Mul4 (c21C (10))
    (S 0 3 1 2))) (c21Mul4 (c21C (4)) (S 0 3 2 3))) (S 1 1 3 3)) (c21Mul4 (c21C (2)) (S 1 3 2 2)))
    (c21Mul4 (c21C (2)) (D 2 2)))

def c21B23 : C21P4 :=
  let S := c21SymPair; let D := c21DiagPair
  (c21Sub4 (c21Add4 (c21Sub4 (c21Add4 (c21Add4 (c21Sub4 (c21Sub4 (c21Sub4 (c21Sub4 (c21Add4 (c21Sub4
    (c21Add4 (c21Sub4 (c21Add4 (c21Add4 (c21Add4 (c21Add4 (c21Add4 (c21Sub4 (c21Mul4 (c21C (-50)) (S
    0 0 1 1)) (c21Mul4 (c21C (20)) (S 0 0 1 2))) (c21Mul4 (c21C (10)) (S 0 0 1 3))) (c21Mul4 (c21C
    (10)) (S 0 0 2 2))) (c21Mul4 (c21C (8)) (S 0 0 2 3))) (c21Mul4 (c21C (100)) (D 0 1))) (c21Mul4
    (c21C (20)) (S 0 1 0 2))) (c21Mul4 (c21C (10)) (S 0 1 0 3))) (c21Mul4 (c21C (10)) (S 0 1 1 2)))
    (c21Mul4 (c21C (4)) (S 0 1 1 3))) (c21Mul4 (c21C (8)) (S 0 1 2 2))) (c21Mul4 (c21C (20)) (D 0
    2))) (c21Mul4 (c21C (8)) (S 0 2 0 3))) (c21Mul4 (c21C (10)) (S 0 2 1 1))) (c21Mul4 (c21C (8)) (S
    0 2 1 2))) (c21Mul4 (c21C (5)) (S 0 2 2 3))) (c21Mul4 (c21C (4)) (S 0 3 1 1))) (c21Mul4 (c21C
    (5)) (S 0 3 2 2))) (S 1 2 3 3)) (S 1 3 2 3))

def c21B24 : C21P4 :=
  let S := c21SymPair; let D := c21DiagPair
  (c21Add4 (c21Add4 (c21Add4 (c21Sub4 (c21Sub4 (c21Sub4 (c21Add4 (c21Add4 (c21Add4 (c21Sub4 (c21Add4
    (c21Add4 (c21Add4 (c21Add4 (c21Sub4 (c21Add4 (c21Sub4 (c21Add4 (c21Add4 (c21Add4 (c21Sub4
    (c21Sub4 (c21Sub4 (c21Add4 (c21Add4 (c21Add4 (c21Sub4 (c21Sub4 (c21Add4 (c21Add4 (c21Mul4 (c21C
    (280)) (D 0 0)) (c21Mul4 (c21C (330)) (S 0 0 0 1))) (c21Mul4 (c21C (64)) (S 0 0 0 2))) (c21Mul4
    (c21C (100)) (S 0 0 0 3))) (c21Mul4 (c21C (20)) (S 0 0 1 3))) (c21Mul4 (c21C (20)) (S 0 0 2 2)))
    (c21Mul4 (c21C (32)) (D 0 1))) (c21Mul4 (c21C (200)) (S 0 1 0 2))) (c21Mul4 (c21C (20)) (S 0 1 0
    3))) (c21Mul4 (c21C (50)) (S 0 1 1 1))) (c21Mul4 (c21C (20)) (S 0 1 1 2))) (c21Mul4 (c21C (20))
    (S 0 1 2 2))) (c21Mul4 (c21C (8)) (S 0 1 2 3))) (c21Mul4 (c21C (35)) (D 0 2))) (c21Mul4 (c21C
    (20)) (S 0 2 0 3))) (c21Mul4 (c21C (20)) (S 0 2 1 2))) (c21Mul4 (c21C (25)) (S 0 2 1 3)))
    (c21Mul4 (c21C (16)) (S 0 2 2 2))) (c21Mul4 (c21C (8)) (D 0 3))) (c21Mul4 (c21C (10)) (S 0 3 1
    1))) (c21Mul4 (c21C (8)) (S 0 3 1 2))) (c21Mul4 (c21C (5)) (S 0 3 2 3))) (c21Mul4 (c21C (10)) (S
    1 1 1 2))) (c21Mul4 (c21C (4)) (S 1 1 1 3))) (c21Mul4 (c21C (8)) (D 1 2))) (c21Mul4 (c21C (5))
    (S 1 2 2 3))) (c21Mul4 (c21C (5)) (D 1 3))) (c21Mul4 (c21C (5)) (S 1 3 2 2))) (S 1 3 3 3))
    (c21Mul4 (c21C (5)) (D 2 2))) (c21Mul4 (c21C (2)) (D 2 3)))

def c21B33 : C21P4 :=
  let S := c21SymPair; let D := c21DiagPair
  (c21Sub4 (c21Add4 (c21Sub4 (c21Sub4 (c21Add4 (c21Add4 (c21Add4 (c21Sub4 (c21Add4 (c21Sub4 (c21Sub4
    (c21Sub4 (c21Add4 (c21Mul4 (c21C (16)) (S 0 0 1 1)) (c21Mul4 (c21C (100)) (S 0 0 1 2))) (c21Mul4
    (c21C (20)) (S 0 0 2 3))) (c21Mul4 (c21C (32)) (D 0 1))) (c21Mul4 (c21C (100)) (S 0 1 0 2)))
    (c21Mul4 (c21C (20)) (S 0 1 1 3))) (c21Mul4 (c21C (20)) (S 0 1 2 2))) (c21Mul4 (c21C (20)) (S 0
    2 0 3))) (c21Mul4 (c21C (20)) (S 0 2 1 2))) (c21Mul4 (c21C (8)) (S 0 2 1 3))) (c21Mul4 (c21C
    (20)) (S 0 3 1 1))) (c21Mul4 (c21C (8)) (S 0 3 1 2))) (S 2 2 3 3)) (c21Mul4 (c21C (2)) (D 2 3)))

def c21B34 : C21P4 :=
  let S := c21SymPair; let D := c21DiagPair
  (c21Add4 (c21Sub4 (c21Add4 (c21Sub4 (c21Add4 (c21Add4 (c21Sub4 (c21Sub4 (c21Sub4 (c21Sub4 (c21Sub4
    (c21Sub4 (c21Add4 (c21Add4 (c21Add4 (c21Sub4 (c21Sub4 (c21Add4 (c21Add4 (c21Add4 (c21Sub4
    (c21Sub4 (c21Sub4 (c21Add4 (c21Add4 (c21Sub4 (c21Sub4 (c21Mul4 (c21C (-400)) (D 0 0)) (c21Mul4
    (c21C (280)) (S 0 0 0 1))) (c21Mul4 (c21C (330)) (S 0 0 0 2))) (c21Mul4 (c21C (32)) (S 0 0 0
    3))) (c21Mul4 (c21C (50)) (S 0 0 1 3))) (c21Mul4 (c21C (50)) (S 0 0 2 2))) (c21Mul4 (c21C (80))
    (D 0 1))) (c21Mul4 (c21C (32)) (S 0 1 0 2))) (c21Mul4 (c21C (100)) (S 0 1 0 3))) (c21Mul4 (c21C
    (16)) (S 0 1 1 1))) (c21Mul4 (c21C (100)) (S 0 1 1 2))) (c21Mul4 (c21C (20)) (S 0 1 2 3)))
    (c21Mul4 (c21C (200)) (D 0 2))) (c21Mul4 (c21C (20)) (S 0 2 0 3))) (c21Mul4 (c21C (50)) (S 0 2 1
    1))) (c21Mul4 (c21C (20)) (S 0 2 1 2))) (c21Mul4 (c21C (20)) (S 0 2 2 2))) (c21Mul4 (c21C (8))
    (S 0 2 2 3))) (c21Mul4 (c21C (30)) (D 0 3))) (c21Mul4 (c21C (10)) (S 0 3 1 2))) (c21Mul4 (c21C
    (4)) (S 0 3 1 3))) (c21Mul4 (c21C (10)) (S 1 1 1 3))) (c21Mul4 (c21C (10)) (S 1 1 2 2)))
    (c21Mul4 (c21C (10)) (D 1 2))) (c21Mul4 (c21C (4)) (S 1 2 1 3))) (c21Mul4 (c21C (8)) (S 1 2 2
    2))) (c21Mul4 (c21C (5)) (S 2 2 2 3))) (S 2 3 3 3))

def c21B44 : C21P4 :=
  let S := c21SymPair; let D := c21DiagPair
  (c21Add4 (c21Add4 (c21Add4 (c21Sub4 (c21Sub4 (c21Sub4 (c21Sub4 (c21Add4 (c21Sub4 (c21Add4 (c21Add4
    (c21Sub4 (c21Add4 (c21Add4 (c21Add4 (c21Sub4 (c21Sub4 (c21Add4 (c21Add4 (c21Sub4 (c21Sub4
    (c21Add4 (c21Add4 (c21Add4 (c21Sub4 (c21Sub4 (c21Add4 (c21Add4 (c21Mul4 (c21C (2272)) (D 0 0))
    (c21Mul4 (c21C (800)) (S 0 0 0 1))) (c21Mul4 (c21C (560)) (S 0 0 0 2))) (c21Mul4 (c21C (500)) (S
    0 0 0 3))) (c21Mul4 (c21C (32)) (S 0 0 1 3))) (c21Mul4 (c21C (32)) (S 0 0 2 2))) (c21Mul4 (c21C
    (560)) (D 0 1))) (c21Mul4 (c21C (660)) (S 0 1 0 2))) (c21Mul4 (c21C (64)) (S 0 1 0 3))) (c21Mul4
    (c21C (100)) (S 0 1 1 3))) (c21Mul4 (c21C (100)) (S 0 1 2 2))) (c21Mul4 (c21C (128)) (D 0 2)))
    (c21Mul4 (c21C (200)) (S 0 2 0 3))) (c21Mul4 (c21C (40)) (S 0 2 1 3))) (c21Mul4 (c21C (40)) (S 0
    2 2 2))) (c21Mul4 (c21C (40)) (D 0 3))) (c21Mul4 (c21C (20)) (S 0 3 1 3))) (c21Mul4 (c21C (20))
    (S 0 3 2 2))) (c21Mul4 (c21C (16)) (D 1 1))) (c21Mul4 (c21C (100)) (S 1 1 1 2))) (c21Mul4 (c21C
    (20)) (S 1 1 2 3))) (c21Mul4 (c21C (40)) (D 1 2))) (c21Mul4 (c21C (20)) (S 1 2 1 3))) (c21Mul4
    (c21C (20)) (S 1 2 2 2))) (c21Mul4 (c21C (16)) (S 1 2 2 3))) (c21Mul4 (c21C (8)) (S 1 3 2 2)))
    (c21Mul4 (c21C (17)) (D 2 2))) (c21Mul4 (c21C (10)) (D 2 3))) (D 3 3))

def c21B (i j : Fin 4) : C21P4 :=
  match i, j with
  | 0, 0 => c21B11
  | 0, 1 | 1, 0 => c21B12
  | 0, 2 | 2, 0 => c21B13
  | 0, 3 | 3, 0 => c21B14
  | 1, 1 => c21B22
  | 1, 2 | 2, 1 => c21B23
  | 1, 3 | 3, 1 => c21B24
  | 2, 2 => c21B33
  | 2, 3 | 3, 2 => c21B34
  | 3, 3 => c21B44

def c21Diff (a b : Fin 4) : C21P4 :=
  c21Sub4 (c21Sub4 (c21Mul4 (c21A5 a) (c21A5 b)) (c21Mul4 c21Fv5 (c21BB5 a b)))
    (c21Mul4 (c21Sq c21Av) (c21B a b))

def c21Check10 : Bool :=
  c21IsEmpty (c21Diff 0 0) && c21IsEmpty (c21Diff 0 1) && c21IsEmpty (c21Diff 0 2) && c21IsEmpty
    (c21Diff 0 3) &&
  c21IsEmpty (c21Diff 1 1) && c21IsEmpty (c21Diff 1 2) && c21IsEmpty (c21Diff 1 3) &&
  c21IsEmpty (c21Diff 2 2) && c21IsEmpty (c21Diff 2 3) && c21IsEmpty (c21Diff 3 3)

set_option maxHeartbeats 2000000 in
-- Ported proof from LEMMA proof graph.
theorem j45_biquad_deg2_deg1_coprime_algebra (a₁ b₁ : Polynomial ℚ) (hred1 : IsReducedMumford45 a₁
  b₁) (hdeg1 : a₁.natDegree = 2)
    (v y₂ : ℚ) (hy2 : y₂ ^ 2 = (curvePoly45 ℚ).eval v) (hav : a₁.eval v ≠ 0) :
    let s₁ := -a₁.coeff 1
    let s₂ := a₁.coeff 0
    let av := a₁.eval v
    let E₁ := s₁ + v
    let E₂ := s₂ + s₁ * v
    let E₃ := s₂ * v
    let H_p := Polynomial.C av * b₁ + Polynomial.C (y₂ - b₁.eval v) * a₁
    let H_m := Polynomial.C av * b₁ + Polynomial.C (-y₂ - b₁.eval v) * a₁
    let c₂p := H_p.coeff 2
    let c₁p := H_p.coeff 1
    let c₀p := H_p.coeff 0
    let c₂m := H_m.coeff 2
    let c₁m := H_m.coeff 1
    let c₀m := H_m.coeff 0
    let z : Fin 4 → ℚ :=
      ![5 * av ^ 2, c₂p ^ 2 - 5 * av ^ 2 * E₁,
        -25 * av ^ 2 - 2 * c₂p * c₁p - E₁ * (c₂p ^ 2 - 5 * av ^ 2 * E₁) - 5 * av ^ 2 * E₂,
        5 * E₁ * E₂ * av ^ 2 - E₂ * c₂p ^ 2 + c₁p ^ 2]
    let w : Fin 4 → ℚ :=
      ![5 * av ^ 2, c₂m ^ 2 - 5 * av ^ 2 * E₁,
        -25 * av ^ 2 - 2 * c₂m * c₁m - E₁ * (c₂m ^ 2 - 5 * av ^ 2 * E₁) - 5 * av ^ 2 * E₂,
        5 * E₁ * E₂ * av ^ 2 - E₂ * c₂m ^ 2 + c₁m ^ 2]
    a₁ * (Polynomial.X - Polynomial.C v) =
      Polynomial.X ^ 3 - Polynomial.C E₁ * Polynomial.X ^ 2 +
        Polynomial.C E₂ * Polynomial.X - Polynomial.C E₃ ∧
    (H_p = Polynomial.C c₂p * Polynomial.X ^ 2 + Polynomial.C c₁p * Polynomial.X +
      Polynomial.C c₀p ∧
     H_m = Polynomial.C c₂m * Polynomial.X ^ 2 + Polynomial.C c₁m * Polynomial.X +
       Polynomial.C c₀m) ∧
    (a₁ ∣ H_p - Polynomial.C av * b₁ ∧
     (Polynomial.X - Polynomial.C v) ∣ H_p - Polynomial.C av * Polynomial.C y₂ ∧
     a₁ * (Polynomial.X - Polynomial.C v) ∣ Polynomial.C (av ^ 2) * curvePoly45 ℚ - H_p ^ 2) ∧
    (a₁ ∣ H_m - Polynomial.C av * b₁ ∧
     (Polynomial.X - Polynomial.C v) ∣ H_m - Polynomial.C av * (-Polynomial.C y₂) ∧
     a₁ * (Polynomial.X - Polynomial.C v) ∣ Polynomial.C (av ^ 2) * curvePoly45 ℚ - H_m ^ 2) ∧
    (∀ i j : Fin 4,
      z i * w j + z j * w i =
        2 * (25 * av ^ 2) * rkummerBiquad45 i j (rkummerRat45 a₁ b₁) ![0, 1, v, v ^ 2]) := by
  have hfin0 : ∀ h : 0 < 4, (⟨0, h⟩ : Fin 4) = 0 := fun _ => rfl
  have hfin1 : ∀ h : 1 < 4, (⟨1, h⟩ : Fin 4) = 1 := fun _ => rfl
  have hfin2 : ∀ h : 2 < 4, (⟨2, h⟩ : Fin 4) = 2 := fun _ => rfl
  have hfin3 : ∀ h : 3 < 4, (⟨3, h⟩ : Fin 4) = 3 := fun _ => rfl
  have hvec0 : ∀ v₀ v₁ v₂ v₃ : ℚ, ![v₀, v₁, v₂, v₃] 0 = v₀ := fun _ _ _ _ => rfl
  have hvec1 : ∀ v₀ v₁ v₂ v₃ : ℚ, ![v₀, v₁, v₂, v₃] 1 = v₁ := fun _ _ _ _ => rfl
  have hvec2 : ∀ v₀ v₁ v₂ v₃ : ℚ, ![v₀, v₁, v₂, v₃] 2 = v₂ := fun _ _ _ _ => rfl
  have hvec3 : ∀ v₀ v₁ v₂ v₃ : ℚ, ![v₀, v₁, v₂, v₃] 3 = v₃ := fun _ _ _ _ => rfl
  have h_biquad_poly : ∀ (s₁ s₂ v x₄ : ℚ) (i j : Fin 4),
      let av := v ^ 2 - s₁ * v + s₂
      let E₁ := s₁ + v
      let E₂ := s₂ + s₁ * v
      let F_v := 5 * (v ^ 5 - 5 * v ^ 3 + 4 * v + 5)
      let A₁ := 5 * s₁ ^ 4 - 15 * s₁ ^ 2 * s₂ - 25 * s₁ ^ 2 + 5 * s₂ ^ 2 + 25 * s₂ + 20
      let A₀ := -5 * s₁ ^ 3 * s₂ + 10 * s₁ * s₂ ^ 2 + 25 * s₁ * s₂ + 25
      let q20 := 5 * (x₄ + s₁ * (s₁ ^ 2 - s₂ - 5))
      let q11 := A₁ - s₁ * q20
      let q02 := A₀ + s₂ * q20
      let U2_lin := v ^ 2 * q20 + v * q11 + q02
      let twoUV_lin := 2 * v * (v ^ 2 + s₂) * q20 + (v ^ 2 + s₂ + s₁ * v) * q11 + 2 * s₁ * q02
      let V2_lin := (v ^ 2 + s₂) ^ 2 * q20 + s₁ * (v ^ 2 + s₂) * q11 + s₁ ^ 2 * q02
      let A_lin : Fin 4 → ℚ :=
        ![5 * av ^ 2, U2_lin + F_v - 5 * av ^ 2 * E₁,
          -25 * av ^ 2 + twoUV_lin + (2 * s₁ - E₁) * F_v -
            E₁ * (U2_lin - 5 * av ^ 2 * E₁) - 5 * av ^ 2 * E₂,
          5 * E₁ * E₂ * av ^ 2 - E₂ * U2_lin + V2_lin + (s₁ ^ 2 - E₂) * F_v]
      let α : Fin 4 → ℚ := ![0, v, s₂, s₂ * (s₁ - v)]
      let γ : Fin 4 → ℚ := ![0, 1, s₁ - v, s₁ ^ 2 - s₁ * v - s₂]
      let BB_lin : Fin 4 → Fin 4 → ℚ := fun i j =>
        4 * (α i * α j) * q20 + 2 * (α i * γ j + α j * γ i) * q11 + 4 * (γ i * γ j) * q02
      2 * (A_lin i * A_lin j - F_v * BB_lin i j) =
        2 * (25 * av ^ 2) * rkummerBiquad45 i j ![1, s₁, s₂, x₄] ![0, 1, v, v ^ 2] := by
    have hL_cons : ∀ {α : Type} (ev : α → ℚ) (iz : α → Bool)
        (_ : ∀ x, iz x = true → ev x = 0) (t : ℚ) (x : α) (xs : List α),
        c21EvalL ev t (c21Cons iz x xs) = ev x + t * c21EvalL ev t xs := by
      intro α ev iz hiz t x xs
      cases xs with
      | nil =>
        dsimp only [c21Cons]
        by_cases h : iz x = true
        · rw [if_pos h]; simp [c21EvalL, hiz x h]
        · rw [if_neg h]; simp [c21EvalL]
      | cons y ys => rfl
    have hL_add : ∀ {α : Type} (ev : α → ℚ) (iz : α → Bool)
        (_ : ∀ x, iz x = true → ev x = 0) (add : α → α → α)
        (_ : ∀ x y, ev (add x y) = ev x + ev y) (t : ℚ) (xs ys : List α),
        c21EvalL ev t (c21AddL iz add xs ys) = c21EvalL ev t xs + c21EvalL ev t ys := by
      intro α ev iz hiz add hadd t xs
      induction xs with
      | nil => intro ys; simp [c21AddL, c21EvalL]
      | cons x xs ih =>
        intro ys
        cases ys with
        | nil => simp [c21AddL, c21EvalL]
        | cons y ys =>
          simp only [c21AddL, hL_cons ev iz hiz, c21EvalL, hadd, ih]
          ring
    have hL_neg : ∀ {α : Type} (ev : α → ℚ) (iz : α → Bool)
        (_ : ∀ x, iz x = true → ev x = 0) (neg : α → α)
        (_ : ∀ x, ev (neg x) = -ev x) (t : ℚ) (xs : List α),
        c21EvalL ev t (c21NegL iz neg xs) = -c21EvalL ev t xs := by
      intro α ev iz hiz neg hneg t xs
      induction xs with
      | nil => simp [c21NegL, c21EvalL]
      | cons x xs ih =>
        simp only [c21NegL, hL_cons ev iz hiz, c21EvalL, hneg, ih]
        ring
    have hL_scale : ∀ {α : Type} (ev : α → ℚ) (iz : α → Bool)
        (_ : ∀ x, iz x = true → ev x = 0) (mul : α → α → α)
        (_ : ∀ x y, ev (mul x y) = ev x * ev y) (t : ℚ) (c : α) (xs : List α),
        c21EvalL ev t (c21ScaleL iz mul c xs) = ev c * c21EvalL ev t xs := by
      intro α ev iz hiz mul hmul t c xs
      induction xs with
      | nil => simp [c21ScaleL, c21EvalL]
      | cons x xs ih =>
        simp only [c21ScaleL, hL_cons ev iz hiz, c21EvalL, hmul, ih]
        ring
    have hL_mul : ∀ {α : Type} (ev : α → ℚ) (zero : α) (iz : α → Bool)
        (_ : ev zero = 0) (_ : ∀ x, iz x = true → ev x = 0)
        (add mul : α → α → α)
        (_ : ∀ x y, ev (add x y) = ev x + ev y)
        (_ : ∀ x y, ev (mul x y) = ev x * ev y) (t : ℚ) (xs ys : List α),
        c21EvalL ev t (c21MulL zero iz add mul xs ys) = c21EvalL ev t xs * c21EvalL ev t ys := by
      intro α ev zero iz hz hiz add mul hadd hmul t xs ys
      induction xs with
      | nil => simp [c21MulL, c21EvalL]
      | cons x xs ih =>
        cases ys with
        | nil => simp [c21MulL, c21EvalL]
        | cons y ys =>
          dsimp only [c21MulL]
          by_cases hx : iz x = true
          · rw [if_pos hx, hL_cons ev iz hiz, hz, ih]
            simp only [c21EvalL, hiz x hx]; ring
          · rw [if_neg hx, hL_add ev iz hiz add hadd, hL_scale ev iz hiz mul hmul,
              hL_cons ev iz hiz, hz, ih]
            simp only [c21EvalL]; ring
    have hL_empty : ∀ {α : Type} (ev : α → ℚ) (t : ℚ) (xs : List α),
        c21IsEmpty xs = true → c21EvalL ev t xs = 0 := by
      intro α ev t xs h
      cases xs with
      | nil => rfl
      | cons _ _ => simp [c21IsEmpty] at h
    intro s₁ s₂ v x₄ i j av E₁ E₂ F_v A₁ A₀ q20 q11 q02 U2_lin twoUV_lin V2_lin A_lin α γ BB_lin
    let q : ℚ := x₄ + s₁ * (s₁ ^ 2 - s₂ - 5)
    have hiz0 : ∀ k : ℤ, c21Iz0 k = true → (k : ℚ) = 0 := fun k hk => by
      have : k = 0 := beq_iff_eq.mp hk; simp [this]
    have he1_add : ∀ a b, c21Eval1 s₂ (c21Add1 a b) = c21Eval1 s₂ a + c21Eval1 s₂ b :=
      hL_add _ c21Iz0 hiz0 _ (fun x y => by push_cast; rfl) s₂
    have he1_neg : ∀ a, c21Eval1 s₂ (c21Neg1 a) = -c21Eval1 s₂ a :=
      hL_neg _ c21Iz0 hiz0 _ (fun x => by push_cast; rfl) s₂
    have he1_mul : ∀ a b, c21Eval1 s₂ (c21Mul1 a b) = c21Eval1 s₂ a * c21Eval1 s₂ b :=
      hL_mul _ 0 c21Iz0 (by simp) hiz0 _ _ (fun x y => by push_cast; rfl)
        (fun x y => by push_cast; rfl) s₂
    have he1_emp : ∀ a, c21IsEmpty a = true → c21Eval1 s₂ a = 0 := hL_empty _ s₂
    have he2_add : ∀ a b, c21Eval2 s₁ s₂ (c21Add2 a b) = c21Eval2 s₁ s₂ a + c21Eval2 s₁ s₂ b :=
      hL_add _ c21IsEmpty he1_emp _ he1_add s₁
    have he2_neg : ∀ a, c21Eval2 s₁ s₂ (c21Neg2 a) = -c21Eval2 s₁ s₂ a :=
      hL_neg _ c21IsEmpty he1_emp _ he1_neg s₁
    have he2_mul : ∀ a b, c21Eval2 s₁ s₂ (c21Mul2 a b) = c21Eval2 s₁ s₂ a * c21Eval2 s₁ s₂ b :=
      hL_mul _ [] c21IsEmpty rfl he1_emp _ _ he1_add he1_mul s₁
    have he2_emp : ∀ a, c21IsEmpty a = true → c21Eval2 s₁ s₂ a = 0 := hL_empty _ s₁
    have he3_add : ∀ a b, c21Eval3 v s₁ s₂ (c21Add3 a b) = c21Eval3 v s₁ s₂ a +
        c21Eval3 v s₁ s₂ b :=
      hL_add _ c21IsEmpty he2_emp _ he2_add v
    have he3_neg : ∀ a, c21Eval3 v s₁ s₂ (c21Neg3 a) = -c21Eval3 v s₁ s₂ a :=
      hL_neg _ c21IsEmpty he2_emp _ he2_neg v
    have he3_mul : ∀ a b, c21Eval3 v s₁ s₂ (c21Mul3 a b) = c21Eval3 v s₁ s₂ a *
        c21Eval3 v s₁ s₂ b :=
      hL_mul _ [] c21IsEmpty rfl he2_emp _ _ he2_add he2_mul v
    have he3_emp : ∀ a, c21IsEmpty a = true → c21Eval3 v s₁ s₂ a = 0 := hL_empty _ v
    have he4_add : ∀ a b, c21Eval4 q v s₁ s₂ (c21Add4 a b) = c21Eval4 q v s₁ s₂ a +
        c21Eval4 q v s₁ s₂ b :=
      hL_add _ c21IsEmpty he3_emp _ he3_add q
    have he4_neg : ∀ a, c21Eval4 q v s₁ s₂ (c21Neg4 a) = -c21Eval4 q v s₁ s₂ a :=
      hL_neg _ c21IsEmpty he3_emp _ he3_neg q
    have he4_sub : ∀ a b, c21Eval4 q v s₁ s₂ (c21Sub4 a b) = c21Eval4 q v s₁ s₂ a -
        c21Eval4 q v s₁ s₂ b := by
      intro a b; dsimp only [c21Sub4]; rw [he4_add, he4_neg, sub_eq_add_neg]
    have he4_mul : ∀ a b, c21Eval4 q v s₁ s₂ (c21Mul4 a b) = c21Eval4 q v s₁ s₂ a *
        c21Eval4 q v s₁ s₂ b :=
      hL_mul _ [] c21IsEmpty rfl he3_emp _ _ he3_add he3_mul q
    have he4_sq : ∀ a, c21Eval4 q v s₁ s₂ (c21Sq a) = (c21Eval4 q v s₁ s₂ a) ^ 2 := by
      intro a; dsimp only [c21Sq]; rw [he4_mul, sq]
    have he4_pow : ∀ a n, c21Eval4 q v s₁ s₂ (c21Pow a n) = (c21Eval4 q v s₁ s₂ a) ^ n := by
      intro a n
      induction n with
      | zero => simp [c21Pow, c21C, c21Eval4, c21Eval3, c21Eval2, c21Eval1, c21EvalL]
      | succ n ih => simp only [c21Pow, he4_mul, ih, pow_succ']
    have he4_emp : ∀ a, c21IsEmpty a = true → c21Eval4 q v s₁ s₂ a = 0 := hL_empty _ q
    have he4_C : ∀ k : ℤ, c21Eval4 q v s₁ s₂ (c21C k) = (k : ℚ) := by
      intro k
      dsimp only [c21C]
      by_cases h : (k == 0) = true
      · rw [if_pos h]; have hk : k = 0 := beq_iff_eq.mp h; simp [hk, c21Eval4, c21EvalL]
      · rw [if_neg h]; simp [c21Eval4, c21Eval3, c21Eval2, c21Eval1, c21EvalL]
    have he4_S2 : c21Eval4 q v s₁ s₂ c21S2 = s₂ := by
      simp [c21S2, c21Eval4, c21Eval3, c21Eval2, c21Eval1, c21EvalL]
    have he4_S1 : c21Eval4 q v s₁ s₂ c21S1 = s₁ := by
      simp [c21S1, c21Eval4, c21Eval3, c21Eval2, c21Eval1, c21EvalL]
    have he4_V : c21Eval4 q v s₁ s₂ c21V = v := by
      simp [c21V, c21Eval4, c21Eval3, c21Eval2, c21Eval1, c21EvalL]
    have he4_Q : c21Eval4 q v s₁ s₂ c21Q = q := by
      simp [c21Q, c21Eval4, c21Eval3, c21Eval2, c21Eval1, c21EvalL]
    have he4_X4 : c21Eval4 q v s₁ s₂ c21X4 = x₄ := by
      simp only [c21X4, he4_sub, he4_mul, he4_sq, he4_C, he4_Q, he4_S1, he4_S2, Int.cast_ofNat]
      dsimp only [q]; ring
    have he4_Av : c21Eval4 q v s₁ s₂ c21Av = av := by
      simp only [c21Av, av, he4_add, he4_sub, he4_mul, he4_sq, he4_V, he4_S1, he4_S2]
    have he4_E1 : c21Eval4 q v s₁ s₂ c21E1 = E₁ := by
      simp only [c21E1, E₁, he4_add, he4_V, he4_S1]
    have he4_E2 : c21Eval4 q v s₁ s₂ c21E2 = E₂ := by
      simp only [c21E2, E₂, he4_add, he4_mul, he4_V, he4_S1, he4_S2]
    have he4_Fv5 : 5 * c21Eval4 q v s₁ s₂ c21Fv5 = F_v := by
      simp only [c21Fv5, F_v, he4_add, he4_sub, he4_mul, he4_pow, he4_C, he4_V, Int.cast_ofNat]
    have he4_A1_5 : 5 * c21Eval4 q v s₁ s₂ c21A1_5 = A₁ := by
      simp only [c21A1_5, A₁, he4_add, he4_sub, he4_mul, he4_sq, he4_pow, he4_C, he4_S1, he4_S2,
        Int.cast_ofNat]; ring
    have he4_A0_5 : 5 * c21Eval4 q v s₁ s₂ c21A0_5 = A₀ := by
      simp only [c21A0_5, A₀, he4_add, he4_neg, he4_mul, he4_sq, he4_pow, he4_C, he4_S1, he4_S2,
        Int.cast_ofNat]; ring
    have hq20_5 : q20 = 5 * q := rfl
    have he4_Q11_5 : 5 * c21Eval4 q v s₁ s₂ c21Q11_5 = q11 := by
      simp only [c21Q11_5, he4_sub, he4_mul, he4_S1, he4_Q, q11, hq20_5]
      linear_combination he4_A1_5
    have he4_Q02_5 : 5 * c21Eval4 q v s₁ s₂ c21Q02_5 = q02 := by
      simp only [c21Q02_5, he4_add, he4_mul, he4_S2, he4_Q, q02, hq20_5]
      linear_combination he4_A0_5
    have he4_U2_5 : 5 * c21Eval4 q v s₁ s₂ c21U2_5 = U2_lin := by
      simp only [c21U2_5, he4_add, he4_mul, he4_sq, he4_V, he4_Q, U2_lin, hq20_5]
      linear_combination v * he4_Q11_5 + he4_Q02_5
    have he4_TwoUV_5 : 5 * c21Eval4 q v s₁ s₂ c21TwoUV_5 = twoUV_lin := by
      simp only [c21TwoUV_5, he4_add, he4_mul, he4_sq, he4_C, he4_V, he4_S1, he4_S2, he4_Q,
        Int.cast_ofNat, twoUV_lin, hq20_5]
      linear_combination (v ^ 2 + s₂ + s₁ * v) * he4_Q11_5 + 2 * s₁ * he4_Q02_5
    have he4_V2_5 : 5 * c21Eval4 q v s₁ s₂ c21V2_5 = V2_lin := by
      simp only [c21V2_5, he4_add, he4_mul, he4_sq, he4_V, he4_S1, he4_S2, he4_Q, V2_lin, hq20_5]
      linear_combination s₁ * (v ^ 2 + s₂) * he4_Q11_5 + s₁ ^ 2 * he4_Q02_5
    have he4_A5 : ∀ a : Fin 4, 5 * c21Eval4 q v s₁ s₂ (c21A5 a) = A_lin a := by
      intro a
      fin_cases a <;>
        simp only [hfin0, hfin1, hfin2, hfin3, c21A5, A_lin, hvec0, hvec1, hvec2, hvec3,
          he4_add, he4_sub, he4_mul, he4_sq, he4_C, he4_Av, he4_E1, he4_E2, he4_S1,
          Int.cast_neg, Int.cast_ofNat]
      · linear_combination he4_U2_5 + he4_Fv5
      · linear_combination he4_TwoUV_5 + (2 * s₁ - E₁) * he4_Fv5 - E₁ * he4_U2_5
      · linear_combination -E₂ * he4_U2_5 + he4_V2_5 + (s₁ ^ 2 - E₂) * he4_Fv5
    have he4_Alpha : ∀ a : Fin 4, c21Eval4 q v s₁ s₂ (c21Alpha a) = α a := by
      intro a
      fin_cases a <;>
        simp only [hfin0, hfin1, hfin2, hfin3, c21Alpha, α, hvec0, hvec1, hvec2, hvec3,
          he4_sub, he4_mul, he4_C, he4_V, he4_S1, he4_S2, Int.cast_zero]
    have he4_Gamma : ∀ a : Fin 4, c21Eval4 q v s₁ s₂ (c21Gamma a) = γ a := by
      intro a
      fin_cases a <;>
        simp only [hfin0, hfin1, hfin2, hfin3, c21Gamma, γ, hvec0, hvec1, hvec2, hvec3,
          he4_sub, he4_mul, he4_sq, he4_C, he4_V, he4_S1, he4_S2, Int.cast_zero, Int.cast_one]
    have he4_BB5 : ∀ a b : Fin 4, 5 * c21Eval4 q v s₁ s₂ (c21BB5 a b) = BB_lin a b := by
      intro a b
      simp only [c21BB5, BB_lin, he4_add, he4_mul, he4_C, he4_Q, he4_Alpha, he4_Gamma,
        Int.cast_ofNat, hq20_5]
      linear_combination 2 * (α a * γ b + α b * γ a) * he4_Q11_5 + 4 * (γ a * γ b) * he4_Q02_5
    have he4_X : ∀ a : Fin 4, c21Eval4 q v s₁ s₂ (c21X a) = ![1, s₁, s₂, x₄] a := by
      intro a
      fin_cases a <;>
        simp only [hfin0, hfin1, hfin2, hfin3, c21X, hvec0, hvec1, hvec2, hvec3,
          he4_C, he4_S1, he4_S2, he4_X4, Int.cast_one]
    have he4_Y : ∀ a : Fin 4, c21Eval4 q v s₁ s₂ (c21Y a) = ![0, 1, v, v ^ 2] a := by
      intro a
      fin_cases a <;>
        simp only [hfin0, hfin1, hfin2, hfin3, c21Y, hvec0, hvec1, hvec2, hvec3,
          he4_C, he4_V, he4_sq, Int.cast_zero, Int.cast_one]
    have he4_S : ∀ a b c d : Fin 4,
        c21Eval4 q v s₁ s₂ (c21SymPair a b c d) =
          rkummerSymPair45 ![1, s₁, s₂, x₄] ![0, 1, v, v ^ 2] a b c d := by
      intro a b c d
      simp only [c21SymPair, rkummerSymPair45, he4_add, he4_mul, he4_X, he4_Y]
    have he4_D : ∀ a b : Fin 4,
        c21Eval4 q v s₁ s₂ (c21DiagPair a b) =
          rkummerDiagPair45 ![1, s₁, s₂, x₄] ![0, 1, v, v ^ 2] a b := by
      intro a b
      simp only [c21DiagPair, rkummerDiagPair45, he4_mul, he4_X, he4_Y]
    have he4_B : ∀ a b : Fin 4,
        c21Eval4 q v s₁ s₂ (c21B a b) = rkummerBiquad45 a b ![1, s₁, s₂, x₄] ![0, 1, v, v ^ 2] := by
      intro a b
      fin_cases a <;> fin_cases b <;>
        simp only [c21B, c21B11, c21B12, c21B13, c21B14, c21B22,
          c21B23, c21B24, c21B33, c21B34, c21B44, rkummerBiquad45, rkummerB11_45, rkummerB12_45,
          rkummerB13_45, rkummerB14_45, rkummerB22_45, rkummerB23_45, rkummerB24_45, rkummerB33_45,
          rkummerB34_45, rkummerB44_45, he4_add, he4_sub, he4_mul, he4_C, he4_S, he4_D,
          Int.cast_neg, Int.cast_ofNat]
    have hchk : c21Check10 = true := rfl
    simp only [c21Check10, Bool.and_eq_true] at hchk
    have hdiff_zero : ∀ a b : Fin 4, c21IsEmpty (c21Diff a b) = true →
        2 * (A_lin a * A_lin b - F_v * BB_lin a b) =
          2 * (25 * av ^ 2) * rkummerBiquad45 a b ![1, s₁, s₂, x₄] ![0, 1, v, v ^ 2] := by
      intro a b hz
      have h0 := he4_emp _ hz
      simp only [c21Diff, he4_sub, he4_mul, he4_sq, he4_Av, he4_B] at h0
      rw [← he4_A5 a, ← he4_A5 b, ← he4_Fv5, ← he4_BB5 a b]
      linear_combination 50 * h0
    have hflip : ∀ a b : Fin 4,
        (2 * (A_lin b * A_lin a - F_v * BB_lin b a) =
          2 * (25 * av ^ 2) * rkummerBiquad45 b a ![1, s₁, s₂, x₄] ![0, 1, v, v ^ 2]) →
        2 * (A_lin a * A_lin b - F_v * BB_lin a b) =
          2 * (25 * av ^ 2) * rkummerBiquad45 a b ![1, s₁, s₂, x₄] ![0, 1, v, v ^ 2] := by
      intro a b h
      have hsym : rkummerBiquad45 a b ![1, s₁, s₂, x₄] ![0, 1, v, v ^ 2] =
          rkummerBiquad45 b a ![1, s₁, s₂, x₄] ![0, 1, v, v ^ 2] := by
        fin_cases a <;> fin_cases b <;> rfl
      have hBB : BB_lin a b = BB_lin b a := by dsimp only [BB_lin]; ring
      rw [hsym, ← h, mul_comm (A_lin a) (A_lin b), hBB]
    fin_cases i <;> fin_cases j <;> simp only [hfin0, hfin1, hfin2, hfin3]
    · exact hdiff_zero 0 0 hchk.1.1.1.1.1.1.1.1.1
    · exact hdiff_zero 0 1 hchk.1.1.1.1.1.1.1.1.2
    · exact hdiff_zero 0 2 hchk.1.1.1.1.1.1.1.2
    · exact hdiff_zero 0 3 hchk.1.1.1.1.1.1.2
    · exact hflip 1 0 (hdiff_zero 0 1 hchk.1.1.1.1.1.1.1.1.2)
    · exact hdiff_zero 1 1 hchk.1.1.1.1.1.2
    · exact hdiff_zero 1 2 hchk.1.1.1.1.2
    · exact hdiff_zero 1 3 hchk.1.1.1.2
    · exact hflip 2 0 (hdiff_zero 0 2 hchk.1.1.1.1.1.1.1.2)
    · exact hflip 2 1 (hdiff_zero 1 2 hchk.1.1.1.1.2)
    · exact hdiff_zero 2 2 hchk.1.1.2
    · exact hdiff_zero 2 3 hchk.1.2
    · exact hflip 3 0 (hdiff_zero 0 3 hchk.1.1.1.1.1.1.2)
    · exact hflip 3 1 (hdiff_zero 1 3 hchk.1.1.1.2)
    · exact hflip 3 2 (hdiff_zero 2 3 hchk.1.2)
    · exact hdiff_zero 3 3 hchk.2
  intro s₁ s₂ av E₁ E₂ E₃ H_p H_m c₂p c₁p c₀p c₂m c₁m c₀m z w
  rcases hred1 with ⟨ha₁_monic, _, hb₁_lt, ha₁_dvd⟩
  let β₁ : ℚ := b₁.coeff 1
  let β₀ : ℚ := b₁.coeff 0
  have ha₁_c2 : a₁.coeff 2 = 1 := by
    simpa [hdeg1] using ha₁_monic.coeff_natDegree
  have ha₁_ne : a₁ ≠ 0 := ha₁_monic.ne_zero
  have ha₁_deg : a₁.degree = ((2 : ℕ) : WithBot ℕ) := by
    rw [Polynomial.degree_eq_natDegree ha₁_ne, hdeg1]
  have ha₁_eq : a₁ = Polynomial.X ^ 2 - Polynomial.C s₁ * Polynomial.X + Polynomial.C s₂ := by
    ext n
    rcases lt_or_ge n 3 with hn | hn
    · interval_cases n
      · simp only [s₂, Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_X_pow,
          Polynomial.coeff_C_mul, Polynomial.coeff_X_zero, Polynomial.coeff_C_zero,
          show (0 : ℕ) ≠ 2 by decide, ↓reduceIte, mul_zero, sub_zero, zero_add]
      · simp only [s₁, Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_X_pow,
          Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_C,
          show (1 : ℕ) ≠ 2 by decide, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte, mul_one,
          zero_sub, neg_neg, add_zero]
      · simp only [ha₁_c2, Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_X_pow,
          Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_C,
          show (1 : ℕ) ≠ 2 by decide, show (2 : ℕ) ≠ 0 by decide, ↓reduceIte, mul_zero,
          sub_zero, add_zero]
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
      simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_X_pow,
        Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_C,
        show n ≠ 2 by omega, show (1 : ℕ) ≠ n by omega, show n ≠ 0 by omega,
        ↓reduceIte, mul_zero, sub_zero, add_zero]
  have hav_eq : av = v ^ 2 - s₁ * v + s₂ := by
    dsimp only [av]
    rw [ha₁_eq]
    simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_pow,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  have hb₁_lt2 : b₁.degree < ((2 : ℕ) : WithBot ℕ) := ha₁_deg ▸ hb₁_lt
  have hb₁_cz : ∀ m, 2 ≤ m → b₁.coeff m = 0 :=
    (Polynomial.degree_lt_iff_coeff_zero b₁ 2).mp hb₁_lt2
  have hb₁_eq : b₁ = Polynomial.C β₁ * Polynomial.X + Polynomial.C β₀ := by
    ext n
    rcases lt_or_ge n 2 with hn | hn
    · interval_cases n
      · simp only [β₀, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_zero,
          Polynomial.coeff_C_zero, mul_zero, zero_add]
      · simp only [β₁, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X,
          Polynomial.coeff_C, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte, mul_one, add_zero]
    · rw [hb₁_cz n hn]
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X,
        Polynomial.coeff_C, show (1 : ℕ) ≠ n by omega, show n ≠ 0 by omega,
        ↓reduceIte, mul_zero, add_zero]
  have hb₁_v : b₁.eval v = β₁ * v + β₀ := by
    rw [hb₁_eq]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  let A₁ : ℚ := 5 * s₁ ^ 4 - 15 * s₁ ^ 2 * s₂ - 25 * s₁ ^ 2 + 5 * s₂ ^ 2 + 25 * s₂ + 20
  let A₀ : ℚ := -5 * s₁ ^ 3 * s₂ + 10 * s₁ * s₂ ^ 2 + 25 * s₁ * s₂ + 25
  let R₁ : ℚ := A₁ - s₁ * β₁ ^ 2 - 2 * β₁ * β₀
  let R₀ : ℚ := A₀ + s₂ * β₁ ^ 2 - β₀ ^ 2
  let q_poly : Polynomial ℚ :=
    Polynomial.C 5 * Polynomial.X ^ 3 + Polynomial.C (5 * s₁) * Polynomial.X ^ 2 +
      Polynomial.C (5 * s₁ ^ 2 - 5 * s₂ - 25) * Polynomial.X +
      Polynomial.C (5 * s₁ ^ 3 - 10 * s₁ * s₂ - 25 * s₁ - β₁ ^ 2)
  have hrem_id :
      curvePoly45 ℚ - b₁ ^ 2 - a₁ * q_poly = Polynomial.C R₁ * Polynomial.X + Polynomial.C R₀ := by
    rw [ha₁_eq, hb₁_eq]
    simp only [curvePoly45, polyF45, q_poly, R₁, R₀, A₁, A₀,
      Polynomial.C_add, Polynomial.C_sub, Polynomial.C_mul, Polynomial.C_pow, Polynomial.C_neg,
      map_ofNat]
    ring
  have hrem_dvd : a₁ ∣ Polynomial.C R₁ * Polynomial.X + Polynomial.C R₀ := by
    rw [← hrem_id]
    exact dvd_sub ha₁_dvd (dvd_mul_right a₁ q_poly)
  have hrem_deg : (Polynomial.C R₁ * Polynomial.X + Polynomial.C R₀).degree < a₁.degree := by
    rw [ha₁_deg, Polynomial.degree_lt_iff_coeff_zero]
    intro m hm
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X,
      Polynomial.coeff_C, show (1 : ℕ) ≠ m by omega, show m ≠ 0 by omega,
      ↓reduceIte, mul_zero, add_zero]
  have hrem_zero : Polynomial.C R₁ * Polynomial.X + Polynomial.C R₀ = 0 :=
    Polynomial.eq_zero_of_dvd_of_degree_lt hrem_dvd hrem_deg
  have hR₁ : R₁ = 0 := by
    have h := congrArg (fun p : Polynomial ℚ => p.coeff 1) hrem_zero
    simpa only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X,
      Polynomial.coeff_C, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte, mul_one, add_zero,
      Polynomial.coeff_zero] using h
  have hR₀ : R₀ = 0 := by
    have h := congrArg (fun p : Polynomial ℚ => p.coeff 0) hrem_zero
    simpa only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_zero,
      Polynomial.coeff_C_zero, mul_zero, zero_add, Polynomial.coeff_zero] using h
  let x₄ : ℚ := (1 / 5 : ℚ) * β₁ ^ 2 - s₁ * (s₁ ^ 2 - s₂ - 5)
  let q20 : ℚ := 5 * (x₄ + s₁ * (s₁ ^ 2 - s₂ - 5))
  let q11 : ℚ := A₁ - s₁ * q20
  let q02 : ℚ := A₀ + s₂ * q20
  have hq20 : β₁ ^ 2 = q20 := by dsimp only [q20, x₄]; ring
  have hq11 : 2 * β₁ * β₀ = q11 := by
    dsimp only [q11]
    rw [← hq20]
    dsimp only [R₁] at hR₁
    linarith only [hR₁]
  have hq02 : β₀ ^ 2 = q02 := by
    dsimp only [q02]
    rw [← hq20]
    dsimp only [R₀] at hR₀
    linarith only [hR₀]
  have h_conj1 : a₁ * (Polynomial.X - Polynomial.C v) =
      Polynomial.X ^ 3 - Polynomial.C E₁ * Polynomial.X ^ 2 +
        Polynomial.C E₂ * Polynomial.X - Polynomial.C E₃ := by
    rw [ha₁_eq]
    dsimp only [E₁, E₂, E₃]
    simp only [Polynomial.C_add, Polynomial.C_mul]
    ring
  have hcoeff3 : ∀ (α β γ : ℚ),
      (Polynomial.C α * Polynomial.X ^ 2 + Polynomial.C β * Polynomial.X +
        Polynomial.C γ).coeff 2 = α ∧
      (Polynomial.C α * Polynomial.X ^ 2 + Polynomial.C β * Polynomial.X +
        Polynomial.C γ).coeff 1 = β ∧
      (Polynomial.C α * Polynomial.X ^ 2 + Polynomial.C β * Polynomial.X +
        Polynomial.C γ).coeff 0 = γ := by
    intro α β γ
    refine ⟨?_, ?_, ?_⟩
    · simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        Polynomial.coeff_X, Polynomial.coeff_C, show (1 : ℕ) ≠ 2 by decide,
        show (2 : ℕ) ≠ 0 by decide, ↓reduceIte, mul_one, mul_zero, add_zero]
    · simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        Polynomial.coeff_X, Polynomial.coeff_C, show (1 : ℕ) ≠ 2 by decide,
        show (1 : ℕ) ≠ 0 by decide, ↓reduceIte, mul_zero, mul_one, zero_add, add_zero]
    · simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        Polynomial.coeff_X_zero, Polynomial.coeff_C_zero, show (0 : ℕ) ≠ 2 by decide,
        ↓reduceIte, mul_zero, zero_add]
  let U : ℚ := v * β₁ + β₀
  let V : ℚ := (v ^ 2 + s₂) * β₁ + s₁ * β₀
  have hHp_form : H_p =
      Polynomial.C (-U + y₂) * Polynomial.X ^ 2 +
      Polynomial.C (V - s₁ * y₂) * Polynomial.X +
      Polynomial.C (av * β₀ + s₂ * (y₂ - U)) := by
    dsimp only [H_p, U, V]
    rw [hb₁_v, ha₁_eq, hb₁_eq, hav_eq]
    simp only [Polynomial.C_add, Polynomial.C_sub, Polynomial.C_mul, Polynomial.C_pow,
        Polynomial.C_neg]
    ring
  have hHm_form : H_m =
      Polynomial.C (-U - y₂) * Polynomial.X ^ 2 +
      Polynomial.C (V + s₁ * y₂) * Polynomial.X +
      Polynomial.C (av * β₀ + s₂ * (-y₂ - U)) := by
    dsimp only [H_m, U, V]
    rw [hb₁_v, ha₁_eq, hb₁_eq, hav_eq]
    simp only [Polynomial.C_add, Polynomial.C_sub, Polynomial.C_mul, Polynomial.C_pow,
        Polynomial.C_neg]
    ring
  have hc₂p : c₂p = -U + y₂ := by
    dsimp only [c₂p]; rw [hHp_form]; exact (hcoeff3 _ _ _).1
  have hc₁p : c₁p = V - s₁ * y₂ := by
    dsimp only [c₁p]; rw [hHp_form]; exact (hcoeff3 _ _ _).2.1
  have hc₀p : c₀p = av * β₀ + s₂ * (y₂ - U) := by
    dsimp only [c₀p]; rw [hHp_form]; exact (hcoeff3 _ _ _).2.2
  have hc₂m : c₂m = -U - y₂ := by
    dsimp only [c₂m]; rw [hHm_form]; exact (hcoeff3 _ _ _).1
  have hc₁m : c₁m = V + s₁ * y₂ := by
    dsimp only [c₁m]; rw [hHm_form]; exact (hcoeff3 _ _ _).2.1
  have hc₀m : c₀m = av * β₀ + s₂ * (-y₂ - U) := by
    dsimp only [c₀m]; rw [hHm_form]; exact (hcoeff3 _ _ _).2.2
  have h_conj2 :
      H_p = Polynomial.C c₂p * Polynomial.X ^ 2 + Polynomial.C c₁p * Polynomial.X +
        Polynomial.C c₀p ∧
      H_m = Polynomial.C c₂m * Polynomial.X ^ 2 + Polynomial.C c₁m * Polynomial.X +
        Polynomial.C c₀m := by
    refine ⟨?_, ?_⟩
    · rw [hc₂p, hc₁p, hc₀p]; exact hHp_form
    · rw [hc₂m, hc₁m, hc₀m]; exact hHm_form
  have hcop : IsCoprime a₁ (Polynomial.X - Polynomial.C v) := by
    refine ⟨Polynomial.C av⁻¹, -Polynomial.C av⁻¹ * (Polynomial.X - Polynomial.C (s₁ - v)), ?_⟩
    have hbez : a₁ - (Polynomial.X - Polynomial.C v) * (Polynomial.X - Polynomial.C (s₁ - v)) =
        Polynomial.C av := by
      rw [ha₁_eq, hav_eq]
      simp only [Polynomial.C_add, Polynomial.C_sub, Polynomial.C_mul, Polynomial.C_pow]
      ring
    have hinv : Polynomial.C av⁻¹ * Polynomial.C av = (1 : Polynomial ℚ) := by
      rw [← Polynomial.C_mul, inv_mul_cancel₀ hav, map_one]
    calc
      Polynomial.C av⁻¹ * a₁ + (-Polynomial.C av⁻¹ * (Polynomial.X - Polynomial.C (s₁ -
        v))) * (Polynomial.X - Polynomial.C v)
          = Polynomial.C av⁻¹ * (a₁ - (Polynomial.X - Polynomial.C v) * (Polynomial.X -
            Polynomial.C (s₁ - v))) := by ring
      _ = Polynomial.C av⁻¹ * Polynomial.C av := by rw [hbez]
      _ = 1 := hinv
  have ha₁_Hp : a₁ ∣ H_p - Polynomial.C av * b₁ :=
    ⟨Polynomial.C (y₂ - b₁.eval v), by dsimp only [H_p]; ring⟩
  have hx_Hp : (Polynomial.X - Polynomial.C v) ∣ H_p - Polynomial.C av * Polynomial.C y₂ := by
    rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def]
    dsimp only [H_p, av]
    simp only [Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]
    ring
  have hA_Hp : a₁ * (Polynomial.X - Polynomial.C v) ∣ Polynomial.C (av ^ 2) * curvePoly45 ℚ -
      H_p ^ 2 := by
    apply hcop.mul_dvd
    · have hfac : Polynomial.C (av ^ 2) * curvePoly45 ℚ - H_p ^ 2 =
          Polynomial.C (av ^ 2) * (curvePoly45 ℚ - b₁ ^ 2) -
            (H_p - Polynomial.C av * b₁) * (H_p + Polynomial.C av * b₁) := by
        rw [Polynomial.C_pow]; ring
      rw [hfac]
      exact dvd_sub (dvd_mul_of_dvd_right ha₁_dvd _) (dvd_mul_of_dvd_left ha₁_Hp _)
    · rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def]
      have hHp_ev : H_p.eval v = av * y₂ := by
        dsimp only [H_p, av]
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]
        ring
      simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C,
        hHp_ev, ← hy2]
      ring
  have ha₁_Hm : a₁ ∣ H_m - Polynomial.C av * b₁ :=
    ⟨Polynomial.C (-y₂ - b₁.eval v), by dsimp only [H_m]; ring⟩
  have hx_Hm : (Polynomial.X - Polynomial.C v) ∣ H_m - Polynomial.C av * (-Polynomial.C y₂) := by
    rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def]
    dsimp only [H_m, av]
    simp only [Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_neg,
      Polynomial.eval_C]
    ring
  have hA_Hm : a₁ * (Polynomial.X - Polynomial.C v) ∣ Polynomial.C (av ^ 2) * curvePoly45 ℚ -
      H_m ^ 2 := by
    apply hcop.mul_dvd
    · have hfac : Polynomial.C (av ^ 2) * curvePoly45 ℚ - H_m ^ 2 =
          Polynomial.C (av ^ 2) * (curvePoly45 ℚ - b₁ ^ 2) -
            (H_m - Polynomial.C av * b₁) * (H_m + Polynomial.C av * b₁) := by
        rw [Polynomial.C_pow]; ring
      rw [hfac]
      exact dvd_sub (dvd_mul_of_dvd_right ha₁_dvd _) (dvd_mul_of_dvd_left ha₁_Hm _)
    · rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def]
      have hHm_ev : H_m.eval v = -(av * y₂) := by
        dsimp only [H_m, av]
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]
        ring
      simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C,
        hHm_ev, neg_sq, ← hy2]
      ring
  have h_conj5 : ∀ i j : Fin 4,
      z i * w j + z j * w i =
        2 * (25 * av ^ 2) * rkummerBiquad45 i j (rkummerRat45 a₁ b₁) ![0, 1, v, v ^ 2] := by
    let F_v : ℚ := 5 * (v ^ 5 - 5 * v ^ 3 + 4 * v + 5)
    let av₀ : ℚ := v ^ 2 - s₁ * v + s₂
    have hav₀ : av = av₀ := hav_eq
    have hy2' : y₂ ^ 2 = F_v := by
      dsimp only [F_v]
      rw [hy2]
      simp only [curvePoly45, polyF45, Polynomial.eval_mul, Polynomial.eval_add,
          Polynomial.eval_sub,
        Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_ofNat]
    let A_vec : Fin 4 → ℚ :=
      ![5 * av₀ ^ 2, U ^ 2 + F_v - 5 * av₀ ^ 2 * E₁,
        -25 * av₀ ^ 2 + 2 * (U * V) + (2 * s₁ - E₁) * F_v -
          E₁ * (U ^ 2 - 5 * av₀ ^ 2 * E₁) - 5 * av₀ ^ 2 * E₂,
        5 * E₁ * E₂ * av₀ ^ 2 - E₂ * U ^ 2 + V ^ 2 + (s₁ ^ 2 - E₂) * F_v]
    let α : Fin 4 → ℚ := ![0, v, s₂, s₂ * (s₁ - v)]
    let γ : Fin 4 → ℚ := ![0, 1, s₁ - v, s₁ ^ 2 - s₁ * v - s₂]
    let B_vec : Fin 4 → ℚ := fun i => -2 * (α i * β₁ + γ i * β₀)
    have hz_split : ∀ i : Fin 4, z i = A_vec i + B_vec i * y₂ := by
      intro i
      fin_cases i <;>
        dsimp only [z, A_vec, B_vec, α, γ] <;>
        simp only [hfin0, hfin1, hfin2, hfin3, hvec0, hvec1, hvec2, hvec3] <;>
        rw [hav₀]
      · ring
      · rw [hc₂p]; dsimp only [U]; linear_combination 1 * hy2'
      · rw [hc₂p, hc₁p]; dsimp only [E₁, U, V]; linear_combination (2 * s₁ - (s₁ + v)) * hy2'
      · rw [hc₂p, hc₁p]; dsimp only [E₂, U, V]; linear_combination (s₁ ^ 2 - (s₂ + s₁ * v)) * hy2'
    have hw_split : ∀ i : Fin 4, w i = A_vec i - B_vec i * y₂ := by
      intro i
      fin_cases i <;>
        dsimp only [w, A_vec, B_vec, α, γ] <;>
        simp only [hfin0, hfin1, hfin2, hfin3, hvec0, hvec1, hvec2, hvec3] <;>
        rw [hav₀]
      · ring
      · rw [hc₂m]; dsimp only [U]; linear_combination 1 * hy2'
      · rw [hc₂m, hc₁m]; dsimp only [E₁, U, V]; linear_combination (2 * s₁ - (s₁ + v)) * hy2'
      · rw [hc₂m, hc₁m]; dsimp only [E₂, U, V]; linear_combination (s₁ ^ 2 - (s₂ + s₁ * v)) * hy2'
    let U2_lin : ℚ := v ^ 2 * q20 + v * q11 + q02
    let twoUV_lin : ℚ := 2 * v * (v ^ 2 + s₂) * q20 + (v ^ 2 + s₂ + s₁ * v) * q11 + 2 * s₁ * q02
    let V2_lin : ℚ := (v ^ 2 + s₂) ^ 2 * q20 + s₁ * (v ^ 2 + s₂) * q11 + s₁ ^ 2 * q02
    have hU2 : U ^ 2 = U2_lin := by
      dsimp only [U, U2_lin]; rw [← hq20, ← hq11, ← hq02]; ring
    have h2UV : 2 * (U * V) = twoUV_lin := by
      dsimp only [U, V, twoUV_lin]; rw [← hq20, ← hq11, ← hq02]; ring
    have hV2 : V ^ 2 = V2_lin := by
      dsimp only [V, V2_lin]; rw [← hq20, ← hq11, ← hq02]; ring
    let A_lin : Fin 4 → ℚ :=
      ![5 * av₀ ^ 2, U2_lin + F_v - 5 * av₀ ^ 2 * E₁,
        -25 * av₀ ^ 2 + twoUV_lin + (2 * s₁ - E₁) * F_v -
          E₁ * (U2_lin - 5 * av₀ ^ 2 * E₁) - 5 * av₀ ^ 2 * E₂,
        5 * E₁ * E₂ * av₀ ^ 2 - E₂ * U2_lin + V2_lin + (s₁ ^ 2 - E₂) * F_v]
    let BB_lin : Fin 4 → Fin 4 → ℚ := fun i j =>
      4 * (α i * α j) * q20 + 2 * (α i * γ j + α j * γ i) * q11 + 4 * (γ i * γ j) * q02
    have hA_lin : ∀ i : Fin 4, A_vec i = A_lin i := by
      intro i
      fin_cases i <;>
        dsimp only [A_vec, A_lin] <;>
        simp only [hfin0, hfin1, hfin2, hfin3, hvec0, hvec1, hvec2, hvec3]
      · rw [hU2]
      · rw [hU2, h2UV]
      · rw [hU2, hV2]
    have hBB_lin : ∀ i j : Fin 4, B_vec i * B_vec j = BB_lin i j := by
      intro i j
      dsimp only [B_vec, BB_lin]
      rw [← hq20, ← hq11, ← hq02]
      ring
    have hrat1 : rkummerRat45 a₁ b₁ = ![1, s₁, s₂, x₄] := by
      simp only [rkummerRat45, hdeg1, OfNat.ofNat_ne_zero, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte]
      rfl
    intro i j
    have hzw : z i * w j + z j * w i = 2 * (A_lin i * A_lin j - F_v * BB_lin i j) := by
      rw [hz_split i, hw_split j, hz_split j, hw_split i, hA_lin i, hA_lin j]
      have hB := hBB_lin i j
      calc
        (A_lin i + B_vec i * y₂) * (A_lin j - B_vec j * y₂) +
            (A_lin j + B_vec j * y₂) * (A_lin i - B_vec i * y₂)
            = 2 * (A_lin i * A_lin j - (B_vec i * B_vec j) * y₂ ^ 2) := by ring
        _ = 2 * (A_lin i * A_lin j - F_v * BB_lin i j) := by rw [hy2', hB]; ring
    rw [hzw, hrat1, hav₀]
    exact h_biquad_poly s₁ s₂ v x₄ i j
  exact ⟨h_conj1, h_conj2, ⟨ha₁_Hp, hx_Hp, hA_Hp⟩, ⟨ha₁_Hm, hx_Hm, hA_Hm⟩, h_conj5⟩

end SingmastersConjecture
