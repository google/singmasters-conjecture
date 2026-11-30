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

@[expose] public section

namespace SingmastersConjecture

abbrev sr2a_NN := ℕ × ℕ

def sr2a_nnAdd : sr2a_NN → sr2a_NN → sr2a_NN
  | (a1, a2), (b1, b2) => (a1 + b1, a2 + b2)
def sr2a_nnNeg : sr2a_NN → sr2a_NN
  | (a1, a2) => (a2, a1)
def sr2a_nnSub : sr2a_NN → sr2a_NN → sr2a_NN
  | (a1, a2), (b1, b2) => (a1 + b2, a2 + b1)
def sr2a_nnMul : sr2a_NN → sr2a_NN → sr2a_NN
  | (a1, a2), (b1, b2) => (a1 * b1 + a2 * b2, a1 * b2 + a2 * b1)
def sr2a_nnScP (c : ℕ) : sr2a_NN → sr2a_NN
  | (a1, a2) => (c * a1, c * a2)
def sr2a_nnScN (c : ℕ) : sr2a_NN → sr2a_NN
  | (a1, a2) => (c * a2, c * a1)
def sr2a_nnPow (a : sr2a_NN) : ℕ → sr2a_NN
  | 0 => (1, 0)
  | n + 1 => sr2a_nnMul a (sr2a_nnPow a n)
def sr2a_nnEq : sr2a_NN → sr2a_NN → Bool
  | (a1, a2), (b1, b2) => Nat.beq (a1 + b2) (a2 + b1)
def sr2a_nnInt (a : sr2a_NN) : ℤ := (a.1 : ℤ) - (a.2 : ℤ)

abbrev sr2a_PC := sr2a_NN × ℕ × ℕ × ℕ

abbrev sr2a_Ops (α : Type) :=
  (ℕ → α) × (ℕ → α) × α × α × (α → α) × (α → α → α) × (α → α → α) × (α → α → α) ×
  (ℕ → α → α) × (ℕ → α → α) × (α → ℕ → α)

def sr2a_cstP {α : Type} (O : sr2a_Ops α) : ℕ → α := O.1
def sr2a_cstN {α : Type} (O : sr2a_Ops α) : ℕ → α := O.2.1
def sr2a_vR {α : Type} (O : sr2a_Ops α) : α := O.2.2.1
def sr2a_vT {α : Type} (O : sr2a_Ops α) : α := O.2.2.2.1
def sr2a_neg {α : Type} (O : sr2a_Ops α) : α → α := O.2.2.2.2.1
def sr2a_add {α : Type} (O : sr2a_Ops α) : α → α → α := O.2.2.2.2.2.1
def sr2a_sub {α : Type} (O : sr2a_Ops α) : α → α → α := O.2.2.2.2.2.2.1
def sr2a_mul {α : Type} (O : sr2a_Ops α) : α → α → α := O.2.2.2.2.2.2.2.1
def sr2a_scP {α : Type} (O : sr2a_Ops α) : ℕ → α → α := O.2.2.2.2.2.2.2.2.1
def sr2a_scN {α : Type} (O : sr2a_Ops α) : ℕ → α → α := O.2.2.2.2.2.2.2.2.2.1
def sr2a_pow {α : Type} (O : sr2a_Ops α) : α → ℕ → α := O.2.2.2.2.2.2.2.2.2.2

def sr2a_pcOps (vr vt : ℕ) : sr2a_Ops sr2a_PC :=
  (fun n => ((n, 0), 0, 0, n),
   fun n => ((0, n), 0, 0, n),
   ((vr, 0), 1, 0, 1),
   ((vt, 0), 0, 1, 1),
   fun (a1, a2, a3, a4) => (sr2a_nnNeg a1, a2, a3, a4),
   fun (a1, a2, a3, a4) (b1, b2, b3, b4) => (sr2a_nnAdd a1 b1, max a2 b2, max a3 b3, a4 + b4),
   fun (a1, a2, a3, a4) (b1, b2, b3, b4) => (sr2a_nnSub a1 b1, max a2 b2, max a3 b3, a4 + b4),
   fun (a1, a2, a3, a4) (b1, b2, b3, b4) => (sr2a_nnMul a1 b1, a2 + b2, a3 + b3, a4 * b4),
   fun c (a1, a2, a3, a4) => (sr2a_nnScP c a1, a2, a3, c * a4),
   fun c (a1, a2, a3, a4) => (sr2a_nnScN c a1, a2, a3, c * a4),
   fun (a1, a2, a3, a4) n => (sr2a_nnPow a1 n, n * a2, n * a3, a4 ^ n))

def sr2a_qAdd {α : Type} (O : sr2a_Ops α) : α × α → α × α → α × α
  | (x1, x2), (y1, y2) => (sr2a_add O x1 y1, sr2a_add O x2 y2)
def sr2a_qNeg {α : Type} (O : sr2a_Ops α) : α × α → α × α
  | (x1, x2) => (sr2a_neg O x1, sr2a_neg O x2)
def sr2a_qSub {α : Type} (O : sr2a_Ops α) : α × α → α × α → α × α
  | (x1, x2), (y1, y2) => (sr2a_sub O x1 y1, sr2a_sub O x2 y2)
def sr2a_qScP {α : Type} (O : sr2a_Ops α) (c : ℕ) : α × α → α × α
  | (x1, x2) => (sr2a_scP O c x1, sr2a_scP O c x2)
def sr2a_qScN {α : Type} (O : sr2a_Ops α) (c : ℕ) : α × α → α × α
  | (x1, x2) => (sr2a_scN O c x1, sr2a_scN O c x2)
def sr2a_qMul {α : Type} (O : sr2a_Ops α) (p2 : α) : α × α → α × α → α × α
  | (x1, x2), (y1, y2) =>
    (sr2a_add O (sr2a_mul O x1 y1) (sr2a_mul O (sr2a_mul O x2 y2) p2),
     sr2a_add O (sr2a_mul O x1 y2) (sr2a_mul O x2 y1))

def sr2a_hornerR {α : Type} (O : sr2a_Ops α) : List (Bool × ℕ) → α
  | [] => sr2a_cstP O 0
  | (false, n) :: cs => sr2a_add O (sr2a_cstP O n) (sr2a_mul O (sr2a_vR O) (sr2a_hornerR O cs))
  | (true, n) :: cs => sr2a_add O (sr2a_cstN O n) (sr2a_mul O (sr2a_vR O) (sr2a_hornerR O cs))

def sr2a_symPairQ {α : Type} (O : sr2a_Ops α) (p2 : α) (X Y : Fin 4 →
  α × α) (a b c d : Fin 4) : α × α :=
  sr2a_qAdd O (sr2a_qMul O p2 (sr2a_qMul O p2 (X a) (X b)) (sr2a_qMul O p2 (Y c) (Y d)))
              (sr2a_qMul O p2 (sr2a_qMul O p2 (X c) (X d)) (sr2a_qMul O p2 (Y a) (Y b)))

def sr2a_diagPairQ {α : Type} (O : sr2a_Ops α) (p2 : α) (X Y : Fin 4 →
  α × α) (a b : Fin 4) : α × α :=
  sr2a_qMul O p2 (sr2a_qMul O p2 (X a) (X b)) (sr2a_qMul O p2 (Y a) (Y b))

abbrev sr2a_BTerm := Bool × Bool × Fin 4 × Fin 4 × Fin 4 × Fin 4 × ℕ

def sr2a_evalBTerms {α : Type} (O : sr2a_Ops α) (p2 : α) (X Y : Fin 4 → α × α) : List sr2a_BTerm →
  α × α
  | [] => (sr2a_cstP O 0, sr2a_cstP O 0)
  | (false, false, a, b, c, d, k) :: ts =>
    sr2a_qAdd O (sr2a_qScP O k (sr2a_symPairQ O p2 X Y a b c d)) (sr2a_evalBTerms O p2 X Y ts)
  | (false, true, a, b, c, d, k) :: ts =>
    sr2a_qAdd O (sr2a_qScN O k (sr2a_symPairQ O p2 X Y a b c d)) (sr2a_evalBTerms O p2 X Y ts)
  | (true, false, a, b, _, _, k) :: ts =>
    sr2a_qAdd O (sr2a_qScP O k (sr2a_diagPairQ O p2 X Y a b)) (sr2a_evalBTerms O p2 X Y ts)
  | (true, true, a, b, _, _, k) :: ts =>
    sr2a_qAdd O (sr2a_qScN O k (sr2a_diagPairQ O p2 X Y a b)) (sr2a_evalBTerms O p2 X Y ts)

def sr2a_evalBTermsRat (X Y : Fin 4 → ℚ) : List sr2a_BTerm → ℚ
  | [] => 0
  | (false, false, a, b, c, d, k) :: ts =>
    (k : ℚ) * rkummerSymPair45 X Y a b c d + sr2a_evalBTermsRat X Y ts
  | (false, true, a, b, c, d, k) :: ts =>
    -((k : ℚ) * rkummerSymPair45 X Y a b c d) + sr2a_evalBTermsRat X Y ts
  | (true, false, a, b, _, _, k) :: ts =>
    (k : ℚ) * rkummerDiagPair45 X Y a b + sr2a_evalBTermsRat X Y ts
  | (true, true, a, b, _, _, k) :: ts =>
    -((k : ℚ) * rkummerDiagPair45 X Y a b) + sr2a_evalBTermsRat X Y ts

def sr2a_b00 : List sr2a_BTerm :=
  [(false,false,0,0,3,3,1),(false,true,0,1,2,3,2),(false,false,0,2,1,3,2),(true,true,0,3,0,0,2),
  (false,false,1,1,2,2,1),(true,true,1,2,0,0,2)]
def sr2a_b01 : List sr2a_BTerm :=
  [(false,false,0,0,1,1,10),(false,false,0,0,1,2,8),(false,true,0,0,2,3,5),(true,true,0,1,0,0,20),
  (false,true,0,1,0,2,8),(false,true,0,1,2,2,5),(false,false,0,1,3,3,1),(false,false,0,2,0,3,5),
  (false,false,0,2,1,2,5),(false,true,0,2,2,3,2),(false,true,0,3,1,3,1),(false,false,0,3,2,2,2),
  (false,false,1,1,2,3,1),(false,true,1,2,1,3,1)]
def sr2a_b02 : List sr2a_BTerm :=
  [(true,true,0,0,0,0,16),(false,true,0,0,0,1,50),(false,true,0,0,0,2,20),(false,false,0,0,0,3,10),
  (false,true,0,0,1,2,10),(false,true,0,0,2,2,4),(false,false,0,1,0,3,4),(false,false,0,1,1,1,10),
  (false,false,0,1,1,2,4),(true,true,0,2,0,0,25),(false,false,0,2,1,1,4),(false,true,0,2,1,3,5),
  (false,true,0,2,2,2,5),(false,false,0,2,3,3,1),(false,false,0,3,2,3,1),(false,false,1,2,2,3,1),
  (true,true,1,3,0,0,1),(true,true,2,2,0,0,1)]
def sr2a_b03 : List sr2a_BTerm :=
  [(true,false,0,0,0,0,250),(false,false,0,0,0,1,32),(false,false,0,0,0,2,100),(false,true,0,0,0,3,
  20),(false,true,0,0,1,3,10),(false,false,0,0,2,2,10),(true,false,0,1,0,0,100),(false,false,0,1,0,
  2,20),(false,true,0,1,0,3,30),(false,true,0,1,1,2,10),(false,true,0,1,1,3,4),(true,false,0,2,0,0,
  20),(false,true,0,2,0,3,8),(false,true,0,2,1,1,10),(false,true,0,2,1,2,8),(false,false,0,2,2,3,5),
  (false,false,0,3,3,3,1),(true,false,1,1,0,0,10),(false,false,1,1,1,2,4),(false,true,1,2,2,2,5),
  (false,true,1,3,2,3,1),(false,false,2,2,2,3,2)]
def sr2a_b11 : List sr2a_BTerm :=
  [(true,false,0,0,0,0,32),(false,false,0,0,0,1,100),(false,false,0,0,0,2,40),(false,true,0,0,0,3,
  20),(false,true,0,0,1,2,20),(false,true,0,0,1,3,8),(false,false,0,0,2,2,17),(false,false,0,1,0,2,
  40),(false,true,0,1,1,1,20),(false,true,0,1,1,2,16),(false,false,0,1,2,3,10),(true,false,0,2,0,0,
  32),(false,true,0,2,1,3,10),(false,false,0,2,2,2,10),(false,false,0,3,1,2,10),(false,true,0,3,2,3,
  4),(false,false,1,1,3,3,1),(false,true,1,3,2,2,2),(true,false,2,2,0,0,2)]
def sr2a_b12 : List sr2a_BTerm :=
  [(false,true,0,0,1,1,50),(false,true,0,0,1,2,20),(false,false,0,0,1,3,10),(false,false,0,0,2,2,
  10),(false,false,0,0,2,3,8),(true,false,0,1,0,0,100),(false,false,0,1,0,2,20),(false,true,0,1,0,3,
  10),(false,false,0,1,1,2,10),(false,true,0,1,1,3,4),(false,false,0,1,2,2,8),(true,true,0,2,0,0,
  20),(false,true,0,2,0,3,8),(false,true,0,2,1,1,10),(false,true,0,2,1,2,8),(false,false,0,2,2,3,5),
  (false,false,0,3,1,1,4),(false,true,0,3,2,2,5),(false,false,1,2,3,3,1),(false,true,1,3,2,3,1)]
def sr2a_b13 : List sr2a_BTerm :=
  [(true,false,0,0,0,0,280),(false,false,0,0,0,1,330),(false,false,0,0,0,2,64),(false,true,0,0,0,3,
  100),(false,true,0,0,1,3,20),(false,false,0,0,2,2,20),(true,false,0,1,0,0,32),(false,false,0,1,0,
  2,200),(false,true,0,1,0,3,20),(false,true,0,1,1,1,50),(false,true,0,1,1,2,20),(false,false,0,1,2,
  2,20),(false,false,0,1,2,3,8),(true,false,0,2,0,0,35),(false,true,0,2,0,3,20),(false,false,0,2,1,
  2,20),(false,true,0,2,1,3,25),(false,false,0,2,2,2,16),(true,false,0,3,0,0,8),(false,false,0,3,1,
  1,10),(false,false,0,3,1,2,8),(false,true,0,3,2,3,5),(false,false,1,1,1,2,10),(false,false,1,1,1,
  3,4),(true,false,1,2,0,0,8),(false,true,1,2,2,3,5),(true,true,1,3,0,0,5),(false,true,1,3,2,2,5),
  (false,false,1,3,3,3,1),(true,false,2,2,0,0,5),(true,false,2,3,0,0,2)]
def sr2a_b22 : List sr2a_BTerm :=
  [(false,false,0,0,1,1,16),(false,false,0,0,1,2,100),(false,true,0,0,2,3,20),(true,true,0,1,0,0,
  32),(false,true,0,1,0,2,100),(false,false,0,1,1,3,20),(false,true,0,1,2,2,20),(false,false,0,2,0,
  3,20),(false,false,0,2,1,2,20),(false,false,0,2,1,3,8),(false,true,0,3,1,1,20),(false,true,0,3,1,
  2,8),(false,false,2,2,3,3,1),(true,true,2,3,0,0,2)]
def sr2a_b23 : List sr2a_BTerm :=
  [(true,true,0,0,0,0,400),(false,true,0,0,0,1,280),(false,true,0,0,0,2,330),(false,false,0,0,0,3,
  32),(false,false,0,0,1,3,50),(false,true,0,0,2,2,50),(true,true,0,1,0,0,80),(false,true,0,1,0,2,
  32),(false,false,0,1,0,3,100),(false,false,0,1,1,1,16),(false,false,0,1,1,2,100),(false,true,0,1,
  2,3,20),(true,true,0,2,0,0,200),(false,false,0,2,0,3,20),(false,false,0,2,1,1,50),(false,false,0,
  2,1,2,20),(false,true,0,2,2,2,20),(false,true,0,2,2,3,8),(true,true,0,3,0,0,30),(false,true,0,3,1,
  2,10),(false,true,0,3,1,3,4),(false,true,1,1,1,3,10),(false,false,1,1,2,2,10),(true,false,1,2,0,0,
  10),(false,true,1,2,1,3,4),(false,false,1,2,2,2,8),(false,true,2,2,2,3,5),(false,false,2,3,3,3,1)]
def sr2a_b33 : List sr2a_BTerm :=
  [(true,false,0,0,0,0,2272),(false,false,0,0,0,1,800),(false,false,0,0,0,2,560),(false,true,0,0,0,
  3,500),(false,true,0,0,1,3,32),(false,false,0,0,2,2,32),(true,false,0,1,0,0,560),(false,false,0,1,
  0,2,660),(false,true,0,1,0,3,64),(false,true,0,1,1,3,100),(false,false,0,1,2,2,100),(true,false,0,
  2,0,0,128),(false,true,0,2,0,3,200),(false,true,0,2,1,3,40),(false,false,0,2,2,2,40),(true,false,
  0,3,0,0,40),(false,false,0,3,1,3,20),(false,true,0,3,2,2,20),(true,false,1,1,0,0,16),(false,false,
  1,1,1,2,100),(false,true,1,1,2,3,20),(true,false,1,2,0,0,40),(false,true,1,2,1,3,20),(false,true,
  1,2,2,2,20),(false,true,1,2,2,3,16),(false,true,1,3,2,2,8),(true,false,2,2,0,0,17),(true,false,2,
  3,0,0,10),(true,false,3,3,0,0,1)]

def sr2a_biquadQ {α : Type} (O : sr2a_Ops α) (p2 : α) (i j : Fin 4) (X Y : Fin 4 → α × α) : α × α :=
  match i, j with
  | 0, 0 => sr2a_evalBTerms O p2 X Y sr2a_b00
  | 0, 1 | 1, 0 => sr2a_evalBTerms O p2 X Y sr2a_b01
  | 0, 2 | 2, 0 => sr2a_evalBTerms O p2 X Y sr2a_b02
  | 0, 3 | 3, 0 => sr2a_evalBTerms O p2 X Y sr2a_b03
  | 1, 1 => sr2a_evalBTerms O p2 X Y sr2a_b11
  | 1, 2 | 2, 1 => sr2a_evalBTerms O p2 X Y sr2a_b12
  | 1, 3 | 3, 1 => sr2a_evalBTerms O p2 X Y sr2a_b13
  | 2, 2 => sr2a_evalBTerms O p2 X Y sr2a_b22
  | 2, 3 | 3, 2 => sr2a_evalBTerms O p2 X Y sr2a_b23
  | 3, 3 => sr2a_evalBTerms O p2 X Y sr2a_b33

abbrev sr2a_Out (α : Type) := List ((α × α) × (α × α))


abbrev sr2a_S1 (α : Type) := α × α × α × α × α × α × α × α × α
def sr2a_evalS1 {α : Type} (O : sr2a_Ops α) : sr2a_S1 α :=
  let u := sr2a_add O (sr2a_vR O) (sr2a_vT O)
  let fr :=
      sr2a_add O (sr2a_sub O (sr2a_pow O (sr2a_vR O) 5) (sr2a_scP O 5 (sr2a_pow O (sr2a_vR O) 3)))
      (sr2a_add O (sr2a_scP O 4 (sr2a_vR O)) (sr2a_cstP O 5))
  let fu :=
      sr2a_add O (sr2a_sub O (sr2a_pow O u 5) (sr2a_scP O 5 (sr2a_pow O u 3))) (sr2a_add O (sr2a_scP
      O 4 u) (sr2a_cstP O 5))
  let fpr :=
      sr2a_add O (sr2a_sub O (sr2a_scP O 5 (sr2a_pow O (sr2a_vR O) 4)) (sr2a_scP O 15 (sr2a_pow O
      (sr2a_vR O) 2))) (sr2a_cstP O 4)
  let fppr := sr2a_sub O (sr2a_scP O 20 (sr2a_pow O (sr2a_vR O) 3)) (sr2a_scP O 30 (sr2a_vR O))
  let frfu := sr2a_mul O fr fu
  let p2 := sr2a_scP O 25 frfu
  let q2 := sr2a_sub O (sr2a_scP O 2 (sr2a_mul O fr fppr)) (sr2a_pow O fpr 2)
  let l2u :=
      sr2a_add O (sr2a_add O (sr2a_scP O 8 (sr2a_pow O fr 2)) (sr2a_scP O 4 (sr2a_mul O (sr2a_mul O
      fr fpr) (sr2a_vT O)))) (sr2a_mul O q2 (sr2a_pow O (sr2a_vT O) 2))
  (u, fr, fu, fpr, fppr, frfu, p2, q2, l2u)

abbrev sr2a_S2 (α : Type) := α × α × α × α × α × α × α × α × α × α
def sr2a_evalS2 {α : Type} (O : sr2a_Ops α) (s1 : sr2a_S1 α) : sr2a_S2 α :=
  let u := s1.1; let fr := s1.2.1; let fpr := s1.2.2.2.1; let q2 := s1.2.2.2.2.2.2.2.1; let l2u :=
      s1.2.2.2.2.2.2.2.2
  let a3 := sr2a_neg O l2u
  let B3 := sr2a_scP O 8 fr
  let a2 :=
      sr2a_add O (sr2a_mul O (sr2a_pow O (sr2a_vT O) 3) q2) (sr2a_scP O 3 (sr2a_mul O (sr2a_vR O)
      l2u))
  let B2 := sr2a_scN O 24 (sr2a_mul O (sr2a_vR O) fr)
  let a1 :=
      sr2a_sub O (sr2a_sub O (sr2a_scP O 4 (sr2a_mul O (sr2a_mul O (sr2a_pow O (sr2a_vT O) 3) fr)
      fpr)) (sr2a_scP O 2 (sr2a_mul O (sr2a_mul O (sr2a_pow O (sr2a_vT O) 3) (sr2a_vR O)) q2)))
      (sr2a_scP O 3 (sr2a_mul O (sr2a_pow O (sr2a_vR O) 2) l2u))
  let B1 := sr2a_scP O 24 (sr2a_mul O (sr2a_pow O (sr2a_vR O) 2) fr)
  let E1 := sr2a_add O (sr2a_scP O 3 (sr2a_vR O)) u
  let E2 :=
      sr2a_add O (sr2a_scP O 3 (sr2a_pow O (sr2a_vR O) 2)) (sr2a_scP O 3 (sr2a_mul O (sr2a_vR O) u))
  let wqYr :=
      sr2a_add O (sr2a_hornerR O
      [(false,80),(false,16),(true,600),(true,200),(false,300),(false,61),(false,0),(false,30),
      (false,0),(true,15)])
    (sr2a_mul O u (sr2a_hornerR O
      [(false,48),(false,300),(true,120),(true,200),(false,335),(false,0),(true,190),(false,0),
      (false,35)]))
  let wqYu :=
      sr2a_add O (sr2a_hornerR O
      [(true,80),(true,48),(false,600),(false,440),(true,300),(true,591),(false,0),(false,270),
      (false,0),(true,35)])
    (sr2a_mul O u (sr2a_hornerR O
      [(true,16),(true,300),(true,120),(false,200),(false,195),(false,0),(true,110),(false,0),
      (false,15)]))
  (a3, B3, a2, B2, a1, B1, E1, E2, wqYr, wqYu)

def sr2a_prod125 {α : Type} (O : sr2a_Ops α) (frfu ai Bi aj Bj : α) : α × α :=
  (sr2a_scP O 5 (sr2a_add O (sr2a_mul O ai aj) (sr2a_mul O (sr2a_mul O Bi Bj) frfu)),
   sr2a_add O (sr2a_mul O ai Bj) (sr2a_mul O aj Bi))

abbrev sr2a_S3 (α : Type) :=
  (α × α) × (α × α) × (α × α) × (α × α) × (α × α) × (α × α) × (α × α) × (α × α) ×
  (α × α) × (α × α) × (α × α) × (α × α) × (α × α) × (α × α)
def sr2a_evalS3 {α : Type} (O : sr2a_Ops α) (s1 : sr2a_S1 α) (s2 : sr2a_S2 α) : sr2a_S3 α :=
  let fr := s1.2.1; let fu := s1.2.2.1; let frfu := s1.2.2.2.2.2.1; let p2 := s1.2.2.2.2.2.2.1
  let a3 := s2.1; let B3 := s2.2.1; let a2 := s2.2.2.1; let B2 := s2.2.2.2.1
  let a1 := s2.2.2.2.2.1; let B1 := s2.2.2.2.2.2.1; let E1 := s2.2.2.2.2.2.2.1
  let E2 := s2.2.2.2.2.2.2.2.1; let wqYr := s2.2.2.2.2.2.2.2.2.1; let wqYu := s2.2.2.2.2.2.2.2.2.2
  let c33 := sr2a_prod125 O frfu a3 B3 a3 B3
  let c32 := sr2a_prod125 O frfu a3 B3 a2 B2
  let c22 := sr2a_prod125 O frfu a2 B2 a2 B2
  let c31 := sr2a_prod125 O frfu a3 B3 a1 B1
  let c12 := sr2a_prod125 O frfu a1 B1 a2 B2
  let qE1 : α × α := (E1, sr2a_cstP O 0)
  let qE2 : α × α := (E2, sr2a_cstP O 0)
  let d64 := sr2a_scP O 64 (sr2a_mul O (sr2a_pow O fr 3) (sr2a_pow O (sr2a_vT O) 6))
  let qD64 : α × α := (d64, sr2a_cstP O 0)
  let z0 := c33
  let z1 :=
      sr2a_qSub O (sr2a_qSub O (sr2a_qScP O 5 qD64) (sr2a_qScP O 2 c32)) (sr2a_qMul O p2 qE1 c33)
  let z2 :=
      sr2a_qSub O (sr2a_qSub O (sr2a_qAdd O c22 (sr2a_qScP O 2 c31)) (sr2a_qMul O p2 qE1 z1))
      (sr2a_qMul O p2 qE2 c33)
  let wsq : α × α :=
      (sr2a_add O (sr2a_scP O 5 (sr2a_mul O (sr2a_pow O wqYr 2) fr)) (sr2a_scP O 5 (sr2a_mul O
      (sr2a_pow O wqYu 2) fu)), sr2a_scP O 2 (sr2a_mul O wqYr wqYu))
  let rest :=
      sr2a_qAdd O (sr2a_qSub O (sr2a_qAdd O (sr2a_qSub O (sr2a_qAdd O (sr2a_qSub O (sr2a_qSub O
    (sr2a_qNeg O (sr2a_qMul O p2 (sr2a_qMul O p2 qE1 qE2) c33)) (sr2a_qMul O p2 qE1 c22))
    (sr2a_qScP O 5 (sr2a_qMul O p2 qE1 c33))) (sr2a_qScP O 5 (sr2a_qMul O p2 qE2 qD64)))
    (sr2a_qScP O 4 (sr2a_qMul O p2 qE2 c32))) (sr2a_qScP O 25 qD64)) (sr2a_qScP O 10 c32))
      (sr2a_qScP O 2 c12)
  let z3 := sr2a_qAdd O wsq rest
  let lhsW :=
      sr2a_qAdd O (sr2a_qSub O (sr2a_qAdd O (sr2a_qMul O p2 qE1 c32) (sr2a_qMul O p2 qE2 c33)) c31)
      c22
  let rhsW : α × α :=
      (sr2a_scP O 40 (sr2a_mul O (sr2a_mul O (sr2a_pow O fr 2) (sr2a_pow O (sr2a_vT O) 3)) wqYr),
                       sr2a_scP O 8 (sr2a_mul O (sr2a_mul O fr (sr2a_pow O (sr2a_vT O) 3)) wqYu))
  (c33, c32, c22, c31, c12, qE1, qE2, qD64, z0, z1, z2, z3, lhsW, rhsW)

abbrev sr2a_S4 (α : Type) :=
  (α × α) × (α × α) × (α × α) × (α × α) × (α × α) ×
  (α × α) × (α × α) × (α × α) × (α × α) × (α × α)
def sr2a_evalS4 {α : Type} (O : sr2a_Ops α) (s1 : sr2a_S1 α) : sr2a_S4 α :=
  let u := s1.1; let fr := s1.2.1; let fu := s1.2.2.1
  let sRU := sr2a_add O (sr2a_vR O) u
  let prRU := sr2a_mul O (sr2a_vR O) u
  let t2 := sr2a_pow O (sr2a_vT O) 2
  let y3A :=
      sr2a_sub O (sr2a_add O (sr2a_scP O 5 fu) (sr2a_scP O 5 fr)) (sr2a_scP O 5 (sr2a_mul O
      (sr2a_mul O t2 sRU) (sr2a_sub O (sr2a_sub O (sr2a_pow O sRU 2) prRU) (sr2a_cstP O 5))))
  let y0 : α × α := (sr2a_scP O 5 t2, sr2a_cstP O 0)
  let y1 : α × α := (sr2a_scP O 5 (sr2a_mul O t2 sRU), sr2a_cstP O 0)
  let y2 : α × α := (sr2a_scP O 5 (sr2a_mul O t2 prRU), sr2a_cstP O 0)
  let yp3 : α × α := (y3A, sr2a_cstN O 2)
  let ym3 : α × α := (y3A, sr2a_cstP O 2)
  let x0 : α × α :=
      (sr2a_hornerR O [(false,20),(false,16),(false,0),(true,20),(false,0),(false,4)],
      sr2a_cstP O 0)
  let x1 : α × α :=
      (sr2a_hornerR O [(false,0),(false,40),(false,32),(false,0),(true,40),(false,0),(false,8)],
      sr2a_cstP O 0)
  let x2 : α × α :=
      (sr2a_hornerR O
      [(false,0),(false,0),(false,20),(false,16),(false,0),(true,20),(false,0),(false,4)],
      sr2a_cstP O 0)
  let x3 : α × α :=
      (sr2a_hornerR O
      [(false,16),(false,200),(false,40),(true,120),(true,31),(false,0),(false,10),(false,0),(false,
      1)], sr2a_cstP O 0)
  let fac : α × α := (sr2a_scP O 2 t2, sr2a_cstP O 0)
  (y0, y1, y2, yp3, ym3, x0, x1, x2, x3, fac)

def sr2a_mkP {α : Type} (O : sr2a_Ops α) (p2 : α) (Z Yp Ym X : Fin 4 →
  α × α) (fac : α × α) (i j : Fin 4) : (α × α) × (α × α) :=
  (sr2a_qAdd O (sr2a_qMul O p2 (Z i) (Ym j)) (sr2a_qMul O p2 (Z j) (Ym i)),
   sr2a_qMul O p2 fac (sr2a_biquadQ O p2 i j X Yp))

def sr2a_mkPairs {α : Type} (O : sr2a_Ops α) (p2 : α) (Z Yp Ym X : Fin 4 →
  α × α) (fac lhsW rhsW : α × α) : sr2a_Out α :=
  [(lhsW, rhsW),
   sr2a_mkP O p2 Z Yp Ym X fac 0 0, sr2a_mkP O p2 Z Yp Ym X fac 0 1,
     sr2a_mkP O p2 Z Yp Ym X fac 0 2, sr2a_mkP O p2 Z Yp Ym X fac 0 3,
   sr2a_mkP O p2 Z Yp Ym X fac 1 1, sr2a_mkP O p2 Z Yp Ym X fac 1 2,
     sr2a_mkP O p2 Z Yp Ym X fac 1 3,
   sr2a_mkP O p2 Z Yp Ym X fac 2 2, sr2a_mkP O p2 Z Yp Ym X fac 2 3,
     sr2a_mkP O p2 Z Yp Ym X fac 3 3]

def sr2a_evalAll {α : Type} (O : sr2a_Ops α) : sr2a_Out α :=
  let s1 := sr2a_evalS1 O
  let s2 := sr2a_evalS2 O s1
  let s3 := sr2a_evalS3 O s1 s2
  let s4 := sr2a_evalS4 O s1
  let Z : Fin 4 → α × α := ![s3.2.2.2.2.2.2.2.2.1, s3.2.2.2.2.2.2.2.2.2.1,
      s3.2.2.2.2.2.2.2.2.2.2.1, s3.2.2.2.2.2.2.2.2.2.2.2.1]
  let Yp : Fin 4 → α × α := ![s4.1, s4.2.1, s4.2.2.1, s4.2.2.2.1]
  let Ym : Fin 4 → α × α := ![s4.1, s4.2.1, s4.2.2.1, s4.2.2.2.2.1]
  let X : Fin 4 → α × α := ![s4.2.2.2.2.2.1, s4.2.2.2.2.2.2.1, s4.2.2.2.2.2.2.2.1,
      s4.2.2.2.2.2.2.2.2.1]
  sr2a_mkPairs O s1.2.2.2.2.2.2.1 Z Yp Ym X s4.2.2.2.2.2.2.2.2.2 s3.2.2.2.2.2.2.2.2.2.2.2.2.1
    s3.2.2.2.2.2.2.2.2.2.2.2.2.2

def sr2a_B : ℕ := 2 ^ 50
def sr2a_Dr : ℕ := 35
def sr2a_Dt : ℕ := 17
def sr2a_vr : ℕ := sr2a_B
def sr2a_vt : ℕ := sr2a_B ^ (sr2a_Dr + 1)

def sr2a_pcEq (a b : sr2a_PC) : Bool :=
  Nat.ble a.2.1 sr2a_Dr && Nat.ble b.2.1 sr2a_Dr &&
  Nat.ble a.2.2.1 sr2a_Dt && Nat.ble b.2.2.1 sr2a_Dt &&
  Nat.blt (a.2.2.2 + b.2.2.2) sr2a_B && sr2a_nnEq a.1 b.1

def sr2a_qEq (a b : sr2a_PC × sr2a_PC) : Bool :=
  sr2a_pcEq a.1 b.1 && sr2a_pcEq a.2 b.2

def sr2a_chkAll : Bool :=
  (sr2a_evalAll (sr2a_pcOps sr2a_vr sr2a_vt)).all (fun p => sr2a_qEq p.1 p.2)

def sr2a_ratOps (r t : ℚ) : sr2a_Ops ℚ :=
  (fun n => (n : ℚ), fun n => -(n : ℚ), r, t,
   fun a => -a, fun a b => a + b, fun a b => a - b, fun a b => a * b,
   fun c a => (c : ℚ) * a, fun c a => -((c : ℚ) * a), fun a n => a ^ n)

noncomputable def sr2a_mvNorm1 (p : MvPolynomial (Fin 2) ℤ) : ℕ :=
  ∑ m ∈ p.support, (p.coeff m).natAbs
def sr2a_mvDegBound (dr dt : ℕ) (p : MvPolynomial (Fin 2) ℤ) : Prop :=
  ∀ m ∈ p.support, m 0 ≤ dr ∧ m 1 ≤ dt
def sr2a_PCInv (pc : sr2a_PC) (mv : MvPolynomial (Fin 2) ℤ) : Prop :=
  sr2a_nnInt pc.1 = MvPolynomial.eval ![(sr2a_vr : ℤ), (sr2a_vt : ℤ)] mv ∧
  sr2a_mvDegBound pc.2.1 pc.2.2.1 mv ∧
  sr2a_mvNorm1 mv ≤ pc.2.2.2
noncomputable def sr2a_mvOps : sr2a_Ops (MvPolynomial (Fin 2) ℤ) :=
  (fun n => MvPolynomial.C (n : ℤ), fun n => -(MvPolynomial.C (n : ℤ)),
   MvPolynomial.X 0, MvPolynomial.X 1,
   fun a => -a, fun a b => a + b, fun a b => a - b, fun a b => a * b,
   fun c a => MvPolynomial.C (c : ℤ) * a, fun c a => -(MvPolynomial.C (c : ℤ) * a),
   fun a n => a ^ n)
def sr2a_OpsRel {α β : Type} (Rel : α → β → Prop) (A : sr2a_Ops α) (B : sr2a_Ops β) : Prop :=
  (∀ n, Rel (sr2a_cstP A n) (sr2a_cstP B n)) ∧
  (∀ n, Rel (sr2a_cstN A n) (sr2a_cstN B n)) ∧
  Rel (sr2a_vR A) (sr2a_vR B) ∧
  Rel (sr2a_vT A) (sr2a_vT B) ∧
  (∀ {a b}, Rel a b → Rel (sr2a_neg A a) (sr2a_neg B b)) ∧
  (∀ {a₁ a₂ b₁ b₂}, Rel a₁ b₁ → Rel a₂ b₂ → Rel (sr2a_add A a₁ a₂) (sr2a_add B b₁ b₂)) ∧
  (∀ {a₁ a₂ b₁ b₂}, Rel a₁ b₁ → Rel a₂ b₂ → Rel (sr2a_sub A a₁ a₂) (sr2a_sub B b₁ b₂)) ∧
  (∀ {a₁ a₂ b₁ b₂}, Rel a₁ b₁ → Rel a₂ b₂ → Rel (sr2a_mul A a₁ a₂) (sr2a_mul B b₁ b₂)) ∧
  (∀ c {a b}, Rel a b → Rel (sr2a_scP A c a) (sr2a_scP B c b)) ∧
  (∀ c {a b}, Rel a b → Rel (sr2a_scN A c a) (sr2a_scN B c b)) ∧
  (∀ {a b} n, Rel a b → Rel (sr2a_pow A a n) (sr2a_pow B b n))
def sr2a_QRel {α β : Type} (Rel : α → β → Prop) (x : α × α) (y : β × β) : Prop :=
  Rel x.1 y.1 ∧ Rel x.2 y.2

set_option maxHeartbeats 2000000 in
-- Ported proof from LEMMA proof graph.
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
         (Polynomial.C ((yu - yr) / (u - r)) * (Polynomial.X - Polynomial.C r) + Polynomial.C yr)) ∧
    (∀ i j : Fin 4,
      (j45Sr2aZE2 r u yr yu i / 125) * j45Sr2aYUs r u yr (-yu) j +
      (j45Sr2aZE2 r u yr yu j / 125) * j45Sr2aYUs r u yr (-yu) i =
        2 * (u - r) ^ 2 * rkummerBiquad45 i j (rkummerDeltaR45 ![0, 1, r,
          r ^ 2]) (j45Sr2aYUs r u yr yu)) := by
  have hrat_eqs : ∀ (r' t' p' : ℚ),
      ∀ pr ∈ sr2a_evalAll (sr2a_ratOps r' t'),
        pr.1.1 + pr.1.2 * p' = pr.2.1 + pr.2.2 * p' := by
    clear r u yr yu hru hyr hyu hFr hFu
    as_aux_lemma =>
      have hnn_add : ∀ a b : sr2a_NN, sr2a_nnInt (sr2a_nnAdd a b) = sr2a_nnInt a + sr2a_nnInt b :=
          by
        rintro ⟨a1, a2⟩ ⟨b1, b2⟩; dsimp only [sr2a_nnInt, sr2a_nnAdd]; push_cast; ring
      have hnn_neg : ∀ a : sr2a_NN, sr2a_nnInt (sr2a_nnNeg a) = -sr2a_nnInt a := by
        rintro ⟨a1, a2⟩; dsimp only [sr2a_nnInt, sr2a_nnNeg]; ring
      have hnn_sub : ∀ a b : sr2a_NN, sr2a_nnInt (sr2a_nnSub a b) = sr2a_nnInt a - sr2a_nnInt b :=
          by
        rintro ⟨a1, a2⟩ ⟨b1, b2⟩; dsimp only [sr2a_nnInt, sr2a_nnSub]; push_cast; ring
      have hnn_mul : ∀ a b : sr2a_NN, sr2a_nnInt (sr2a_nnMul a b) = sr2a_nnInt a * sr2a_nnInt b :=
          by
        rintro ⟨a1, a2⟩ ⟨b1, b2⟩; dsimp only [sr2a_nnInt, sr2a_nnMul]; push_cast; ring
      have hnn_scP : ∀ (c : ℕ) (a : sr2a_NN), sr2a_nnInt (sr2a_nnScP c a) =
          (c : ℤ) * sr2a_nnInt a := by
        rintro c ⟨a1, a2⟩; dsimp only [sr2a_nnInt, sr2a_nnScP]; push_cast; ring
      have hnn_scN : ∀ (c : ℕ) (a : sr2a_NN), sr2a_nnInt (sr2a_nnScN c a) =
          -((c : ℤ) * sr2a_nnInt a) := by
        rintro c ⟨a1, a2⟩; dsimp only [sr2a_nnInt, sr2a_nnScN]; push_cast; ring
      have hnn_pow : ∀ (a : sr2a_NN) (n : ℕ), sr2a_nnInt (sr2a_nnPow a n) = (sr2a_nnInt a) ^ n := by
        intro a n; induction n with
        | zero => simp [sr2a_nnPow, sr2a_nnInt]
        | succ n ih => simp [sr2a_nnPow, hnn_mul, ih, pow_succ']
      have hnn_eq : ∀ {a b : sr2a_NN}, sr2a_nnEq a b = true → sr2a_nnInt a = sr2a_nnInt b := by
        rintro ⟨a1, a2⟩ ⟨b1, b2⟩ h; unfold sr2a_nnEq at h
        have : a1 + b2 = a2 + b1 := Nat.beq_eq.mp h
        dsimp only [sr2a_nnInt]; omega
      have hnorm_neg : ∀ p : MvPolynomial (Fin 2) ℤ, sr2a_mvNorm1 (-p) = sr2a_mvNorm1 p := by
        intro p; simp [sr2a_mvNorm1, MvPolynomial.support_neg]
      have hnorm_add : ∀ p q : MvPolynomial (Fin 2) ℤ, sr2a_mvNorm1 (p + q) ≤
          sr2a_mvNorm1 p + sr2a_mvNorm1 q := by
        intro p q; dsimp only [sr2a_mvNorm1]
        calc ∑ m ∈ (p + q).support, ((p + q).coeff m).natAbs
            ≤ ∑ m ∈ p.support ∪ q.support, ((p + q).coeff m).natAbs :=
              Finset.sum_le_sum_of_subset MvPolynomial.support_add
          _ ≤ ∑ m ∈ p.support ∪ q.support, ((p.coeff m).natAbs + (q.coeff m).natAbs) := by
              refine Finset.sum_le_sum fun m _ => ?_; rw [MvPolynomial.coeff_add]; exact
                  Int.natAbs_add_le _ _
          _ = (∑ m ∈ p.support ∪ q.support, (p.coeff m).natAbs) + (∑ m ∈ p.support ∪ q.support,
            (q.coeff m).natAbs) := Finset.sum_add_distrib
          _ = (∑ m ∈ p.support, (p.coeff m).natAbs) + (∑ m ∈ q.support, (q.coeff m).natAbs) := by
              congr 1
              · refine (Finset.sum_subset Finset.subset_union_left fun m _ hm => ?_).symm
                rw [MvPolynomial.notMem_support_iff.mp hm, Int.natAbs_zero]
              · refine (Finset.sum_subset Finset.subset_union_right fun m _ hm => ?_).symm
                rw [MvPolynomial.notMem_support_iff.mp hm, Int.natAbs_zero]
      have hnorm_sub : ∀ p q : MvPolynomial (Fin 2) ℤ, sr2a_mvNorm1 (p - q) ≤
          sr2a_mvNorm1 p + sr2a_mvNorm1 q := by
        intro p q; rw [sub_eq_add_neg]; exact (hnorm_add p (-q)).trans_eq (by rw [hnorm_neg])
      have hnorm_C : ∀ c : ℤ, sr2a_mvNorm1 (MvPolynomial.C c) ≤ c.natAbs := by
        intro c; dsimp only [sr2a_mvNorm1]; rw [MvPolynomial.C_apply, MvPolynomial.support_monomial]
        split_ifs; · simp
        · rw [Finset.sum_singleton, MvPolynomial.coeff_monomial]; simp
      have hnorm_X : ∀ i : Fin 2, sr2a_mvNorm1 (MvPolynomial.X i) = 1 := by
        intro i; dsimp only [sr2a_mvNorm1]; rw [MvPolynomial.support_X, Finset.sum_singleton,
          MvPolynomial.coeff_X]; simp
      have hnatAbs_sum : ∀ {ι : Type} (s : Finset ι) (f : ι → ℤ),
          (∑ x ∈ s, f x).natAbs ≤ ∑ x ∈ s, (f x).natAbs := by
        intro ι s f; classical
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha]
          exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add_left ih _)
      have hnorm_mul : ∀ p q : MvPolynomial (Fin 2) ℤ, sr2a_mvNorm1 (p * q) ≤
          sr2a_mvNorm1 p * sr2a_mvNorm1 q := by
        intro p q
        have hmul : p * q = ∑ a ∈ p.support, ∑ b ∈ q.support, MvPolynomial.monomial (a +
            b) (p.coeff a * q.coeff b) := by
          conv_lhs => rw [p.as_sum, q.as_sum]
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ => MvPolynomial.monomial_mul
        dsimp only [sr2a_mvNorm1]
        calc ∑ m ∈ (p * q).support, ((p * q).coeff m).natAbs
            ≤ ∑ m ∈ (p * q).support, ∑ a ∈ p.support, ∑ b ∈ q.support,
                if a + b = m then (p.coeff a).natAbs * (q.coeff b).natAbs else 0 := by
              refine Finset.sum_le_sum fun m _ => ?_
              rw [hmul, MvPolynomial.coeff_sum]
              refine (hnatAbs_sum _ _).trans ?_
              refine Finset.sum_le_sum fun a _ => ?_
              rw [MvPolynomial.coeff_sum]
              refine (hnatAbs_sum _ _).trans ?_
              refine Finset.sum_le_sum fun b _ => ?_
              rw [MvPolynomial.coeff_monomial]; split_ifs <;> simp [Int.natAbs_mul]
          _ = ∑ a ∈ p.support, ∑ b ∈ q.support, ∑ m ∈ (p * q).support,
                if m = a + b then (p.coeff a).natAbs * (q.coeff b).natAbs else 0 := by
              simp_rw [eq_comm (a := _ + _)]; rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ ≤ ∑ a ∈ p.support, ∑ b ∈ q.support, (p.coeff a).natAbs * (q.coeff b).natAbs := by
              refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
              rw [Finset.sum_ite_eq']; split_ifs <;> simp
          _ = (∑ a ∈ p.support, (p.coeff a).natAbs) * (∑ b ∈ q.support, (q.coeff b).natAbs) := by
              simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
      have hnorm_pow : ∀ (p : MvPolynomial (Fin 2) ℤ) (n : ℕ), sr2a_mvNorm1 (p ^ n) ≤
          (sr2a_mvNorm1 p) ^ n := by
        intro p n; induction n with
        | zero => simpa [pow_zero] using hnorm_C 1
        | succ n ih =>
          rw [pow_succ, pow_succ]; exact (hnorm_mul _ _).trans (Nat.mul_le_mul_right _ ih)
      have hdeg_C : ∀ (dr dt : ℕ) (c : ℤ), sr2a_mvDegBound dr dt (MvPolynomial.C c) := by
        intro dr dt c m hm; rw [MvPolynomial.C_apply, MvPolynomial.support_monomial] at hm
        split_ifs at hm <;> simp_all
      have hdeg_X0 : sr2a_mvDegBound 1 0 (MvPolynomial.X 0) := by
        intro m hm; rw [MvPolynomial.support_X, Finset.mem_singleton] at hm; subst hm; simp
      have hdeg_X1 : sr2a_mvDegBound 0 1 (MvPolynomial.X 1) := by
        intro m hm; rw [MvPolynomial.support_X, Finset.mem_singleton] at hm; subst hm; simp
      have hdeg_neg : ∀ {dr dt : ℕ} {p : MvPolynomial (Fin 2) ℤ}, sr2a_mvDegBound dr dt p →
          sr2a_mvDegBound dr dt (-p) := by
        intro dr dt p hp m hm; rw [MvPolynomial.support_neg] at hm; exact hp m hm
      have hdeg_mono : ∀ {dr₁ dt₁ dr₂ dt₂ : ℕ} {p : MvPolynomial (Fin 2) ℤ},
          dr₁ ≤ dr₂ → dt₁ ≤ dt₂ → sr2a_mvDegBound dr₁ dt₁ p → sr2a_mvDegBound dr₂ dt₂ p := by
        intro _ _ _ _ p h1 h2 hp m hm; exact ⟨(hp m hm).1.trans h1, (hp m hm).2.trans h2⟩
      have hdeg_add : ∀ {dr₁ dt₁ dr₂ dt₂ : ℕ} {p q : MvPolynomial (Fin 2) ℤ},
          sr2a_mvDegBound dr₁ dt₁ p → sr2a_mvDegBound dr₂ dt₂ q →
            sr2a_mvDegBound (max dr₁ dr₂) (max dt₁ dt₂) (p + q) := by
        intro _ _ _ _ p q hp hq m hm
        rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with h | h
        · exact ⟨(hp m h).1.trans (le_max_left _ _), (hp m h).2.trans (le_max_left _ _)⟩
        · exact ⟨(hq m h).1.trans (le_max_right _ _), (hq m h).2.trans (le_max_right _ _)⟩
      have hdeg_sub : ∀ {dr₁ dt₁ dr₂ dt₂ : ℕ} {p q : MvPolynomial (Fin 2) ℤ},
          sr2a_mvDegBound dr₁ dt₁ p → sr2a_mvDegBound dr₂ dt₂ q →
            sr2a_mvDegBound (max dr₁ dr₂) (max dt₁ dt₂) (p - q) := by
        intro _ _ _ _ p q hp hq; rw [sub_eq_add_neg]; exact hdeg_add hp (hdeg_neg hq)
      have hdeg_mul : ∀ {dr₁ dt₁ dr₂ dt₂ : ℕ} {p q : MvPolynomial (Fin 2) ℤ},
          sr2a_mvDegBound dr₁ dt₁ p → sr2a_mvDegBound dr₂ dt₂ q →
            sr2a_mvDegBound (dr₁ + dr₂) (dt₁ + dt₂) (p * q) := by
        intro _ _ _ _ p q hp hq m hm
        rcases Finset.mem_add.mp (MvPolynomial.support_mul p q hm) with ⟨a, ha, b, hb, hab⟩
        rw [← hab, Finsupp.add_apply, Finsupp.add_apply]
        exact ⟨Nat.add_le_add (hp a ha).1 (hq b hb).1, Nat.add_le_add (hp a ha).2 (hq b hb).2⟩
      have hdeg_pow : ∀ {dr dt : ℕ} {p : MvPolynomial (Fin 2) ℤ} (n : ℕ),
          sr2a_mvDegBound dr dt p → sr2a_mvDegBound (n * dr) (n * dt) (p ^ n) := by
        intro dr dt p n hp; induction n with
        | zero => simpa using hdeg_C 0 0 1
        | succ n ih =>
          rw [pow_succ]; exact hdeg_mono (by linarith) (by linarith) (hdeg_mul ih hp)
      have hkron_zero : ∀ {p : MvPolynomial (Fin 2) ℤ},
          sr2a_mvDegBound sr2a_Dr sr2a_Dt p → sr2a_mvNorm1 p < sr2a_B →
          MvPolynomial.eval ![(sr2a_vr : ℤ), (sr2a_vt : ℤ)] p = 0 → p = 0 := by
        intro p hdeg hnorm heval
        by_contra hp
        have hne : p.support.Nonempty := MvPolynomial.support_nonempty.mpr hp
        let M0 : ℕ := sr2a_Dr + 1
        let idx (m : Fin 2 →₀ ℕ) : ℕ := m 0 + M0 * m 1
        obtain ⟨m₀, hm₀, hmin⟩ := Finset.exists_min_image p.support idx hne
        have hidx_inj : ∀ {m₁ m₂ : Fin 2 →₀ ℕ}, m₁ ∈ p.support → m₂ ∈ p.support → idx m₁ = idx m₂ →
            m₁ = m₂ := by
          intro m₁ m₂ h1 h2 heq
          have ha₁ : m₁ 0 < M0 := Nat.lt_succ_of_le (hdeg m₁ h1).1
          have ha₂ : m₂ 0 < M0 := Nat.lt_succ_of_le (hdeg m₂ h2).1
          have hM : 0 < M0 := Nat.succ_pos _
          have hmod : (m₁ 0 + M0 * m₁ 1) % M0 = (m₂ 0 + M0 * m₂ 1) % M0 := congrArg (· % M0) heq
          rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha₁,
              Nat.mod_eq_of_lt ha₂] at hmod
          have h1eq : m₁ 1 = m₂ 1 := Nat.eq_of_mul_eq_mul_left hM (by
              dsimp only [idx] at heq; omega)
          ext i; fin_cases i
          · exact hmod
          · exact h1eq
        have hprod : ∀ m : Fin 2 →₀ ℕ,
            (∏ i : Fin 2, (![(sr2a_vr : ℤ), (sr2a_vt : ℤ)] i) ^ m i) = (sr2a_B : ℤ) ^ idx m := by
          intro m; rw [Fin.prod_univ_two]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, sr2a_vr, sr2a_vt, idx, M0]
          push_cast; rw [← pow_mul, ← pow_add]
        have heval_sum : MvPolynomial.eval ![(sr2a_vr : ℤ), (sr2a_vt : ℤ)] p =
            ∑ m ∈ p.support, p.coeff m * (sr2a_B : ℤ) ^ idx m := by
          rw [MvPolynomial.eval_eq']; exact Finset.sum_congr rfl fun m _ => congrArg _ (hprod m)
        have hdvd_sum : (sr2a_B : ℤ) ^ (idx m₀ + 1) ∣ ∑ m ∈ p.support.erase m₀,
            p.coeff m * (sr2a_B : ℤ) ^ idx m := by
          refine Finset.dvd_sum fun m hm => ?_
          rcases Finset.mem_erase.mp hm with ⟨hm_ne, hm_sup⟩
          have hk_ne : idx m ≠ idx m₀ := fun h => hm_ne (hidx_inj hm_sup hm₀ h)
          exact dvd_mul_of_dvd_right (pow_dvd_pow (sr2a_B : ℤ) (Nat.lt_of_le_of_ne (hmin m hm_sup)
              (Ne.symm hk_ne))) _
        have he_sum := Finset.add_sum_erase p.support (fun m => p.coeff m *
            (sr2a_B : ℤ) ^ idx m) hm₀
        have hsplit : p.coeff m₀ * (sr2a_B : ℤ) ^ idx m₀ + ∑ m ∈ p.support.erase m₀,
            p.coeff m * (sr2a_B : ℤ) ^ idx m = 0 :=
          he_sum.trans (heval_sum.symm.trans heval)
        have hdvd_m0 : (sr2a_B : ℤ) ^ (idx m₀ + 1) ∣ p.coeff m₀ * (sr2a_B : ℤ) ^ idx m₀ := by
          rw [show p.coeff m₀ * (sr2a_B : ℤ) ^ idx m₀ = -(∑ m ∈ p.support.erase m₀,
              p.coeff m * (sr2a_B : ℤ) ^ idx m) by linarith]
          exact hdvd_sum.neg_right
        have hBpos : 0 < sr2a_B := by unfold sr2a_B; positivity
        have hdvd : (sr2a_B : ℤ) ∣ p.coeff m₀ := by
          rw [pow_succ', mul_comm (sr2a_B : ℤ)] at hdvd_m0
          have hpow_ne : (sr2a_B : ℤ) ^ idx m₀ ≠ 0 :=
              pow_ne_zero _ (Int.natCast_ne_zero.mpr hBpos.ne')
          rcases hdvd_m0 with ⟨q, hq⟩; exact ⟨q, mul_right_cancel₀ hpow_ne (by linarith)⟩
        have hc_ne : p.coeff m₀ ≠ 0 := MvPolynomial.mem_support_iff.mp hm₀
        have hc_le : (p.coeff m₀).natAbs ≤ sr2a_mvNorm1 p :=
          Finset.single_le_sum (f := fun m => (p.coeff m).natAbs) (fun _ _ => Nat.zero_le _) hm₀
        have hB_le : sr2a_B ≤ (p.coeff m₀).natAbs :=
            Nat.le_of_dvd (Int.natAbs_pos.mpr hc_ne) (Int.natCast_dvd.mp hdvd)
        omega
      have hpcEq_sound : ∀ {a b : sr2a_PC} {ma mb : MvPolynomial (Fin 2) ℤ},
          sr2a_PCInv a ma → sr2a_PCInv b mb → sr2a_pcEq a b = true → ma = mb := by
        intro a b ma mb ha hb hchk
        simp only [sr2a_pcEq, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at hchk
        rcases hchk with ⟨⟨⟨⟨⟨hdr1, hdr2⟩, hdt1⟩, hdt2⟩, hnm⟩, hnn⟩
        have hdeg := hdeg_mono (max_le hdr1 hdr2) (max_le hdt1 hdt2) (hdeg_sub ha.2.1 hb.2.1)
        have hnorm := (hnorm_sub ma mb).trans_lt ((Nat.add_le_add ha.2.2 hb.2.2).trans_lt hnm)
        have hev : MvPolynomial.eval ![(sr2a_vr : ℤ), (sr2a_vt : ℤ)] (ma - mb) = 0 := by
          rw [map_sub, ← ha.1, ← hb.1, hnn_eq hnn, sub_self]
        exact sub_eq_zero.mp (hkron_zero hdeg hnorm hev)
      have hqEq_sound : ∀ {a b : sr2a_PC × sr2a_PC} {ma mb : MvPolynomial (Fin 2) ℤ × MvPolynomial
          (Fin 2) ℤ},
          sr2a_QRel sr2a_PCInv a ma → sr2a_QRel sr2a_PCInv b mb →
          sr2a_qEq a b = true → ma.1 = mb.1 ∧ ma.2 = mb.2 := by
        intro a b ma mb ha hb hchk
        simp only [sr2a_qEq, Bool.and_eq_true] at hchk
        exact ⟨hpcEq_sound ha.1 hb.1 hchk.1, hpcEq_sound ha.2 hb.2 hchk.2⟩
      have hpc_mv_rel : sr2a_OpsRel sr2a_PCInv (sr2a_pcOps sr2a_vr sr2a_vt) sr2a_mvOps := by
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro n; exact ⟨by
            simp [sr2a_pcOps, sr2a_mvOps, sr2a_cstP, sr2a_nnInt], hdeg_C 0 0 _,
                (hnorm_C (n : ℤ)).trans (by simp [sr2a_pcOps, sr2a_cstP])⟩
        · intro n; exact ⟨by
            simp [sr2a_pcOps, sr2a_mvOps, sr2a_cstN, sr2a_nnInt], hdeg_neg (hdeg_C 0 0 _),
            by simp only [sr2a_pcOps, sr2a_mvOps, sr2a_cstN,
              hnorm_neg]; exact (hnorm_C (n : ℤ)).trans (by simp)⟩
        · exact ⟨by simp [sr2a_pcOps, sr2a_mvOps, sr2a_vR, sr2a_nnInt], hdeg_X0, (hnorm_X 0).le⟩
        · exact ⟨by simp [sr2a_pcOps, sr2a_mvOps, sr2a_vT, sr2a_nnInt], hdeg_X1, (hnorm_X 1).le⟩
        · rintro ⟨a1, a2, a3, a4⟩ _ ha; exact ⟨by
            simp only [sr2a_pcOps, sr2a_mvOps, sr2a_neg]; rw [hnn_neg, ha.1, map_neg],
            hdeg_neg ha.2.1, (hnorm_neg _).trans_le ha.2.2⟩
        · rintro ⟨a1, a2, a3, a4⟩ ⟨b1, b2, b3, b4⟩ _ _ h1 h2; exact ⟨by
            simp only [sr2a_pcOps, sr2a_mvOps, sr2a_add]; rw [hnn_add, h1.1, h2.1, map_add],
            hdeg_add h1.2.1 h2.2.1, (hnorm_add _ _).trans (Nat.add_le_add h1.2.2 h2.2.2)⟩
        · rintro ⟨a1, a2, a3, a4⟩ ⟨b1, b2, b3, b4⟩ _ _ h1 h2; exact ⟨by
            simp only [sr2a_pcOps, sr2a_mvOps, sr2a_sub]; rw [hnn_sub, h1.1, h2.1, map_sub],
            hdeg_sub h1.2.1 h2.2.1, (hnorm_sub _ _).trans (Nat.add_le_add h1.2.2 h2.2.2)⟩
        · rintro ⟨a1, a2, a3, a4⟩ ⟨b1, b2, b3, b4⟩ _ _ h1 h2; exact ⟨by
            simp only [sr2a_pcOps, sr2a_mvOps, sr2a_mul]; rw [hnn_mul, h1.1, h2.1, map_mul],
            hdeg_mul h1.2.1 h2.2.1, (hnorm_mul _ _).trans (Nat.mul_le_mul h1.2.2 h2.2.2)⟩
        · rintro c ⟨a1, a2, a3, a4⟩ _ ha; exact ⟨by
            simp only [sr2a_pcOps, sr2a_mvOps, sr2a_scP]; rw [hnn_scP, ha.1, map_mul,
                MvPolynomial.eval_C],
            by simp only [sr2a_pcOps, sr2a_mvOps, sr2a_scP]
               exact hdeg_mono (Nat.zero_add _).le (Nat.zero_add _).le
                 (hdeg_mul (hdeg_C 0 0 (c : ℤ)) ha.2.1),
            by simp only [sr2a_pcOps, sr2a_mvOps, sr2a_scP]
               exact (hnorm_mul _ _).trans ((Nat.mul_le_mul (hnorm_C (c : ℤ)) ha.2.2).trans (by
                   simp))⟩
        · rintro c ⟨a1, a2, a3, a4⟩ _ ha; exact ⟨by
            simp only [sr2a_pcOps, sr2a_mvOps, sr2a_scN]; rw [hnn_scN, ha.1, map_neg, map_mul,
                MvPolynomial.eval_C],
            by simp only [sr2a_pcOps, sr2a_mvOps, sr2a_scN]
               exact hdeg_mono (Nat.zero_add _).le (Nat.zero_add _).le
                 (hdeg_neg (hdeg_mul (hdeg_C 0 0 (c : ℤ)) ha.2.1)),
            by simp only [sr2a_pcOps, sr2a_mvOps, sr2a_scN, hnorm_neg]
               exact (hnorm_mul _ _).trans ((Nat.mul_le_mul (hnorm_C (c : ℤ)) ha.2.2).trans (by
                   simp))⟩
        · rintro ⟨a1, a2, a3, a4⟩ _ n ha; exact ⟨by
            simp only [sr2a_pcOps, sr2a_mvOps, sr2a_pow]; rw [hnn_pow, ha.1, map_pow],
            hdeg_pow n ha.2.1, (hnorm_pow _ _).trans (Nat.pow_le_pow_left ha.2.2 n)⟩
      have hevalAll_rel : ∀ {α β : Type} {Rel : α → β → Prop} {A : sr2a_Ops α} {B : sr2a_Ops β},
          sr2a_OpsRel Rel A B →
          List.Forall₂ (fun x y => sr2a_QRel Rel x.1 y.1 ∧ sr2a_QRel Rel x.2 y.2)
            (sr2a_evalAll A) (sr2a_evalAll B) := by
        intro α β Rel A B h
        rcases h with ⟨hcP, hcN, hvR, hvT, hneg, hadd, hsub, hmul, hscP, hscN, hpow⟩
        have hqAdd : ∀ {x1 x2 y1 y2}, sr2a_QRel Rel x1 y1 → sr2a_QRel Rel x2 y2 →
            sr2a_QRel Rel (sr2a_qAdd A x1 x2) (sr2a_qAdd B y1 y2) :=
          fun h1 h2 => ⟨hadd h1.1 h2.1, hadd h1.2 h2.2⟩
        have hqNeg : ∀ {x y}, sr2a_QRel Rel x y → sr2a_QRel Rel (sr2a_qNeg A x) (sr2a_qNeg B y) :=
          fun h1 => ⟨hneg h1.1, hneg h1.2⟩
        have hqSub : ∀ {x1 x2 y1 y2}, sr2a_QRel Rel x1 y1 → sr2a_QRel Rel x2 y2 →
            sr2a_QRel Rel (sr2a_qSub A x1 x2) (sr2a_qSub B y1 y2) :=
          fun h1 h2 => ⟨hsub h1.1 h2.1, hsub h1.2 h2.2⟩
        have hqScP : ∀ c {x y}, sr2a_QRel Rel x y →
            sr2a_QRel Rel (sr2a_qScP A c x) (sr2a_qScP B c y) :=
          fun c {_ _} h1 => ⟨hscP c h1.1, hscP c h1.2⟩
        have hqScN : ∀ c {x y}, sr2a_QRel Rel x y →
            sr2a_QRel Rel (sr2a_qScN A c x) (sr2a_qScN B c y) :=
          fun c {_ _} h1 => ⟨hscN c h1.1, hscN c h1.2⟩
        have hqMul : ∀ {p2a p2b x1 x2 y1 y2}, Rel p2a p2b → sr2a_QRel Rel x1 y1 →
            sr2a_QRel Rel x2 y2 →
            sr2a_QRel Rel (sr2a_qMul A p2a x1 x2) (sr2a_qMul B p2b y1 y2) :=
          fun hp h1 h2 => ⟨hadd (hmul h1.1 h2.1) (hmul (hmul h1.2 h2.2) hp),
            hadd (hmul h1.1 h2.2) (hmul h1.2 h2.1)⟩
        have hhorner : ∀ cs : List (Bool × ℕ), Rel (sr2a_hornerR A cs) (sr2a_hornerR B cs) := by
          intro cs; induction cs with
          | nil => exact hcP 0
          | cons hd tl ih =>
            rcases hd with ⟨b, n⟩
            cases b
            · exact hadd (hcP n) (hmul hvR ih)
            · exact hadd (hcN n) (hmul hvR ih)
        have hprod125 : ∀ {fa fb a1 b1 c1 d1 a2 b2 c2 d2},
            Rel fa fb → Rel a1 a2 → Rel b1 b2 → Rel c1 c2 → Rel d1 d2 →
            sr2a_QRel Rel (sr2a_prod125 A fa a1 b1 c1 d1) (sr2a_prod125 B fb a2 b2 c2 d2) :=
          fun hf ha hb hc hd => ⟨hscP 5 (hadd (hmul ha hc) (hmul (hmul hb hd) hf)),
            hadd (hmul ha hd) (hmul hc hb)⟩
        have hsymP : ∀ {p2a p2b} {XA YA : Fin 4 → α × α} {XB YB : Fin 4 → β × β} (a b c d : Fin 4),
            Rel p2a p2b → (∀ i, sr2a_QRel Rel (XA i) (XB i)) → (∀ i, sr2a_QRel Rel (YA i) (YB i)) →
            sr2a_QRel Rel (sr2a_symPairQ A p2a XA YA a b c d) (sr2a_symPairQ B p2b XB YB a b c d) :=
          fun a b c d hp hX hY => hqAdd (hqMul hp (hqMul hp (hX a) (hX b)) (hqMul hp (hY c) (hY d)))
            (hqMul hp (hqMul hp (hX c) (hX d)) (hqMul hp (hY a) (hY b)))
        have hdiagP : ∀ {p2a p2b} {XA YA : Fin 4 → α × α} {XB YB : Fin 4 → β × β} (a b : Fin 4),
            Rel p2a p2b → (∀ i, sr2a_QRel Rel (XA i) (XB i)) → (∀ i, sr2a_QRel Rel (YA i) (YB i)) →
            sr2a_QRel Rel (sr2a_diagPairQ A p2a XA YA a b) (sr2a_diagPairQ B p2b XB YB a b) :=
          fun a b hp hX hY => hqMul hp (hqMul hp (hX a) (hX b)) (hqMul hp (hY a) (hY b))
        have hevalBT : ∀ {p2a p2b} {XA YA : Fin 4 → α × α} {XB YB : Fin 4 →
            β × β} (ts : List sr2a_BTerm),
            Rel p2a p2b → (∀ i, sr2a_QRel Rel (XA i) (XB i)) → (∀ i, sr2a_QRel Rel (YA i) (YB i)) →
            sr2a_QRel Rel (sr2a_evalBTerms A p2a XA YA ts) (sr2a_evalBTerms B p2b XB YB ts) := by
          intro p2a p2b XA YA XB YB ts hp hX hY; induction ts with
          | nil => exact ⟨hcP 0, hcP 0⟩
          | cons hd tl ih =>
            rcases hd with ⟨isD, isN, a, b, c, d, k⟩
            cases isD <;> cases isN
            · exact hqAdd (hqScP k (hsymP a b c d hp hX hY)) ih
            · exact hqAdd (hqScN k (hsymP a b c d hp hX hY)) ih
            · exact hqAdd (hqScP k (hdiagP a b hp hX hY)) ih
            · exact hqAdd (hqScN k (hdiagP a b hp hX hY)) ih
        have hbiquad : ∀ {p2a p2b} {XA YA : Fin 4 → α × α} {XB YB : Fin 4 → β × β} (i j : Fin 4),
            Rel p2a p2b → (∀ k, sr2a_QRel Rel (XA k) (XB k)) → (∀ k, sr2a_QRel Rel (YA k) (YB k)) →
            sr2a_QRel Rel (sr2a_biquadQ A p2a i j XA YA) (sr2a_biquadQ B p2b i j XB YB) := by
          intro p2a p2b XA YA XB YB i j hp hX hY
          fin_cases i <;> fin_cases j <;> exact hevalBT _ hp hX hY
        have hmkP : ∀ {p2a p2b} {ZA YpA YmA XA : Fin 4 → α × α} {ZB YpB YmB XB : Fin 4 →
            β × β} {fA fB} (i j : Fin 4),
            Rel p2a p2b → (∀ k, sr2a_QRel Rel (ZA k) (ZB k)) → (∀ k,
              sr2a_QRel Rel (YpA k) (YpB k)) →
            (∀ k, sr2a_QRel Rel (YmA k) (YmB k)) → (∀ k, sr2a_QRel Rel (XA k) (XB k)) →
              sr2a_QRel Rel fA fB →
            sr2a_QRel Rel (sr2a_mkP A p2a ZA YpA YmA XA fA i j).1 (sr2a_mkP B p2b ZB YpB YmB XB fB i
              j).1 ∧
            sr2a_QRel Rel (sr2a_mkP A p2a ZA YpA YmA XA fA i j).2 (sr2a_mkP B p2b ZB YpB YmB XB fB i
              j).2 :=
          fun i j hp hZ hYp hYm hX hf =>
            ⟨hqAdd (hqMul hp (hZ i) (hYm j)) (hqMul hp (hZ j) (hYm i)),
              hqMul hp hf (hbiquad i j hp hX hYp)⟩
        have hmkPairs : ∀ {p2a p2b} {ZA YpA YmA XA : Fin 4 → α × α} {ZB YpB YmB XB : Fin 4 →
            β × β} {fA fB lA lB rA rB},
            Rel p2a p2b → (∀ k, sr2a_QRel Rel (ZA k) (ZB k)) → (∀ k,
              sr2a_QRel Rel (YpA k) (YpB k)) →
            (∀ k, sr2a_QRel Rel (YmA k) (YmB k)) → (∀ k, sr2a_QRel Rel (XA k) (XB k)) →
              sr2a_QRel Rel fA fB →
            sr2a_QRel Rel lA lB → sr2a_QRel Rel rA rB →
            List.Forall₂ (fun x y => sr2a_QRel Rel x.1 y.1 ∧ sr2a_QRel Rel x.2 y.2)
              (sr2a_mkPairs A p2a ZA YpA YmA XA fA lA rA) (sr2a_mkPairs B p2b ZB YpB YmB XB fB lB
                rB) := by
          intro p2a p2b ZA YpA YmA XA ZB YpB YmB XB fA fB lA lB rA rB hp hZ hYp hYm hX hf hl hr
          exact List.Forall₂.cons ⟨hl, hr⟩
            (List.Forall₂.cons (hmkP 0 0 hp hZ hYp hYm hX hf)
            (List.Forall₂.cons (hmkP 0 1 hp hZ hYp hYm hX hf)
            (List.Forall₂.cons (hmkP 0 2 hp hZ hYp hYm hX hf)
            (List.Forall₂.cons (hmkP 0 3 hp hZ hYp hYm hX hf)
            (List.Forall₂.cons (hmkP 1 1 hp hZ hYp hYm hX hf)
            (List.Forall₂.cons (hmkP 1 2 hp hZ hYp hYm hX hf)
            (List.Forall₂.cons (hmkP 1 3 hp hZ hYp hYm hX hf)
            (List.Forall₂.cons (hmkP 2 2 hp hZ hYp hYm hX hf)
            (List.Forall₂.cons (hmkP 2 3 hp hZ hYp hYm hX hf)
            (List.Forall₂.cons (hmkP 3 3 hp hZ hYp hYm hX hf) List.Forall₂.nil))))))))))
        have hvec4 : ∀ {a0 a1 a2 a3 : α × α} {b0 b1 b2 b3 : β × β},
            sr2a_QRel Rel a0 b0 → sr2a_QRel Rel a1 b1 → sr2a_QRel Rel a2 b2 → sr2a_QRel Rel a3 b3 →
            ∀ k : Fin 4, sr2a_QRel Rel (![a0, a1, a2, a3] k) (![b0, b1, b2, b3] k) := by
          intro a0 a1 a2 a3 b0 b1 b2 b3 h0 h1 h2 h3 k; fin_cases k <;> assumption
        let s1A := sr2a_evalS1 A; let s1B := sr2a_evalS1 B
        have hs1 : Rel s1A.1 s1B.1 ∧ Rel s1A.2.1 s1B.2.1 ∧ Rel s1A.2.2.1 s1B.2.2.1 ∧
            Rel s1A.2.2.2.1 s1B.2.2.2.1 ∧ Rel s1A.2.2.2.2.1 s1B.2.2.2.2.1 ∧
            Rel s1A.2.2.2.2.2.1 s1B.2.2.2.2.2.1 ∧ Rel s1A.2.2.2.2.2.2.1 s1B.2.2.2.2.2.2.1 ∧
            Rel s1A.2.2.2.2.2.2.2.1 s1B.2.2.2.2.2.2.2.1 ∧ Rel s1A.2.2.2.2.2.2.2.2
              s1B.2.2.2.2.2.2.2.2 := by
          dsimp only [s1A, s1B, sr2a_evalS1]
          have hu := hadd hvR hvT
          have hfr := hadd (hsub (hpow 5 hvR) (hscP 5 (hpow 3 hvR))) (hadd (hscP 4 hvR) (hcP 5))
          have hfu := hadd (hsub (hpow 5 hu) (hscP 5 (hpow 3 hu))) (hadd (hscP 4 hu) (hcP 5))
          have hfpr := hadd (hsub (hscP 5 (hpow 4 hvR)) (hscP 15 (hpow 2 hvR))) (hcP 4)
          have hfppr := hsub (hscP 20 (hpow 3 hvR)) (hscP 30 hvR)
          have hfrfu := hmul hfr hfu
          have hp2 := hscP 25 hfrfu
          have hq2 := hsub (hscP 2 (hmul hfr hfppr)) (hpow 2 hfpr)
          have hl2u :=
              hadd (hadd (hscP 8 (hpow 2 hfr)) (hscP 4 (hmul (hmul hfr hfpr) hvT))) (hmul hq2 (hpow
              2 hvT))
          exact ⟨hu, hfr, hfu, hfpr, hfppr, hfrfu, hp2, hq2, hl2u⟩
        rcases hs1 with ⟨hu, hfr, hfu, hfpr, hfppr, hfrfu, hp2, hq2, hl2u⟩
        let s2A := sr2a_evalS2 A s1A; let s2B := sr2a_evalS2 B s1B
        have hs2 : Rel s2A.1 s2B.1 ∧ Rel s2A.2.1 s2B.2.1 ∧ Rel s2A.2.2.1 s2B.2.2.1 ∧
            Rel s2A.2.2.2.1 s2B.2.2.2.1 ∧ Rel s2A.2.2.2.2.1 s2B.2.2.2.2.1 ∧
            Rel s2A.2.2.2.2.2.1 s2B.2.2.2.2.2.1 ∧ Rel s2A.2.2.2.2.2.2.1 s2B.2.2.2.2.2.2.1 ∧
            Rel s2A.2.2.2.2.2.2.2.1 s2B.2.2.2.2.2.2.2.1 ∧ Rel s2A.2.2.2.2.2.2.2.2.1
              s2B.2.2.2.2.2.2.2.2.1 ∧
            Rel s2A.2.2.2.2.2.2.2.2.2 s2B.2.2.2.2.2.2.2.2.2 := by
          dsimp only [s2A, s2B, sr2a_evalS2]
          exact ⟨hneg hl2u, hscP 8 hfr,
            hadd (hmul (hpow 3 hvT) hq2) (hscP 3 (hmul hvR hl2u)),
            hscN 24 (hmul hvR hfr),
            hsub (hsub (hscP 4 (hmul (hmul (hpow 3 hvT) hfr) hfpr)) (hscP 2 (hmul (hmul (hpow 3 hvT)
              hvR) hq2))) (hscP 3 (hmul (hpow 2 hvR) hl2u)),
            hscP 24 (hmul (hpow 2 hvR) hfr),
            hadd (hscP 3 hvR) hu,
            hadd (hscP 3 (hpow 2 hvR)) (hscP 3 (hmul hvR hu)),
            hadd (hhorner _) (hmul hu (hhorner _)),
            hadd (hhorner _) (hmul hu (hhorner _))⟩
        rcases hs2 with ⟨ha3, hB3, ha2, hB2, ha1, hB1, hE1, hE2, hwqYr, hwqYu⟩
        let s3A := sr2a_evalS3 A s1A s2A; let s3B := sr2a_evalS3 B s1B s2B
        have hs3 : sr2a_QRel Rel s3A.2.2.2.2.2.2.2.2.1 s3B.2.2.2.2.2.2.2.2.1 ∧
            sr2a_QRel Rel s3A.2.2.2.2.2.2.2.2.2.1 s3B.2.2.2.2.2.2.2.2.2.1 ∧
            sr2a_QRel Rel s3A.2.2.2.2.2.2.2.2.2.2.1 s3B.2.2.2.2.2.2.2.2.2.2.1 ∧
            sr2a_QRel Rel s3A.2.2.2.2.2.2.2.2.2.2.2.1 s3B.2.2.2.2.2.2.2.2.2.2.2.1 ∧
            sr2a_QRel Rel s3A.2.2.2.2.2.2.2.2.2.2.2.2.1 s3B.2.2.2.2.2.2.2.2.2.2.2.2.1 ∧
            sr2a_QRel Rel s3A.2.2.2.2.2.2.2.2.2.2.2.2.2 s3B.2.2.2.2.2.2.2.2.2.2.2.2.2 := by
          dsimp only [s3A, s3B, sr2a_evalS3]
          have hc33 := hprod125 hfrfu ha3 hB3 ha3 hB3
          have hc32 := hprod125 hfrfu ha3 hB3 ha2 hB2
          have hc22 := hprod125 hfrfu ha2 hB2 ha2 hB2
          have hc31 := hprod125 hfrfu ha3 hB3 ha1 hB1
          have hc12 := hprod125 hfrfu ha1 hB1 ha2 hB2
          have hqE1 : sr2a_QRel Rel (s2A.2.2.2.2.2.2.1, sr2a_cstP A 0) (s2B.2.2.2.2.2.2.1,
              sr2a_cstP B 0) := ⟨hE1, hcP 0⟩
          have hqE2 : sr2a_QRel Rel (s2A.2.2.2.2.2.2.2.1, sr2a_cstP A 0) (s2B.2.2.2.2.2.2.2.1,
              sr2a_cstP B 0) := ⟨hE2, hcP 0⟩
          have hd64 := hscP 64 (hmul (hpow 3 hfr) (hpow 6 hvT))
          have hqD64 : sr2a_QRel Rel (_, _) (_, _) := ⟨hd64, hcP 0⟩
          have hz1 := hqSub (hqSub (hqScP 5 hqD64) (hqScP 2 hc32)) (hqMul hp2 hqE1 hc33)
          have hz2 :=
              hqSub (hqSub (hqAdd hc22 (hqScP 2 hc31)) (hqMul hp2 hqE1 hz1)) (hqMul hp2 hqE2 hc33)
          have hwsq : sr2a_QRel Rel (_, _) (_, _) :=
              ⟨hadd (hscP 5 (hmul (hpow 2 hwqYr) hfr)) (hscP 5 (hmul (hpow 2 hwqYu) hfu)),
              hscP 2 (hmul hwqYr hwqYu)⟩
          have hrest := hqAdd (hqSub (hqAdd (hqSub (hqAdd (hqSub (hqSub
            (hqNeg (hqMul hp2 (hqMul hp2 hqE1 hqE2) hc33)) (hqMul hp2 hqE1 hc22))
            (hqScP 5 (hqMul hp2 hqE1 hc33))) (hqScP 5 (hqMul hp2 hqE2 hqD64)))
            (hqScP 4 (hqMul hp2 hqE2 hc32))) (hqScP 25 hqD64)) (hqScP 10 hc32)) (hqScP 2 hc12)
          have hz3 := hqAdd hwsq hrest
          have hlhsW := hqAdd (hqSub (hqAdd (hqMul hp2 hqE1 hc32) (hqMul hp2 hqE2 hc33)) hc31) hc22
          have hrhsW : sr2a_QRel Rel (_, _) (_, _) :=
              ⟨hscP 40 (hmul (hmul (hpow 2 hfr) (hpow 3 hvT)) hwqYr),
              hscP 8 (hmul (hmul hfr (hpow 3 hvT)) hwqYu)⟩
          exact ⟨hc33, hz1, hz2, hz3, hlhsW, hrhsW⟩
        rcases hs3 with ⟨hz0, hz1, hz2, hz3, hlhsW, hrhsW⟩
        let s4A := sr2a_evalS4 A s1A; let s4B := sr2a_evalS4 B s1B
        have hs4 : sr2a_QRel Rel s4A.1 s4B.1 ∧ sr2a_QRel Rel s4A.2.1 s4B.2.1 ∧ sr2a_QRel Rel
            s4A.2.2.1 s4B.2.2.1 ∧
            sr2a_QRel Rel s4A.2.2.2.1 s4B.2.2.2.1 ∧ sr2a_QRel Rel s4A.2.2.2.2.1 s4B.2.2.2.2.1 ∧
            sr2a_QRel Rel s4A.2.2.2.2.2.1 s4B.2.2.2.2.2.1 ∧ sr2a_QRel Rel s4A.2.2.2.2.2.2.1
              s4B.2.2.2.2.2.2.1 ∧
            sr2a_QRel Rel s4A.2.2.2.2.2.2.2.1 s4B.2.2.2.2.2.2.2.1 ∧ sr2a_QRel Rel
              s4A.2.2.2.2.2.2.2.2.1 s4B.2.2.2.2.2.2.2.2.1 ∧
            sr2a_QRel Rel s4A.2.2.2.2.2.2.2.2.2 s4B.2.2.2.2.2.2.2.2.2 := by
          dsimp only [s4A, s4B, sr2a_evalS4]
          have hsRU := hadd hvR hu
          have hprRU := hmul hvR hu
          have ht2 := hpow 2 hvT
          have hy3A :=
              hsub (hadd (hscP 5 hfu) (hscP 5 hfr)) (hscP 5 (hmul (hmul ht2 hsRU) (hsub (hsub (hpow
              2 hsRU) hprRU) (hcP 5))))
          exact ⟨⟨hscP 5 ht2, hcP 0⟩, ⟨hscP 5 (hmul ht2 hsRU), hcP 0⟩, ⟨hscP 5 (hmul ht2 hprRU),
              hcP 0⟩,
            ⟨hy3A, hcN 2⟩, ⟨hy3A, hcP 2⟩,
            ⟨hhorner _, hcP 0⟩, ⟨hhorner _, hcP 0⟩, ⟨hhorner _, hcP 0⟩, ⟨hhorner _, hcP 0⟩,
              ⟨hscP 2 ht2, hcP 0⟩⟩
        rcases hs4 with ⟨hy0, hy1, hy2, hyp3, hym3, hx0, hx1, hx2, hx3, hfac⟩
        exact hmkPairs hp2 (hvec4 hz0 hz1 hz2 hz3) (hvec4 hy0 hy1 hy2 hyp3) (hvec4 hy0 hy1 hy2 hym3)
            (hvec4 hx0 hx1 hx2 hx3) hfac hlhsW hrhsW
      have hchkAll : sr2a_chkAll = true := by as_aux_lemma => rfl
      have hchk_all : ∀ pr ∈ sr2a_evalAll (sr2a_pcOps sr2a_vr sr2a_vt), sr2a_qEq pr.1 pr.2 = true :=
        List.all_eq_true.mp hchkAll
      have hrel_pm := hevalAll_rel hpc_mv_rel
      have hmv_eq : ∀ pr ∈ sr2a_evalAll sr2a_mvOps, pr.1.1 = pr.2.1 ∧ pr.1.2 = pr.2.2 := by
        have hgen : ∀ {l1 : sr2a_Out sr2a_PC} {l2 : sr2a_Out (MvPolynomial (Fin 2) ℤ)},
            List.Forall₂ (fun x y => sr2a_QRel sr2a_PCInv x.1 y.1 ∧ sr2a_QRel sr2a_PCInv x.2 y.2) l1
              l2 →
            (∀ pr ∈ l1, sr2a_qEq pr.1 pr.2 = true) →
            ∀ pr ∈ l2, pr.1.1 = pr.2.1 ∧ pr.1.2 = pr.2.2 := by
          intro l1 l2 hf hall
          induction hf with
          | nil => intro _ h; cases h
          | cons hhd htl ih =>
            intro pr hmem
            rcases List.mem_cons.mp hmem with rfl | hmem'
            · exact hqEq_sound hhd.1 hhd.2 (hall _ (List.mem_cons_self ..))
            · exact ih (fun x hx => hall x (List.mem_cons_of_mem _ hx)) pr hmem'
        exact hgen hrel_pm hchk_all
      intro r' t' p'
      have hmv_rat_rel : sr2a_OpsRel (fun m q => MvPolynomial.aeval ![r', t'] m =
          q) sr2a_mvOps (sr2a_ratOps r' t') := by
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro n; simp [sr2a_mvOps, sr2a_ratOps, sr2a_cstP]
        · intro n; simp [sr2a_mvOps, sr2a_ratOps, sr2a_cstN]
        · simp [sr2a_mvOps, sr2a_ratOps, sr2a_vR]
        · simp [sr2a_mvOps, sr2a_ratOps, sr2a_vT]
        · intro _ _ ha; simp [sr2a_mvOps, sr2a_ratOps, sr2a_neg, ha]
        · intro _ _ _ _ ha hb; simp [sr2a_mvOps, sr2a_ratOps, sr2a_add, ha, hb]
        · intro _ _ _ _ ha hb; simp [sr2a_mvOps, sr2a_ratOps, sr2a_sub, ha, hb]
        · intro _ _ _ _ ha hb; simp [sr2a_mvOps, sr2a_ratOps, sr2a_mul, ha, hb]
        · intro c _ _ ha; simp [sr2a_mvOps, sr2a_ratOps, sr2a_scP, ha]
        · intro c _ _ ha; simp [sr2a_mvOps, sr2a_ratOps, sr2a_scN, ha]
        · intro _ _ n ha; simp [sr2a_mvOps, sr2a_ratOps, sr2a_pow, ha]
      have hrel_mr := hevalAll_rel hmv_rat_rel
      have hgen2 : ∀ {l1 : sr2a_Out (MvPolynomial (Fin 2) ℤ)} {l2 : sr2a_Out ℚ},
          List.Forall₂ (fun x y =>
            sr2a_QRel (fun m q => MvPolynomial.aeval ![r', t'] m = q) x.1 y.1 ∧
            sr2a_QRel (fun m q => MvPolynomial.aeval ![r', t'] m = q) x.2 y.2) l1 l2 →
          (∀ pr ∈ l1, pr.1.1 = pr.2.1 ∧ pr.1.2 = pr.2.2) →
          ∀ pr ∈ l2, pr.1.1 + pr.1.2 * p' = pr.2.1 + pr.2.2 * p' := by
        intro l1 l2 hf hall
        induction hf with
        | nil => intro _ h; cases h
        | cons hhd htl ih =>
          intro pr hmem
          rcases List.mem_cons.mp hmem with rfl | hmem'
          · obtain ⟨he1, he2⟩ := hall _ (List.mem_cons_self ..)
            rw [← hhd.1.1, ← hhd.1.2, ← hhd.2.1, ← hhd.2.2, he1, he2]
          · exact ih (fun x hx => hall x (List.mem_cons_of_mem _ hx)) pr hmem'
      exact hgen2 hrel_mr hmv_eq
  have hconj15 : ∀ (r u yr yu : ℚ) (hru : u ≠ r) (hyr : yr ≠ 0) (hyu : yu ≠ 0)
      (hFr : yr ^ 2 = (curvePoly45 ℚ).eval r) (hFu : yu ^ 2 = (curvePoly45 ℚ).eval u),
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
             Polynomial.C yr)) := by
    clear r u yr yu hru hyr hyu hFr hFu hrat_eqs
    as_aux_lemma =>
      intro r u yr yu hru hyr hyu hFr hFu
      have hF_poly : curvePoly45 ℚ =
          Polynomial.C 5 * Polynomial.X ^ 5 - Polynomial.C 25 * Polynomial.X ^ 3 +
            Polynomial.C 20 * Polynomial.X + Polynomial.C 25 := by
        simp only [curvePoly45, polyF45, map_ofNat]
        ring
      have hFp_poly : (curvePoly45 ℚ).derivative =
          Polynomial.C 25 * Polynomial.X ^ 4 - Polynomial.C 75 * Polynomial.X ^ 2 +
            Polynomial.C 20 := by
        rw [hF_poly]
        simp only [Polynomial.derivative_add, Polynomial.derivative_sub, Polynomial.derivative_mul,
          Polynomial.derivative_pow, Polynomial.derivative_X, Polynomial.derivative_C,
          Nat.cast_ofNat]
        simp only [map_ofNat]
        ring
      have hFpp_poly : (curvePoly45 ℚ).derivative.derivative =
          Polynomial.C 100 * Polynomial.X ^ 3 - Polynomial.C 150 * Polynomial.X := by
        rw [hFp_poly]
        simp only [Polynomial.derivative_add, Polynomial.derivative_sub, Polynomial.derivative_mul,
          Polynomial.derivative_pow, Polynomial.derivative_X, Polynomial.derivative_C,
          Nat.cast_ofNat]
        simp only [map_ofNat]
        ring
      obtain ⟨fr, hfr_def⟩ : ∃ x : ℚ, x = r ^ 5 - 5 * r ^ 3 + 4 * r + 5 := ⟨_, rfl⟩
      obtain ⟨fu, hfu_def⟩ : ∃ x : ℚ, x = u ^ 5 - 5 * u ^ 3 + 4 * u + 5 := ⟨_, rfl⟩
      obtain ⟨fpr, hfpr_def⟩ : ∃ x : ℚ, x = 5 * r ^ 4 - 15 * r ^ 2 + 4 := ⟨_, rfl⟩
      obtain ⟨fppr, hfppr_def⟩ : ∃ x : ℚ, x = 20 * r ^ 3 - 30 * r := ⟨_, rfl⟩
      obtain ⟨t, ht_def⟩ : ∃ x : ℚ, x = u - r := ⟨_, rfl⟩
      obtain ⟨p, hp_def⟩ : ∃ x : ℚ, x = yr * yu := ⟨_, rfl⟩
      have ht_ne : t ≠ 0 := by rw [ht_def]; exact sub_ne_zero.mpr hru
      have hFr_val : (curvePoly45 ℚ).eval r = 5 * fr := by
        rw [hF_poly, hfr_def]
        simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
            Polynomial.eval_pow,
          Polynomial.eval_C, Polynomial.eval_X]
        ring
      have hFu_val : (curvePoly45 ℚ).eval u = 5 * fu := by
        rw [hF_poly, hfu_def]
        simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
            Polynomial.eval_pow,
          Polynomial.eval_C, Polynomial.eval_X]
        ring
      have hFpr_val : (curvePoly45 ℚ).derivative.eval r = 5 * fpr := by
        rw [hFp_poly, hfpr_def]
        simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
            Polynomial.eval_pow,
          Polynomial.eval_C, Polynomial.eval_X]
        ring
      have hFppr_val : (curvePoly45 ℚ).derivative.derivative.eval r = 5 * fppr := by
        rw [hFpp_poly, hfppr_def]
        simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
          Polynomial.eval_C, Polynomial.eval_X]
        ring
      have hyr2 : yr ^ 2 = 5 * fr := hFr.trans hFr_val
      have hyu2 : yu ^ 2 = 5 * fu := hFu.trans hFu_val
      have hp2 : p ^ 2 = 25 * fr * fu := by
        rw [hp_def]
        linear_combination yu ^ 2 * hyr2 + 5 * fr * hyu2
      have hDE2_ne : j45Sr2aDE2 r u yr ≠ 0 := by
        dsimp only [j45Sr2aDE2]
        exact mul_ne_zero (mul_ne_zero (by
            norm_num) (pow_ne_zero 3 hyr)) (pow_ne_zero 3 (sub_ne_zero.mpr hru))
      have hDE2_sq : j45Sr2aDE2 r u yr ^ 2 = 8000 * fr ^ 3 * t ^ 6 := by
        dsimp only [j45Sr2aDE2]; rw [ht_def]
        have hyr6 : yr ^ 6 = 125 * fr ^ 3 := by
          calc yr ^ 6 = (yr ^ 2) ^ 3 := by ring
            _ = (5 * fr) ^ 3 := by rw [hyr2]
            _ = 125 * fr ^ 3 := by ring
        linear_combination 64 * (u - r) ^ 6 * hyr6
      have hAE2 : j45Sr2aAE2 r u =
          Polynomial.X ^ 4 - Polynomial.C (3 * r + u) * Polynomial.X ^ 3 +
            Polynomial.C (3 * r ^ 2 + 3 * r * u) * Polynomial.X ^ 2 -
            Polynomial.C (r ^ 3 + 3 * r ^ 2 * u) * Polynomial.X + Polynomial.C (r ^ 3 * u) := by
        simp only [j45Sr2aAE2, map_add, map_mul, map_pow, map_ofNat]
        ring
      obtain ⟨q2, hq2_def⟩ : ∃ x : ℚ, x = 2 * fr * fppr - fpr ^ 2 := ⟨_, rfl⟩
      obtain ⟨l2u, hl2u_def⟩ : ∃ x : ℚ, x = 8 * fr ^ 2 + 4 * fr * fpr * t + q2 * t ^ 2 := ⟨_, rfl⟩
      let a3 : ℚ := -l2u
      let B3 : ℚ := 8 * fr
      let a2 : ℚ := t ^ 3 * q2 + 3 * r * l2u
      let B2 : ℚ := -24 * r * fr
      let a1 : ℚ := 4 * t ^ 3 * fr * fpr - 2 * t ^ 3 * r * q2 - 3 * r ^ 2 * l2u
      let B1 : ℚ := 24 * r ^ 2 * fr
      let a0 : ℚ := 8 * t ^ 3 * fr ^ 2 - 4 * t ^ 3 * r * fr * fpr + t ^ 3 * r ^ 2 * q2 + r ^ 3 * l2u
      let B0 : ℚ := -8 * r ^ 3 * fr
      let T : Polynomial ℚ := Polynomial.X - Polynomial.C r
      let L2p : Polynomial ℚ :=
        Polynomial.C (200 * fr ^ 2) + Polynomial.C (100 * fr * fpr) * T +
          Polynomial.C (25 * q2) * T ^ 2
      have hHE2_L2 : j45Sr2aHE2 r u yr yu =
          Polynomial.C (t ^ 3) * L2p + Polynomial.C (40 * fr * p - 25 * l2u) * T ^ 3 := by
        dsimp only [j45Sr2aHE2, L2p, T]
        rw [hFr_val, hFpr_val, hFppr_val]
        have h1 : 8 * (5 * fr) ^ 2 = 200 * fr ^ 2 := by ring
        have h2 : 4 * (5 * fr) * (5 * fpr) = 100 * fr * fpr := by ring
        have h3 : 2 * (5 * fr) * (5 * fppr) - (5 * fpr) ^ 2 = 25 * q2 := by rw [hq2_def]; ring
        have h4 : (Polynomial.C (200 * fr ^ 2) + Polynomial.C (100 * fr * fpr) * (Polynomial.X -
            Polynomial.C r) +
            Polynomial.C (25 * q2) * (Polynomial.X - Polynomial.C r) ^ 2).eval u = 25 * l2u := by
          simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
              Polynomial.eval_pow,
            Polynomial.eval_C, Polynomial.eval_X]
          rw [hl2u_def, ht_def]; ring
        have h5 : 8 * (5 * fr) * yr * yu - 25 * l2u = 40 * fr * p - 25 * l2u := by rw [hp_def]; ring
        rw [h1, h2, h3, h4, h5, ht_def]
      have hshift_cub : ∀ (d0 d1 d2 d3 : ℚ),
          Polynomial.C d0 + Polynomial.C d1 * T + Polynomial.C d2 * T ^ 2 +
            Polynomial.C d3 * T ^ 3 =
          Polynomial.C d3 * Polynomial.X ^ 3 +
          Polynomial.C (d2 - 3 * r * d3) * Polynomial.X ^ 2 +
          Polynomial.C (d1 - 2 * r * d2 + 3 * r ^ 2 * d3) * Polynomial.X +
          Polynomial.C (d0 - r * d1 + r ^ 2 * d2 - r ^ 3 * d3) := by
        intro d0 d1 d2 d3
        dsimp only [T]
        simp only [map_add, map_sub, map_mul, map_pow, map_ofNat]
        ring
      have hHE2_exp : j45Sr2aHE2 r u yr yu =
          Polynomial.C (25 * a3 + 5 * B3 * p) * Polynomial.X ^ 3 +
          Polynomial.C (25 * a2 + 5 * B2 * p) * Polynomial.X ^ 2 +
          Polynomial.C (25 * a1 + 5 * B1 * p) * Polynomial.X +
          Polynomial.C (25 * a0 + 5 * B0 * p) := by
        have hmul : Polynomial.C (t ^ 3) * L2p + Polynomial.C (40 * fr * p - 25 * l2u) * T ^ 3 =
            Polynomial.C (t ^ 3 * (200 * fr ^ 2)) +
            Polynomial.C (t ^ 3 * (100 * fr * fpr)) * T +
            Polynomial.C (t ^ 3 * (25 * q2)) * T ^ 2 +
            Polynomial.C (40 * fr * p - 25 * l2u) * T ^ 3 := by
          dsimp only [L2p]
          simp only [Polynomial.C_mul]
          ring
        rw [hHE2_L2, hmul, hshift_cub]
        have hd3 : 40 * fr * p - 25 * l2u = 25 * a3 + 5 * B3 * p := by dsimp only [a3, B3]; ring
        have hd2 : t ^ 3 * (25 * q2) - 3 * r * (40 * fr * p - 25 * l2u) = 25 * a2 + 5 * B2 * p := by
          dsimp only [a2, B2]; ring
        have hd1 : t ^ 3 * (100 * fr * fpr) - 2 * r * (t ^ 3 * (25 * q2)) +
            3 * r ^ 2 * (40 * fr * p - 25 * l2u) = 25 * a1 + 5 * B1 * p := by
          dsimp only [a1, B1]; ring
        have hd0 : t ^ 3 * (200 * fr ^ 2) - r * (t ^ 3 * (100 * fr * fpr)) +
            r ^ 2 * (t ^ 3 * (25 * q2)) - r ^ 3 * (40 * fr * p - 25 * l2u) =
              25 * a0 + 5 * B0 * p := by
          dsimp only [a0, B0]; ring
        rw [hd0, hd1, hd2, hd3]
      have hcoeff_cub : ∀ (d₃ d₂ d₁ d₀ : ℚ),
          let P : Polynomial ℚ :=
            Polynomial.C d₃ * Polynomial.X ^ 3 + Polynomial.C d₂ * Polynomial.X ^ 2 +
            Polynomial.C d₁ * Polynomial.X + Polynomial.C d₀
          P.coeff 3 = d₃ ∧ P.coeff 2 = d₂ ∧ P.coeff 1 = d₁ ∧ P.coeff 0 = d₀ := by
        intro d₃ d₂ d₁ d₀
        refine ⟨?_, ?_, ?_, ?_⟩ <;>
          simp [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
            Polynomial.coeff_X, Polynomial.coeff_C]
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
      have hcop_ru : IsCoprime (Polynomial.X - Polynomial.C r) (Polynomial.X - Polynomial.C u) := by
        refine ⟨Polynomial.C t⁻¹, -Polynomial.C t⁻¹, ?_⟩
        have ht_inv : Polynomial.C t⁻¹ * Polynomial.C t = (1 : Polynomial ℚ) := by
          rw [← map_mul, inv_mul_cancel₀ ht_ne, map_one]
        calc Polynomial.C t⁻¹ * (Polynomial.X - Polynomial.C r) +
              -Polynomial.C t⁻¹ * (Polynomial.X - Polynomial.C u)
            = Polynomial.C t⁻¹ * Polynomial.C t := by
                rw [ht_def]; simp only [map_sub]; ring
          _ = 1 := ht_inv
      have hHE2_eval_r : (j45Sr2aHE2 r u yr yu).eval r = j45Sr2aDE2 r u yr * yr := by
        dsimp only [j45Sr2aHE2, j45Sr2aDE2]
        rw [hFr_val]
        simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
            Polynomial.eval_pow,
          Polynomial.eval_C, Polynomial.eval_X, sub_self, zero_pow (by norm_num : 2 ≠ 0),
          zero_pow (by norm_num : 3 ≠ 0), mul_zero, add_zero]
        linear_combination -8 * (u - r) ^ 3 * (yr ^ 2 + 5 * fr) * hyr2
      have hHE2_eval_u : (j45Sr2aHE2 r u yr yu).eval u = j45Sr2aDE2 r u yr * yu := by
        dsimp only [j45Sr2aHE2, j45Sr2aDE2]
        rw [hFr_val]
        simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
            Polynomial.eval_pow,
          Polynomial.eval_C, Polynomial.eval_X]
        linear_combination -8 * (u - r) ^ 3 * yr * yu * hyr2
      have hdiv5a : (Polynomial.X - Polynomial.C r) ^ 2 ∣
          j45Sr2aHE2 r u yr yu - Polynomial.C (j45Sr2aDE2 r u yr) *
            (Polynomial.C ((curvePoly45 ℚ).derivative.eval r / (2 * yr)) * (Polynomial.X -
              Polynomial.C r) +
              Polynomial.C yr) := by
        refine ⟨Polynomial.C (t ^ 3 * (25 * q2)) +
          Polynomial.C (40 * fr * p - 25 * l2u) * (Polynomial.X - Polynomial.C r), ?_⟩
        have hD_mul1 : j45Sr2aDE2 r u yr * ((curvePoly45 ℚ).derivative.eval r / (2 * yr)) =
            100 * fr * fpr * t ^ 3 := by
          rw [hFpr_val]
          dsimp only [j45Sr2aDE2]; rw [ht_def]
          calc 8 * yr ^ 3 * (u - r) ^ 3 * (5 * fpr / (2 * yr))
              = 20 * yr ^ 2 * fpr * (u - r) ^ 3 := by field_simp [hyr]; ring
            _ = 20 * (5 * fr) * fpr * (u - r) ^ 3 := by rw [hyr2]
            _ = 100 * fr * fpr * (u - r) ^ 3 := by ring
        have hD_mul2 : j45Sr2aDE2 r u yr * yr = 200 * fr ^ 2 * t ^ 3 := by
          dsimp only [j45Sr2aDE2]; rw [ht_def]
          linear_combination 8 * (u - r) ^ 3 * (yr ^ 2 + 5 * fr) * hyr2
        have hrhs_lin : Polynomial.C (j45Sr2aDE2 r u yr) *
            (Polynomial.C ((curvePoly45 ℚ).derivative.eval r / (2 * yr)) * (Polynomial.X -
              Polynomial.C r) +
              Polynomial.C yr) =
            Polynomial.C (100 * fr * fpr * t ^ 3) * (Polynomial.X - Polynomial.C r) +
            Polynomial.C (200 * fr ^ 2 * t ^ 3) := by
          rw [mul_add, ← mul_assoc, ← Polynomial.C_mul, ← Polynomial.C_mul, hD_mul1, hD_mul2]
        rw [hrhs_lin, hHE2_L2]
        dsimp only [L2p, T]
        have hm1 : Polynomial.C (t ^ 3) * Polynomial.C (200 * fr ^ 2) =
            Polynomial.C (200 * fr ^ 2 * t ^ 3) := by
          rw [← Polynomial.C_mul]; congr 1; ring
        have hm2 : Polynomial.C (t ^ 3) * Polynomial.C (100 * fr * fpr) =
            Polynomial.C (100 * fr * fpr * t ^ 3) := by
          rw [← Polynomial.C_mul]; congr 1; ring
        have hm3 : Polynomial.C (t ^ 3) * Polynomial.C (25 * q2) =
            Polynomial.C (t ^ 3 * (25 * q2)) := by
          rw [← Polynomial.C_mul]
        rw [mul_add, mul_add, ← mul_assoc, ← mul_assoc, hm1, hm2, hm3]
        ring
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
          have hdiv : (yu - yr) / (u - r) * (u - r) + yr = yu := by
            have hne : u - r ≠ 0 := sub_ne_zero.mpr hru
            field_simp [hne]; ring
          rw [hdiv, sub_self]
      have hconj4 : j45Sr2aHE2 r u yr yu ^ 2 - Polynomial.C (j45Sr2aDE2 r u yr) ^ 2 *
          curvePoly45 ℚ =
          j45Sr2aAE2 r u *
            (Polynomial.C (j45Sr2aZE2 r u yr yu 0) * Polynomial.X ^ 2 -
             Polynomial.C (j45Sr2aZE2 r u yr yu 1) * Polynomial.X +
             Polynomial.C (j45Sr2aZE2 r u yr yu 2)) := by
        set LHS : Polynomial ℚ :=
          j45Sr2aHE2 r u yr yu ^ 2 - Polynomial.C (j45Sr2aDE2 r u yr) ^ 2 * curvePoly45 ℚ
        set RHS : Polynomial ℚ :=
          j45Sr2aAE2 r u *
            (Polynomial.C (j45Sr2aZE2 r u yr yu 0) * Polynomial.X ^ 2 -
             Polynomial.C (j45Sr2aZE2 r u yr yu 1) * Polynomial.X +
             Polynomial.C (j45Sr2aZE2 r u yr yu 2))
        have hT_taylor : curvePoly45 ℚ =
            Polynomial.C (5 * fr) + Polynomial.C (5 * fpr) * T +
            Polynomial.C (5 * fppr / 2) * T ^ 2 +
            T ^ 3 *
              (Polynomial.C (50 * r ^ 2 - 25) + Polynomial.C (25 * r) * T +
                Polynomial.C 5 * T ^ 2) := by
          dsimp only [T]
          have hfppr_half : 5 * fppr / 2 = 50 * r ^ 3 - 75 * r := by rw [hfppr_def]; ring
          rw [hF_poly, hfppr_half, hfr_def, hfpr_def]
          simp only [map_add, map_sub, map_mul, map_pow, map_ofNat]
          ring
        have hdvd_r3 : (Polynomial.X - Polynomial.C r) ^ 3 ∣ LHS := by
          change T ^ 3 ∣ LHS; dsimp only [LHS]
          have hC_sq : Polynomial.C (j45Sr2aDE2 r u yr) ^ 2 = Polynomial.C (8000 * fr ^ 3 *
              t ^ 6) := by
            rw [← Polynomial.C_pow, hDE2_sq]
          rw [hC_sq, hT_taylor, hHE2_L2]
          have habs : ∀ (c0 c1 c2 c3 D2 f0 f1 f2 : ℚ) (R : Polynomial ℚ),
              c0 ^ 2 = D2 * f0 → 2 * c0 * c1 = D2 * f1 → c1 ^ 2 + 2 * c0 * c2 = D2 * f2 →
              (Polynomial.C c0 + Polynomial.C c1 * T + Polynomial.C c2 * T ^ 2 +
                Polynomial.C c3 * T ^ 3) ^ 2 -
                Polynomial.C D2 * (Polynomial.C f0 + Polynomial.C f1 * T +
                  Polynomial.C f2 * T ^ 2 + T ^ 3 * R) =
                T ^ 3 * (Polynomial.C (2 * c1 * c2) + Polynomial.C (c2 ^ 2) * T +
                  2 * (Polynomial.C c0 + Polynomial.C c1 * T + Polynomial.C c2 * T ^ 2) *
                    Polynomial.C c3 +
                  Polynomial.C c3 ^ 2 * T ^ 3 - Polynomial.C D2 * R) := by
            intro c0 c1 c2 c3 D2 f0 f1 f2 R h0 h1 h2
            have h0' : Polynomial.C c0 ^ 2 = Polynomial.C D2 * Polynomial.C f0 := by
              rw [← Polynomial.C_pow, ← Polynomial.C_mul, h0]
            have h1' : 2 * Polynomial.C c0 * Polynomial.C c1 = Polynomial.C D2 * Polynomial.C f1 :=
                by
              rw [show (2 : Polynomial ℚ) = Polynomial.C 2 from rfl, ← Polynomial.C_mul,
                  ← Polynomial.C_mul, ← Polynomial.C_mul, h1]
            have h2' : Polynomial.C c1 ^ 2 + 2 * Polynomial.C c0 * Polynomial.C c2 =
                Polynomial.C D2 * Polynomial.C f2 := by
              rw [show (2 : Polynomial ℚ) = Polynomial.C 2 from rfl, ← Polynomial.C_pow,
                  ← Polynomial.C_mul,
                ← Polynomial.C_mul, ← Polynomial.C_add, ← Polynomial.C_mul, h2]
            have h3' : Polynomial.C (2 * c1 * c2) = 2 * Polynomial.C c1 * Polynomial.C c2 := by
              rw [show (2 : Polynomial ℚ) = Polynomial.C 2 from rfl, ← Polynomial.C_mul,
                  ← Polynomial.C_mul]
            have h4' : Polynomial.C (c2 ^ 2) = Polynomial.C c2 ^ 2 := by rw [Polynomial.C_pow]
            rw [h3', h4']
            linear_combination h0' + T * h1' + T ^ 2 * h2'
          have hL2_mul : Polynomial.C (t ^ 3) * L2p =
              Polynomial.C (200 * fr ^ 2 * t ^ 3) + Polynomial.C (100 * fr * fpr * t ^ 3) * T +
              Polynomial.C (25 * q2 * t ^ 3) * T ^ 2 := by
            dsimp only [L2p]
            rw [mul_add, mul_add, ← mul_assoc, ← mul_assoc, ← Polynomial.C_mul, ← Polynomial.C_mul,
                ← Polynomial.C_mul]
            have s1 : t ^ 3 * (200 * fr ^ 2) = 200 * fr ^ 2 * t ^ 3 := by ring
            have s2 : t ^ 3 * (100 * fr * fpr) = 100 * fr * fpr * t ^ 3 := by ring
            have s3 : t ^ 3 * (25 * q2) = 25 * q2 * t ^ 3 := by ring
            rw [s1, s2, s3]
          rw [hL2_mul]
          refine ⟨_, habs (200 * fr ^ 2 * t ^ 3) (100 * fr * fpr * t ^ 3) (25 * q2 * t ^ 3)
            (40 * fr * p - 25 * l2u) (8000 * fr ^ 3 * t ^ 6) (5 * fr) (5 * fpr) (5 * fppr / 2)
            (Polynomial.C (50 * r ^ 2 - 25) + Polynomial.C (25 * r) * T + Polynomial.C 5 * T ^ 2)
            (by ring) (by ring) (by rw [hq2_def]; ring)⟩
        have hdvd_u : Polynomial.X - Polynomial.C u ∣ LHS := by
          rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def]
          dsimp only [LHS]
          rw [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_mul, Polynomial.eval_pow,
            Polynomial.eval_C, hHE2_eval_u, ← hFu]
          ring
        have hdvd_A : j45Sr2aAE2 r u ∣ LHS - RHS := by
          have hA_dvd_LHS : j45Sr2aAE2 r u ∣ LHS :=
            IsCoprime.mul_dvd (hcop_ru.pow_left) hdvd_r3 hdvd_u
          exact dvd_sub hA_dvd_LHS (dvd_mul_right _ _)
        have hdeg_A : (j45Sr2aAE2 r u).degree = (4 : ℕ) := by
          have hm : (j45Sr2aAE2 r u).Monic :=
            ((Polynomial.monic_X_sub_C r).pow 3).mul (Polynomial.monic_X_sub_C u)
          have hnd : (j45Sr2aAE2 r u).natDegree = 4 := by
            dsimp only [j45Sr2aAE2]
            rw [Polynomial.natDegree_mul (pow_ne_zero 3 (Polynomial.X_sub_C_ne_zero r))
                  (Polynomial.X_sub_C_ne_zero u),
                Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C,
                  Polynomial.natDegree_X_sub_C]
          rw [Polynomial.degree_eq_natDegree hm.ne_zero, hnd]
        have hdeg_lt : (LHS - RHS).degree < (j45Sr2aAE2 r u).degree := by
          rw [hdeg_A, Polynomial.degree_lt_iff_coeff_zero]
          intro n hn
          set c₃ := (j45Sr2aHE2 r u yr yu).coeff 3
          set c₂ := (j45Sr2aHE2 r u yr yu).coeff 2
          set c₁ := (j45Sr2aHE2 r u yr yu).coeff 1
          set c₀ := (j45Sr2aHE2 r u yr yu).coeff 0
          set D := j45Sr2aDE2 r u yr
          set E₁ : ℚ := 3 * r + u
          set E₂ : ℚ := 3 * r ^ 2 + 3 * r * u
          set E₃ : ℚ := r ^ 3 + 3 * r ^ 2 * u
          set E₄ : ℚ := r ^ 3 * u
          set z₀ := j45Sr2aZE2 r u yr yu 0
          set z₁ := j45Sr2aZE2 r u yr yu 1
          set z₂ := j45Sr2aZE2 r u yr yu 2
          have hz0 : z₀ = c₃ ^ 2 := rfl
          have hz1 : z₁ = 5 * D ^ 2 - 2 * c₃ * c₂ - E₁ * c₃ ^ 2 := rfl
          have hz2 : z₂ = c₂ ^ 2 + 2 * c₃ * c₁ - E₁ * z₁ - E₂ * c₃ ^ 2 := rfl
          have hdiff_abs : ∀ (a3' a2' a1' a0' D' e1' e2' e3' e4' w0' w1' w2' : ℚ),
              (Polynomial.C a3' * Polynomial.X ^ 3 + Polynomial.C a2' * Polynomial.X ^ 2 +
                Polynomial.C a1' * Polynomial.X + Polynomial.C a0') ^ 2 -
              Polynomial.C D' ^ 2 * (Polynomial.C 5 * Polynomial.X ^ 5 -
                Polynomial.C 25 * Polynomial.X ^ 3 +
                Polynomial.C 20 * Polynomial.X + Polynomial.C 25) -
              (Polynomial.X ^ 4 - Polynomial.C e1' * Polynomial.X ^ 3 +
                Polynomial.C e2' * Polynomial.X ^ 2 -
                Polynomial.C e3' * Polynomial.X + Polynomial.C e4') *
              (Polynomial.C w0' * Polynomial.X ^ 2 - Polynomial.C w1' * Polynomial.X +
                Polynomial.C w2') =
              Polynomial.C (a3' ^ 2 - w0') * Polynomial.X ^ 6 +
              Polynomial.C (2 * a3' * a2' - 5 * D' ^ 2 + w1' + e1' * w0') * Polynomial.X ^ 5 +
              Polynomial.C (a2' ^ 2 + 2 * a3' * a1' - w2' - e1' * w1' -
                e2' * w0') * Polynomial.X ^ 4 +
              Polynomial.C (2 * a3' * a0' + 2 * a2' * a1' + 25 * D' ^ 2 + e1' * w2' + e2' * w1' +
                e3' * w0') * Polynomial.X ^ 3 +
              Polynomial.C (a1' ^ 2 + 2 * a2' * a0' - e2' * w2' - e3' * w1' -
                e4' * w0') * Polynomial.X ^ 2 +
              Polynomial.C (2 * a1' * a0' - 20 * D' ^ 2 + e3' * w2' + e4' * w1') * Polynomial.X +
              Polynomial.C (a0' ^ 2 - 25 * D' ^ 2 - e4' * w2') := by
            intro a3' a2' a1' a0' D' e1' e2' e3' e4' w0' w1' w2'
            have hp1 : (Polynomial.C a3' * Polynomial.X ^ 3 + Polynomial.C a2' * Polynomial.X ^ 2 +
                Polynomial.C a1' * Polynomial.X + Polynomial.C a0') ^ 2 =
                Polynomial.C (a3' ^ 2) * Polynomial.X ^ 6 +
                Polynomial.C (2 * a3' * a2') * Polynomial.X ^ 5 +
                Polynomial.C (a2' ^ 2 + 2 * a3' * a1') * Polynomial.X ^ 4 +
                Polynomial.C (2 * a3' * a0' + 2 * a2' * a1') * Polynomial.X ^ 3 +
                Polynomial.C (a1' ^ 2 + 2 * a2' * a0') * Polynomial.X ^ 2 +
                Polynomial.C (2 * a1' * a0') * Polynomial.X +
                Polynomial.C (a0' ^ 2) := by
              simp only [map_add, map_mul, map_pow, map_ofNat]; ring
            have hp2 : Polynomial.C D' ^ 2 * (Polynomial.C 5 * Polynomial.X ^ 5 -
                Polynomial.C 25 * Polynomial.X ^ 3 +
                Polynomial.C 20 * Polynomial.X + Polynomial.C 25) =
                Polynomial.C (5 * D' ^ 2) * Polynomial.X ^ 5 -
                Polynomial.C (25 * D' ^ 2) * Polynomial.X ^ 3 +
                Polynomial.C (20 * D' ^ 2) * Polynomial.X +
                Polynomial.C (25 * D' ^ 2) := by
              simp only [map_mul, map_pow, map_ofNat]; ring
            have hp3 : (Polynomial.X ^ 4 - Polynomial.C e1' * Polynomial.X ^ 3 +
                Polynomial.C e2' * Polynomial.X ^ 2 -
                Polynomial.C e3' * Polynomial.X + Polynomial.C e4') *
                (Polynomial.C w0' * Polynomial.X ^ 2 - Polynomial.C w1' * Polynomial.X +
                  Polynomial.C w2') =
                Polynomial.C w0' * Polynomial.X ^ 6 +
                Polynomial.C (-w1' - e1' * w0') * Polynomial.X ^ 5 +
                Polynomial.C (w2' + e1' * w1' + e2' * w0') * Polynomial.X ^ 4 +
                Polynomial.C (-e1' * w2' - e2' * w1' - e3' * w0') * Polynomial.X ^ 3 +
                Polynomial.C (e2' * w2' + e3' * w1' + e4' * w0') * Polynomial.X ^ 2 +
                Polynomial.C (-e3' * w2' - e4' * w1') * Polynomial.X +
                Polynomial.C (e4' * w2') := by
              simp only [map_add, map_sub, map_neg, map_mul]; ring
            rw [hp1, hp2, hp3]
            simp only [neg_mul, Polynomial.C_add, Polynomial.C_sub, Polynomial.C_neg]
            ring
          have hdiff_exp : LHS - RHS =
              Polynomial.C (c₃ ^ 2 - z₀) * Polynomial.X ^ 6 +
              Polynomial.C (2 * c₃ * c₂ - 5 * D ^ 2 + z₁ + E₁ * z₀) * Polynomial.X ^ 5 +
              Polynomial.C (c₂ ^ 2 + 2 * c₃ * c₁ - z₂ - E₁ * z₁ - E₂ * z₀) * Polynomial.X ^ 4 +
              Polynomial.C (2 * c₃ * c₀ + 2 * c₂ * c₁ + 25 * D ^ 2 + E₁ * z₂ + E₂ * z₁ +
                E₃ * z₀) * Polynomial.X ^ 3 +
              Polynomial.C (c₁ ^ 2 + 2 * c₂ * c₀ - E₂ * z₂ - E₃ * z₁ - E₄ * z₀) * Polynomial.X ^ 2 +
              Polynomial.C (2 * c₁ * c₀ - 20 * D ^ 2 + E₃ * z₂ + E₄ * z₁) * Polynomial.X +
              Polynomial.C (c₀ ^ 2 - 25 * D ^ 2 - E₄ * z₂) := by
            dsimp only [LHS, RHS]
            rw [hHE2_canon, hF_poly, hAE2]
            exact hdiff_abs c₃ c₂ c₁ c₀ D E₁ E₂ E₃ E₄ z₀ z₁ z₂
          have h6 : c₃ ^ 2 - z₀ = 0 := by rw [hz0]; generalize c₃ = v3; ring
          have h5 : 2 * c₃ * c₂ - 5 * D ^ 2 + z₁ + E₁ * z₀ = 0 := by
            rw [hz1, hz0]; generalize c₃ = v3; generalize c₂ = v2; generalize D =
                vD; generalize E₁ = vE1; ring
          have h4 : c₂ ^ 2 + 2 * c₃ * c₁ - z₂ - E₁ * z₁ - E₂ * z₀ = 0 := by
            rw [hz2, hz1, hz0]; generalize c₃ = v3; generalize c₂ = v2; generalize c₁ =
                v1; generalize D = vD; generalize E₁ = vE1; generalize E₂ = vE2; ring
          rw [hdiff_exp, h6, h5, h4]
          simp only [map_zero, zero_mul, zero_add, Polynomial.coeff_add, Polynomial.coeff_C_mul,
            Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C]
          have hn3 : n ≠ 3 := by omega
          have hn2 : n ≠ 2 := by omega
          have hn1 : 1 ≠ n := by omega
          have hn0 : n ≠ 0 := by omega
          simp only [hn3, hn2, hn1, hn0, ↓reduceIte, mul_zero, add_zero]
        exact sub_eq_zero.mp (Polynomial.eq_zero_of_dvd_of_degree_lt hdvd_A hdeg_lt)
      exact ⟨hDE2_ne, hAE2, hHE2_canon, hconj4, ⟨hdiv5a, hdiv5b⟩⟩
  have hBT_biquad : ∀ (r' t' p' fr' fu' : ℚ), p' ^ 2 = 25 * fr' * fu' →
      ∀ (i j : Fin 4) (X Y : Fin 4 → ℚ × ℚ),
        (sr2a_biquadQ (sr2a_ratOps r' t') (25 * (fr' * fu')) i j X Y).1 +
        (sr2a_biquadQ (sr2a_ratOps r' t') (25 * (fr' * fu')) i j X Y).2 * p' =
          rkummerBiquad45 i j (fun k => (X k).1 + (X k).2 * p') (fun k => (Y k).1 +
            (Y k).2 * p') := by
    clear r u yr yu hru hyr hyu hFr hFu hrat_eqs hconj15
    as_aux_lemma =>
      intro r' t' p' fr' fu' hp2'
      let OQ := sr2a_ratOps r' t'
      let evQ (x : ℚ × ℚ) : ℚ := x.1 + x.2 * p'
      have hev_add : ∀ x y : ℚ × ℚ, evQ (sr2a_qAdd OQ x y) = evQ x + evQ y := by
        rintro ⟨x1, x2⟩ ⟨y1, y2⟩; dsimp only [evQ, sr2a_qAdd, sr2a_add, OQ, sr2a_ratOps]; ring
      have hev_scP : ∀ (c : ℕ) (x : ℚ × ℚ), evQ (sr2a_qScP OQ c x) = (c : ℚ) * evQ x := by
        rintro c ⟨x1, x2⟩; dsimp only [evQ, sr2a_qScP, sr2a_scP, OQ, sr2a_ratOps]; ring
      have hev_scN : ∀ (c : ℕ) (x : ℚ × ℚ), evQ (sr2a_qScN OQ c x) = -((c : ℚ) * evQ x) := by
        rintro c ⟨x1, x2⟩; dsimp only [evQ, sr2a_qScN, sr2a_scN, OQ, sr2a_ratOps]; ring
      have hev_mul : ∀ x y : ℚ × ℚ, evQ (sr2a_qMul OQ (25 * (fr' * fu')) x y) = evQ x * evQ y := by
        rintro ⟨x1, x2⟩ ⟨y1, y2⟩; dsimp only [evQ, sr2a_qMul, sr2a_add, sr2a_mul, OQ, sr2a_ratOps]
        linear_combination -x2 * y2 * hp2'
      have hev_S : ∀ (X Y : Fin 4 → ℚ × ℚ) (a b c d : Fin 4),
          evQ (sr2a_symPairQ OQ (25 * (fr' * fu')) X Y a b c d) =
            rkummerSymPair45 (fun k => evQ (X k)) (fun k => evQ (Y k)) a b c d := by
        intro X Y a b c d; simp only [sr2a_symPairQ, rkummerSymPair45, hev_add, hev_mul]
      have hev_D : ∀ (X Y : Fin 4 → ℚ × ℚ) (a b : Fin 4),
          evQ (sr2a_diagPairQ OQ (25 * (fr' * fu')) X Y a b) =
            rkummerDiagPair45 (fun k => evQ (X k)) (fun k => evQ (Y k)) a b := by
        intro X Y a b; simp only [sr2a_diagPairQ, rkummerDiagPair45, hev_mul]
      have hev_BT : ∀ (X Y : Fin 4 → ℚ × ℚ) (ts : List sr2a_BTerm),
          evQ (sr2a_evalBTerms OQ (25 * (fr' * fu')) X Y ts) =
            sr2a_evalBTermsRat (fun k => evQ (X k)) (fun k => evQ (Y k)) ts := by
        intro X Y ts; induction ts with
        | nil => simp [sr2a_evalBTerms, sr2a_evalBTermsRat, evQ, OQ, sr2a_ratOps, sr2a_cstP]
        | cons hd tl ih =>
          rcases hd with ⟨isD, isN, a, b, c, d, k⟩
          cases isD <;> cases isN <;>
            simp only [sr2a_evalBTerms, sr2a_evalBTermsRat, hev_add, hev_scP, hev_scN, hev_S,
                hev_D, ih]
      have hBT_00 : ∀ X Y : Fin 4 → ℚ, sr2a_evalBTermsRat X Y sr2a_b00 = rkummerB11_45 X Y :=
          fun X Y => by
        dsimp only [sr2a_b00, sr2a_evalBTermsRat, rkummerB11_45]; generalize rkummerSymPair45 X Y =
          S; generalize rkummerDiagPair45 X Y = D; simp only [Nat.cast_ofNat, Nat.cast_one]; ring
      have hBT_01 : ∀ X Y : Fin 4 → ℚ, sr2a_evalBTermsRat X Y sr2a_b01 = rkummerB12_45 X Y :=
          fun X Y => by
        dsimp only [sr2a_b01, sr2a_evalBTermsRat, rkummerB12_45]; generalize rkummerSymPair45 X Y =
          S; generalize rkummerDiagPair45 X Y = D; simp only [Nat.cast_ofNat, Nat.cast_one]; ring
      have hBT_02 : ∀ X Y : Fin 4 → ℚ, sr2a_evalBTermsRat X Y sr2a_b02 = rkummerB13_45 X Y :=
          fun X Y => by
        dsimp only [sr2a_b02, sr2a_evalBTermsRat, rkummerB13_45]; generalize rkummerSymPair45 X Y =
          S; generalize rkummerDiagPair45 X Y = D; simp only [Nat.cast_ofNat, Nat.cast_one]; ring
      have hBT_03 : ∀ X Y : Fin 4 → ℚ, sr2a_evalBTermsRat X Y sr2a_b03 = rkummerB14_45 X Y :=
          fun X Y => by
        dsimp only [sr2a_b03, sr2a_evalBTermsRat, rkummerB14_45]; generalize rkummerSymPair45 X Y =
          S; generalize rkummerDiagPair45 X Y = D; simp only [Nat.cast_ofNat, Nat.cast_one]; ring
      have hBT_11 : ∀ X Y : Fin 4 → ℚ, sr2a_evalBTermsRat X Y sr2a_b11 = rkummerB22_45 X Y :=
          fun X Y => by
        dsimp only [sr2a_b11, sr2a_evalBTermsRat, rkummerB22_45]; generalize rkummerSymPair45 X Y =
          S; generalize rkummerDiagPair45 X Y = D; simp only [Nat.cast_ofNat, Nat.cast_one]; ring
      have hBT_12 : ∀ X Y : Fin 4 → ℚ, sr2a_evalBTermsRat X Y sr2a_b12 = rkummerB23_45 X Y :=
          fun X Y => by
        dsimp only [sr2a_b12, sr2a_evalBTermsRat, rkummerB23_45]; generalize rkummerSymPair45 X Y =
          S; generalize rkummerDiagPair45 X Y = D; simp only [Nat.cast_ofNat, Nat.cast_one]; ring
      have hBT_13 : ∀ X Y : Fin 4 → ℚ, sr2a_evalBTermsRat X Y sr2a_b13 = rkummerB24_45 X Y :=
          fun X Y => by
        dsimp only [sr2a_b13, sr2a_evalBTermsRat, rkummerB24_45]; generalize rkummerSymPair45 X Y =
          S; generalize rkummerDiagPair45 X Y = D; simp only [Nat.cast_ofNat, Nat.cast_one]; ring
      have hBT_22 : ∀ X Y : Fin 4 → ℚ, sr2a_evalBTermsRat X Y sr2a_b22 = rkummerB33_45 X Y :=
          fun X Y => by
        dsimp only [sr2a_b22, sr2a_evalBTermsRat, rkummerB33_45]; generalize rkummerSymPair45 X Y =
          S; generalize rkummerDiagPair45 X Y = D; simp only [Nat.cast_ofNat, Nat.cast_one]; ring
      have hBT_23 : ∀ X Y : Fin 4 → ℚ, sr2a_evalBTermsRat X Y sr2a_b23 = rkummerB34_45 X Y :=
          fun X Y => by
        dsimp only [sr2a_b23, sr2a_evalBTermsRat, rkummerB34_45]; generalize rkummerSymPair45 X Y =
          S; generalize rkummerDiagPair45 X Y = D; simp only [Nat.cast_ofNat, Nat.cast_one]; ring
      have hBT_33 : ∀ X Y : Fin 4 → ℚ, sr2a_evalBTermsRat X Y sr2a_b33 = rkummerB44_45 X Y :=
          fun X Y => by
        dsimp only [sr2a_b33, sr2a_evalBTermsRat, rkummerB44_45]; generalize rkummerSymPair45 X Y =
          S; generalize rkummerDiagPair45 X Y = D; simp only [Nat.cast_ofNat, Nat.cast_one]; ring
      have hQev_biquad : ∀ (i j : Fin 4) (X Y : Fin 4 → ℚ × ℚ),
          evQ (sr2a_biquadQ OQ (25 * (fr' * fu')) i j X Y) =
            rkummerBiquad45 i j (fun k => evQ (X k)) (fun k => evQ (Y k)) := by
        intro i j X Y
        fin_cases i <;> fin_cases j <;>
          simp only [sr2a_biquadQ, rkummerBiquad45, hev_BT,
            hBT_00, hBT_01, hBT_02, hBT_03, hBT_11, hBT_12, hBT_13, hBT_22, hBT_23, hBT_33]
      exact hQev_biquad
  have hconj6_closed : ∀ (r u yr yu : ℚ) (hru : u ≠ r) (hyr : yr ≠ 0) (hyu : yu ≠ 0)
      (hFr : yr ^ 2 = (curvePoly45 ℚ).eval r) (hFu : yu ^ 2 = (curvePoly45 ℚ).eval u),
      (∀ pr ∈ sr2a_evalAll (sr2a_ratOps r (u - r)), pr.1.1 + pr.1.2 * (yr * yu) =
        pr.2.1 + pr.2.2 * (yr * yu)) →
      (∀ (r' t' p' fr' fu' : ℚ), p' ^ 2 = 25 * fr' * fu' → ∀ (i j : Fin 4) (X Y : Fin 4 → ℚ × ℚ),
        (sr2a_biquadQ (sr2a_ratOps r' t') (25 * (fr' * fu')) i j X Y).1 +
        (sr2a_biquadQ (sr2a_ratOps r' t') (25 * (fr' * fu')) i j X Y).2 * p' =
          rkummerBiquad45 i j (fun k => (X k).1 + (X k).2 * p') (fun k => (Y k).1 + (Y k).2 * p')) →
      ∀ i j : Fin 4,
        (j45Sr2aZE2 r u yr yu i / 125) * j45Sr2aYUs r u yr (-yu) j +
        (j45Sr2aZE2 r u yr yu j / 125) * j45Sr2aYUs r u yr (-yu) i =
          2 * (u - r) ^ 2 * rkummerBiquad45 i j (rkummerDeltaR45 ![0, 1, r,
            r ^ 2]) (j45Sr2aYUs r u yr yu) := by
    clear r u yr yu hru hyr hyu hFr hFu hrat_eqs hconj15 hBT_biquad
    intro r u yr yu hru hyr hyu hFr hFu hrat_all hBT_biquad
    have hF_poly : curvePoly45 ℚ =
        Polynomial.C 5 * Polynomial.X ^ 5 - Polynomial.C 25 * Polynomial.X ^ 3 +
          Polynomial.C 20 * Polynomial.X + Polynomial.C 25 := by
      simp only [curvePoly45, polyF45, map_ofNat]
      ring
    have hFp_poly : (curvePoly45 ℚ).derivative =
        Polynomial.C 25 * Polynomial.X ^ 4 - Polynomial.C 75 * Polynomial.X ^ 2 +
          Polynomial.C 20 := by
      rw [hF_poly]
      simp only [Polynomial.derivative_add, Polynomial.derivative_sub, Polynomial.derivative_mul,
        Polynomial.derivative_pow, Polynomial.derivative_X, Polynomial.derivative_C,
        Nat.cast_ofNat]
      simp only [map_ofNat]
      ring
    have hFpp_poly : (curvePoly45 ℚ).derivative.derivative =
        Polynomial.C 100 * Polynomial.X ^ 3 - Polynomial.C 150 * Polynomial.X := by
      rw [hFp_poly]
      simp only [Polynomial.derivative_add, Polynomial.derivative_sub, Polynomial.derivative_mul,
        Polynomial.derivative_pow, Polynomial.derivative_X, Polynomial.derivative_C,
        Nat.cast_ofNat]
      simp only [map_ofNat]
      ring
    obtain ⟨fr, hfr_def⟩ : ∃ x : ℚ, x = r ^ 5 - 5 * r ^ 3 + 4 * r + 5 := ⟨_, rfl⟩
    obtain ⟨fu, hfu_def⟩ : ∃ x : ℚ, x = u ^ 5 - 5 * u ^ 3 + 4 * u + 5 := ⟨_, rfl⟩
    obtain ⟨fpr, hfpr_def⟩ : ∃ x : ℚ, x = 5 * r ^ 4 - 15 * r ^ 2 + 4 := ⟨_, rfl⟩
    obtain ⟨fppr, hfppr_def⟩ : ∃ x : ℚ, x = 20 * r ^ 3 - 30 * r := ⟨_, rfl⟩
    let t : ℚ := u - r
    let p : ℚ := yr * yu
    have ht_ne : t ≠ 0 := sub_ne_zero.mpr hru
    have hFr_val : (curvePoly45 ℚ).eval r = 5 * fr := by
      rw [hF_poly, hfr_def]
      simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
        Polynomial.eval_C, Polynomial.eval_X]
      ring
    have hFu_val : (curvePoly45 ℚ).eval u = 5 * fu := by
      rw [hF_poly, hfu_def]
      simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
        Polynomial.eval_C, Polynomial.eval_X]
      ring
    have hFpr_val : (curvePoly45 ℚ).derivative.eval r = 5 * fpr := by
      rw [hFp_poly, hfpr_def]
      simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
        Polynomial.eval_C, Polynomial.eval_X]
      ring
    have hFppr_val : (curvePoly45 ℚ).derivative.derivative.eval r = 5 * fppr := by
      rw [hFpp_poly, hfppr_def]
      simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
        Polynomial.eval_C, Polynomial.eval_X]
      ring
    have hyr2 : yr ^ 2 = 5 * fr := hFr.trans hFr_val
    have hyu2 : yu ^ 2 = 5 * fu := hFu.trans hFu_val
    have hp2 : p ^ 2 = 25 * fr * fu := by
      dsimp only [p]
      linear_combination yu ^ 2 * hyr2 + 5 * fr * hyu2
    have hDE2_ne : j45Sr2aDE2 r u yr ≠ 0 := by
      dsimp only [j45Sr2aDE2]
      exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 3 hyr)) (pow_ne_zero 3 ht_ne)
    have hDE2_sq : j45Sr2aDE2 r u yr ^ 2 = 8000 * fr ^ 3 * t ^ 6 := by
      dsimp only [j45Sr2aDE2, t]
      have hyr6 : yr ^ 6 = 125 * fr ^ 3 := by
        calc yr ^ 6 = (yr ^ 2) ^ 3 := by ring
          _ = (5 * fr) ^ 3 := by rw [hyr2]
          _ = 125 * fr ^ 3 := by ring
      linear_combination 64 * (u - r) ^ 6 * hyr6
    obtain ⟨q2, hq2_def⟩ : ∃ x : ℚ, x = 2 * fr * fppr - fpr ^ 2 := ⟨_, rfl⟩
    obtain ⟨l2u, hl2u_def⟩ : ∃ x : ℚ, x = 8 * fr ^ 2 + 4 * fr * fpr * t + q2 * t ^ 2 := ⟨_, rfl⟩
    let a3 : ℚ := -l2u
    let B3 : ℚ := 8 * fr
    let a2 : ℚ := t ^ 3 * q2 + 3 * r * l2u
    let B2 : ℚ := -24 * r * fr
    let a1 : ℚ := 4 * t ^ 3 * fr * fpr - 2 * t ^ 3 * r * q2 - 3 * r ^ 2 * l2u
    let B1 : ℚ := 24 * r ^ 2 * fr
    let a0 : ℚ := 8 * t ^ 3 * fr ^ 2 - 4 * t ^ 3 * r * fr * fpr + t ^ 3 * r ^ 2 * q2 + r ^ 3 * l2u
    let B0 : ℚ := -8 * r ^ 3 * fr
    let T : Polynomial ℚ := Polynomial.X - Polynomial.C r
    let L2p : Polynomial ℚ :=
      Polynomial.C (200 * fr ^ 2) + Polynomial.C (100 * fr * fpr) * T +
        Polynomial.C (25 * q2) * T ^ 2
    have hHE2_L2 : j45Sr2aHE2 r u yr yu =
        Polynomial.C (t ^ 3) * L2p + Polynomial.C (40 * fr * p - 25 * l2u) * T ^ 3 := by
      dsimp only [j45Sr2aHE2, L2p, T]
      rw [hFr_val, hFpr_val, hFppr_val]
      have h1 : 8 * (5 * fr) ^ 2 = 200 * fr ^ 2 := by ring
      have h2 : 4 * (5 * fr) * (5 * fpr) = 100 * fr * fpr := by ring
      have h3 : 2 * (5 * fr) * (5 * fppr) - (5 * fpr) ^ 2 = 25 * q2 := by rw [hq2_def]; ring
      have h4 : (Polynomial.C (200 * fr ^ 2) + Polynomial.C (100 * fr * fpr) * (Polynomial.X -
          Polynomial.C r) +
          Polynomial.C (25 * q2) * (Polynomial.X - Polynomial.C r) ^ 2).eval u = 25 * l2u := by
        simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
            Polynomial.eval_pow,
          Polynomial.eval_C, Polynomial.eval_X]
        rw [hl2u_def]; dsimp only [t]; ring
      have h5 : 8 * (5 * fr) * yr * yu - 25 * l2u = 40 * fr * p - 25 * l2u := by
        dsimp only [p]; ring
      rw [h1, h2, h3, h4, h5]
    have hshift_cub : ∀ (d0 d1 d2 d3 : ℚ),
        Polynomial.C d0 + Polynomial.C d1 * T + Polynomial.C d2 * T ^ 2 + Polynomial.C d3 * T ^ 3 =
        Polynomial.C d3 * Polynomial.X ^ 3 +
        Polynomial.C (d2 - 3 * r * d3) * Polynomial.X ^ 2 +
        Polynomial.C (d1 - 2 * r * d2 + 3 * r ^ 2 * d3) * Polynomial.X +
        Polynomial.C (d0 - r * d1 + r ^ 2 * d2 - r ^ 3 * d3) := by
      intro d0 d1 d2 d3
      dsimp only [T]
      simp only [map_add, map_sub, map_mul, map_pow, map_ofNat]
      ring
    have hHE2_exp : j45Sr2aHE2 r u yr yu =
        Polynomial.C (25 * a3 + 5 * B3 * p) * Polynomial.X ^ 3 +
        Polynomial.C (25 * a2 + 5 * B2 * p) * Polynomial.X ^ 2 +
        Polynomial.C (25 * a1 + 5 * B1 * p) * Polynomial.X +
        Polynomial.C (25 * a0 + 5 * B0 * p) := by
      have hmul : Polynomial.C (t ^ 3) * L2p + Polynomial.C (40 * fr * p - 25 * l2u) * T ^ 3 =
          Polynomial.C (t ^ 3 * (200 * fr ^ 2)) +
          Polynomial.C (t ^ 3 * (100 * fr * fpr)) * T +
          Polynomial.C (t ^ 3 * (25 * q2)) * T ^ 2 +
          Polynomial.C (40 * fr * p - 25 * l2u) * T ^ 3 := by
        dsimp only [L2p]
        simp only [Polynomial.C_mul]
        ring
      rw [hHE2_L2, hmul, hshift_cub]
      have hd3 : 40 * fr * p - 25 * l2u = 25 * a3 + 5 * B3 * p := by dsimp only [a3, B3]; ring
      have hd2 : t ^ 3 * (25 * q2) - 3 * r * (40 * fr * p - 25 * l2u) = 25 * a2 + 5 * B2 * p := by
        dsimp only [a2, B2]; ring
      have hd1 : t ^ 3 * (100 * fr * fpr) - 2 * r * (t ^ 3 * (25 * q2)) +
          3 * r ^ 2 * (40 * fr * p - 25 * l2u) = 25 * a1 + 5 * B1 * p := by
        dsimp only [a1, B1]; ring
      have hd0 : t ^ 3 * (200 * fr ^ 2) - r * (t ^ 3 * (100 * fr * fpr)) +
          r ^ 2 * (t ^ 3 * (25 * q2)) - r ^ 3 * (40 * fr * p - 25 * l2u) = 25 * a0 + 5 * B0 * p :=
            by
        dsimp only [a0, B0]; ring
      rw [hd0, hd1, hd2, hd3]
    have hcoeff_cub : ∀ (d₃ d₂ d₁ d₀ : ℚ),
        let P : Polynomial ℚ :=
          Polynomial.C d₃ * Polynomial.X ^ 3 + Polynomial.C d₂ * Polynomial.X ^ 2 +
          Polynomial.C d₁ * Polynomial.X + Polynomial.C d₀
        P.coeff 3 = d₃ ∧ P.coeff 2 = d₂ ∧ P.coeff 1 = d₁ ∧ P.coeff 0 = d₀ := by
      intro d₃ d₂ d₁ d₀
      refine ⟨?_, ?_, ?_, ?_⟩ <;>
        simp [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
          Polynomial.coeff_X, Polynomial.coeff_C]
    have hc3 : (j45Sr2aHE2 r u yr yu).coeff 3 = 25 * a3 + 5 * B3 * p := by
      rw [hHE2_exp]; exact (hcoeff_cub _ _ _ _).1
    have hc2 : (j45Sr2aHE2 r u yr yu).coeff 2 = 25 * a2 + 5 * B2 * p := by
      rw [hHE2_exp]; exact (hcoeff_cub _ _ _ _).2.1
    have hc1 : (j45Sr2aHE2 r u yr yu).coeff 1 = 25 * a1 + 5 * B1 * p := by
      rw [hHE2_exp]; exact (hcoeff_cub _ _ _ _).2.2.1
    have hc0 : (j45Sr2aHE2 r u yr yu).coeff 0 = 25 * a0 + 5 * B0 * p := by
      rw [hHE2_exp]; exact (hcoeff_cub _ _ _ _).2.2.2
    have hYUs_eval : ∀ (y' : ℚ),
        j45Sr2aYUs r u yr y' =
          ![5 * t ^ 2, 5 * t ^ 2 * (r + u), 5 * t ^ 2 * (r * u),
            (y' - yr) ^ 2 - 5 * t ^ 2 * (r + u) * ((r + u) ^ 2 - r * u - 5)] := by
      intro y'
      have ha_eq : (Polynomial.X - Polynomial.C r) * (Polynomial.X - Polynomial.C u) =
          Polynomial.X ^ 2 - Polynomial.C (r + u) * Polynomial.X + Polynomial.C (r * u) := by
        simp only [map_add, map_mul]; ring
      have ha_deg : ((Polynomial.X - Polynomial.C r) * (Polynomial.X - Polynomial.C u)).natDegree =
          2 := by
        rw [Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero r) (Polynomial.X_sub_C_ne_zero u),
          Polynomial.natDegree_X_sub_C, Polynomial.natDegree_X_sub_C]
      have ha_c1 : ((Polynomial.X - Polynomial.C r) * (Polynomial.X - Polynomial.C u)).coeff 1 =
          -(r + u) := by
        rw [ha_eq]
        simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_X_pow,
          Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_C,
          show (1 : ℕ) ≠ 2 by decide, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte,
          mul_one, zero_sub, add_zero]
      have ha_c0 : ((Polynomial.X - Polynomial.C r) * (Polynomial.X - Polynomial.C u)).coeff 0 =
          r * u := by
        rw [ha_eq]
        simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_X_pow,
          Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_C,
          show (0 : ℕ) ≠ 2 by decide, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte,
          mul_zero, sub_zero, zero_add]
      have hb_c1 : (Polynomial.C ((y' - yr) / (u - r)) * (Polynomial.X - Polynomial.C r) +
          Polynomial.C yr).coeff 1 =
          (y' - yr) / (u - r) := by
        have hlin : Polynomial.C ((y' - yr) / (u - r)) * (Polynomial.X - Polynomial.C r) +
            Polynomial.C yr =
            Polynomial.C ((y' - yr) / (u - r)) * Polynomial.X +
              Polynomial.C (yr - r * ((y' - yr) / (u - r))) := by
          simp only [map_sub, map_mul]; ring
        rw [hlin]
        simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X,
            Polynomial.coeff_C,
          show (1 : ℕ) ≠ 0 by decide, ↓reduceIte, mul_one, add_zero]
      ext i
      fin_cases i
      · change 5 * (u - r) ^ 2 * rkummerRat45 _ _ 0 = 5 * t ^ 2
        simp only [rkummerRat45, ha_deg, show (2 : ℕ) ≠ 0 by
            decide, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte,
          Matrix.cons_val_zero, t]; ring
      · change 5 * (u - r) ^ 2 * rkummerRat45 _ _ 1 = 5 * t ^ 2 * (r + u)
        simp only [rkummerRat45, ha_deg, ha_c1, show (2 : ℕ) ≠ 0 by
            decide, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte,
          Matrix.cons_val_one, Matrix.cons_val_zero, t]; ring
      · change 5 * (u - r) ^ 2 * rkummerRat45 _ _ 2 = 5 * t ^ 2 * (r * u)
        simp only [rkummerRat45, ha_deg, ha_c0, show (2 : ℕ) ≠ 0 by
            decide, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte,
          Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, t]
      · change 5 * (u - r) ^ 2 * rkummerRat45 _ _ 3 = (y' - yr) ^ 2 - 5 * t ^ 2 * (r + u) * ((r +
          u) ^ 2 - r * u - 5)
        simp only [rkummerRat45, ha_deg, ha_c1, ha_c0, hb_c1, show (2 : ℕ) ≠ 0 by
            decide, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte,
          Matrix.cons_val_three, Matrix.tail_cons, Matrix.head_cons, t]
        have hur : u - r ≠ 0 := sub_ne_zero.mpr hru
        field_simp [hur]
    let y3A : ℚ := 5 * fu + 5 * fr - 5 * t ^ 2 * (r + u) * ((r + u) ^ 2 - r * u - 5)
    have hYp : j45Sr2aYUs r u yr yu =
        ![5 * t ^ 2, 5 * t ^ 2 * (r + u), 5 * t ^ 2 * (r * u), y3A - 2 * p] := by
      rw [hYUs_eval yu]
      ext i; fin_cases i
      · rfl
      · rfl
      · rfl
      · change (yu - yr) ^ 2 - 5 * t ^ 2 * (r + u) * ((r + u) ^ 2 - r * u - 5) = y3A - 2 * p
        dsimp only [y3A, p]; linear_combination hyu2 + hyr2
    have hYm : j45Sr2aYUs r u yr (-yu) =
        ![5 * t ^ 2, 5 * t ^ 2 * (r + u), 5 * t ^ 2 * (r * u), y3A + 2 * p] := by
      rw [hYUs_eval (-yu)]
      ext i; fin_cases i
      · rfl
      · rfl
      · rfl
      · change (-yu - yr) ^ 2 - 5 * t ^ 2 * (r + u) * ((r + u) ^ 2 - r * u - 5) = y3A + 2 * p
        dsimp only [y3A, p]; linear_combination hyu2 + hyr2
    have hX2R : rkummerDeltaR45 ![0, 1, r, r ^ 2] =
        ![4 * r ^ 5 - 20 * r ^ 3 + 16 * r + 20,
          8 * r ^ 6 - 40 * r ^ 4 + 32 * r ^ 2 + 40 * r,
          4 * r ^ 7 - 20 * r ^ 5 + 16 * r ^ 3 + 20 * r ^ 2,
          r ^ 8 + 10 * r ^ 6 - 31 * r ^ 4 - 120 * r ^ 3 + 40 * r ^ 2 + 200 * r + 16] := by
      ext i
      fin_cases i
      · change rkummerDelta1R45 ![0, 1, r, r ^ 2] = 4 * r ^ 5 - 20 * r ^ 3 + 16 * r + 20
        simp only [rkummerDelta1R45, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]; ring
      · change rkummerDelta2R45 ![0, 1, r, r ^ 2] = 8 * r ^ 6 - 40 * r ^ 4 + 32 * r ^ 2 + 40 * r
        simp only [rkummerDelta2R45, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]; ring
      · change rkummerDelta3R45 ![0, 1, r, r ^ 2] = 4 * r ^ 7 - 20 * r ^ 5 + 16 * r ^ 3 + 20 * r ^ 2
        simp only [rkummerDelta3R45, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]; ring
      · change rkummerDelta4R45 ![0, 1, r, r ^ 2] = r ^ 8 + 10 * r ^ 6 - 31 * r ^ 4 - 120 * r ^ 3 +
          40 * r ^ 2 + 200 * r + 16
        simp only [rkummerDelta4R45, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]; ring
    let OQ := sr2a_ratOps r t
    let evQ (x : ℚ × ℚ) : ℚ := x.1 + x.2 * p
    have hev_add : ∀ x y : ℚ × ℚ, evQ (sr2a_qAdd OQ x y) = evQ x + evQ y := by
      rintro ⟨x1, x2⟩ ⟨y1, y2⟩; dsimp only [evQ, sr2a_qAdd, sr2a_add, OQ, sr2a_ratOps]; ring
    have hev_neg : ∀ x : ℚ × ℚ, evQ (sr2a_qNeg OQ x) = -evQ x := by
      rintro ⟨x1, x2⟩; dsimp only [evQ, sr2a_qNeg, sr2a_neg, OQ, sr2a_ratOps]; ring
    have hev_sub : ∀ x y : ℚ × ℚ, evQ (sr2a_qSub OQ x y) = evQ x - evQ y := by
      rintro ⟨x1, x2⟩ ⟨y1, y2⟩; dsimp only [evQ, sr2a_qSub, sr2a_sub, OQ, sr2a_ratOps]; ring
    have hev_scP : ∀ (c : ℕ) (x : ℚ × ℚ), evQ (sr2a_qScP OQ c x) = (c : ℚ) * evQ x := by
      rintro c ⟨x1, x2⟩; dsimp only [evQ, sr2a_qScP, sr2a_scP, OQ, sr2a_ratOps]; ring
    have hev_scN : ∀ (c : ℕ) (x : ℚ × ℚ), evQ (sr2a_qScN OQ c x) = -((c : ℚ) * evQ x) := by
      rintro c ⟨x1, x2⟩; dsimp only [evQ, sr2a_qScN, sr2a_scN, OQ, sr2a_ratOps]; ring
    have hev_mul : ∀ x y : ℚ × ℚ, evQ (sr2a_qMul OQ (25 * (fr * fu)) x y) = evQ x * evQ y := by
      rintro ⟨x1, x2⟩ ⟨y1, y2⟩; dsimp only [evQ, sr2a_qMul, sr2a_add, sr2a_mul, OQ, sr2a_ratOps]
      have hm : ∀ (a b c d fr' fu' p' : ℚ), p' ^ 2 = 25 * fr' * fu' →
          a * c + b * d * (25 * (fr' * fu')) + (a * d + b * c) * p' =
            (a + b * p') * (c + d * p') := by
        intro a b c d fr' fu' p' hp'; linear_combination -b * d * hp'
      exact hm x1 x2 y1 y2 fr fu p hp2
    have hQev_biquad : ∀ (i j : Fin 4) (X Y : Fin 4 → ℚ × ℚ),
        evQ (sr2a_biquadQ OQ (25 * (fr * fu)) i j X Y) =
          rkummerBiquad45 i j (fun k => evQ (X k)) (fun k => evQ (Y k)) :=
      hBT_biquad r t p fr fu hp2
    let s1Q := sr2a_evalS1 OQ
    let s2Q := sr2a_evalS2 OQ s1Q
    let s3Q := sr2a_evalS3 OQ s1Q s2Q
    let s4Q := sr2a_evalS4 OQ s1Q
    let ZQ : Fin 4 → ℚ × ℚ := ![s3Q.2.2.2.2.2.2.2.2.1, s3Q.2.2.2.2.2.2.2.2.2.1,
        s3Q.2.2.2.2.2.2.2.2.2.2.1, s3Q.2.2.2.2.2.2.2.2.2.2.2.1]
    let YpQ : Fin 4 → ℚ × ℚ := ![s4Q.1, s4Q.2.1, s4Q.2.2.1, s4Q.2.2.2.1]
    let YmQ : Fin 4 → ℚ × ℚ := ![s4Q.1, s4Q.2.1, s4Q.2.2.1, s4Q.2.2.2.2.1]
    let XQ : Fin 4 → ℚ × ℚ := ![s4Q.2.2.2.2.2.1, s4Q.2.2.2.2.2.2.1, s4Q.2.2.2.2.2.2.2.1,
        s4Q.2.2.2.2.2.2.2.2.1]
    have hrat_list : ∀ pr ∈ sr2a_mkPairs OQ s1Q.2.2.2.2.2.2.1 ZQ YpQ YmQ XQ s4Q.2.2.2.2.2.2.2.2.2
        s3Q.2.2.2.2.2.2.2.2.2.2.2.2.1 s3Q.2.2.2.2.2.2.2.2.2.2.2.2.2, evQ pr.1 = evQ pr.2 := hrat_all
    unfold sr2a_mkPairs at hrat_list
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
        and_true] at hrat_list
    rcases hrat_list with ⟨hW_rat, h00_rat, h01_rat, h02_rat, h03_rat, h11_rat, h12_rat, h13_rat,
        h22_rat, h23_rat, h33_rat⟩
    have huQ : s1Q.1 = u := by
      dsimp only [s1Q, sr2a_evalS1, OQ, sr2a_ratOps, sr2a_add, sr2a_vR, sr2a_vT, t]; ring
    have hfrQ : s1Q.2.1 = fr := by
      rw [hfr_def]; dsimp only [s1Q, sr2a_evalS1, OQ, sr2a_ratOps, sr2a_add, sr2a_sub, sr2a_pow,
          sr2a_scP, sr2a_cstP, sr2a_vR]; simp only [Nat.cast_ofNat]; ring
    have hfuQ : s1Q.2.2.1 = fu := by
      have h : s1Q.2.2.1 = ((s1Q.1 ^ 5 - (5 : ℕ) * s1Q.1 ^ 3) + ((4 : ℕ) * s1Q.1 + (5 : ℕ))) := rfl
      rw [h, huQ, hfu_def]; simp only [Nat.cast_ofNat]; ring
    have hfprQ : s1Q.2.2.2.1 = fpr := by
      rw [hfpr_def]; dsimp only [s1Q, sr2a_evalS1, OQ, sr2a_ratOps, sr2a_add, sr2a_sub, sr2a_pow,
          sr2a_scP, sr2a_cstP, sr2a_vR]; simp only [Nat.cast_ofNat]
    have hfpprQ : s1Q.2.2.2.2.1 = fppr := by
      rw [hfppr_def]; dsimp only [s1Q, sr2a_evalS1, OQ, sr2a_ratOps, sr2a_sub, sr2a_pow, sr2a_scP,
          sr2a_vR]; simp only [Nat.cast_ofNat]
    have hfrfuQ : s1Q.2.2.2.2.2.1 = fr * fu := by
      have h : s1Q.2.2.2.2.2.1 = s1Q.2.1 * s1Q.2.2.1 := rfl; rw [h, hfrQ, hfuQ]
    have hp2Q : s1Q.2.2.2.2.2.2.1 = 25 * (fr * fu) := by
      have h : s1Q.2.2.2.2.2.2.1 = (25 : ℕ) * s1Q.2.2.2.2.2.1 := rfl; rw [h,
          hfrfuQ]; simp only [Nat.cast_ofNat]
    have hq2Q : s1Q.2.2.2.2.2.2.2.1 = q2 := by
      have h : s1Q.2.2.2.2.2.2.2.1 = (2 : ℕ) * (s1Q.2.1 * s1Q.2.2.2.2.1) - s1Q.2.2.2.1 ^ 2 := rfl
      rw [h, hfrQ, hfpprQ, hfprQ, hq2_def]; simp only [Nat.cast_ofNat]; ring
    have hl2uQ : s1Q.2.2.2.2.2.2.2.2 = l2u := by
      have h : s1Q.2.2.2.2.2.2.2.2 = ((8 : ℕ) * s1Q.2.1 ^ 2 + (4 : ℕ) * (s1Q.2.1 * s1Q.2.2.2.1 *
          t)) + s1Q.2.2.2.2.2.2.2.1 * t ^ 2 := rfl
      rw [h, hfrQ, hfprQ, hq2Q, hl2u_def]; simp only [Nat.cast_ofNat]; ring
    let E₁ : ℚ := 3 * r + u
    let E₂ : ℚ := 3 * r ^ 2 + 3 * r * u
    have ha3Q : s2Q.1 = a3 := by
      have h : s2Q.1 = -s1Q.2.2.2.2.2.2.2.2 := rfl; rw [h, hl2uQ]
    have hB3Q : s2Q.2.1 = B3 := by
      have h : s2Q.2.1 = (8 : ℕ) * s1Q.2.1 := rfl; rw [h, hfrQ]; simp only [Nat.cast_ofNat]; rfl
    have ha2Q : s2Q.2.2.1 = a2 := by
      have h : s2Q.2.2.1 = t ^ 3 * s1Q.2.2.2.2.2.2.2.1 + (3 : ℕ) * (r * s1Q.2.2.2.2.2.2.2.2) := rfl
      rw [h, hq2Q, hl2uQ]; dsimp only [a2]; simp only [Nat.cast_ofNat]; generalize t =
          v1; generalize q2 = v2; generalize l2u = v4; ring
    have hB2Q : s2Q.2.2.2.1 = B2 := by
      have h : s2Q.2.2.2.1 = -((24 : ℕ) * (r * s1Q.2.1)) := rfl
      rw [h, hfrQ]; dsimp only [B2]; simp only [Nat.cast_ofNat]; generalize fr = v2; ring
    have ha1Q : s2Q.2.2.2.2.1 = a1 := by
      have h : s2Q.2.2.2.2.1 = ((4 : ℕ) * (t ^ 3 * s1Q.2.1 * s1Q.2.2.2.1) -
          (2 : ℕ) * (t ^ 3 * r * s1Q.2.2.2.2.2.2.2.1)) - (3 : ℕ) * (r ^ 2 * s1Q.2.2.2.2.2.2.2.2) :=
          rfl
      rw [h, hfrQ, hfprQ, hq2Q, hl2uQ]; dsimp only [a1]; simp only [Nat.cast_ofNat]; generalize t =
          v1; generalize fr = v2; generalize fpr = v3; generalize q2 = v5; generalize l2u = v6; ring
    have hB1Q : s2Q.2.2.2.2.2.1 = B1 := by
      have h : s2Q.2.2.2.2.2.1 = (24 : ℕ) * (r ^ 2 * s1Q.2.1) := rfl
      rw [h, hfrQ]; dsimp only [B1]; simp only [Nat.cast_ofNat]; generalize fr = v2; ring
    have hE1Q : s2Q.2.2.2.2.2.2.1 = E₁ := by
      have h : s2Q.2.2.2.2.2.2.1 = (3 : ℕ) * r + s1Q.1 := rfl
      rw [h, huQ]; simp only [Nat.cast_ofNat]; rfl
    have hE2Q : s2Q.2.2.2.2.2.2.2.1 = E₂ := by
      have h : s2Q.2.2.2.2.2.2.2.1 = (3 : ℕ) * r ^ 2 + (3 : ℕ) * (r * s1Q.1) := rfl
      rw [h, huQ]; simp only [Nat.cast_ofNat]; ring
    have hprod125Q : ∀ ai Bi aj Bj : ℚ,
        125 * evQ (sr2a_prod125 OQ s1Q.2.2.2.2.2.1 ai Bi aj Bj) =
          (25 * ai + 5 * Bi * p) * (25 * aj + 5 * Bj * p) := by
      intro ai Bi aj Bj
      dsimp only [evQ, sr2a_prod125, OQ, sr2a_ratOps, sr2a_scP, sr2a_add, sr2a_mul]
      rw [hfrfuQ]; simp only [Nat.cast_ofNat]
      have hm : ∀ (a1' b1' a2' b2' fr' fu' p' : ℚ), p' ^ 2 = 25 * fr' * fu' →
          125 * (5 * (a1' * a2' + b1' * b2' * (fr' * fu')) + (a1' * b2' + a2' * b1') * p') =
          (25 * a1' + 5 * b1' * p') * (25 * a2' + 5 * b2' * p') := by
        intro a1' b1' a2' b2' fr' fu' p' hp'; linear_combination -25 * b1' * b2' * hp'
      exact hm ai Bi aj Bj fr fu p hp2
    have hc33Q : 125 * evQ s3Q.1 = (j45Sr2aHE2 r u yr yu).coeff 3 ^ 2 := by
      have h : s3Q.1 = sr2a_prod125 OQ s1Q.2.2.2.2.2.1 s2Q.1 s2Q.2.1 s2Q.1 s2Q.2.1 := rfl
      rw [h, ha3Q, hB3Q, hprod125Q, hc3, sq]
    have hc32Q : 125 * evQ s3Q.2.1 = (j45Sr2aHE2 r u yr yu).coeff 3 *
        (j45Sr2aHE2 r u yr yu).coeff 2 := by
      have h : s3Q.2.1 = sr2a_prod125 OQ s1Q.2.2.2.2.2.1 s2Q.1 s2Q.2.1 s2Q.2.2.1 s2Q.2.2.2.1 := rfl
      rw [h, ha3Q, hB3Q, ha2Q, hB2Q, hprod125Q, hc3, hc2]
    have hc22Q : 125 * evQ s3Q.2.2.1 = (j45Sr2aHE2 r u yr yu).coeff 2 ^ 2 := by
      have h : s3Q.2.2.1 =
          sr2a_prod125 OQ s1Q.2.2.2.2.2.1 s2Q.2.2.1 s2Q.2.2.2.1 s2Q.2.2.1 s2Q.2.2.2.1 := rfl
      rw [h, ha2Q, hB2Q, hprod125Q, hc2, sq]
    have hc31Q : 125 * evQ s3Q.2.2.2.1 = (j45Sr2aHE2 r u yr yu).coeff 3 *
        (j45Sr2aHE2 r u yr yu).coeff 1 := by
      have h : s3Q.2.2.2.1 =
          sr2a_prod125 OQ s1Q.2.2.2.2.2.1 s2Q.1 s2Q.2.1 s2Q.2.2.2.2.1 s2Q.2.2.2.2.2.1 := rfl
      rw [h, ha3Q, hB3Q, ha1Q, hB1Q, hprod125Q, hc3, hc1]
    have hc12Q : 125 * evQ s3Q.2.2.2.2.1 = (j45Sr2aHE2 r u yr yu).coeff 1 *
        (j45Sr2aHE2 r u yr yu).coeff 2 := by
      have h : s3Q.2.2.2.2.1 =
          sr2a_prod125 OQ s1Q.2.2.2.2.2.1 s2Q.2.2.2.2.1 s2Q.2.2.2.2.2.1 s2Q.2.2.1 s2Q.2.2.2.1 := rfl
      rw [h, ha1Q, hB1Q, ha2Q, hB2Q, hprod125Q, hc1, hc2]
    have hqE1v : evQ s3Q.2.2.2.2.2.1 = E₁ := by
      have h : evQ s3Q.2.2.2.2.2.1 = s2Q.2.2.2.2.2.2.1 + (0 : ℕ) * p := rfl
      rw [h, hE1Q]; simp
    have hqE2v : evQ s3Q.2.2.2.2.2.2.1 = E₂ := by
      have h : evQ s3Q.2.2.2.2.2.2.1 = s2Q.2.2.2.2.2.2.2.1 + (0 : ℕ) * p := rfl
      rw [h, hE2Q]; simp
    have hqD64v : 125 * evQ s3Q.2.2.2.2.2.2.2.1 = j45Sr2aDE2 r u yr ^ 2 := by
      have h : evQ s3Q.2.2.2.2.2.2.2.1 = (64 : ℕ) * (s1Q.2.1 ^ 3 * t ^ 6) + (0 : ℕ) * p := rfl
      rw [h, hfrQ, hDE2_sq]; simp only [Nat.cast_ofNat, Nat.cast_zero]; generalize fr =
          v1; generalize t = v2; generalize p = v3; ring
    have hW_eq :
        E₁ * (j45Sr2aHE2 r u yr yu).coeff 2 * (j45Sr2aHE2 r u yr yu).coeff 3 +
        E₂ * (j45Sr2aHE2 r u yr yu).coeff 3 ^ 2 -
        (j45Sr2aHE2 r u yr yu).coeff 1 * (j45Sr2aHE2 r u yr yu).coeff 3 +
        (j45Sr2aHE2 r u yr yu).coeff 2 ^ 2 =
          j45Sr2aDE2 r u yr * 25 * (s2Q.2.2.2.2.2.2.2.2.1 * yr + s2Q.2.2.2.2.2.2.2.2.2 * yu) := by
      have hlhs_def : s3Q.2.2.2.2.2.2.2.2.2.2.2.2.1 =
          sr2a_qAdd OQ (sr2a_qSub OQ (sr2a_qAdd OQ (sr2a_qMul OQ s1Q.2.2.2.2.2.2.1 s3Q.2.2.2.2.2.1
            s3Q.2.1)
            (sr2a_qMul OQ s1Q.2.2.2.2.2.2.1 s3Q.2.2.2.2.2.2.1 s3Q.1)) s3Q.2.2.2.1) s3Q.2.2.1 := rfl
      rw [hlhs_def, hp2Q] at hW_rat
      simp only [hev_add, hev_sub, hev_mul, hqE1v, hqE2v] at hW_rat
      have hR_p : j45Sr2aDE2 r u yr * 25 * (s2Q.2.2.2.2.2.2.2.2.1 * yr +
          s2Q.2.2.2.2.2.2.2.2.2 * yu) =
          125 * evQ s3Q.2.2.2.2.2.2.2.2.2.2.2.2.2 := by
        have hr : evQ s3Q.2.2.2.2.2.2.2.2.2.2.2.2.2 =
            (40 : ℕ) * (s1Q.2.1 ^ 2 * t ^ 3 * s2Q.2.2.2.2.2.2.2.2.1) +
            (8 : ℕ) * (s1Q.2.1 * t ^ 3 * s2Q.2.2.2.2.2.2.2.2.2) * p := rfl
        rw [hr, hfrQ]; simp only [Nat.cast_ofNat]
        dsimp only [j45Sr2aDE2, t, p]
        have hm : ∀ (w1 w2 ur yr' yu' fr' : ℚ), yr' ^ 2 = 5 * fr' →
            8 * yr' ^ 3 * ur ^ 3 * 25 * (w1 * yr' + w2 * yu') =
            125 * (40 * (fr' ^ 2 * ur ^ 3 * w1) + 8 * (fr' * ur ^ 3 * w2) * (yr' * yu')) := by
          intro w1 w2 ur yr' yu' fr' h; linear_combination 200 * ur ^ 3 * w1 * (yr' ^ 2 +
            5 * fr') * h + 200 * ur ^ 3 * w2 * yr' * yu' * h
        exact hm _ _ (u - r) yr yu fr hyr2
      rw [hR_p]
      have hfin : ∀ (e1 e2 c1' c2' c3' q33 q32 q22 q31 rhs : ℚ),
          e1 * q32 + e2 * q33 - q31 + q22 = rhs →
          125 * q33 = c3' ^ 2 → 125 * q32 = c3' * c2' → 125 * q22 = c2' ^ 2 →
            125 * q31 = c3' * c1' →
          e1 * c2' * c3' + e2 * c3' ^ 2 - c1' * c3' + c2' ^ 2 = 125 * rhs := by
        intro e1 e2 c1' c2' c3' q33 q32 q22 q31 rhs hw h1 h2 h3 h4
        linear_combination 125 * hw - e1 * h2 - e2 * h1 + h4 - h3
      exact hfin E₁ E₂ _ _ _ _ _ _ _ _ hW_rat hc33Q hc32Q hc22Q hc31Q
    have hZQ_eval : ∀ i : Fin 4, evQ (ZQ i) = j45Sr2aZE2 r u yr yu i / 125 := by
      intro i; fin_cases i
      · change evQ s3Q.1 = (j45Sr2aHE2 r u yr yu).coeff 3 ^ 2 / 125
        linarith [hc33Q]
      · change evQ s3Q.2.2.2.2.2.2.2.2.2.1 = (5 * j45Sr2aDE2 r u yr ^ 2 -
          2 * (j45Sr2aHE2 r u yr yu).coeff 3 * (j45Sr2aHE2 r u yr yu).coeff 2 -
            E₁ * (j45Sr2aHE2 r u yr yu).coeff 3 ^ 2) / 125
        have hz1d : s3Q.2.2.2.2.2.2.2.2.2.1 =
            sr2a_qSub OQ (sr2a_qSub OQ (sr2a_qScP OQ 5 s3Q.2.2.2.2.2.2.2.1) (sr2a_qScP OQ 2
              s3Q.2.1))
              (sr2a_qMul OQ s1Q.2.2.2.2.2.2.1 s3Q.2.2.2.2.2.1 s3Q.1) := rfl
        rw [hz1d, hp2Q]; simp only [hev_sub, hev_scP, hev_mul, hqE1v, Nat.cast_ofNat]
        have hfin : ∀ (e1 d2 c3' c2' qd q32 q33 : ℚ), 125 * qd = d2 → 125 * q32 = c3' * c2' →
            125 * q33 = c3' ^ 2 →
            5 * qd - 2 * q32 - e1 * q33 = (5 * d2 - 2 * c3' * c2' - e1 * c3' ^ 2) / 125 := by
          intro e1 d2 c3' c2' qd q32 q33 h1 h2 h3; linear_combination 5 / 125 * h1 - 2 / 125 * h2 -
            e1 / 125 * h3
        exact hfin E₁ _ _ _ _ _ _ hqD64v hc32Q hc33Q
      · change evQ s3Q.2.2.2.2.2.2.2.2.2.2.1 = ((j45Sr2aHE2 r u yr yu).coeff 2 ^ 2 +
          2 * (j45Sr2aHE2 r u yr yu).coeff 3 * (j45Sr2aHE2 r u yr yu).coeff 1 -
            E₁ * (5 * j45Sr2aDE2 r u yr ^ 2 - 2 * (j45Sr2aHE2 r u yr yu).coeff 3 *
              (j45Sr2aHE2 r u yr yu).coeff 2 -
              E₁ * (j45Sr2aHE2 r u yr yu).coeff 3 ^ 2) - E₂ *
                (j45Sr2aHE2 r u yr yu).coeff 3 ^ 2) / 125
        have hz2d : s3Q.2.2.2.2.2.2.2.2.2.2.1 =
            sr2a_qSub OQ (sr2a_qSub OQ (sr2a_qAdd OQ s3Q.2.2.1 (sr2a_qScP OQ 2 s3Q.2.2.2.1))
              (sr2a_qMul OQ s1Q.2.2.2.2.2.2.1 s3Q.2.2.2.2.2.1
                (sr2a_qSub OQ (sr2a_qSub OQ (sr2a_qScP OQ 5 s3Q.2.2.2.2.2.2.2.1) (sr2a_qScP OQ 2
                  s3Q.2.1))
                  (sr2a_qMul OQ s1Q.2.2.2.2.2.2.1 s3Q.2.2.2.2.2.1 s3Q.1))))
              (sr2a_qMul OQ s1Q.2.2.2.2.2.2.1 s3Q.2.2.2.2.2.2.1 s3Q.1) := rfl
        rw [hz2d, hp2Q]; simp only [hev_sub, hev_add, hev_scP, hev_mul, hqE1v, hqE2v,
            Nat.cast_ofNat]
        have hfin : ∀ (e1 e2 d2 c3' c2' c1' qd q33 q32 q22 q31 : ℚ),
            125 * qd = d2 → 125 * q33 = c3' ^ 2 → 125 * q32 = c3' * c2' → 125 * q22 = c2' ^ 2 →
              125 * q31 = c3' * c1' →
            q22 + 2 * q31 - e1 * (5 * qd - 2 * q32 - e1 * q33) - e2 * q33 =
            (c2' ^ 2 + 2 * c3' * c1' - e1 * (5 * d2 - 2 * c3' * c2' - e1 * c3' ^ 2) -
              e2 * c3' ^ 2) / 125 := by
          intro e1 e2 d2 c3' c2' c1' qd q33 q32 q22 q31 h0 h1 h2 h3 h4
          linear_combination 1 / 125 * h3 + 2 / 125 * h4 - 5 * e1 / 125 * h0 +
            2 * e1 / 125 * h2 - (e2 - e1 ^ 2) / 125 * h1
        exact hfin E₁ E₂ _ _ _ _ _ _ _ _ _ hqD64v hc33Q hc32Q hc22Q hc31Q
      · change evQ s3Q.2.2.2.2.2.2.2.2.2.2.2.1 = ((E₁ * (j45Sr2aHE2 r u yr yu).coeff 2 *
          (j45Sr2aHE2 r u yr yu).coeff 3 +
            E₂ * (j45Sr2aHE2 r u yr yu).coeff 3 ^ 2 -
            (j45Sr2aHE2 r u yr yu).coeff 1 * (j45Sr2aHE2 r u yr yu).coeff 3 +
            (j45Sr2aHE2 r u yr yu).coeff 2 ^ 2) ^ 2 / (5 * j45Sr2aDE2 r u yr ^ 2) +
            (-E₁ * E₂ * (j45Sr2aHE2 r u yr yu).coeff 3 ^ 2 - E₁ *
              (j45Sr2aHE2 r u yr yu).coeff 2 ^ 2 -
              5 * E₁ * (j45Sr2aHE2 r u yr yu).coeff 3 ^ 2 + 5 * E₂ * j45Sr2aDE2 r u yr ^ 2 -
              4 * E₂ * (j45Sr2aHE2 r u yr yu).coeff 2 * (j45Sr2aHE2 r u yr yu).coeff 3 +
              25 * j45Sr2aDE2 r u yr ^ 2 + 2 * (j45Sr2aHE2 r u yr yu).coeff 1 *
                (j45Sr2aHE2 r u yr yu).coeff 2 -
              10 * (j45Sr2aHE2 r u yr yu).coeff 2 * (j45Sr2aHE2 r u yr yu).coeff 3)) / 125
        rw [hW_eq]
        let wsqQ : ℚ × ℚ := ((5 : ℕ) * (s2Q.2.2.2.2.2.2.2.2.1 ^ 2 * s1Q.2.1) +
            (5 : ℕ) * (s2Q.2.2.2.2.2.2.2.2.2 ^ 2 * s1Q.2.2.1),
          (2 : ℕ) * (s2Q.2.2.2.2.2.2.2.2.1 * s2Q.2.2.2.2.2.2.2.2.2))
        have hWsq : (j45Sr2aDE2 r u yr * 25 * (s2Q.2.2.2.2.2.2.2.2.1 * yr +
            s2Q.2.2.2.2.2.2.2.2.2 * yu)) ^ 2 /
            (5 * j45Sr2aDE2 r u yr ^ 2) = 125 * evQ wsqQ := by
          have hcancel : ∀ (d0 a : ℚ), d0 ≠ 0 → (d0 * 25 * a) ^ 2 / (5 * d0 ^ 2) = 125 * a ^ 2 := by
            intro d0 a hd0; field_simp [hd0]; ring
          rw [hcancel _ _ hDE2_ne]
          dsimp only [evQ, wsqQ, p]; rw [hfrQ, hfuQ]; simp only [Nat.cast_ofNat]
          have hm : ∀ (w1 w2 yr' yu' fr' fu' : ℚ), yr' ^ 2 = 5 * fr' → yu' ^ 2 = 5 * fu' →
              125 * (w1 * yr' + w2 * yu') ^ 2 = 125 * (5 * (w1 ^ 2 * fr') + 5 * (w2 ^ 2 * fu') +
                2 * (w1 * w2) * (yr' * yu')) := by
            intro w1 w2 yr' yu' fr' fu' h1 h2; linear_combination 125 * w1 ^ 2 * h1 +
              125 * w2 ^ 2 * h2
          exact hm _ _ yr yu fr fu hyr2 hyu2
        rw [hWsq]
        have hz3d : s3Q.2.2.2.2.2.2.2.2.2.2.2.1 = sr2a_qAdd OQ wsqQ
            (sr2a_qAdd OQ (sr2a_qSub OQ (sr2a_qAdd OQ (sr2a_qSub OQ (sr2a_qAdd OQ (sr2a_qSub OQ
              (sr2a_qSub OQ
              (sr2a_qNeg OQ (sr2a_qMul OQ s1Q.2.2.2.2.2.2.1 (sr2a_qMul OQ s1Q.2.2.2.2.2.2.1
                s3Q.2.2.2.2.2.1 s3Q.2.2.2.2.2.2.1) s3Q.1))
              (sr2a_qMul OQ s1Q.2.2.2.2.2.2.1 s3Q.2.2.2.2.2.1 s3Q.2.2.1))
              (sr2a_qScP OQ 5 (sr2a_qMul OQ s1Q.2.2.2.2.2.2.1 s3Q.2.2.2.2.2.1 s3Q.1)))
              (sr2a_qScP OQ 5 (sr2a_qMul OQ s1Q.2.2.2.2.2.2.1 s3Q.2.2.2.2.2.2.1
                s3Q.2.2.2.2.2.2.2.1)))
              (sr2a_qScP OQ 4 (sr2a_qMul OQ s1Q.2.2.2.2.2.2.1 s3Q.2.2.2.2.2.2.1 s3Q.2.1)))
              (sr2a_qScP OQ 25 s3Q.2.2.2.2.2.2.2.1))
              (sr2a_qScP OQ 10 s3Q.2.1))
              (sr2a_qScP OQ 2 s3Q.2.2.2.2.1)) := rfl
        rw [hz3d, hp2Q]
        simp only [hev_add, hev_sub, hev_neg, hev_scP, hev_mul, hqE1v, hqE2v, Nat.cast_ofNat]
        have hfin : ∀ (e1 e2 d2 c3' c2' c1' qw qd q33 q32 q22 q12 : ℚ),
            125 * qd = d2 → 125 * q33 = c3' ^ 2 → 125 * q32 = c3' * c2' → 125 * q22 = c2' ^ 2 →
              125 * q12 = c1' * c2' →
            qw + (-(e1 * e2 * q33) - e1 * q22 - 5 * (e1 * q33) + 5 * (e2 * qd) - 4 * (e2 * q32) +
              25 * qd - 10 * q32 + 2 * q12) =
            (125 * qw + (-e1 * e2 * c3' ^ 2 - e1 * c2' ^ 2 - 5 * e1 * c3' ^ 2 + 5 * e2 * d2 -
              4 * e2 * c2' * c3' + 25 * d2 + 2 * c1' * c2' - 10 * c2' * c3')) / 125 := by
          intro e1 e2 d2 c3' c2' c1' qw qd q33 q32 q22 q12 h0 h1 h2 h3 h4
          linear_combination -(e1 * e2 + 5 * e1) / 125 * h1 - e1 / 125 * h3 +
            (5 * e2 + 25) / 125 * h0 - (4 * e2 + 10) / 125 * h2 + 2 / 125 * h4
        exact hfin E₁ E₂ _ _ _ _ _ _ _ _ _ _ hqD64v hc33Q hc32Q hc22Q hc12Q
    have hy3A_Q : s4Q.2.2.2.1.1 = y3A := by
      dsimp only [s4Q, sr2a_evalS4, OQ, sr2a_ratOps, sr2a_add, sr2a_sub, sr2a_mul, sr2a_pow,
        sr2a_scP, sr2a_cstP, sr2a_vR, sr2a_vT]
      rw [huQ, hfrQ, hfuQ]; simp only [Nat.cast_ofNat]; dsimp only [y3A]
      generalize fr = v1; generalize fu = v2; generalize t = v3; ring
    have hy0_Q : evQ s4Q.1 = 5 * t ^ 2 := by
      dsimp only [evQ, s4Q, sr2a_evalS4, OQ, sr2a_ratOps, sr2a_scP, sr2a_pow, sr2a_vT, sr2a_cstP]
      simp only [Nat.cast_ofNat, Nat.cast_zero]; ring
    have hy1_Q : evQ s4Q.2.1 = 5 * t ^ 2 * (r + u) := by
      dsimp only [evQ, s4Q, sr2a_evalS4, OQ, sr2a_ratOps, sr2a_add, sr2a_mul, sr2a_scP, sr2a_pow,
        sr2a_vR, sr2a_vT, sr2a_cstP]
      rw [huQ]; simp only [Nat.cast_ofNat, Nat.cast_zero]; ring
    have hy2_Q : evQ s4Q.2.2.1 = 5 * t ^ 2 * (r * u) := by
      dsimp only [evQ, s4Q, sr2a_evalS4, OQ, sr2a_ratOps, sr2a_mul, sr2a_scP, sr2a_pow, sr2a_vR,
        sr2a_vT, sr2a_cstP]
      rw [huQ]; simp only [Nat.cast_ofNat, Nat.cast_zero]; ring
    have hYpQ_eval : (fun k => evQ (YpQ k)) = j45Sr2aYUs r u yr yu := by
      rw [hYp]; ext i; fin_cases i
      · exact hy0_Q
      · exact hy1_Q
      · exact hy2_Q
      · change evQ s4Q.2.2.2.1 = y3A - 2 * p
        have h1 : s4Q.2.2.2.1.2 = -((2 : ℕ) : ℚ) := by
          dsimp only [s4Q, sr2a_evalS4, OQ, sr2a_ratOps, sr2a_cstN]
        dsimp only [evQ]; rw [hy3A_Q, h1]; simp only [Nat.cast_ofNat]; ring
    have hYmQ_eval : ∀ k : Fin 4, evQ (YmQ k) = j45Sr2aYUs r u yr (-yu) k := by
      rw [hYm]; intro i; fin_cases i
      · exact hy0_Q
      · exact hy1_Q
      · exact hy2_Q
      · change evQ s4Q.2.2.2.2.1 = y3A + 2 * p
        have h0 : s4Q.2.2.2.2.1.1 = y3A := hy3A_Q
        have h1 : s4Q.2.2.2.2.1.2 = ((2 : ℕ) : ℚ) := by
          dsimp only [s4Q, sr2a_evalS4, OQ, sr2a_ratOps, sr2a_cstP]
        dsimp only [evQ]; rw [h0, h1]; simp only [Nat.cast_ofNat]
    have hXQ_eval : (fun k => evQ (XQ k)) = rkummerDeltaR45 ![0, 1, r, r ^ 2] := by
      rw [hX2R]; ext i; fin_cases i
      · change evQ s4Q.2.2.2.2.2.1 = 4 * r ^ 5 - 20 * r ^ 3 + 16 * r + 20
        dsimp only [evQ, s4Q, sr2a_evalS4, sr2a_hornerR, OQ, sr2a_ratOps, sr2a_add, sr2a_mul,
          sr2a_vR, sr2a_cstP, sr2a_cstN]
        simp only [Nat.cast_ofNat, Nat.cast_zero]; ring
      · change evQ s4Q.2.2.2.2.2.2.1 = 8 * r ^ 6 - 40 * r ^ 4 + 32 * r ^ 2 + 40 * r
        dsimp only [evQ, s4Q, sr2a_evalS4, sr2a_hornerR, OQ, sr2a_ratOps, sr2a_add, sr2a_mul,
          sr2a_vR, sr2a_cstP, sr2a_cstN]
        simp only [Nat.cast_ofNat, Nat.cast_zero]; ring
      · change evQ s4Q.2.2.2.2.2.2.2.1 = 4 * r ^ 7 - 20 * r ^ 5 + 16 * r ^ 3 + 20 * r ^ 2
        dsimp only [evQ, s4Q, sr2a_evalS4, sr2a_hornerR, OQ, sr2a_ratOps, sr2a_add, sr2a_mul,
          sr2a_vR, sr2a_cstP, sr2a_cstN]
        simp only [Nat.cast_ofNat, Nat.cast_zero]; ring
      · change evQ s4Q.2.2.2.2.2.2.2.2.1 = r ^ 8 + 10 * r ^ 6 - 31 * r ^ 4 - 120 * r ^ 3 +
          40 * r ^ 2 + 200 * r + 16
        dsimp only [evQ, s4Q, sr2a_evalS4, sr2a_hornerR, OQ, sr2a_ratOps, sr2a_add, sr2a_mul,
          sr2a_vR, sr2a_cstP, sr2a_cstN]
        simp only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; ring
    have hfacQ : evQ s4Q.2.2.2.2.2.2.2.2.2 = 2 * (u - r) ^ 2 := by
      dsimp only [evQ, s4Q, sr2a_evalS4, OQ, sr2a_ratOps, sr2a_scP, sr2a_pow, sr2a_vT, sr2a_cstP, t]
      simp only [Nat.cast_ofNat, Nat.cast_zero]; ring
    have hpair_bridge : ∀ (i j : Fin 4),
        evQ (sr2a_mkP OQ s1Q.2.2.2.2.2.2.1 ZQ YpQ YmQ XQ s4Q.2.2.2.2.2.2.2.2.2 i j).1 =
        evQ (sr2a_mkP OQ s1Q.2.2.2.2.2.2.1 ZQ YpQ YmQ XQ s4Q.2.2.2.2.2.2.2.2.2 i j).2 →
        (j45Sr2aZE2 r u yr yu i / 125) * j45Sr2aYUs r u yr (-yu) j +
        (j45Sr2aZE2 r u yr yu j / 125) * j45Sr2aYUs r u yr (-yu) i =
          2 * (u - r) ^ 2 * rkummerBiquad45 i j (rkummerDeltaR45 ![0, 1, r,
            r ^ 2]) (j45Sr2aYUs r u yr yu) := by
      intro i j h
      dsimp only [sr2a_mkP] at h; rw [hp2Q] at h
      simp only [hev_add, hev_mul, hQev_biquad, hZQ_eval, hYmQ_eval, hXQ_eval, hYpQ_eval,
          hfacQ] at h
      exact h
    have hsym : ∀ (X Y : Fin 4 → ℚ) (i j : Fin 4),
        rkummerBiquad45 j i X Y = rkummerBiquad45 i j X Y := by
      intro X Y i j; fin_cases i <;> fin_cases j <;> rfl
    have hpair_sym : ∀ (i j : Fin 4),
        evQ (sr2a_mkP OQ s1Q.2.2.2.2.2.2.1 ZQ YpQ YmQ XQ s4Q.2.2.2.2.2.2.2.2.2 i j).1 =
        evQ (sr2a_mkP OQ s1Q.2.2.2.2.2.2.1 ZQ YpQ YmQ XQ s4Q.2.2.2.2.2.2.2.2.2 i j).2 →
        (j45Sr2aZE2 r u yr yu j / 125) * j45Sr2aYUs r u yr (-yu) i +
        (j45Sr2aZE2 r u yr yu i / 125) * j45Sr2aYUs r u yr (-yu) j =
          2 * (u - r) ^ 2 * rkummerBiquad45 j i (rkummerDeltaR45 ![0, 1, r,
            r ^ 2]) (j45Sr2aYUs r u yr yu) := by
      intro i j h; rw [add_comm, hsym _ _ i j]; exact hpair_bridge i j h
    intro i j; fin_cases i <;> fin_cases j
    · exact hpair_bridge 0 0 h00_rat
    · exact hpair_bridge 0 1 h01_rat
    · exact hpair_bridge 0 2 h02_rat
    · exact hpair_bridge 0 3 h03_rat
    · exact hpair_sym 0 1 h01_rat
    · exact hpair_bridge 1 1 h11_rat
    · exact hpair_bridge 1 2 h12_rat
    · exact hpair_bridge 1 3 h13_rat
    · exact hpair_sym 0 2 h02_rat
    · exact hpair_sym 1 2 h12_rat
    · exact hpair_bridge 2 2 h22_rat
    · exact hpair_bridge 2 3 h23_rat
    · exact hpair_sym 0 3 h03_rat
    · exact hpair_sym 1 3 h13_rat
    · exact hpair_sym 2 3 h23_rat
    · exact hpair_bridge 3 3 h33_rat
  obtain ⟨h1, h2, h3, h4, h5⟩ := hconj15 r u yr yu hru hyr hyu hFr hFu
  exact ⟨h1, h2, h3, h4, h5, hconj6_closed r u yr yu hru hyr hyu hFr hFu (hrat_eqs r (u -
      r) (yr * yu)) hBT_biquad⟩

end SingmastersConjecture
