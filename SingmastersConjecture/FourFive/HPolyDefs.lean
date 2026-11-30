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

public import Mathlib.Data.Real.Basic

/-!
# Shared Homogeneous 4-Variable Polynomial Ring Helpers (`HPoly1` / `HPoly2` / `HPoly3`)

Computable nested-list representation of homogeneous integer polynomials in 2, 3, and 4 variables,
shared between Pillar 4 (`j45_kummer_archimedean_lower_bound`) and Pillar 5
(`kummer_height_bounds_and_nullstellensatz`).
-/

@[expose] public section

namespace SingmastersConjecture

abbrev HPoly1 : Type := List ℤ
abbrev HPoly2 : Type := List HPoly1
abbrev HPoly3 : Type := List HPoly2

def hEval1D : ℕ → List ℤ → ℝ → ℝ → ℝ
  | _, [], _, _ => 0
  | 0, c :: _, _, _ => (c : ℝ)
  | d + 1, c :: cs, x, y => (c : ℝ) * y ^ (d + 1) + x * hEval1D d cs x y

def layerEval {α : Type*} (evalSub : ℕ → α → ℝ) (x : ℝ) : ℕ → List α → ℝ
  | _, [] => 0
  | 0, p :: _ => evalSub 0 p
  | d + 1, p :: ps => evalSub (d + 1) p + x * layerEval evalSub x d ps

def hEval2D (d : ℕ) (p : HPoly2) (x1 x2 x3 : ℝ) : ℝ :=
  layerEval (fun d1 cs => hEval1D d1 cs x2 x3) x1 d p

def hEval3D (d : ℕ) (p : HPoly3) (k : Fin 4 → ℝ) : ℝ :=
  layerEval (fun d2 q => hEval2D d2 q (k 1) (k 2) (k 3)) (k 0) d p

def hShape1b : ℕ → List ℤ → Bool
  | _, [] => true
  | 0, [_] => true
  | 0, _ :: _ :: _ => false
  | d + 1, _ :: cs => hShape1b d cs

def layerShapeb {α : Type*} (shapeSub : ℕ → α → Bool) : ℕ → List α → Bool
  | _, [] => true
  | 0, [p] => shapeSub 0 p
  | 0, _ :: _ :: _ => false
  | d + 1, p :: ps => shapeSub (d + 1) p && layerShapeb shapeSub d ps

def hShape2b : ℕ → HPoly2 → Bool := layerShapeb hShape1b
def hShape3b : ℕ → HPoly3 → Bool := layerShapeb hShape2b

def hAdd1 : List ℤ → List ℤ → List ℤ
  | [], q => q
  | p, [] => p
  | a :: as, b :: bs => (a + b) :: hAdd1 as bs

def hScale1 (c : ℤ) : List ℤ → List ℤ := List.map (c * ·)

def hMul1 : List ℤ → List ℤ → List ℤ
  | [], _ => []
  | _, [] => []
  | [a], q => hScale1 a q
  | a :: as, q => hAdd1 (hScale1 a q) (0 :: hMul1 as q)

def layerAdd {α : Type*} (addSub : α → α → α) : List α → List α → List α
  | [], q => q
  | p, [] => p
  | a :: as, b :: bs => addSub a b :: layerAdd addSub as bs

def layerScale {α : Type*} (scaleSub : ℤ → α → α) (c : ℤ) : List α → List α :=
  List.map (scaleSub c)

def layerMul {α : Type*} (zSub : α) (addSub : α → α → α) (mulSub : α → α → α) :
    List α → List α → List α
  | [], _ => []
  | _, [] => []
  | [a], q => q.map (mulSub a)
  | a :: as, q => layerAdd addSub (q.map (mulSub a)) (zSub :: layerMul zSub addSub mulSub as q)

def hAdd2 : HPoly2 → HPoly2 → HPoly2 := layerAdd hAdd1
def hScale2 : ℤ → HPoly2 → HPoly2 := layerScale hScale1
def hMul2 : HPoly2 → HPoly2 → HPoly2 := layerMul [] hAdd1 hMul1

def hAdd3 : HPoly3 → HPoly3 → HPoly3 := layerAdd hAdd2
def hScale3 : ℤ → HPoly3 → HPoly3 := layerScale hScale2
def hMul3 : HPoly3 → HPoly3 → HPoly3 := layerMul [] hAdd2 hMul2

def hAddMono1 : ℕ → ℤ → List ℤ → List ℤ
  | 0, cf, [] => [cf]
  | 0, cf, c :: cs => (c + cf) :: cs
  | idx + 1, cf, [] => 0 :: hAddMono1 idx cf []
  | idx + 1, cf, c :: cs => c :: hAddMono1 idx cf cs

def layerAddMono {α β : Type*} (zSub : α) (subUpd : β → α → α) : ℕ → β → List α → List α
  | 0, arg, [] => [subUpd arg zSub]
  | 0, arg, p :: ps => subUpd arg p :: ps
  | idx + 1, arg, [] => zSub :: layerAddMono zSub subUpd idx arg []
  | idx + 1, arg, p :: ps => p :: layerAddMono zSub subUpd idx arg ps

def hAddMono2 (b c : ℕ) (cf : ℤ) : HPoly2 → HPoly2 :=
  layerAddMono [] (fun (c', cf') => hAddMono1 c' cf') b (c, cf)

def hAddMono3 (a b c : ℕ) (cf : ℤ) : HPoly3 → HPoly3 :=
  layerAddMono [] (fun (b', c', cf') => hAddMono2 b' c' cf') a (b, c, cf)

end SingmastersConjecture
