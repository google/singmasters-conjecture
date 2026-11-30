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

/-!
# Definitions for Pillar 5: Integral-Point Coordinate Bound and Parity

Defines reduced Mumford representations `IsMumfordRed45` / `MumfordRed45`, Cantor arithmetic
(`cantorZero45`, `cantorNeg45`, `cantorAdd45`), Kummer coordinates and biquadratic forms
(`kummerVec45`, `kummerQuartic45`, `kummerBiquad45`, `kummerDup45`), and naive Kummer heights.
-/

@[expose] public section

namespace SingmastersConjecture

def IsMumfordRed45 (a b : Polynomial ℚ) : Prop :=
  a.Monic ∧ a.natDegree ≤ 2 ∧ b.degree < a.degree ∧ a ∣ curvePoly45 ℚ - b ^ 2

abbrev MumfordRed45 : Type :=
  { D : Polynomial ℚ × Polynomial ℚ // IsMumfordRed45 D.1 D.2 }

noncomputable def polyMonic45 (p : Polynomial ℚ) : Polynomial ℚ :=
  Polynomial.C p.leadingCoeff⁻¹ * p

noncomputable def cantorZero45 : Polynomial ℚ × Polynomial ℚ :=
  (1, 0)

noncomputable def cantorNeg45 (D : Polynomial ℚ × Polynomial ℚ) : Polynomial ℚ × Polynomial ℚ :=
  (D.1, -D.2)

noncomputable def cantorAdd45 (D₁ D₂ : Polynomial ℚ × Polynomial ℚ) :
    Polynomial ℚ × Polynomial ℚ :=
  let a₁ := D₁.1
  let b₁ := D₁.2
  let a₂ := D₂.1
  let b₂ := D₂.2
  let d₁ := EuclideanDomain.gcd a₁ a₂
  let e₁ := EuclideanDomain.gcdA a₁ a₂
  let e₂ := EuclideanDomain.gcdB a₁ a₂
  let d := EuclideanDomain.gcd d₁ (b₁ + b₂)
  let c₁ := EuclideanDomain.gcdA d₁ (b₁ + b₂)
  let c₂ := EuclideanDomain.gcdB d₁ (b₁ + b₂)
  let s₁ := c₁ * e₁
  let s₂ := c₁ * e₂
  let s₃ := c₂
  let a₃ := polyMonic45 ((a₁ * a₂) / (d * d))
  let b₃ := ((s₁ * a₁ * b₂ + s₂ * a₂ * b₁ + s₃ * (b₁ * b₂ + curvePoly45 ℚ)) / d) %ₘ a₃
  if a₃.natDegree ≤ 2 then
    (a₃, b₃)
  else
    let a' := polyMonic45 ((curvePoly45 ℚ - b₃ ^ 2) / a₃)
    let b' := (-b₃) %ₘ a'
    (a', b')

noncomputable def kummerVec45 (D : Polynomial ℚ × Polynomial ℚ) : Fin 4 → ℚ :=
  let a := D.1
  let b := D.2
  if a.natDegree = 0 then
    ![0, 0, 0, 1]
  else if a.natDegree = 1 then
    let u := -a.coeff 0
    ![0, 1, u, 5 * u ^ 2]
  else
    let s₁ := -a.coeff 1
    let s₂ := a.coeff 0
    let b₁ := b.coeff 1
    ![1, s₁, s₂, b₁ ^ 2 - 5 * s₁ * (s₁ ^ 2 - s₂ - 5)]

def kummerQuartic45 {R : Type*} [CommRing R] (k : Fin 4 → R) : R :=
  let k1 := k 0
  let k2 := k 1
  let k3 := k 2
  let k4 := k 3
  (k2 ^ 2 - 4 * k1 * k3) * k4 ^ 2 +
  (-100 * k1 ^ 3 - 40 * k1 ^ 2 * k2 + 50 * k1 * k2 * k3 - 10 * k2 * k3 ^ 2) * k4 +
  400 * k1 ^ 4 + 2500 * k1 ^ 3 * k2 + 1000 * k1 ^ 3 * k3 + 500 * k1 ^ 2 * k2 * k3 +
  825 * k1 ^ 2 * k3 ^ 2 - 500 * k1 * k2 ^ 3 - 400 * k1 * k2 ^ 2 * k3 +
  250 * k1 * k3 ^ 3 + 25 * k3 ^ 4

def kummerM11_45 {R : Type*} [CommRing R] (k l : Fin 4 → R) : R :=
  let k1 := k 0; let k2 := k 1; let k3 := k 2; let k4 := k 3
  let l1 := l 0; let l2 := l 1; let l3 := l 2; let l4 := l 3
  (k1 * l4 - k4 * l1 - 5 * (k2 * l3 - k3 * l2)) ^ 2

def kummerM12_45 {R : Type*} [CommRing R] (k l : Fin 4 → R) : R :=
  let k1 := k 0; let k2 := k 1; let k3 := k 2; let k4 := k 3
  let l1 := l 0; let l2 := l 1; let l3 := l 2; let l4 := l 3
  500 * k1 ^ 2 * l2 ^ 2 + 400 * k1 ^ 2 * l2 * l3 - 50 * k1 ^ 2 * l3 * l4 -
  1000 * k1 * k2 * l1 * l2 - 400 * k1 * k2 * l1 * l3 - 250 * k1 * k2 * l3 ^ 2 +
  2 * k1 * k2 * l4 ^ 2 - 400 * k1 * k3 * l1 * l2 + 50 * k1 * k3 * l1 * l4 +
  250 * k1 * k3 * l2 * l3 - 20 * k1 * k3 * l3 * l4 + 50 * k1 * k4 * l1 * l3 -
  2 * k1 * k4 * l2 * l4 + 20 * k1 * k4 * l3 ^ 2 + 500 * k2 ^ 2 * l1 ^ 2 +
  10 * k2 ^ 2 * l3 * l4 + 400 * k2 * k3 * l1 ^ 2 + 250 * k2 * k3 * l1 * l3 -
  10 * k2 * k3 * l2 * l4 - 2 * k2 * k4 * l1 * l4 - 10 * k2 * k4 * l2 * l3 -
  250 * k3 ^ 2 * l1 * l2 + 20 * k3 ^ 2 * l1 * l4 - 50 * k3 * k4 * l1 ^ 2 -
  20 * k3 * k4 * l1 * l3 + 10 * k3 * k4 * l2 ^ 2 + 2 * k4 ^ 2 * l1 * l2

def kummerM13_45 {R : Type*} [CommRing R] (k l : Fin 4 → R) : R :=
  let k1 := k 0; let k2 := k 1; let k3 := k 2; let k4 := k 3
  let l1 := l 0; let l2 := l 1; let l3 := l 2; let l4 := l 3
  (-800) * k1 ^ 2 * l1 ^ 2 - 2500 * k1 ^ 2 * l1 * l2 - 1000 * k1 ^ 2 * l1 * l3 +
  100 * k1 ^ 2 * l1 * l4 - 500 * k1 ^ 2 * l2 * l3 - 200 * k1 ^ 2 * l3 ^ 2 -
  2500 * k1 * k2 * l1 ^ 2 + 40 * k1 * k2 * l1 * l4 + 500 * k1 * k2 * l2 ^ 2 +
  200 * k1 * k2 * l2 * l3 - 1000 * k1 * k3 * l1 ^ 2 - 1250 * k1 * k3 * l1 * l3 +
  200 * k1 * k3 * l2 ^ 2 - 50 * k1 * k3 * l2 * l4 - 250 * k1 * k3 * l3 ^ 2 +
  2 * k1 * k3 * l4 ^ 2 + 100 * k1 * k4 * l1 ^ 2 + 40 * k1 * k4 * l1 * l2 +
  2 * k1 * k4 * l3 * l4 + 500 * k2 ^ 2 * l1 * l2 + 200 * k2 ^ 2 * l1 * l3 -
  500 * k2 * k3 * l1 ^ 2 + 200 * k2 * k3 * l1 * l2 + 10 * k2 * k3 * l3 * l4 -
  50 * k2 * k4 * l1 * l3 - 2 * k2 * k4 * l2 * l4 - 200 * k3 ^ 2 * l1 ^ 2 -
  250 * k3 ^ 2 * l1 * l3 - 50 * k3 ^ 2 * l3 ^ 2 + 2 * k3 * k4 * l1 * l4 +
  10 * k3 * k4 * l2 * l3 + 2 * k4 ^ 2 * l1 * l3

def kummerM14_45 {R : Type*} [CommRing R] (k l : Fin 4 → R) : R :=
  let k1 := k 0; let k2 := k 1; let k3 := k 2; let k4 := k 3
  let l1 := l 0; let l2 := l 1; let l3 := l 2; let l4 := l 3
  62500 * k1 ^ 2 * l1 ^ 2 + 8000 * k1 ^ 2 * l1 * l2 + 25000 * k1 ^ 2 * l1 * l3 -
  1000 * k1 ^ 2 * l1 * l4 - 500 * k1 ^ 2 * l2 * l4 + 2500 * k1 ^ 2 * l3 ^ 2 +
  8000 * k1 * k2 * l1 ^ 2 + 25000 * k1 * k2 * l1 * l2 + 5000 * k1 * k2 * l1 * l3 -
  1500 * k1 * k2 * l1 * l4 - 2500 * k1 * k2 * l2 * l3 - 200 * k1 * k2 * l2 * l4 +
  25000 * k1 * k3 * l1 ^ 2 + 5000 * k1 * k3 * l1 * l2 + 5000 * k1 * k3 * l1 * l3 -
  400 * k1 * k3 * l1 * l4 - 2500 * k1 * k3 * l2 ^ 2 - 2000 * k1 * k3 * l2 * l3 +
  250 * k1 * k3 * l3 * l4 - 1000 * k1 * k4 * l1 ^ 2 - 1500 * k1 * k4 * l1 * l2 -
  400 * k1 * k4 * l1 * l3 + 2 * k1 * k4 * l4 ^ 2 - 2500 * k2 ^ 2 * l1 * l3 +
  2500 * k2 ^ 2 * l2 ^ 2 + 1000 * k2 ^ 2 * l2 * l3 - 2500 * k2 * k3 * l1 * l2 -
  2000 * k2 * k3 * l1 * l3 + 1000 * k2 * k3 * l2 ^ 2 - 1250 * k2 * k3 * l3 ^ 2 -
  500 * k2 * k4 * l1 ^ 2 - 200 * k2 * k4 * l1 * l2 - 10 * k2 * k4 * l3 * l4 +
  2500 * k3 ^ 2 * l1 ^ 2 - 1250 * k3 ^ 2 * l2 * l3 + 100 * k3 ^ 2 * l3 * l4 +
  250 * k3 * k4 * l1 * l3 - 10 * k3 * k4 * l2 * l4 + 100 * k3 * k4 * l3 ^ 2 +
  2 * k4 ^ 2 * l1 * l4

def kummerM22_45 {R : Type*} [CommRing R] (k l : Fin 4 → R) : R :=
  let k1 := k 0; let k2 := k 1; let k3 := k 2; let k4 := k 3
  let l1 := l 0; let l2 := l 1; let l3 := l 2; let l4 := l 3
  800 * k1 ^ 2 * l1 ^ 2 + 2500 * k1 ^ 2 * l1 * l2 + 1000 * k1 ^ 2 * l1 * l3 -
  100 * k1 ^ 2 * l1 * l4 - 500 * k1 ^ 2 * l2 * l3 - 40 * k1 ^ 2 * l2 * l4 +
  425 * k1 ^ 2 * l3 ^ 2 + 2500 * k1 * k2 * l1 ^ 2 + 1000 * k1 * k2 * l1 * l3 -
  500 * k1 * k2 * l2 ^ 2 - 400 * k1 * k2 * l2 * l3 + 50 * k1 * k2 * l3 * l4 +
  1000 * k1 * k3 * l1 ^ 2 + 1000 * k1 * k3 * l1 * l2 + 800 * k1 * k3 * l1 * l3 -
  50 * k1 * k3 * l2 * l4 + 250 * k1 * k3 * l3 ^ 2 - 100 * k1 * k4 * l1 ^ 2 +
  50 * k1 * k4 * l2 * l3 - 4 * k1 * k4 * l3 * l4 - 500 * k2 ^ 2 * l1 * l2 +
  k2 ^ 2 * l4 ^ 2 - 500 * k2 * k3 * l1 ^ 2 - 400 * k2 * k3 * l1 * l2 +
  50 * k2 * k3 * l1 * l4 - 40 * k2 * k4 * l1 ^ 2 - 50 * k2 * k4 * l1 * l3 -
  10 * k2 * k4 * l3 ^ 2 + 425 * k3 ^ 2 * l1 ^ 2 + 250 * k3 ^ 2 * l1 * l3 -
  10 * k3 ^ 2 * l2 * l4 + 50 * k3 ^ 2 * l3 ^ 2 + 50 * k3 * k4 * l1 * l2 -
  4 * k3 * k4 * l1 * l4 + k4 ^ 2 * l2 ^ 2

def kummerM23_45 {R : Type*} [CommRing R] (k l : Fin 4 → R) : R :=
  let k1 := k 0; let k2 := k 1; let k3 := k 2; let k4 := k 3
  let l1 := l 0; let l2 := l 1; let l3 := l 2; let l4 := l 3
  (-2500) * k1 ^ 2 * l2 ^ 2 - 1000 * k1 ^ 2 * l2 * l3 + 100 * k1 ^ 2 * l2 * l4 +
  500 * k1 ^ 2 * l3 ^ 2 + 80 * k1 ^ 2 * l3 * l4 + 5000 * k1 * k2 * l1 * l2 +
  1000 * k1 * k2 * l1 * l3 - 100 * k1 * k2 * l1 * l4 + 500 * k1 * k2 * l2 * l3 -
  40 * k1 * k2 * l2 * l4 + 400 * k1 * k2 * l3 ^ 2 + 1000 * k1 * k3 * l1 * l2 -
  1000 * k1 * k3 * l1 * l3 - 80 * k1 * k3 * l1 * l4 - 500 * k1 * k3 * l2 ^ 2 -
  400 * k1 * k3 * l2 * l3 + 50 * k1 * k3 * l3 * l4 - 100 * k1 * k4 * l1 * l2 -
  80 * k1 * k4 * l1 * l3 + 40 * k1 * k4 * l2 ^ 2 - 50 * k1 * k4 * l3 ^ 2 -
  2500 * k2 ^ 2 * l1 ^ 2 - 500 * k2 ^ 2 * l1 * l3 + 40 * k2 ^ 2 * l1 * l4 -
  1000 * k2 * k3 * l1 ^ 2 + 500 * k2 * k3 * l1 * l2 - 400 * k2 * k3 * l1 * l3 +
  2 * k2 * k3 * l4 ^ 2 + 100 * k2 * k4 * l1 ^ 2 - 40 * k2 * k4 * l1 * l2 -
  2 * k2 * k4 * l3 * l4 + 500 * k3 ^ 2 * l1 ^ 2 + 400 * k3 ^ 2 * l1 * l2 -
  50 * k3 ^ 2 * l1 * l4 + 80 * k3 * k4 * l1 ^ 2 + 50 * k3 * k4 * l1 * l3 -
  2 * k3 * k4 * l2 * l4 + 2 * k4 ^ 2 * l2 * l3

def kummerM24_45 {R : Type*} [CommRing R] (k l : Fin 4 → R) : R :=
  let k1 := k 0; let k2 := k 1; let k3 := k 2; let k4 := k 3
  let l1 := l 0; let l2 := l 1; let l3 := l 2; let l4 := l 3
  70000 * k1 ^ 2 * l1 ^ 2 + 82500 * k1 ^ 2 * l1 * l2 + 16000 * k1 ^ 2 * l1 * l3 -
  5000 * k1 ^ 2 * l1 * l4 - 1000 * k1 ^ 2 * l2 * l4 + 5000 * k1 ^ 2 * l3 ^ 2 +
  82500 * k1 * k2 * l1 ^ 2 + 8000 * k1 * k2 * l1 * l2 + 50000 * k1 * k2 * l1 * l3 -
  1000 * k1 * k2 * l1 * l4 - 12500 * k1 * k2 * l2 ^ 2 - 5000 * k1 * k2 * l2 * l3 +
  5000 * k1 * k2 * l3 ^ 2 + 400 * k1 * k2 * l3 * l4 + 16000 * k1 * k3 * l1 ^ 2 +
  50000 * k1 * k3 * l1 * l2 + 8750 * k1 * k3 * l1 * l3 - 1000 * k1 * k3 * l1 * l4 +
  5000 * k1 * k3 * l2 * l3 - 1250 * k1 * k3 * l2 * l4 + 4000 * k1 * k3 * l3 ^ 2 -
  5000 * k1 * k4 * l1 ^ 2 - 1000 * k1 * k4 * l1 * l2 - 1000 * k1 * k4 * l1 * l3 +
  80 * k1 * k4 * l1 * l4 + 500 * k1 * k4 * l2 ^ 2 + 400 * k1 * k4 * l2 * l3 -
  50 * k1 * k4 * l3 * l4 - 12500 * k2 ^ 2 * l1 * l2 + 500 * k2 ^ 2 * l1 * l4 +
  2500 * k2 ^ 2 * l2 * l3 + 200 * k2 ^ 2 * l2 * l4 - 5000 * k2 * k3 * l1 * l2 +
  5000 * k2 * k3 * l1 * l3 + 400 * k2 * k3 * l1 * l4 + 2500 * k2 * k3 * l2 ^ 2 +
  2000 * k2 * k3 * l2 * l3 - 250 * k2 * k3 * l3 * l4 - 1000 * k2 * k4 * l1 ^ 2 -
  1250 * k2 * k4 * l1 * l3 + 200 * k2 * k4 * l2 ^ 2 - 50 * k2 * k4 * l2 * l4 -
  250 * k2 * k4 * l3 ^ 2 + 2 * k2 * k4 * l4 ^ 2 + 5000 * k3 ^ 2 * l1 ^ 2 +
  5000 * k3 ^ 2 * l1 * l2 + 4000 * k3 ^ 2 * l1 * l3 - 250 * k3 ^ 2 * l2 * l4 +
  1250 * k3 ^ 2 * l3 ^ 2 + 400 * k3 * k4 * l1 * l2 - 50 * k3 * k4 * l1 * l4 -
  250 * k3 * k4 * l2 * l3 + 20 * k3 * k4 * l3 * l4 + 2 * k4 ^ 2 * l2 * l4

def kummerM33_45 {R : Type*} [CommRing R] (k l : Fin 4 → R) : R :=
  let k1 := k 0; let k2 := k 1; let k3 := k 2; let k4 := k 3
  let l1 := l 0; let l2 := l 1; let l3 := l 2; let l4 := l 3
  400 * k1 ^ 2 * l2 ^ 2 + 2500 * k1 ^ 2 * l2 * l3 - 100 * k1 ^ 2 * l3 * l4 -
  800 * k1 * k2 * l1 * l2 - 2500 * k1 * k2 * l1 * l3 + 100 * k1 * k2 * l2 * l4 -
  500 * k1 * k2 * l3 ^ 2 - 2500 * k1 * k3 * l1 * l2 + 100 * k1 * k3 * l1 * l4 +
  500 * k1 * k3 * l2 * l3 + 40 * k1 * k3 * l2 * l4 + 100 * k1 * k4 * l1 * l3 -
  100 * k1 * k4 * l2 ^ 2 - 40 * k1 * k4 * l2 * l3 + 400 * k2 ^ 2 * l1 ^ 2 -
  100 * k2 ^ 2 * l1 * l4 + 2500 * k2 * k3 * l1 ^ 2 + 500 * k2 * k3 * l1 * l3 -
  40 * k2 * k3 * l1 * l4 + 100 * k2 * k4 * l1 * l2 + 40 * k2 * k4 * l1 * l3 -
  500 * k3 ^ 2 * l1 * l2 + k3 ^ 2 * l4 ^ 2 - 100 * k3 * k4 * l1 ^ 2 -
  2 * k3 * k4 * l3 * l4 + k4 ^ 2 * l3 ^ 2

def kummerM34_45 {R : Type*} [CommRing R] (k l : Fin 4 → R) : R :=
  let k1 := k 0; let k2 := k 1; let k3 := k 2; let k4 := k 3
  let l1 := l 0; let l2 := l 1; let l3 := l 2; let l4 := l 3
  (-100000) * k1 ^ 2 * l1 ^ 2 - 70000 * k1 ^ 2 * l1 * l2 - 82500 * k1 ^ 2 * l1 * l3 +
  1600 * k1 ^ 2 * l1 * l4 + 2500 * k1 ^ 2 * l2 * l4 - 12500 * k1 ^ 2 * l3 ^ 2 -
  70000 * k1 * k2 * l1 ^ 2 - 20000 * k1 * k2 * l1 * l2 - 8000 * k1 * k2 * l1 * l3 +
  5000 * k1 * k2 * l1 * l4 + 4000 * k1 * k2 * l2 ^ 2 + 25000 * k1 * k2 * l2 * l3 -
  1000 * k1 * k2 * l3 * l4 - 82500 * k1 * k3 * l1 ^ 2 - 8000 * k1 * k3 * l1 * l2 -
  50000 * k1 * k3 * l1 * l3 + 1000 * k1 * k3 * l1 * l4 + 12500 * k1 * k3 * l2 ^ 2 +
  5000 * k1 * k3 * l2 * l3 - 5000 * k1 * k3 * l3 ^ 2 - 400 * k1 * k3 * l3 * l4 +
  1600 * k1 * k4 * l1 ^ 2 + 5000 * k1 * k4 * l1 * l2 + 1000 * k1 * k4 * l1 * l3 -
  300 * k1 * k4 * l1 * l4 - 500 * k1 * k4 * l2 * l3 - 40 * k1 * k4 * l2 * l4 +
  4000 * k2 ^ 2 * l1 * l2 + 12500 * k2 ^ 2 * l1 * l3 - 500 * k2 ^ 2 * l2 * l4 +
  2500 * k2 ^ 2 * l3 ^ 2 + 25000 * k2 * k3 * l1 * l2 + 5000 * k2 * k3 * l1 * l3 -
  500 * k2 * k3 * l1 * l4 + 2500 * k2 * k3 * l2 * l3 - 200 * k2 * k3 * l2 * l4 +
  2000 * k2 * k3 * l3 ^ 2 + 2500 * k2 * k4 * l1 ^ 2 - 40 * k2 * k4 * l1 * l4 -
  500 * k2 * k4 * l2 ^ 2 - 200 * k2 * k4 * l2 * l3 - 12500 * k3 ^ 2 * l1 ^ 2 -
  5000 * k3 ^ 2 * l1 * l3 + 2500 * k3 ^ 2 * l2 ^ 2 + 2000 * k3 ^ 2 * l2 * l3 -
  250 * k3 ^ 2 * l3 * l4 - 1000 * k3 * k4 * l1 * l2 - 400 * k3 * k4 * l1 * l3 -
  250 * k3 * k4 * l3 ^ 2 + 2 * k3 * k4 * l4 ^ 2 + 2 * k4 ^ 2 * l3 * l4

def kummerM44_45 {R : Type*} [CommRing R] (k l : Fin 4 → R) : R :=
  let k1 := k 0; let k2 := k 1; let k3 := k 2; let k4 := k 3
  let l1 := l 0; let l2 := l 1; let l3 := l 2; let l4 := l 3
  1420000 * k1 ^ 2 * l1 ^ 2 + 500000 * k1 ^ 2 * l1 * l2 + 350000 * k1 ^ 2 * l1 * l3 -
  62500 * k1 ^ 2 * l1 * l4 - 4000 * k1 ^ 2 * l2 * l4 + 20000 * k1 ^ 2 * l3 ^ 2 +
  500000 * k1 * k2 * l1 ^ 2 + 350000 * k1 * k2 * l1 * l2 + 412500 * k1 * k2 * l1 * l3 -
  8000 * k1 * k2 * l1 * l4 - 12500 * k1 * k2 * l2 * l4 + 62500 * k1 * k2 * l3 ^ 2 +
  350000 * k1 * k3 * l1 ^ 2 + 412500 * k1 * k3 * l1 * l2 + 80000 * k1 * k3 * l1 * l3 -
  25000 * k1 * k3 * l1 * l4 - 5000 * k1 * k3 * l2 * l4 + 25000 * k1 * k3 * l3 ^ 2 -
  62500 * k1 * k4 * l1 ^ 2 - 8000 * k1 * k4 * l1 * l2 - 25000 * k1 * k4 * l1 * l3 +
  1000 * k1 * k4 * l1 * l4 + 500 * k1 * k4 * l2 * l4 - 2500 * k1 * k4 * l3 ^ 2 +
  10000 * k2 ^ 2 * l2 ^ 2 + 62500 * k2 ^ 2 * l2 * l3 - 2500 * k2 ^ 2 * l3 * l4 +
  62500 * k2 * k3 * l2 ^ 2 + 25000 * k2 * k3 * l2 * l3 - 2500 * k2 * k3 * l2 * l4 -
  12500 * k2 * k3 * l3 ^ 2 - 2000 * k2 * k3 * l3 * l4 - 4000 * k2 * k4 * l1 ^ 2 -
  12500 * k2 * k4 * l1 * l2 - 5000 * k2 * k4 * l1 * l3 + 500 * k2 * k4 * l1 * l4 -
  2500 * k2 * k4 * l2 * l3 - 1000 * k2 * k4 * l3 ^ 2 + 20000 * k3 ^ 2 * l1 ^ 2 +
  62500 * k3 ^ 2 * l1 * l2 + 25000 * k3 ^ 2 * l1 * l3 - 2500 * k3 ^ 2 * l1 * l4 -
  12500 * k3 ^ 2 * l2 * l3 - 1000 * k3 ^ 2 * l2 * l4 + 10625 * k3 ^ 2 * l3 ^ 2 -
  2500 * k3 * k4 * l2 ^ 2 - 2000 * k3 * k4 * l2 * l3 + 250 * k3 * k4 * l3 * l4 +
  k4 ^ 2 * l4 ^ 2

def kummerBiquad45 {R : Type*} [CommRing R] (i j : Fin 4) (k l : Fin 4 → R) : R :=
  match i, j with
  | 0, 0 => kummerM11_45 k l
  | 0, 1 | 1, 0 => kummerM12_45 k l
  | 0, 2 | 2, 0 => kummerM13_45 k l
  | 0, 3 | 3, 0 => kummerM14_45 k l
  | 1, 1 => kummerM22_45 k l
  | 1, 2 | 2, 1 => kummerM23_45 k l
  | 1, 3 | 3, 1 => kummerM24_45 k l
  | 2, 2 => kummerM33_45 k l
  | 2, 3 | 3, 2 => kummerM34_45 k l
  | 3, 3 => kummerM44_45 k l

def kummerDup45 {R : Type*} [CommRing R] (k : Fin 4 → R) : Fin 4 → R :=
  fun i => kummerBiquad45 i 3 k k

def vec4MaxNatAbs45 (z : Fin 4 → ℤ) : ℕ :=
  max (max (z 0).natAbs (z 1).natAbs) (max (z 2).natAbs (z 3).natAbs)

def vec4Gcd45 (z : Fin 4 → ℤ) : ℕ :=
  Nat.gcd (Nat.gcd (z 0).natAbs (z 1).natAbs) (Nat.gcd (z 2).natAbs (z 3).natAbs)

def kummerClearDen45 (k : Fin 4 → ℚ) : Fin 4 → ℤ :=
  let L : ℕ := Nat.lcm (Nat.lcm (k 0).den (k 1).den) (Nat.lcm (k 2).den (k 3).den)
  fun i => (k i).num * ((L / (k i).den : ℕ) : ℤ)

noncomputable def naiveKummerHeight45 (k : Fin 4 → ℚ) : ℝ :=
  let z := kummerClearDen45 k
  Real.log (((vec4MaxNatAbs45 z / vec4Gcd45 z : ℕ) : ℝ))

def kummerDiagInit45 : Fin 4 → Fin 4 → ℤ :=
  ![![0, 1, -2, 20], ![0, 1, -1, 5], ![0, 1, 0, 0], ![0, 1, 1, 5]]

def kummerDiagBits45 : Fin 4 → ℕ :=
  ![494, 324, 282, 286]

def kummerPlusInit45 : Fin 4 → Fin 4 → Fin 4 → ℤ := fun i j =>
  match i, j with
  | 0, 1 | 1, 0 => ![1, -3, 2, 30]
  | 0, 2 | 2, 0 => ![1, -2, 0, -10]
  | 0, 3 | 3, 0 => ![1, -1, -2, -10]
  | 1, 2 | 2, 1 => ![1, -1, 0, -20]
  | 1, 3 | 3, 1 => ![1, 0, -1, 0]
  | 2, 3 | 3, 2 => ![1, 1, 0, 20]
  | _, _ => ![0, 0, 0, 1]

def kummerMinusInit45 : Fin 4 → Fin 4 → Fin 4 → ℤ := fun i j =>
  match i, j with
  | 0, 1 | 1, 0 => ![1, -3, 2, 130]
  | 0, 2 | 2, 0 => ![1, -2, 0, 15]
  | 0, 3 | 3, 0 => ![9, -9, -18, 10]
  | 1, 2 | 2, 1 => ![1, -1, 0, 80]
  | 1, 3 | 3, 1 => ![1, 0, -1, 25]
  | 2, 3 | 3, 2 => ![1, 1, 0, 120]
  | _, _ => ![0, 0, 0, 1]

def kummerPlusBits45 : Fin 4 → Fin 4 → ℕ := fun i j =>
  match i, j with
  | 0, 1 | 1, 0 => 677
  | 0, 2 | 2, 0 => 677
  | 0, 3 | 3, 0 => 380
  | 1, 2 | 2, 1 => 457
  | 1, 3 | 3, 1 => 658
  | 2, 3 | 3, 2 => 299
  | _, _ => 0

def kummerMinusBits45 : Fin 4 → Fin 4 → ℕ := fun i j =>
  match i, j with
  | 0, 1 | 1, 0 => 959
  | 0, 2 | 2, 0 => 876
  | 0, 3 | 3, 0 => 1183
  | 1, 2 | 2, 1 => 757
  | 1, 3 | 3, 1 => 562
  | 2, 3 | 3, 2 => 839
  | _, _ => 0

end SingmastersConjecture
