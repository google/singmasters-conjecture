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

@[expose] public section

namespace SingmastersConjecture

noncomputable def rkummerRat45 (a b : Polynomial ℚ) : Fin 4 → ℚ :=
  if a.natDegree = 0 then
    ![0, 0, 0, 1]
  else if a.natDegree = 1 then
    let u := -a.coeff 0
    ![0, 1, u, u ^ 2]
  else if a.natDegree = 2 then
    let s₁ := -a.coeff 1
    let s₂ := a.coeff 0
    let b₁ := b.coeff 1
    ![1, s₁, s₂, (1 / 5 : ℚ) * b₁ ^ 2 - s₁ * (s₁ ^ 2 - s₂ - 5)]
  else
    0

def rkummerScaleInt45 (v : Fin 4 → ℚ) : Fin 4 → ℤ :=
  let L : ℕ := (v 0).den * (v 1).den * (v 2).den * (v 3).den
  let w : Fin 4 → ℤ := fun i => (v i).num * ((L / (v i).den : ℕ) : ℤ)
  let g : ℕ := rkummerGcd45 w
  if g = 0 then 0 else fun i => w i / (g : ℤ)

noncomputable def j45MumfordPair45 (h_mum : J45MumfordRep ℚ) (D : J45 ℚ) :
    Polynomial ℚ × Polynomial ℚ :=
  Classical.choose (h_mum.2.2.2 D).exists

noncomputable def rkummerMap45 (h_mum : J45MumfordRep ℚ) (D : J45 ℚ) : Fin 4 → ℤ :=
  let p := j45MumfordPair45 h_mum D
  rkummerScaleInt45 (rkummerRat45 p.1 p.2)

def rkummerQuarticR45 {R : Type*} [CommRing R] (k : Fin 4 → R) : R :=
  let k1 := k 0; let k2 := k 1; let k3 := k 2; let k4 := k 3
  16 * k1 ^ 4 + 100 * k1 ^ 3 * k2 + 40 * k1 ^ 3 * k3 - 20 * k1 ^ 3 * k4 +
  20 * k1 ^ 2 * k2 * k3 - 8 * k1 ^ 2 * k2 * k4 + 33 * k1 ^ 2 * k3 ^ 2 -
  20 * k1 * k2 ^ 3 - 16 * k1 * k2 ^ 2 * k3 + 10 * k1 * k2 * k3 * k4 +
  10 * k1 * k3 ^ 3 - 4 * k1 * k3 * k4 ^ 2 + k2 ^ 2 * k4 ^ 2 -
  2 * k2 * k3 ^ 2 * k4 + k3 ^ 4

def rkummerDelta1R45 {R : Type*} [CommRing R] (k : Fin 4 → R) : R :=
  let k1 := k 0; let k2 := k 1; let k3 := k 2; let k4 := k 3
  500 * k1 ^ 4 + 128 * k1 ^ 3 * k2 + 400 * k1 ^ 3 * k3 - 80 * k1 ^ 3 * k4 +
  200 * k1 ^ 2 * k2 ^ 2 + 80 * k1 ^ 2 * k2 * k3 - 160 * k1 ^ 2 * k2 * k4 +
  80 * k1 ^ 2 * k3 ^ 2 - 32 * k1 ^ 2 * k3 * k4 - 80 * k1 * k2 ^ 2 * k3 -
  16 * k1 * k2 ^ 2 * k4 - 32 * k1 * k2 * k3 ^ 2 + 20 * k1 * k3 ^ 2 * k4 +
  4 * k1 * k4 ^ 3 + 20 * k2 ^ 4 + 16 * k2 ^ 3 * k3 - 20 * k2 * k3 ^ 3 -
  4 * k2 * k3 * k4 ^ 2 + 8 * k3 ^ 3 * k4

def rkummerDelta2R45 {R : Type*} [CommRing R] (k : Fin 4 → R) : R :=
  let k1 := k 0; let k2 := k 1; let k3 := k 2; let k4 := k 3
  720 * k1 ^ 4 + 2320 * k1 ^ 3 * k2 + 656 * k1 ^ 3 * k3 - 600 * k1 ^ 3 * k4 +
  64 * k1 ^ 2 * k2 ^ 2 + 1000 * k1 ^ 2 * k2 * k3 - 240 * k1 ^ 2 * k2 * k4 +
  480 * k1 ^ 2 * k3 ^ 2 - 80 * k1 ^ 2 * k3 * k4 + 16 * k1 ^ 2 * k4 ^ 2 -
  400 * k1 * k2 ^ 3 - 240 * k1 * k2 ^ 2 * k3 + 40 * k1 * k2 ^ 2 * k4 +
  160 * k1 * k2 * k3 ^ 2 + 64 * k1 * k2 * k3 * k4 + 164 * k1 * k3 ^ 3 -
  60 * k1 * k3 * k4 ^ 2 + 40 * k2 ^ 3 * k3 + 16 * k2 ^ 3 * k4 +
  16 * k2 ^ 2 * k3 ^ 2 - 60 * k2 * k3 ^ 2 * k4 + 4 * k2 * k4 ^ 3 +
  20 * k3 ^ 4 + 4 * k3 ^ 2 * k4 ^ 2

def rkummerDelta3R45 {R : Type*} [CommRing R] (k : Fin 4 → R) : R :=
  let k1 := k 0; let k2 := k 1; let k3 := k 2; let k4 := k 3
  ((-800) * k1 ^ 4 - 1120 * k1 ^ 3 * k2 - 1320 * k1 ^ 3 * k3 + 128 * k1 ^ 3 * k4 -
  160 * k1 ^ 2 * k2 ^ 2 - 128 * k1 ^ 2 * k2 * k3 + 600 * k1 ^ 2 * k2 * k4 -
  600 * k1 ^ 2 * k3 ^ 2 + 80 * k1 ^ 2 * k3 * k4 - 60 * k1 ^ 2 * k4 ^ 2 +
  64 * k1 * k2 ^ 3 + 600 * k1 * k2 ^ 2 * k3 + 80 * k1 * k2 * k3 ^ 2 -
  120 * k1 * k2 * k3 * k4 - 16 * k1 * k2 * k4 ^ 2 - 80 * k1 * k3 ^ 3 -
  32 * k1 * k3 ^ 2 * k4 - 40 * k2 ^ 3 * k4 + 60 * k2 ^ 2 * k3 ^ 2 -
  16 * k2 ^ 2 * k3 * k4 + 32 * k2 * k3 ^ 3 - 20 * k3 ^ 3 * k4 + 4 * k3 * k4 ^ 3)

def rkummerDelta4R45 {R : Type*} [CommRing R] (k : Fin 4 → R) : R :=
  let k1 := k 0; let k2 := k 1; let k3 := k 2; let k4 := k 3
  2272 * k1 ^ 4 + 1600 * k1 ^ 3 * k2 + 1120 * k1 ^ 3 * k3 - 1000 * k1 ^ 3 * k4 +
  560 * k1 ^ 2 * k2 ^ 2 + 1320 * k1 ^ 2 * k2 * k3 - 192 * k1 ^ 2 * k2 * k4 +
  192 * k1 ^ 2 * k3 ^ 2 - 400 * k1 ^ 2 * k3 * k4 + 40 * k1 ^ 2 * k4 ^ 2 -
  200 * k1 * k2 ^ 2 * k4 + 200 * k1 * k2 * k3 ^ 2 - 80 * k1 * k2 * k3 * k4 +
  40 * k1 * k2 * k4 ^ 2 + 80 * k1 * k3 ^ 3 - 40 * k1 * k3 ^ 2 * k4 +
  16 * k2 ^ 4 + 200 * k2 ^ 3 * k3 + 40 * k2 ^ 2 * k3 ^ 2 -
  80 * k2 ^ 2 * k3 * k4 - 40 * k2 * k3 ^ 3 - 48 * k2 * k3 ^ 2 * k4 +
  17 * k3 ^ 4 + 10 * k3 ^ 2 * k4 ^ 2 + k4 ^ 4

def rkummerDeltaR45 {R : Type*} [CommRing R] (k : Fin 4 → R) : Fin 4 → R :=
  ![rkummerDelta1R45 k, rkummerDelta2R45 k, rkummerDelta3R45 k, rkummerDelta4R45 k]

def rkummerSymPair45 {R : Type*} [CommRing R] (X Y : Fin 4 → R) (a b c d : Fin 4) : R :=
  (X a * X b) * (Y c * Y d) + (X c * X d) * (Y a * Y b)

def rkummerDiagPair45 {R : Type*} [CommRing R] (X Y : Fin 4 → R) (a b : Fin 4) : R :=
  (X a * X b) * (Y a * Y b)

def rkummerB11_45 {R : Type*} [CommRing R] (X Y : Fin 4 → R) : R :=
  let S := rkummerSymPair45 X Y; let D := rkummerDiagPair45 X Y
  S 0 0 3 3 - 2 * S 0 1 2 3 + 2 * S 0 2 1 3 - 2 * D 0 3 + S 1 1 2 2 - 2 * D 1 2

def rkummerB12_45 {R : Type*} [CommRing R] (X Y : Fin 4 → R) : R :=
  let S := rkummerSymPair45 X Y; let D := rkummerDiagPair45 X Y
  10 * S 0 0 1 1 + 8 * S 0 0 1 2 - 5 * S 0 0 2 3 - 20 * D 0 1 - 8 * S 0 1 0 2 -
  5 * S 0 1 2 2 + S 0 1 3 3 + 5 * S 0 2 0 3 + 5 * S 0 2 1 2 - 2 * S 0 2 2 3 -
  S 0 3 1 3 + 2 * S 0 3 2 2 + S 1 1 2 3 - S 1 2 1 3

def rkummerB13_45 {R : Type*} [CommRing R] (X Y : Fin 4 → R) : R :=
  let S := rkummerSymPair45 X Y; let D := rkummerDiagPair45 X Y
  (-16) * D 0 0 - 50 * S 0 0 0 1 - 20 * S 0 0 0 2 + 10 * S 0 0 0 3 - 10 * S 0 0 1 2 -
  4 * S 0 0 2 2 + 4 * S 0 1 0 3 + 10 * S 0 1 1 1 + 4 * S 0 1 1 2 - 25 * D 0 2 +
  4 * S 0 2 1 1 - 5 * S 0 2 1 3 - 5 * S 0 2 2 2 + S 0 2 3 3 + S 0 3 2 3 +
  S 1 2 2 3 - D 1 3 - D 2 2

def rkummerB14_45 {R : Type*} [CommRing R] (X Y : Fin 4 → R) : R :=
  let S := rkummerSymPair45 X Y; let D := rkummerDiagPair45 X Y
  250 * D 0 0 + 32 * S 0 0 0 1 + 100 * S 0 0 0 2 - 20 * S 0 0 0 3 - 10 * S 0 0 1 3 +
  10 * S 0 0 2 2 + 100 * D 0 1 + 20 * S 0 1 0 2 - 30 * S 0 1 0 3 - 10 * S 0 1 1 2 -
  4 * S 0 1 1 3 + 20 * D 0 2 - 8 * S 0 2 0 3 - 10 * S 0 2 1 1 - 8 * S 0 2 1 2 +
  5 * S 0 2 2 3 + S 0 3 3 3 + 10 * D 1 1 + 4 * S 1 1 1 2 - 5 * S 1 2 2 2 -
  S 1 3 2 3 + 2 * S 2 2 2 3

def rkummerB22_45 {R : Type*} [CommRing R] (X Y : Fin 4 → R) : R :=
  let S := rkummerSymPair45 X Y; let D := rkummerDiagPair45 X Y
  32 * D 0 0 + 100 * S 0 0 0 1 + 40 * S 0 0 0 2 - 20 * S 0 0 0 3 - 20 * S 0 0 1 2 -
  8 * S 0 0 1 3 + 17 * S 0 0 2 2 + 40 * S 0 1 0 2 - 20 * S 0 1 1 1 - 16 * S 0 1 1 2 +
  10 * S 0 1 2 3 + 32 * D 0 2 - 10 * S 0 2 1 3 + 10 * S 0 2 2 2 + 10 * S 0 3 1 2 -
  4 * S 0 3 2 3 + S 1 1 3 3 - 2 * S 1 3 2 2 + 2 * D 2 2

def rkummerB23_45 {R : Type*} [CommRing R] (X Y : Fin 4 → R) : R :=
  let S := rkummerSymPair45 X Y; let D := rkummerDiagPair45 X Y
  (-50) * S 0 0 1 1 - 20 * S 0 0 1 2 + 10 * S 0 0 1 3 + 10 * S 0 0 2 2 + 8 * S 0 0 2 3 +
  100 * D 0 1 + 20 * S 0 1 0 2 - 10 * S 0 1 0 3 + 10 * S 0 1 1 2 - 4 * S 0 1 1 3 +
  8 * S 0 1 2 2 - 20 * D 0 2 - 8 * S 0 2 0 3 - 10 * S 0 2 1 1 - 8 * S 0 2 1 2 +
  5 * S 0 2 2 3 + 4 * S 0 3 1 1 - 5 * S 0 3 2 2 + S 1 2 3 3 - S 1 3 2 3

def rkummerB24_45 {R : Type*} [CommRing R] (X Y : Fin 4 → R) : R :=
  let S := rkummerSymPair45 X Y; let D := rkummerDiagPair45 X Y
  280 * D 0 0 + 330 * S 0 0 0 1 + 64 * S 0 0 0 2 - 100 * S 0 0 0 3 - 20 * S 0 0 1 3 +
  20 * S 0 0 2 2 + 32 * D 0 1 + 200 * S 0 1 0 2 - 20 * S 0 1 0 3 - 50 * S 0 1 1 1 -
  20 * S 0 1 1 2 + 20 * S 0 1 2 2 + 8 * S 0 1 2 3 + 35 * D 0 2 - 20 * S 0 2 0 3 +
  20 * S 0 2 1 2 - 25 * S 0 2 1 3 + 16 * S 0 2 2 2 + 8 * D 0 3 + 10 * S 0 3 1 1 +
  8 * S 0 3 1 2 - 5 * S 0 3 2 3 + 10 * S 1 1 1 2 + 4 * S 1 1 1 3 + 8 * D 1 2 -
  5 * S 1 2 2 3 - 5 * D 1 3 - 5 * S 1 3 2 2 + S 1 3 3 3 + 5 * D 2 2 + 2 * D 2 3

def rkummerB33_45 {R : Type*} [CommRing R] (X Y : Fin 4 → R) : R :=
  let S := rkummerSymPair45 X Y; let D := rkummerDiagPair45 X Y
  16 * S 0 0 1 1 + 100 * S 0 0 1 2 - 20 * S 0 0 2 3 - 32 * D 0 1 - 100 * S 0 1 0 2 +
  20 * S 0 1 1 3 - 20 * S 0 1 2 2 + 20 * S 0 2 0 3 + 20 * S 0 2 1 2 + 8 * S 0 2 1 3 -
  20 * S 0 3 1 1 - 8 * S 0 3 1 2 + S 2 2 3 3 - 2 * D 2 3

def rkummerB34_45 {R : Type*} [CommRing R] (X Y : Fin 4 → R) : R :=
  let S := rkummerSymPair45 X Y; let D := rkummerDiagPair45 X Y
  (-400) * D 0 0 - 280 * S 0 0 0 1 - 330 * S 0 0 0 2 + 32 * S 0 0 0 3 + 50 * S 0 0 1 3 -
  50 * S 0 0 2 2 - 80 * D 0 1 - 32 * S 0 1 0 2 + 100 * S 0 1 0 3 + 16 * S 0 1 1 1 +
  100 * S 0 1 1 2 - 20 * S 0 1 2 3 - 200 * D 0 2 + 20 * S 0 2 0 3 + 50 * S 0 2 1 1 +
  20 * S 0 2 1 2 - 20 * S 0 2 2 2 - 8 * S 0 2 2 3 - 30 * D 0 3 - 10 * S 0 3 1 2 -
  4 * S 0 3 1 3 - 10 * S 1 1 1 3 + 10 * S 1 1 2 2 + 10 * D 1 2 - 4 * S 1 2 1 3 +
  8 * S 1 2 2 2 - 5 * S 2 2 2 3 + S 2 3 3 3

def rkummerB44_45 {R : Type*} [CommRing R] (X Y : Fin 4 → R) : R :=
  let S := rkummerSymPair45 X Y; let D := rkummerDiagPair45 X Y
  2272 * D 0 0 + 800 * S 0 0 0 1 + 560 * S 0 0 0 2 - 500 * S 0 0 0 3 - 32 * S 0 0 1 3 +
  32 * S 0 0 2 2 + 560 * D 0 1 + 660 * S 0 1 0 2 - 64 * S 0 1 0 3 - 100 * S 0 1 1 3 +
  100 * S 0 1 2 2 + 128 * D 0 2 - 200 * S 0 2 0 3 - 40 * S 0 2 1 3 + 40 * S 0 2 2 2 +
  40 * D 0 3 + 20 * S 0 3 1 3 - 20 * S 0 3 2 2 + 16 * D 1 1 + 100 * S 1 1 1 2 -
  20 * S 1 1 2 3 + 40 * D 1 2 - 20 * S 1 2 1 3 - 20 * S 1 2 2 2 - 16 * S 1 2 2 3 -
  8 * S 1 3 2 2 + 17 * D 2 2 + 10 * D 2 3 + D 3 3

def rkummerBiquad45 {R : Type*} [CommRing R] (i j : Fin 4) (X Y : Fin 4 → R) : R :=
  match i, j with
  | 0, 0 => rkummerB11_45 X Y
  | 0, 1 | 1, 0 => rkummerB12_45 X Y
  | 0, 2 | 2, 0 => rkummerB13_45 X Y
  | 0, 3 | 3, 0 => rkummerB14_45 X Y
  | 1, 1 => rkummerB22_45 X Y
  | 1, 2 | 2, 1 => rkummerB23_45 X Y
  | 1, 3 | 3, 1 => rkummerB24_45 X Y
  | 2, 2 => rkummerB33_45 X Y
  | 2, 3 | 3, 2 => rkummerB34_45 X Y
  | 3, 3 => rkummerB44_45 X Y

end SingmastersConjecture
