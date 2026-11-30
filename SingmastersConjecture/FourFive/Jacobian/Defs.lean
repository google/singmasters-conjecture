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

@[expose] public section

namespace SingmastersConjecture

def IsReducedMumford45 {k : Type*} [Field k] (a b : Polynomial k) : Prop :=
  a.Monic ∧ a.natDegree ≤ 2 ∧ b.degree < a.degree ∧ a ∣ curvePoly45 k - b ^ 2

noncomputable def j45MumfordIdeal {k : Type*} [Field k] (a b : Polynomial k) :
    Ideal (CoordRing45 k) :=
  Ideal.span {⟨a, 0⟩, ⟨-b, 1⟩}

def j45ClassOfIdeal {k : Type*} [Field k] [Fact ((5 : k) ≠ 0)]
    (D : J45 k) (I : Ideal (CoordRing45 k)) : Prop :=
  ∃ U : (FractionalIdeal (nonZeroDivisors (CoordRing45 k))
      (FractionRing (CoordRing45 k)))ˣ,
    (U : FractionalIdeal (nonZeroDivisors (CoordRing45 k))
      (FractionRing (CoordRing45 k))) =
      (I : FractionalIdeal (nonZeroDivisors (CoordRing45 k))
        (FractionRing (CoordRing45 k))) ∧
    D = Additive.ofMul (ClassGroup.mk (FractionRing (CoordRing45 k)) U)

def J45MumfordRep (k : Type*) [Field k] [Fact ((5 : k) ≠ 0)] : Prop :=
  IsDedekindDomain (CoordRing45 k) ∧
  (∀ I : Ideal (CoordRing45 k), I ≠ ⊥ →
    ∃ c a b : Polynomial k, c.Monic ∧ a.Monic ∧ b.degree < a.degree ∧
      a ∣ curvePoly45 k - b ^ 2 ∧
      I = Ideal.span {⟨c, 0⟩} * j45MumfordIdeal a b) ∧
  (∀ a b : Polynomial k, a.Monic → a ∣ curvePoly45 k - b ^ 2 →
    j45MumfordIdeal a b * j45MumfordIdeal a (-b) = Ideal.span {⟨a, 0⟩}) ∧
  (∀ D : J45 k, ∃! p : Polynomial k × Polynomial k,
    IsReducedMumford45 p.1 p.2 ∧ j45ClassOfIdeal D (j45MumfordIdeal p.1 p.2))

noncomputable def j45Basis : Fin 4 → J45 ℚ :=
  ![P1_45, P2_45, P3_45, P4_45]

def linComb4 {A : Type*} [AddCommGroup A] (P : Fin 4 → A) : (Fin 4 → ℤ) →+ A where
  toFun m := ∑ i : Fin 4, m i • P i
  map_zero' := by simp
  map_add' m₁ m₂ := by simp [add_zsmul, Finset.sum_add_distrib]

def rkummerQuartic45 (k : Fin 4 → ℤ) : ℤ :=
  let k1 := k 0; let k2 := k 1; let k3 := k 2; let k4 := k 3
  16 * k1 ^ 4 + 100 * k1 ^ 3 * k2 + 40 * k1 ^ 3 * k3 - 20 * k1 ^ 3 * k4 +
  20 * k1 ^ 2 * k2 * k3 - 8 * k1 ^ 2 * k2 * k4 + 33 * k1 ^ 2 * k3 ^ 2 -
  20 * k1 * k2 ^ 3 - 16 * k1 * k2 ^ 2 * k3 + 10 * k1 * k2 * k3 * k4 +
  10 * k1 * k3 ^ 3 - 4 * k1 * k3 * k4 ^ 2 + k2 ^ 2 * k4 ^ 2 -
  2 * k2 * k3 ^ 2 * k4 + k3 ^ 4

def rkummerDelta1_45 (k : Fin 4 → ℤ) : ℤ :=
  let k1 := k 0; let k2 := k 1; let k3 := k 2; let k4 := k 3
  500 * k1 ^ 4 + 128 * k1 ^ 3 * k2 + 400 * k1 ^ 3 * k3 - 80 * k1 ^ 3 * k4 +
  200 * k1 ^ 2 * k2 ^ 2 + 80 * k1 ^ 2 * k2 * k3 - 160 * k1 ^ 2 * k2 * k4 +
  80 * k1 ^ 2 * k3 ^ 2 - 32 * k1 ^ 2 * k3 * k4 - 80 * k1 * k2 ^ 2 * k3 -
  16 * k1 * k2 ^ 2 * k4 - 32 * k1 * k2 * k3 ^ 2 + 20 * k1 * k3 ^ 2 * k4 +
  4 * k1 * k4 ^ 3 + 20 * k2 ^ 4 + 16 * k2 ^ 3 * k3 - 20 * k2 * k3 ^ 3 -
  4 * k2 * k3 * k4 ^ 2 + 8 * k3 ^ 3 * k4

def rkummerDelta2_45 (k : Fin 4 → ℤ) : ℤ :=
  let k1 := k 0; let k2 := k 1; let k3 := k 2; let k4 := k 3
  720 * k1 ^ 4 + 2320 * k1 ^ 3 * k2 + 656 * k1 ^ 3 * k3 - 600 * k1 ^ 3 * k4 +
  64 * k1 ^ 2 * k2 ^ 2 + 1000 * k1 ^ 2 * k2 * k3 - 240 * k1 ^ 2 * k2 * k4 +
  480 * k1 ^ 2 * k3 ^ 2 - 80 * k1 ^ 2 * k3 * k4 + 16 * k1 ^ 2 * k4 ^ 2 -
  400 * k1 * k2 ^ 3 - 240 * k1 * k2 ^ 2 * k3 + 40 * k1 * k2 ^ 2 * k4 +
  160 * k1 * k2 * k3 ^ 2 + 64 * k1 * k2 * k3 * k4 + 164 * k1 * k3 ^ 3 -
  60 * k1 * k3 * k4 ^ 2 + 40 * k2 ^ 3 * k3 + 16 * k2 ^ 3 * k4 +
  16 * k2 ^ 2 * k3 ^ 2 - 60 * k2 * k3 ^ 2 * k4 + 4 * k2 * k4 ^ 3 +
  20 * k3 ^ 4 + 4 * k3 ^ 2 * k4 ^ 2

def rkummerDelta3_45 (k : Fin 4 → ℤ) : ℤ :=
  let k1 := k 0; let k2 := k 1; let k3 := k 2; let k4 := k 3
  ((-800) * k1 ^ 4 - 1120 * k1 ^ 3 * k2 - 1320 * k1 ^ 3 * k3 + 128 * k1 ^ 3 * k4 -
  160 * k1 ^ 2 * k2 ^ 2 - 128 * k1 ^ 2 * k2 * k3 + 600 * k1 ^ 2 * k2 * k4 -
  600 * k1 ^ 2 * k3 ^ 2 + 80 * k1 ^ 2 * k3 * k4 - 60 * k1 ^ 2 * k4 ^ 2 +
  64 * k1 * k2 ^ 3 + 600 * k1 * k2 ^ 2 * k3 + 80 * k1 * k2 * k3 ^ 2 -
  120 * k1 * k2 * k3 * k4 - 16 * k1 * k2 * k4 ^ 2 - 80 * k1 * k3 ^ 3 -
  32 * k1 * k3 ^ 2 * k4 - 40 * k2 ^ 3 * k4 + 60 * k2 ^ 2 * k3 ^ 2 -
  16 * k2 ^ 2 * k3 * k4 + 32 * k2 * k3 ^ 3 - 20 * k3 ^ 3 * k4 + 4 * k3 * k4 ^ 3)

def rkummerDelta4_45 (k : Fin 4 → ℤ) : ℤ :=
  let k1 := k 0; let k2 := k 1; let k3 := k 2; let k4 := k 3
  2272 * k1 ^ 4 + 1600 * k1 ^ 3 * k2 + 1120 * k1 ^ 3 * k3 - 1000 * k1 ^ 3 * k4 +
  560 * k1 ^ 2 * k2 ^ 2 + 1320 * k1 ^ 2 * k2 * k3 - 192 * k1 ^ 2 * k2 * k4 +
  192 * k1 ^ 2 * k3 ^ 2 - 400 * k1 ^ 2 * k3 * k4 + 40 * k1 ^ 2 * k4 ^ 2 -
  200 * k1 * k2 ^ 2 * k4 + 200 * k1 * k2 * k3 ^ 2 - 80 * k1 * k2 * k3 * k4 +
  40 * k1 * k2 * k4 ^ 2 + 80 * k1 * k3 ^ 3 - 40 * k1 * k3 ^ 2 * k4 +
  16 * k2 ^ 4 + 200 * k2 ^ 3 * k3 + 40 * k2 ^ 2 * k3 ^ 2 -
  80 * k2 ^ 2 * k3 * k4 - 40 * k2 * k3 ^ 3 - 48 * k2 * k3 ^ 2 * k4 +
  17 * k3 ^ 4 + 10 * k3 ^ 2 * k4 ^ 2 + k4 ^ 4

def rkummerDelta45 (k : Fin 4 → ℤ) : Fin 4 → ℤ :=
  ![rkummerDelta1_45 k, rkummerDelta2_45 k, rkummerDelta3_45 k, rkummerDelta4_45 k]

def rkummerGcd45 (k : Fin 4 → ℤ) : ℕ :=
  Nat.gcd (Nat.gcd (k 0).natAbs (k 1).natAbs) (Nat.gcd (k 2).natAbs (k 3).natAbs)

def IsPrimTuple45 (k : Fin 4 → ℤ) : Prop :=
  rkummerGcd45 k = 1

def rkummerInfNorm45 (k : Fin 4 → ℤ) : ℕ :=
  max (max (k 0).natAbs (k 1).natAbs) (max (k 2).natAbs (k 3).natAbs)

def rkummerPrimDouble45 (k : Fin 4 → ℤ) : Fin 4 → ℤ :=
  let d := rkummerDelta45 k
  let g := rkummerGcd45 d
  if g = 0 then 0 else fun i => d i / (g : ℤ)

noncomputable def rkummerTupleHeight45 (k : Fin 4 → ℤ) : ℝ :=
  Real.log (rkummerInfNorm45 k : ℝ)

def rkummerBasisTuple45 : Fin 4 → Fin 4 → ℤ :=
  ![![0, 1, -2, 4], ![0, 1, -1, 1], ![0, 1, 0, 0], ![0, 1, 1, 1]]

def rkummerPairTuple45 (i j : Fin 4) : Fin 4 → ℤ :=
  match i.val, j.val with
  | 0, 1 | 1, 0 => ![1, -3, 2, 6]
  | 0, 2 | 2, 0 => ![1, -2, 0, -2]
  | 0, 3 | 3, 0 => ![1, -1, -2, -2]
  | 1, 2 | 2, 1 => ![1, -1, 0, -4]
  | 1, 3 | 3, 1 => ![1, 0, -1, 0]
  | 2, 3 | 3, 2 => ![1, 1, 0, 4]
  | _, _ => 0

noncomputable def tateHeight {A : Type*} [AddCommGroup A] (h : A → ℝ) (x : A) : ℝ :=
  Filter.limUnder Filter.atTop (fun n : ℕ => h ((2 ^ n : ℕ) • x) / (4 : ℝ) ^ n)

noncomputable def tateHeightMatrix {A : Type*} [AddCommGroup A]
    (h : A → ℝ) (P : Fin 4 → A) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j =>
    (tateHeight h (P i + P j) - tateHeight h (P i) - tateHeight h (P j)) / 2

end SingmastersConjecture
