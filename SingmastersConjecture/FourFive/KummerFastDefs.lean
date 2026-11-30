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

public import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Shared Fast Computable Kummer Duplication Helpers

Computable `ℤ`/`ℕ` helpers for four-step Kummer duplication certificates, shared between
Pillar 4 (`j45_kummer_basis_pair_double4_bit_bounds`) and Pillar 5
(`kummer_height_matrix_lower_bound`).
-/

@[expose] public section

namespace SingmastersConjecture

/-- Convert a 4-tuple of integers to a `Fin 4 → ℤ` vector. -/
def kummerToVec4_45 (t : ℤ × ℤ × ℤ × ℤ) : Fin 4 → ℤ :=
  ![t.1, t.2.1, t.2.2.1, t.2.2.2]

/-- Fast integer Kummer duplication quartics `δ(k₁, k₂, k₃, k₄)`. -/
def kummerDeltaFast45 (t : ℤ × ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ × ℤ :=
  let k1 := t.1; let k2 := t.2.1; let k3 := t.2.2.1; let k4 := t.2.2.2
  let k1_2 := k1 * k1; let k1_3 := k1_2 * k1
  let k2_2 := k2 * k2; let k2_3 := k2_2 * k2
  let k3_2 := k3 * k3
  let k4_2 := k4 * k4; let k4_3 := k4_2 * k4; let k4_4 := k4_2 * k4_2
  let d1 :=
    k1_3 * (500 * k1 + 128 * k2 + 400 * k3 - 80 * k4) +
    k1_2 * (k2 * (200 * k2 + 80 * k3 - 160 * k4) + k3 * (80 * k3 - 32 * k4)) +
    k1 * (k2_2 * (-80 * k3 - 16 * k4) + k3_2 * (-32 * k2 + 20 * k4) + 4 * k4_3) +
    k2_3 * (20 * k2 + 16 * k3) +
    k3 * (k3_2 * (-20 * k2 + 8 * k4) - 4 * k2 * k4_2)
  let d2 :=
    k1_3 * (720 * k1 + 2320 * k2 + 656 * k3 - 600 * k4) +
    k1_2 * (k2 * (64 * k2 + 1000 * k3 - 240 * k4) + k3 * (480 * k3 - 80 * k4) + 16 * k4_2) +
    k1 * (k2_2 * (-400 * k2 - 240 * k3 + 40 * k4) +
      k3 * (k2 * (160 * k3 + 64 * k4) + 164 * k3_2 - 60 * k4_2)) +
    k2_2 * (k2 * (40 * k3 + 16 * k4) + 16 * k3_2) +
    k3_2 * (-60 * k2 * k4 + 20 * k3_2 + 4 * k4_2) +
    4 * k2 * k4_3
  let d3 :=
    k1_3 * (-800 * k1 - 1120 * k2 - 1320 * k3 + 128 * k4) +
    k1_2 * (k2 * (-160 * k2 - 128 * k3 + 600 * k4) + k3 * (-600 * k3 + 80 * k4) - 60 * k4_2) +
    k1 * (k2_2 * (64 * k2 + 600 * k3) + k2 * (80 * k3_2 - 120 * k3 * k4 - 16 * k4_2) +
      k3_2 * (-80 * k3 - 32 * k4)) +
    k2_2 * (-40 * k2 * k4 + k3 * (60 * k3 - 16 * k4)) +
    k3 * (k3_2 * (32 * k2 - 20 * k4) + 4 * k4_3)
  let d4 :=
    k1_3 * (2272 * k1 + 1600 * k2 + 1120 * k3 - 1000 * k4) +
    k1_2 * (k2 * (560 * k2 + 1320 * k3 - 192 * k4) + k3 * (192 * k3 - 400 * k4) + 40 * k4_2) +
    k1 * (k2 * (-200 * k2 * k4 + 200 * k3_2 - 80 * k3 * k4 + 40 * k4_2) +
      k3_2 * (80 * k3 - 40 * k4)) +
    k2_2 * (16 * k2_2 + 200 * k2 * k3 + 40 * k3_2 - 80 * k3 * k4) +
    k3_2 * (-40 * k2 * k3 - 48 * k2 * k4 + 17 * k3_2 + 10 * k4_2) +
    k4_4
  (d1, d2, d3, d4)

/-- Computable natural-number maximum. -/
def kummerNatMax45 (a b : ℕ) : ℕ :=
  if Nat.ble a b then b else a

/-- Infinity norm of an integer 4-tuple. -/
def kummerNormTup4_45 (t : ℤ × ℤ × ℤ × ℤ) : ℕ :=
  kummerNatMax45 (kummerNatMax45 t.1.natAbs t.2.1.natAbs)
    (kummerNatMax45 t.2.2.1.natAbs t.2.2.2.natAbs)

/-- Fast chunked power `2^b` in `ℕ`. -/
def kummerPow2Fast45 (b : ℕ) : ℕ :=
  (2 ^ 200) ^ (b / 200) * 2 ^ (b % 200)

/-- Boolean checker for one primitive Kummer duplication step with Bezout witness. -/
def kummerCheckDoubleStep45 (t t' : ℤ × ℤ × ℤ × ℤ) (g : ℕ)
    (p q : ℕ × ℕ × ℕ × ℕ) : Bool :=
  let (d1, d2, d3, d4) := kummerDeltaFast45 t
  let (t1, t2, t3, t4) := t'
  let a0 := t1.natAbs
  let a1 := t2.natAbs
  let a2 := t3.natAbs
  let a3 := t4.natAbs
  let G : ℤ := (g : ℤ)
  Nat.ble 1 g &&
  (d1 == G * t1) && (d2 == G * t2) && (d3 == G * t3) && (d4 == G * t4) &&
  Nat.beq (p.1 * a0 + p.2.1 * a1 + p.2.2.1 * a2 + p.2.2.2 * a3)
          (q.1 * a0 + q.2.1 * a1 + q.2.2.1 * a2 + q.2.2.2 * a3 + 1)

/-- Boolean checker for a 4-step primitive Kummer duplication chain and final bit-length bound. -/
def kummerCheckDouble4Bound45
    (t0 t1 t2 t3 t4 : ℤ × ℤ × ℤ × ℤ) (g1 g2 g3 g4 : ℕ)
    (p1 p2 p3 p4 q1 q2 q3 q4 : ℕ × ℕ × ℕ × ℕ) (b : ℕ) : Bool :=
  let N := kummerNormTup4_45 t4
  kummerCheckDoubleStep45 t0 t1 g1 p1 q1 &&
  kummerCheckDoubleStep45 t1 t2 g2 p2 q2 &&
  kummerCheckDoubleStep45 t2 t3 g3 p3 q3 &&
  kummerCheckDoubleStep45 t3 t4 g4 p4 q4 &&
  Nat.ble (kummerPow2Fast45 b) N &&
  Nat.ble N (kummerPow2Fast45 (b + 1))

end SingmastersConjecture
