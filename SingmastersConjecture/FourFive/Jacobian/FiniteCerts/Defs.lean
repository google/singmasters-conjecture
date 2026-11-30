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
public import SingmastersConjecture.FourFive.KummerFastDefs
public import SingmastersConjecture.FourFive.Jacobian.Defs
public import SingmastersConjecture.FourFive.Jacobian.Kummer.Defs

@[expose] public section

namespace SingmastersConjecture

def box8Sols45 : Finset (Fin 4 → ℤ) :=
  {![0, 1, 0, 0], ![0, 1, 1, 1], ![0, 1, -1, 1], ![0, 1, 2, 4], ![0, 1, -2, 4],
   ![0, 4, 2, 1], ![0, 4, -2, 1],
   ![1, 1, -2, 2], ![1, 1, 0, 4], ![1, -1, -2, -2], ![1, -1, 0, -4],
   ![1, 3, 0, 8], ![1, 0, -4, 0], ![1, 0, -1, 5], ![1, 2, 0, 2],
   ![1, 0, -1, 0], ![1, 2, -3, 1], ![1, -2, 0, -2], ![1, 2, 0, 7],
   ![1, -3, 2, 6], ![1, 3, 2, -6], ![1, -2, 0, 3],
   ![4, -7, 5, -7],
   ![5, 1, -8, 4], ![5, 0, 0, 4], ![5, -1, -3, -4]}

def allNat45 : ℕ → (ℕ → Bool) → Bool
  | 0, _ => true
  | n + 1, p => p n && allNat45 n p

def zpAdd45 (a b : ℕ × ℕ) : ℕ × ℕ := (a.1 + b.1, a.2 + b.2)
def zpSub45 (a b : ℕ × ℕ) : ℕ × ℕ := (a.1 + b.2, a.2 + b.1)
def zpNeg45 (a : ℕ × ℕ) : ℕ × ℕ := (a.2, a.1)
def zpMul45 (a b : ℕ × ℕ) : ℕ × ℕ := (a.1 * b.1 + a.2 * b.2, a.1 * b.2 + a.2 * b.1)
def zpScale45 (c : ℕ) (a : ℕ × ℕ) : ℕ × ℕ := (c * a.1, c * a.2)
def zpNorm45 (a : ℕ × ℕ) : ℕ × ℕ := if a.1 ≤ a.2 then (0, a.2 - a.1) else (a.1 - a.2, 0)
def zpEq45 (a b : ℕ × ℕ) : Bool := a.1 + b.2 == a.2 + b.1
def zpLe45 (a b : ℕ × ℕ) : Bool := a.1 + b.2 ≤ a.2 + b.1
def zpAbs45 (a : ℕ × ℕ) : ℕ := if a.1 ≤ a.2 then a.2 - a.1 else a.1 - a.2

def zpA45 (k1 k2 k3 : ℕ × ℕ) : ℕ × ℕ :=
  zpNorm45 (zpSub45 (zpMul45 k2 k2) (zpScale45 4 (zpMul45 k1 k3)))

def zpB045 (k1 k2 k3 : ℕ × ℕ) : ℕ × ℕ :=
  let k1_2 := zpMul45 k1 k1
  let k1_3 := zpMul45 k1_2 k1
  let t1 := zpScale45 10 k1_3
  let t2 := zpScale45 4 (zpMul45 k1_2 k2)
  let t3 := zpScale45 5 (zpMul45 k1 (zpMul45 k2 k3))
  let t4 := zpMul45 k2 (zpMul45 k3 k3)
  zpNorm45 (zpSub45 (zpAdd45 t1 (zpAdd45 t2 t4)) t3)

def zpC45 (k1 k2 k3 : ℕ × ℕ) : ℕ × ℕ :=
  let k1_2 := zpMul45 k1 k1
  let k1_3 := zpMul45 k1_2 k1
  let k1_4 := zpMul45 k1_2 k1_2
  let k2_2 := zpMul45 k2 k2
  let k2_3 := zpMul45 k2_2 k2
  let k3_2 := zpMul45 k3 k3
  let k3_3 := zpMul45 k3_2 k3
  let k3_4 := zpMul45 k3_2 k3_2
  let pos := zpAdd45 (zpScale45 16 k1_4)
              (zpAdd45 (zpScale45 100 (zpMul45 k1_3 k2))
              (zpAdd45 (zpScale45 40 (zpMul45 k1_3 k3))
              (zpAdd45 (zpScale45 20 (zpMul45 k1_2 (zpMul45 k2 k3)))
              (zpAdd45 (zpScale45 33 (zpMul45 k1_2 k3_2))
              (zpAdd45 (zpScale45 10 (zpMul45 k1 k3_3)) k3_4)))))
  let neg := zpAdd45 (zpScale45 20 (zpMul45 k1 k2_3))
              (zpScale45 16 (zpMul45 k1 (zpMul45 k2_2 k3)))
  zpNorm45 (zpSub45 pos neg)

def isQrOkNat45 (v : ℕ) : Bool :=
  (let r16 := v % 16; r16 == 0 || r16 == 1 || r16 == 4 || r16 == 9) &&
  (let r9 := v % 9; r9 == 0 || r9 == 1 || r9 == 4 || r9 == 7) &&
  (let r5 := v % 5; r5 == 0 || r5 == 1 || r5 == 4) &&
  (let r7 := v % 7; r7 == 0 || r7 == 1 || r7 == 2 || r7 == 4)

def isK1OneSolNat45 (i2 i3 i4 : ℕ) : Bool :=
  (i2 == 9 && i3 == 6 && i4 == 10) ||
  (i2 == 9 && i3 == 8 && i4 == 12) ||
  (i2 == 7 && i3 == 6 && i4 == 6) ||
  (i2 == 7 && i3 == 8 && i4 == 4) ||
  (i2 == 11 && i3 == 8 && i4 == 16) ||
  (i2 == 8 && i3 == 4 && i4 == 8) ||
  (i2 == 8 && i3 == 7 && i4 == 13) ||
  (i2 == 10 && i3 == 8 && i4 == 10) ||
  (i2 == 8 && i3 == 7 && i4 == 8) ||
  (i2 == 10 && i3 == 5 && i4 == 9) ||
  (i2 == 6 && i3 == 8 && i4 == 6) ||
  (i2 == 10 && i3 == 8 && i4 == 15) ||
  (i2 == 5 && i3 == 10 && i4 == 14) ||
  (i2 == 11 && i3 == 10 && i4 == 2) ||
  (i2 == 6 && i3 == 8 && i4 == 11)

def isK1FourSolNat45 (i2 i3 i4 : ℕ) : Bool :=
  (i2 % 2 == 0 && i3 % 2 == 0 && i4 % 2 == 0) ||
  (i2 == 1 && i3 == 13 && i4 == 1)

def isK1FiveSolNat45 (i2 i3 i4 : ℕ) : Bool :=
  (i2 % 5 == 3 && i3 % 5 == 3 && i4 % 5 == 3) ||
  (i2 == 9 && i3 == 0 && i4 == 12) ||
  (i2 == 8 && i3 == 8 && i4 == 12) ||
  (i2 == 7 && i3 == 5 && i4 == 4)

def checkPairSliceNat45 (k1Nat : ℕ) (parity4 : Bool) (solOk : ℕ → ℕ → ℕ → Bool)
    (i2 i3 : ℕ) : Bool :=
  if parity4 && (i2 % 2 == 0) && (i3 % 2 != 0) then true
  else
    let k1 := (k1Nat, 0)
    let k2 := (i2, 8)
    let k3 := (i3, 8)
    let a := zpA45 k1 k2 k3
    let b0 := zpB045 k1 k2 k3
    let c := zpC45 k1 k2 k3
    if a.1 == a.2 then
      if zpAbs45 b0 * 16 < zpAbs45 c then true
      else allNat45 17 fun i4 =>
        let k4 := (i4, 8)
        !zpEq45 (zpMul45 (zpScale45 2 b0) k4) c || solOk i2 i3 i4
    else
      let ap := if a.2 < a.1 then a else zpNeg45 a
      let bp := if a.2 < a.1 then zpNeg45 (zpScale45 2 b0) else zpScale45 2 b0
      let cp := if a.2 < a.1 then c else zpNeg45 c
      let qm8 := zpAdd45 (zpScale45 64 ap) (zpSub45 cp (zpScale45 8 bp))
      let qp8 := zpAdd45 (zpScale45 64 ap) (zpAdd45 (zpScale45 8 bp) cp)
      if (qm8.1 < qm8.2 && qp8.1 < qp8.2) ||
         (zpLe45 (zpScale45 16 ap) bp && qm8.2 < qm8.1) ||
         (zpLe45 bp (zpNeg45 (zpScale45 16 ap)) && qp8.2 < qp8.1) then true
      else
        let d0 := zpNorm45 (zpSub45 (zpMul45 b0 b0) (zpMul45 a c))
        if d0.1 < d0.2 then true
        else
          let v := (d0.1 - d0.2) / 4
          let ok := isQrOkNat45 v && (if v % 4 == 0 then isQrOkNat45 (v / 4) else true) &&
            (if v % 5 == 0 then v % 25 == 0 && isQrOkNat45 (v / 25) else true)
          if !ok then true
          else allNat45 17 fun i4 =>
            let k4 := (i4, 8)
            !zpEq45 (zpMul45 (zpSub45 (zpMul45 a k4) (zpScale45 2 b0)) k4) (zpNeg45 c) ||
              solOk i2 i3 i4

def checkK1TwoNat45 : Bool :=
  allNat45 5 fun ib =>
    allNat45 9 fun ic =>
      if ib % 2 != ic % 2 then true
      else
        let k1 := (2, 0)
        let k2 := zpScale45 4 (ib, 2)
        let k3 := zpScale45 2 (ic, 4)
        let a := zpA45 k1 k2 k3
        let b0 := zpB045 k1 k2 k3
        let c := zpC45 k1 k2 k3
        allNat45 8 fun i4 =>
          let k4 := (2 * i4, 7)
          !zpEq45 (zpMul45 (zpSub45 (zpMul45 a k4) (zpScale45 2 b0)) k4) (zpNeg45 c)

def rA45 (k1 k2 k3 : ℤ) : ℤ := k2 ^ 2 - 4 * k1 * k3
def rB045 (k1 k2 k3 : ℤ) : ℤ :=
  10 * k1 ^ 3 + 4 * k1 ^ 2 * k2 - 5 * k1 * k2 * k3 + k2 * k3 ^ 2
def rC45 (k1 k2 k3 : ℤ) : ℤ :=
  16 * k1 ^ 4 + 100 * k1 ^ 3 * k2 + 40 * k1 ^ 3 * k3 + 20 * k1 ^ 2 * k2 * k3 +
  33 * k1 ^ 2 * k3 ^ 2 - 20 * k1 * k2 ^ 3 - 16 * k1 * k2 ^ 2 * k3 +
  10 * k1 * k3 ^ 3 + k3 ^ 4
def rR45 (k1 k2 k3 : ℤ) : ℤ :=
  25 * k1 ^ 5 + 20 * k1 ^ 4 * k2 + 16 * k1 ^ 4 * k3 + 75 * k1 ^ 3 * k2 * k3 +
  40 * k1 ^ 3 * k3 ^ 2 - 25 * k1 ^ 2 * k2 ^ 3 - 20 * k1 ^ 2 * k2 ^ 2 * k3 +
  25 * k1 ^ 2 * k2 * k3 ^ 2 + 33 * k1 ^ 2 * k3 ^ 3 - 25 * k1 * k2 ^ 3 * k3 -
  16 * k1 * k2 ^ 2 * k3 ^ 2 + 10 * k1 * k3 ^ 4 + 5 * k2 ^ 5 + 4 * k2 ^ 4 * k3 -
  5 * k2 ^ 2 * k3 ^ 3 + k3 ^ 5

end SingmastersConjecture
