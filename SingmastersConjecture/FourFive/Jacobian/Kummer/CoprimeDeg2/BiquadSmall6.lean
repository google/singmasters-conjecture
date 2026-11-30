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
public import SingmastersConjecture.FourFive.Jacobian.Kummer.CoprimeDeg2.Defs

@[expose] public section

namespace SingmastersConjecture

abbrev p1Sm6_NN := ℕ × ℕ

def p1Sm6_nnAdd (a b : p1Sm6_NN) : p1Sm6_NN := (a.1 + b.1, a.2 + b.2)

def p1Sm6_nnNeg (a : p1Sm6_NN) : p1Sm6_NN := (a.2, a.1)

def p1Sm6_nnSub (a b : p1Sm6_NN) : p1Sm6_NN := (a.1 + b.2, a.2 + b.1)

def p1Sm6_nnMul (a b : p1Sm6_NN) : p1Sm6_NN := (a.1 * b.1 + a.2 * b.2, a.1 * b.2 + a.2 * b.1)

def p1Sm6_nnScP (c : ℕ) (a : p1Sm6_NN) : p1Sm6_NN := (c * a.1, c * a.2)

def p1Sm6_nnScN (c : ℕ) (a : p1Sm6_NN) : p1Sm6_NN := (c * a.2, c * a.1)

def p1Sm6_nnPow (a : p1Sm6_NN) : ℕ → p1Sm6_NN
  | 0 => (1, 0)
  | n + 1 => p1Sm6_nnMul a (p1Sm6_nnPow a n)

def p1Sm6_nnEq (a b : p1Sm6_NN) : Bool := Nat.beq (a.1 + b.2) (a.2 + b.1)

def p1Sm6_nnInt (a : p1Sm6_NN) : ℤ := (a.1 : ℤ) - (a.2 : ℤ)

abbrev p1Sm6_SVal := Bool × ℕ

abbrev p1Sm6_D2 := ℕ × ℕ

abbrev p1Sm6_DPoly (α : Type) := List (p1Sm6_D2 × α)

abbrev p1Sm6_Q1 := p1Sm6_DPoly p1Sm6_SVal

abbrev p1Sm6_Q2 := p1Sm6_DPoly p1Sm6_Q1

abbrev p1Sm6_Q3 := p1Sm6_DPoly p1Sm6_Q2

def p1Sm6_evalQ1_nn (t1 t2 : ℕ) : p1Sm6_Q1 → p1Sm6_NN
  | [] => (0, 0)
  | (d, (false, n)) :: ps => p1Sm6_nnAdd (n * (t1 ^ d.1 * t2 ^ d.2), 0) (p1Sm6_evalQ1_nn t1 t2 ps)
  | (d, (true, n)) :: ps => p1Sm6_nnAdd (0, n * (t1 ^ d.1 * t2 ^ d.2)) (p1Sm6_evalQ1_nn t1 t2 ps)

def p1Sm6_evalQ2_nn (s1 s2 t1 t2 : ℕ) : p1Sm6_Q2 → p1Sm6_NN
  | [] => (0, 0)
  | (d, c) :: ps =>
    p1Sm6_nnAdd (p1Sm6_nnScP (s1 ^ d.1 *
      s2 ^ d.2) (p1Sm6_evalQ1_nn t1 t2 c)) (p1Sm6_evalQ2_nn s1 s2 t1 t2 ps)

def p1Sm6_evalQ3_nn (x4 y4 s1 s2 t1 t2 : ℕ) : p1Sm6_Q3 → p1Sm6_NN
  | [] => (0, 0)
  | (d, c) :: ps =>
    p1Sm6_nnAdd (p1Sm6_nnScP (x4 ^ d.1 *
      y4 ^ d.2) (p1Sm6_evalQ2_nn s1 s2 t1 t2 c)) (p1Sm6_evalQ3_nn x4 y4 s1 s2 t1 t2 ps)

def p1Sm6_q1Norm1 : p1Sm6_Q1 → ℕ
  | [] => 0
  | (_, c) :: ps => c.2 + p1Sm6_q1Norm1 ps

def p1Sm6_q2Norm1 : p1Sm6_Q2 → ℕ
  | [] => 0
  | (_, c) :: ps => p1Sm6_q1Norm1 c + p1Sm6_q2Norm1 ps

def p1Sm6_q3Norm1 : p1Sm6_Q3 → ℕ
  | [] => 0
  | (_, c) :: ps => p1Sm6_q2Norm1 c + p1Sm6_q3Norm1 ps

noncomputable def p1Sm6_q1Mv : p1Sm6_Q1 → MvPolynomial (Fin 6) ℤ
  | [] => 0
  | (d, (false, n)) :: ps =>
    MvPolynomial.C (n : ℤ) * MvPolynomial.X 4 ^ d.1 * MvPolynomial.X 5 ^ d.2 + p1Sm6_q1Mv ps
  | (d, (true, n)) :: ps =>
    -(MvPolynomial.C (n : ℤ) * MvPolynomial.X 4 ^ d.1 * MvPolynomial.X 5 ^ d.2) + p1Sm6_q1Mv ps

noncomputable def p1Sm6_q2Mv : p1Sm6_Q2 → MvPolynomial (Fin 6) ℤ
  | [] => 0
  | (d, c) :: ps => MvPolynomial.X 2 ^ d.1 * MvPolynomial.X 3 ^ d.2 * p1Sm6_q1Mv c + p1Sm6_q2Mv ps

noncomputable def p1Sm6_q3Mv : p1Sm6_Q3 → MvPolynomial (Fin 6) ℤ
  | [] => 0
  | (d, c) :: ps => MvPolynomial.X 0 ^ d.1 * MvPolynomial.X 1 ^ d.2 * p1Sm6_q2Mv c + p1Sm6_q3Mv ps

def p1Sm6_ptOf (x4 y4 s1 s2 t1 t2 : ℕ) : Fin 6 → ℤ :=
  ![(x4 : ℤ), (y4 : ℤ), (s1 : ℤ), (s2 : ℤ), (t1 : ℤ), (t2 : ℤ)]

noncomputable def p1Sm6_mvNorm1 (p : MvPolynomial (Fin 6) ℤ) : ℕ :=
  ∑ m ∈ p.support, (p.coeff m).natAbs

def p1Sm6_mvDegBound (d : Fin 6 → ℕ) (p : MvPolynomial (Fin 6) ℤ) : Prop :=
  ∀ m ∈ p.support, ∀ i : Fin 6, m i ≤ d i

abbrev p1Sm6_Deg6 := ℕ × ℕ × ℕ × ℕ × ℕ × ℕ

def p1Sm6_d6Fn (d : p1Sm6_Deg6) : Fin 6 → ℕ := ![d.1, d.2.1, d.2.2.1, d.2.2.2.1, d.2.2.2.2.1,
  d.2.2.2.2.2]

def p1Sm6_d6Max (a b : p1Sm6_Deg6) : p1Sm6_Deg6 :=
  (max a.1 b.1, max a.2.1 b.2.1, max a.2.2.1 b.2.2.1,
   max a.2.2.2.1 b.2.2.2.1, max a.2.2.2.2.1 b.2.2.2.2.1, max a.2.2.2.2.2 b.2.2.2.2.2)

def p1Sm6_d6Add (a b : p1Sm6_Deg6) : p1Sm6_Deg6 :=
  (a.1 + b.1, a.2.1 + b.2.1, a.2.2.1 + b.2.2.1,
   a.2.2.2.1 + b.2.2.2.1, a.2.2.2.2.1 + b.2.2.2.2.1, a.2.2.2.2.2 + b.2.2.2.2.2)

def p1Sm6_d6Scale (n : ℕ) (a : p1Sm6_Deg6) : p1Sm6_Deg6 :=
  (n * a.1, n * a.2.1, n * a.2.2.1, n * a.2.2.2.1, n * a.2.2.2.2.1, n * a.2.2.2.2.2)

def p1Sm6_d6Le (a b : p1Sm6_Deg6) : Bool :=
  Nat.ble a.1 b.1 && Nat.ble a.2.1 b.2.1 && Nat.ble a.2.2.1 b.2.2.1 &&
  Nat.ble a.2.2.2.1 b.2.2.2.1 && Nat.ble a.2.2.2.2.1 b.2.2.2.2.1 && Nat.ble a.2.2.2.2.2 b.2.2.2.2.2

def p1Sm6_q1Deg (x4 y4 s1 s2 : ℕ) : p1Sm6_Q1 → p1Sm6_Deg6
  | [] => (0, 0, 0, 0, 0, 0)
  | (d, _) :: ps => p1Sm6_d6Max (x4, y4, s1, s2, d.1, d.2) (p1Sm6_q1Deg x4 y4 s1 s2 ps)

def p1Sm6_q2Deg (x4 y4 : ℕ) : p1Sm6_Q2 → p1Sm6_Deg6
  | [] => (0, 0, 0, 0, 0, 0)
  | (d, c) :: ps => p1Sm6_d6Max (p1Sm6_q1Deg x4 y4 d.1 d.2 c) (p1Sm6_q2Deg x4 y4 ps)

def p1Sm6_q3Deg : p1Sm6_Q3 → p1Sm6_Deg6
  | [] => (0, 0, 0, 0, 0, 0)
  | (d, c) :: ps => p1Sm6_d6Max (p1Sm6_q2Deg d.1 d.2 c) (p1Sm6_q3Deg ps)

def p1Sm6_kronW (M : Fin 6 → ℕ) : Fin 6 → ℕ
  | 5 => 1
  | 4 => M 5
  | 3 => M 4 * M 5
  | 2 => M 3 * (M 4 * M 5)
  | 1 => M 2 * (M 3 * (M 4 * M 5))
  | 0 => M 1 * (M 2 * (M 3 * (M 4 * M 5)))

def p1Sm6_kronIdx (M : Fin 6 → ℕ) (m : Fin 6 →₀ ℕ) : ℕ := ∑ i : Fin 6, m i * p1Sm6_kronW M i

def p1Sm6_kronPt (B : ℕ) (d : p1Sm6_Deg6) : Fin 6 → ℤ :=
  let M : Fin 6 → ℕ := ![d.1 + 1, d.2.1 + 1, d.2.2.1 + 1, d.2.2.2.1 + 1, d.2.2.2.2.1 + 1,
      d.2.2.2.2.2 + 1]
  fun i => (B ^ p1Sm6_kronW M i : ℤ)

def p1Sm6_kronT2 (B : ℕ) (_d : p1Sm6_Deg6) : ℕ := B

def p1Sm6_kronT1 (B : ℕ) (d : p1Sm6_Deg6) : ℕ := (p1Sm6_kronT2 B d) ^ (d.2.2.2.2.2 + 1)

def p1Sm6_kronS2 (B : ℕ) (d : p1Sm6_Deg6) : ℕ := (p1Sm6_kronT1 B d) ^ (d.2.2.2.2.1 + 1)

def p1Sm6_kronS1 (B : ℕ) (d : p1Sm6_Deg6) : ℕ := (p1Sm6_kronS2 B d) ^ (d.2.2.2.1 + 1)

def p1Sm6_kronY4 (B : ℕ) (d : p1Sm6_Deg6) : ℕ := (p1Sm6_kronS1 B d) ^ (d.2.2.1 + 1)

def p1Sm6_kronX4 (B : ℕ) (d : p1Sm6_Deg6) : ℕ := (p1Sm6_kronY4 B d) ^ (d.2.1 + 1)

abbrev p1Sm6_PC : Type := p1Sm6_NN × p1Sm6_Deg6 × ℕ

def p1Sm6_pcEqB (D : p1Sm6_Deg6) (B : ℕ) (a b : p1Sm6_PC) : Bool :=
  p1Sm6_d6Le a.2.1 D && p1Sm6_d6Le b.2.1 D && Nat.blt (a.2.2 + b.2.2) B && p1Sm6_nnEq a.1 b.1

def p1Sm6_PCInv (x4 y4 s1 s2 t1 t2 : ℕ) (pc : p1Sm6_PC) (mv : MvPolynomial (Fin 6) ℤ) : Prop :=
  p1Sm6_nnInt pc.1 = MvPolynomial.eval (p1Sm6_ptOf x4 y4 s1 s2 t1 t2) mv ∧
  p1Sm6_mvDegBound (p1Sm6_d6Fn pc.2.1) mv ∧
  p1Sm6_mvNorm1 mv ≤ pc.2.2

def p1Sm6_POps (α : Type) : Type := ((ℕ → α) × (ℕ → α) × α × α) × (α × α × α × α) × ((p1Sm6_Q3 →
  α) × (α → α) × (α → α → α) × (α → α → α)) × ((α → α → α) × (ℕ → α → α) × (ℕ → α → α) × (α → ℕ →
  α))
def p1Sm6_POps.cstP {α : Type} (O : p1Sm6_POps α) : ℕ → α := O.1.1
def p1Sm6_POps.cstN {α : Type} (O : p1Sm6_POps α) : ℕ → α := O.1.2.1
def p1Sm6_POps.v0 {α : Type} (O : p1Sm6_POps α) : α := O.1.2.2.1
def p1Sm6_POps.v1 {α : Type} (O : p1Sm6_POps α) : α := O.1.2.2.2
def p1Sm6_POps.v2 {α : Type} (O : p1Sm6_POps α) : α := O.2.1.1
def p1Sm6_POps.v3 {α : Type} (O : p1Sm6_POps α) : α := O.2.1.2.1
def p1Sm6_POps.v4 {α : Type} (O : p1Sm6_POps α) : α := O.2.1.2.2.1
def p1Sm6_POps.v5 {α : Type} (O : p1Sm6_POps α) : α := O.2.1.2.2.2
def p1Sm6_POps.lit {α : Type} (O : p1Sm6_POps α) : p1Sm6_Q3 → α := O.2.2.1.1
def p1Sm6_POps.neg {α : Type} (O : p1Sm6_POps α) : α → α := O.2.2.1.2.1
def p1Sm6_POps.add {α : Type} (O : p1Sm6_POps α) : α → α → α := O.2.2.1.2.2.1
def p1Sm6_POps.sub {α : Type} (O : p1Sm6_POps α) : α → α → α := O.2.2.1.2.2.2
def p1Sm6_POps.mul {α : Type} (O : p1Sm6_POps α) : α → α → α := O.2.2.2.1
def p1Sm6_POps.scP {α : Type} (O : p1Sm6_POps α) : ℕ → α → α := O.2.2.2.2.1
def p1Sm6_POps.scN {α : Type} (O : p1Sm6_POps α) : ℕ → α → α := O.2.2.2.2.2.1
def p1Sm6_POps.pow {α : Type} (O : p1Sm6_POps α) : α → ℕ → α := O.2.2.2.2.2.2

def p1Sm6_POpsRel {α β : Type} (R : α → β → Prop) (A : p1Sm6_POps α) (B : p1Sm6_POps β) : Prop :=
  ((∀ n, R (A.cstP n) (B.cstP n)) ∧ (∀ n,
    R (A.cstN n) (B.cstN n)) ∧ (R A.v0 B.v0) ∧ (R A.v1 B.v1)) ∧ ((R A.v2 B.v2) ∧ (R A.v3 B.v3) ∧ (R
    A.v4 B.v4) ∧ (R A.v5 B.v5)) ∧ ((∀ q, R (A.lit q) (B.lit q)) ∧ (∀ {a b}, R a b →
    R (A.neg a) (B.neg b)) ∧ (∀ {a₁ a₂ b₁ b₂}, R a₁ b₁ → R a₂ b₂ →
    R (A.add a₁ a₂) (B.add b₁ b₂)) ∧ (∀ {a₁ a₂ b₁ b₂}, R a₁ b₁ → R a₂ b₂ →
    R (A.sub a₁ a₂) (B.sub b₁ b₂))) ∧ ((∀ {a₁ a₂ b₁ b₂}, R a₁ b₁ → R a₂ b₂ →
    R (A.mul a₁ a₂) (B.mul b₁ b₂)) ∧ (∀ c {a b}, R a b → R (A.scP c a) (B.scP c b)) ∧ (∀ c {a b},
    R a b → R (A.scN c a) (B.scN c b)) ∧ (∀ {a b} n, R a b → R (A.pow a n) (B.pow b n)))

def p1Sm6_pcOps (x4 y4 s1 s2 t1 t2 : ℕ) : p1Sm6_POps p1Sm6_PC :=
  (((fun n => ⟨(n, 0), (0, 0, 0, 0, 0, 0), n⟩), (fun n => ⟨(0, n), (0, 0, 0, 0, 0, 0), n⟩), (⟨(x4,
    0), (1, 0, 0, 0, 0, 0), 1⟩), (⟨(y4, 0), (0, 1, 0, 0, 0, 0), 1⟩)),
   ((⟨(s1, 0), (0, 0, 1, 0, 0, 0), 1⟩), (⟨(s2, 0), (0, 0, 0, 1, 0, 0), 1⟩), (⟨(t1, 0), (0, 0, 0, 0,
     1, 0), 1⟩), (⟨(t2, 0), (0, 0, 0, 0, 0, 1), 1⟩)),
   ((fun q => ⟨p1Sm6_evalQ3_nn x4 y4 s1 s2 t1 t2 q, p1Sm6_q3Deg q, p1Sm6_q3Norm1 q⟩),
     (fun a => ⟨p1Sm6_nnNeg a.1, a.2.1, a.2.2⟩), (fun a b => ⟨p1Sm6_nnAdd a.1 b.1,
     p1Sm6_d6Max a.2.1 b.2.1, a.2.2 + b.2.2⟩), (fun a b => ⟨p1Sm6_nnSub a.1 b.1,
     p1Sm6_d6Max a.2.1 b.2.1, a.2.2 + b.2.2⟩)),
   ((fun a b => ⟨p1Sm6_nnMul a.1 b.1, p1Sm6_d6Add a.2.1 b.2.1, a.2.2 * b.2.2⟩),
     (fun c a => ⟨p1Sm6_nnScP c a.1, a.2.1, c * a.2.2⟩), (fun c a => ⟨p1Sm6_nnScN c a.1, a.2.1,
     c * a.2.2⟩), (fun a n => ⟨p1Sm6_nnPow a.1 n, p1Sm6_d6Scale n a.2.1, a.2.2 ^ n⟩)))

noncomputable def p1Sm6_mvOps : p1Sm6_POps (MvPolynomial (Fin 6) ℤ) :=
  (((fun n => MvPolynomial.C (n : ℤ)), (fun n => -(MvPolynomial.C (n : ℤ))), (MvPolynomial.X 0),
    (MvPolynomial.X 1)),
   ((MvPolynomial.X 2), (MvPolynomial.X 3), (MvPolynomial.X 4), (MvPolynomial.X 5)),
   ((fun q => p1Sm6_q3Mv q), (fun a => -a), (fun a b => a + b), (fun a b => a - b)),
   ((fun a b => a * b), (fun c a => MvPolynomial.C (c : ℤ) * a),
     (fun c a => -(MvPolynomial.C (c : ℤ) * a)), (fun a n => a ^ n)))

noncomputable def p1Sm6_ratOps (x4 y4 s1 s2 t1 t2 : ℚ) : p1Sm6_POps ℚ :=
  (((fun n => (n : ℚ)), (fun n => -(n : ℚ)), (x4), (y4)),
   ((s1), (s2), (t1), (t2)),
   ((fun q => MvPolynomial.aeval ![x4, y4, s1, s2, t1, t2] (p1Sm6_q3Mv q)), (fun a => -a),
     (fun a b => a + b), (fun a b => a - b)),
   ((fun a b => a * b), (fun c a => (c : ℚ) * a), (fun c a => -((c : ℚ) * a)), (fun a n => a ^ n)))

def p1Sm6_pR_lit : p1Sm6_Q3 := [((0,0),[((0,0),[((0,2),(false, 1))]),((0,1),[((0,1),(true,
  2)),((2,0),(false, 1))]),((0,2),[((0,0),(false, 1))]),((1,0),[((1,1),(true,
  1))]),((1,1),[((1,0),(true, 1))]),((2,0),[((0,1),(false, 1))])])]

def p1Sm6_twoM1_lit : p1Sm6_Q3 := [((0, 0), [((0, 0), [((1, 1), false, 80), ((2, 0), false, 100)]),
  ((0, 1), [((1, 0), true, 80), ((1, 1), false, 100), ((1, 2), false, 10)]), ((0, 2), [((1, 0),
  true, 100), ((3, 0), false, 10)]), ((0, 3), [((1, 0), true, 10)]), ((1, 0), [((0, 1), true, 80),
  ((0, 2), true, 100), ((0, 3), true, 10), ((1, 0), true, 200)]), ((1, 1), [((0, 0), false, 80),
  ((0, 1), false, 100), ((2, 1), true, 20)]), ((1, 2), [((0, 1), false, 10), ((2, 0), false, 10)]),
  ((2, 0), [((0, 0), false, 100), ((1, 2), false, 10)]), ((2, 1), [((1, 1), true, 20)]), ((3, 0),
  [((0, 2), false, 10)])]), ((0, 1), [((0, 0), [((0, 2), false, 10)]), ((0, 1), [((0, 1), true,
  20), ((2, 0), false, 10)]), ((0, 2), [((0, 0), false, 10)]), ((1, 0), [((1, 1), true, 10)]), ((1,
  1), [((1, 0), true, 10)]), ((2, 0), [((0, 1), false, 10)])]), ((1, 0), [((0, 0), [((0, 2), false,
  10)]), ((0, 1), [((0, 1), true, 20), ((2, 0), false, 10)]), ((0, 2), [((0, 0), false, 10)]), ((1,
  0), [((1, 1), true, 10)]), ((1, 1), [((1, 0), true, 10)]), ((2, 0), [((0, 1), false, 10)])])]

def p1Sm6_twoM2_lit : p1Sm6_Q3 := [((0, 0), [((0, 0), [((0, 2), true, 80), ((0, 3), true, 50), ((1,
  1), true, 200), ((2, 1), false, 80), ((3, 0), false, 100)]), ((0, 1), [((0, 1), false, 160), ((0,
  2), false, 50), ((0, 3), true, 20), ((1, 0), false, 200), ((2, 1), false, 50)]), ((0, 2), [((0,
  0), true, 80), ((0, 1), false, 50), ((0, 2), false, 40), ((2, 0), false, 50)]), ((0, 3), [((0,
  0), true, 50), ((0, 1), true, 20), ((2, 0), false, 20)]), ((1, 0), [((0, 1), false, 200), ((1,
  1), true, 80), ((1, 2), true, 50), ((2, 0), true, 100)]), ((1, 1), [((0, 0), true, 200), ((1, 0),
  true, 80), ((1, 1), true, 100), ((1, 2), true, 20)]), ((1, 2), [((1, 0), true, 50), ((1, 1),
  true, 20)]), ((2, 0), [((0, 2), false, 50), ((0, 3), false, 20), ((1, 0), true, 100)]), ((2, 1),
  [((0, 0), false, 80), ((0, 1), false, 50)]), ((3, 0), [((0, 0), false, 100)])]), ((0, 1), [((1,
  0), [((0, 2), false, 10)]), ((1, 1), [((0, 1), true, 20), ((2, 0), false, 10)]), ((1, 2), [((0,
  0), false, 10)]), ((2, 0), [((1, 1), true, 10)]), ((2, 1), [((1, 0), true, 10)]), ((3, 0), [((0,
  1), false, 10)])]), ((1, 0), [((0, 0), [((1, 2), false, 10)]), ((0, 1), [((1, 1), true, 20), ((3,
  0), false, 10)]), ((0, 2), [((1, 0), false, 10)]), ((1, 0), [((2, 1), true, 10)]), ((1, 1), [((2,
  0), true, 10)]), ((2, 0), [((1, 1), false, 10)])])]

def p1Sm6_twoM3_lit : p1Sm6_Q3 := [((0, 0), [((0, 0), [((0, 2), false, 100), ((1, 2), true, 40),
  ((2, 1), true, 100)]), ((0, 1), [((0, 1), true, 200), ((1, 2), true, 100), ((2, 0), false, 100),
  ((3, 0), false, 40)]), ((0, 2), [((0, 0), false, 100), ((1, 0), false, 40), ((1, 1), false, 100),
  ((1, 2), true, 20)]), ((0, 3), [((1, 1), false, 20)]), ((1, 0), [((0, 2), false, 40), ((2, 1),
  false, 40), ((3, 0), false, 100)]), ((1, 1), [((0, 2), false, 100), ((0, 3), false, 20), ((2, 0),
  true, 80)]), ((1, 2), [((0, 0), true, 40), ((0, 1), true, 100), ((0, 2), true, 20)]), ((2, 0),
  [((0, 1), false, 100), ((1, 1), true, 80), ((2, 0), true, 200)]), ((2, 1), [((0, 0), true, 100),
  ((1, 0), false, 40)]), ((3, 0), [((0, 1), false, 40), ((1, 0), false, 100)])]), ((0, 1), [((0,
  1), [((0, 2), false, 10)]), ((0, 2), [((0, 1), true, 20), ((2, 0), false, 10)]), ((0, 3), [((0,
  0), false, 10)]), ((1, 1), [((1, 1), true, 10)]), ((1, 2), [((1, 0), true, 10)]), ((2, 1), [((0,
  1), false, 10)])]), ((1, 0), [((0, 0), [((0, 3), false, 10)]), ((0, 1), [((0, 2), true, 20), ((2,
  1), false, 10)]), ((0, 2), [((0, 1), false, 10)]), ((1, 0), [((1, 2), true, 10)]), ((1, 1), [((1,
  1), true, 10)]), ((2, 0), [((0, 2), false, 10)])])]

def p1Sm6_N1_1_lit : p1Sm6_Q3 := [((0, 0), [((0, 0), [((0, 2), true, 2)]), ((0, 1), [((0, 1),
  false, 4)]), ((0, 2), [((0, 0), true, 2)])])]

def p1Sm6_N1_2_lit : p1Sm6_Q3 := [((0, 0), [((0, 0), [((1, 1), true, 2)]), ((0, 1), [((1, 0),
  false, 2)]), ((1, 0), [((0, 1), false, 2)]), ((1, 1), [((0, 0), true, 2)])])]

def p1Sm6_N1_3_lit : p1Sm6_Q3 := [((0, 0), [((0, 0), [((1, 1), true, 2)]), ((0, 1), [((1, 0),
  false, 2)]), ((1, 0), [((0, 1), false, 2)]), ((1, 1), [((0, 0), true, 2)])])]

def p1Sm6_N1_4_lit : p1Sm6_Q3 := [((0, 0), [((0, 0), [((2, 0), true, 2)]), ((1, 0), [((1, 0),
  false, 4)]), ((2, 0), [((0, 0), true, 2)])])]

def p1Sm6_N2_1_lit : p1Sm6_Q3 := [((0, 0), [((0, 0), [((1, 2), true, 2)]), ((0, 2), [((1, 0),
  false, 2)]), ((1, 0), [((0, 2), false, 2)]), ((1, 2), [((0, 0), true, 2)])])]

def p1Sm6_N2_2_lit : p1Sm6_Q3 := [((0, 0), [((0, 0), [((0, 2), false, 2), ((2, 1), true, 2)]), ((0,
  1), [((0, 1), true, 4)]), ((0, 2), [((0, 0), false, 2)]), ((1, 0), [((1, 1), false, 2)]), ((1,
  1), [((1, 0), false, 2)]), ((2, 1), [((0, 0), true, 2)])])]

def p1Sm6_N2_3_lit : p1Sm6_Q3 := [((0, 0), [((0, 0), [((0, 2), false, 2), ((2, 1), true, 2)]), ((0,
  1), [((0, 1), true, 4)]), ((0, 2), [((0, 0), false, 2)]), ((1, 0), [((1, 1), false, 2)]), ((1,
  1), [((1, 0), false, 2)]), ((2, 1), [((0, 0), true, 2)])])]

def p1Sm6_N2_4_lit : p1Sm6_Q3 := [((0, 0), [((0, 0), [((1, 1), false, 4), ((3, 0), true, 2)]), ((0,
  1), [((1, 0), true, 4)]), ((1, 0), [((0, 1), true, 4), ((2, 0), false, 2)]), ((1, 1), [((0, 0),
  false, 4)]), ((2, 0), [((1, 0), false, 2)]), ((3, 0), [((0, 0), true, 2)])])]

def p1Sm6_N3_1_lit : p1Sm6_Q3 := [((0, 0), [((0, 1), [((2, 1), true, 2)]), ((1, 1), [((1, 1),
  false, 4)]), ((2, 1), [((0, 1), true, 2)])])]

def p1Sm6_N3_2_lit : p1Sm6_Q3 := [((0, 0), [((0, 1), [((1, 1), false, 2), ((3, 0), true, 2)]), ((0,
  2), [((1, 0), true, 2)]), ((1, 1), [((0, 1), true, 2), ((2, 0), false, 4)]), ((1, 2), [((0, 0),
  false, 2)]), ((2, 1), [((1, 0), true, 2)])])]

def p1Sm6_N3_3_lit : p1Sm6_Q3 := [((0, 0), [((0, 0), [((1, 2), false, 2)]), ((0, 1), [((1, 1),
  true, 2)]), ((1, 0), [((0, 2), true, 2), ((2, 1), true, 2)]), ((1, 1), [((0, 1), false, 2)]),
  ((2, 0), [((1, 1), false, 4)]), ((3, 0), [((0, 1), true, 2)])])]

def p1Sm6_N3_4_lit : p1Sm6_Q3 := [((0, 0), [((0, 0), [((0, 2), true, 2), ((2, 1), false, 2)]), ((0,
  1), [((0, 1), false, 4), ((2, 0), true, 2)]), ((0, 2), [((0, 0), true, 2)]), ((1, 0), [((3, 0),
  true, 2)]), ((2, 0), [((0, 1), true, 2), ((2, 0), false, 4)]), ((2, 1), [((0, 0), false, 2)]),
  ((3, 0), [((1, 0), true, 2)])])]

def p1Sm6_opBData {α : Type} (O : p1Sm6_POps α) (k4 k2 k3 : α) : α × α × α :=
  let sq1 := O.scP 5 (O.add k4 (O.mul k2 (O.sub (O.sub (O.pow k2 2) k3) (O.cstP 5))))
  let mid2 :=
      O.sub (O.add (O.sub (O.scP 5 (O.pow k2 4)) (O.mul (O.add (O.scP 15 k3) (O.cstP 25)) (O.pow k2
      2)))
    (O.add (O.scP 5 (O.pow k3 2)) (O.add (O.scP 25 k3) (O.cstP 20)))) (O.mul k2 sq1)
  let sq0 := O.add (O.add (O.add (O.scN 5 (O.mul k3 (O.pow k2 3)))
    (O.mul (O.add (O.scP 10 (O.pow k3 2)) (O.scP 25 k3)) k2)) (O.cstP 25)) (O.mul k3 sq1)
  (sq1, mid2, sq0)

def p1Sm6_opTwoElim {α : Type} (O : p1Sm6_POps α) (sq1 mid2 sq0 A1 A0 C1 C0 : α) : α :=
  O.add (O.add (O.scP 2 (O.mul (O.mul A1 C1) sq1)) (O.mul (O.add (O.mul A1 C0) (O.mul A0 C1)) mid2))
    (O.scP 2 (O.mul (O.mul A0 C0) sq0))

def p1Sm6_opFel {α : Type} (O : p1Sm6_POps α) (b11 b10 b00 d11 d10 d00 : α) (P Q : α × α × α × α) :
  α :=
  let (p11, p10, p01, p00) := P
  let (q11, q10, q01, q00) := Q
  let t1 :=
      O.mul b11 (O.add (O.add (O.mul d11 (O.mul p11 q11)) (O.mul d10 (O.add (O.mul p11 q10) (O.mul
      p10 q11)))) (O.mul d00 (O.mul p10 q10)))
  let t2 := O.mul b10 (O.add (O.add (O.mul d11 (O.add (O.mul p11 q01) (O.mul p01 q11)))
    (O.mul d10 (O.add (O.add (O.mul p11 q00) (O.mul p10 q01)) (O.add (O.mul p01 q10) (O.mul p00
      q11)))))
    (O.mul d00 (O.add (O.mul p10 q00) (O.mul p00 q10))))
  let t3 :=
      O.mul b00 (O.add (O.add (O.mul d11 (O.mul p01 q01)) (O.mul d10 (O.add (O.mul p01 q00) (O.mul
      p00 q01)))) (O.mul d00 (O.mul p00 q00)))
  O.add (O.add t1 t2) t3

def p1Sm6_opVX {α : Type} (O : p1Sm6_POps α) : ℕ → α
  | 0 => O.cstP 1 | 1 => O.v2 | 2 => O.v3 | _ => O.v0

def p1Sm6_opVY {α : Type} (O : p1Sm6_POps α) : ℕ → α
  | 0 => O.cstP 1 | 1 => O.v4 | 2 => O.v5 | _ => O.v1

def p1Sm6_opPS {α : Type} (O : p1Sm6_POps α) (a b c d : ℕ) : α :=
  O.add (O.mul (O.mul (p1Sm6_opVX O a) (p1Sm6_opVX O b)) (O.mul (p1Sm6_opVY O c) (p1Sm6_opVY O d)))
    (O.mul (O.mul (p1Sm6_opVX O c) (p1Sm6_opVX O d)) (O.mul (p1Sm6_opVY O a) (p1Sm6_opVY O b)))

def p1Sm6_opPD {α : Type} (O : p1Sm6_POps α) (a b : ℕ) : α :=
  O.mul (O.mul (p1Sm6_opVX O a) (p1Sm6_opVX O b)) (O.mul (p1Sm6_opVY O a) (p1Sm6_opVY O b))

def p1Sm6_opB11m {α : Type} (O : p1Sm6_POps α) : α :=
  O.sub (O.add (O.sub (O.add (p1Sm6_opPS O 0 0 3 3) (O.scP 2 (p1Sm6_opPS O 0 2 1 3))) (O.scP 2
    (p1Sm6_opPS O 0 1 2 3))) (p1Sm6_opPS O 1 1 2 2))
    (O.add (O.scP 2 (p1Sm6_opPD O 0 3)) (O.scP 2 (p1Sm6_opPD O 1 2)))

def p1Sm6_opB12m {α : Type} (O : p1Sm6_POps α) : α :=
  O.scP 10 (p1Sm6_opPS O 0 0 1 1) |> O.add (O.scP 8 (p1Sm6_opPS O 0 0 1 2)) |> O.add (O.scN 5
    (p1Sm6_opPS O 0 0 2 3)) |> O.add (O.scN 20 (p1Sm6_opPD O 0 1)) |> O.add (O.scN 8 (p1Sm6_opPS O 0
    1 0 2)) |> O.add (O.scN 5 (p1Sm6_opPS O 0 1 2 2)) |> O.add (p1Sm6_opPS O 0 1 3 3) |> O.add
    (O.scP 5 (p1Sm6_opPS O 0 2 0 3)) |> O.add (O.scP 5 (p1Sm6_opPS O 0 2 1 2)) |> O.add (O.scN 2
    (p1Sm6_opPS O 0 2 2 3)) |> O.add (O.scN 1 (p1Sm6_opPS O 0 3 1 3)) |> O.add (O.scP 2 (p1Sm6_opPS
    O 0 3 2 2)) |> O.add (p1Sm6_opPS O 1 1 2 3) |> O.add (O.scN 1 (p1Sm6_opPS O 1 2 1 3))

def p1Sm6_opB13m {α : Type} (O : p1Sm6_POps α) : α :=
  O.scN 16 (p1Sm6_opPD O 0 0) |> O.add (O.scN 50 (p1Sm6_opPS O 0 0 0 1)) |> O.add (O.scN 20
    (p1Sm6_opPS O 0 0 0 2)) |> O.add (O.scP 10 (p1Sm6_opPS O 0 0 0 3)) |> O.add (O.scN 10
    (p1Sm6_opPS O 0 0 1 2)) |> O.add (O.scN 4 (p1Sm6_opPS O 0 0 2 2)) |> O.add (O.scP 4 (p1Sm6_opPS
    O 0 1 0 3)) |> O.add (O.scP 10 (p1Sm6_opPS O 0 1 1 1)) |> O.add (O.scP 4 (p1Sm6_opPS O 0 1 1 2))
    |> O.add (O.scN 25 (p1Sm6_opPD O 0 2)) |> O.add (O.scP 4 (p1Sm6_opPS O 0 2 1 1)) |> O.add (O.scN
    5 (p1Sm6_opPS O 0 2 1 3)) |> O.add (O.scN 5 (p1Sm6_opPS O 0 2 2 2)) |> O.add (p1Sm6_opPS O 0 2 3
    3) |> O.add (p1Sm6_opPS O 0 3 2 3) |> O.add (p1Sm6_opPS O 1 2 2 3) |> O.add (O.scN 1 (p1Sm6_opPD
    O 1 3)) |> O.add (O.scN 1 (p1Sm6_opPD O 2 2))

def p1Sm6_opB22m {α : Type} (O : p1Sm6_POps α) : α :=
  O.scP 32 (p1Sm6_opPD O 0 0) |> O.add (O.scP 100 (p1Sm6_opPS O 0 0 0 1)) |> O.add (O.scP 40
    (p1Sm6_opPS O 0 0 0 2)) |> O.add (O.scN 20 (p1Sm6_opPS O 0 0 0 3)) |> O.add (O.scN 20
    (p1Sm6_opPS O 0 0 1 2)) |> O.add (O.scN 8 (p1Sm6_opPS O 0 0 1 3)) |> O.add (O.scP 17 (p1Sm6_opPS
    O 0 0 2 2)) |> O.add (O.scP 40 (p1Sm6_opPS O 0 1 0 2)) |> O.add (O.scN 20 (p1Sm6_opPS O 0 1 1
    1)) |> O.add (O.scN 16 (p1Sm6_opPS O 0 1 1 2)) |> O.add (O.scP 10 (p1Sm6_opPS O 0 1 2 3)) |>
    O.add (O.scP 32 (p1Sm6_opPD O 0 2)) |> O.add (O.scN 10 (p1Sm6_opPS O 0 2 1 3)) |> O.add (O.scP
    10 (p1Sm6_opPS O 0 2 2 2)) |> O.add (O.scP 10 (p1Sm6_opPS O 0 3 1 2)) |> O.add (O.scN 4
    (p1Sm6_opPS O 0 3 2 3)) |> O.add (p1Sm6_opPS O 1 1 3 3) |> O.add (O.scN 2 (p1Sm6_opPS O 1 3 2
    2)) |> O.add (O.scP 2 (p1Sm6_opPD O 2 2))

def p1Sm6_opB23m {α : Type} (O : p1Sm6_POps α) : α :=
  O.scN 50 (p1Sm6_opPS O 0 0 1 1) |> O.add (O.scN 20 (p1Sm6_opPS O 0 0 1 2)) |> O.add (O.scP 10
    (p1Sm6_opPS O 0 0 1 3)) |> O.add (O.scP 10 (p1Sm6_opPS O 0 0 2 2)) |> O.add (O.scP 8 (p1Sm6_opPS
    O 0 0 2 3)) |> O.add (O.scP 100 (p1Sm6_opPD O 0 1)) |> O.add (O.scP 20 (p1Sm6_opPS O 0 1 0 2))
    |> O.add (O.scN 10 (p1Sm6_opPS O 0 1 0 3)) |> O.add (O.scP 10 (p1Sm6_opPS O 0 1 1 2)) |> O.add
    (O.scN 4 (p1Sm6_opPS O 0 1 1 3)) |> O.add (O.scP 8 (p1Sm6_opPS O 0 1 2 2)) |> O.add (O.scN 20
    (p1Sm6_opPD O 0 2)) |> O.add (O.scN 8 (p1Sm6_opPS O 0 2 0 3)) |> O.add (O.scN 10 (p1Sm6_opPS O 0
    2 1 1)) |> O.add (O.scN 8 (p1Sm6_opPS O 0 2 1 2)) |> O.add (O.scP 5 (p1Sm6_opPS O 0 2 2 3)) |>
    O.add (O.scP 4 (p1Sm6_opPS O 0 3 1 1)) |> O.add (O.scN 5 (p1Sm6_opPS O 0 3 2 2)) |> O.add
    (p1Sm6_opPS O 1 2 3 3) |> O.add (O.scN 1 (p1Sm6_opPS O 1 3 2 3))

def p1Sm6_opB33m {α : Type} (O : p1Sm6_POps α) : α :=
  O.scP 16 (p1Sm6_opPS O 0 0 1 1) |> O.add (O.scP 100 (p1Sm6_opPS O 0 0 1 2)) |> O.add (O.scN 20
    (p1Sm6_opPS O 0 0 2 3)) |> O.add (O.scN 32 (p1Sm6_opPD O 0 1)) |> O.add (O.scN 100 (p1Sm6_opPS O
    0 1 0 2)) |> O.add (O.scP 20 (p1Sm6_opPS O 0 1 1 3)) |> O.add (O.scN 20 (p1Sm6_opPS O 0 1 2 2))
    |> O.add (O.scP 20 (p1Sm6_opPS O 0 2 0 3)) |> O.add (O.scP 20 (p1Sm6_opPS O 0 2 1 2)) |> O.add
    (O.scP 8 (p1Sm6_opPS O 0 2 1 3)) |> O.add (O.scN 20 (p1Sm6_opPS O 0 3 1 1)) |> O.add (O.scN 8
    (p1Sm6_opPS O 0 3 1 2)) |> O.add (p1Sm6_opPS O 2 2 3 3) |> O.add (O.scN 2 (p1Sm6_opPD O 2 3))

def p1Sm6_SmallDefsOut (α : Type) : Type :=
  (α × α × α × α × α × α × α × α) × (α × α × α × α × α × α × α × α) × (α × α × α × α × α × α × α ×
  α) × (α × α × α × α × α × α × α × α)
def p1Sm6_SmallDefsOut.R {α : Type} (x : p1Sm6_SmallDefsOut α) : α := x.1.1
def p1Sm6_SmallDefsOut.twoM1 {α : Type} (x : p1Sm6_SmallDefsOut α) : α := x.1.2.1
def p1Sm6_SmallDefsOut.twoM2 {α : Type} (x : p1Sm6_SmallDefsOut α) : α := x.1.2.2.1
def p1Sm6_SmallDefsOut.twoM3 {α : Type} (x : p1Sm6_SmallDefsOut α) : α := x.1.2.2.2.1
def p1Sm6_SmallDefsOut.n11 {α : Type} (x : p1Sm6_SmallDefsOut α) : α := x.1.2.2.2.2.1
def p1Sm6_SmallDefsOut.n12 {α : Type} (x : p1Sm6_SmallDefsOut α) : α := x.1.2.2.2.2.2.1
def p1Sm6_SmallDefsOut.n13 {α : Type} (x : p1Sm6_SmallDefsOut α) : α := x.1.2.2.2.2.2.2.1
def p1Sm6_SmallDefsOut.n14 {α : Type} (x : p1Sm6_SmallDefsOut α) : α := x.1.2.2.2.2.2.2.2
def p1Sm6_SmallDefsOut.n21 {α : Type} (x : p1Sm6_SmallDefsOut α) : α := x.2.1.1
def p1Sm6_SmallDefsOut.n22 {α : Type} (x : p1Sm6_SmallDefsOut α) : α := x.2.1.2.1
def p1Sm6_SmallDefsOut.n23 {α : Type} (x : p1Sm6_SmallDefsOut α) : α := x.2.1.2.2.1
def p1Sm6_SmallDefsOut.n24 {α : Type} (x : p1Sm6_SmallDefsOut α) : α := x.2.1.2.2.2.1
def p1Sm6_SmallDefsOut.n31 {α : Type} (x : p1Sm6_SmallDefsOut α) : α := x.2.1.2.2.2.2.1
def p1Sm6_SmallDefsOut.n32 {α : Type} (x : p1Sm6_SmallDefsOut α) : α := x.2.1.2.2.2.2.2.1
def p1Sm6_SmallDefsOut.n33 {α : Type} (x : p1Sm6_SmallDefsOut α) : α := x.2.1.2.2.2.2.2.2.1
def p1Sm6_SmallDefsOut.n34 {α : Type} (x : p1Sm6_SmallDefsOut α) : α := x.2.1.2.2.2.2.2.2.2
def p1Sm6_SmallDefsOut.litR {α : Type} (x : p1Sm6_SmallDefsOut α) : α := x.2.2.1.1
def p1Sm6_SmallDefsOut.litTwoM1 {α : Type} (x : p1Sm6_SmallDefsOut α) : α := x.2.2.1.2.1
def p1Sm6_SmallDefsOut.litTwoM2 {α : Type} (x : p1Sm6_SmallDefsOut α) : α := x.2.2.1.2.2.1
def p1Sm6_SmallDefsOut.litTwoM3 {α : Type} (x : p1Sm6_SmallDefsOut α) : α := x.2.2.1.2.2.2.1
def p1Sm6_SmallDefsOut.litN11 {α : Type} (x : p1Sm6_SmallDefsOut α) : α := x.2.2.1.2.2.2.2.1
def p1Sm6_SmallDefsOut.litN12 {α : Type} (x : p1Sm6_SmallDefsOut α) : α := x.2.2.1.2.2.2.2.2.1
def p1Sm6_SmallDefsOut.litN13 {α : Type} (x : p1Sm6_SmallDefsOut α) : α := x.2.2.1.2.2.2.2.2.2.1
def p1Sm6_SmallDefsOut.litN14 {α : Type} (x : p1Sm6_SmallDefsOut α) : α := x.2.2.1.2.2.2.2.2.2.2
def p1Sm6_SmallDefsOut.litN21 {α : Type} (x : p1Sm6_SmallDefsOut α) : α := x.2.2.2.1
def p1Sm6_SmallDefsOut.litN22 {α : Type} (x : p1Sm6_SmallDefsOut α) : α := x.2.2.2.2.1
def p1Sm6_SmallDefsOut.litN23 {α : Type} (x : p1Sm6_SmallDefsOut α) : α := x.2.2.2.2.2.1
def p1Sm6_SmallDefsOut.litN24 {α : Type} (x : p1Sm6_SmallDefsOut α) : α := x.2.2.2.2.2.2.1
def p1Sm6_SmallDefsOut.litN31 {α : Type} (x : p1Sm6_SmallDefsOut α) : α := x.2.2.2.2.2.2.2.1
def p1Sm6_SmallDefsOut.litN32 {α : Type} (x : p1Sm6_SmallDefsOut α) : α := x.2.2.2.2.2.2.2.2.1
def p1Sm6_SmallDefsOut.litN33 {α : Type} (x : p1Sm6_SmallDefsOut α) : α := x.2.2.2.2.2.2.2.2.2.1
def p1Sm6_SmallDefsOut.litN34 {α : Type} (x : p1Sm6_SmallDefsOut α) : α := x.2.2.2.2.2.2.2.2.2.2

def p1Sm6_evalSmallDefsOf {α : Type} (O : p1Sm6_POps α) : p1Sm6_SmallDefsOut α :=
  let bd := p1Sm6_opBData O O.v0 O.v2 O.v3
  let b1sq := bd.1
  let twob1b0 := bd.2.1
  let b0sq := bd.2.2
  let dd := p1Sm6_opBData O O.v1 O.v4 O.v5
  let d1sq := dd.1
  let twod1d0 := dd.2.1
  let d0sq := dd.2.2
  let twoElimB := p1Sm6_opTwoElim O b1sq twob1b0 b0sq
  let twoElimD := p1Sm6_opTwoElim O d1sq twod1d0 d0sq
  let al1 := O.sub O.v2 O.v4
  let al0 := O.sub O.v5 O.v3
  let R := O.add (O.add (O.mul (O.pow al1 2) O.v3) (O.mul (O.mul al1 al0) O.v2)) (O.pow al0 2)
  let E1 := O.add O.v2 O.v4
  let E2 := O.add (O.add O.v3 O.v5) (O.mul O.v2 O.v4)
  let c3b1 := al0
  let c3b0 := O.neg al1
  let cu0b1 := O.mul al1 O.v3
  let cu0b0 := O.add (O.mul al1 O.v2) al0
  let c2b1 := O.sub cu0b1 (O.mul O.v4 c3b1)
  let c2b0 := O.sub cu0b0 (O.mul O.v4 c3b0)
  let c1b1 := O.sub (O.mul O.v5 c3b1) (O.mul O.v4 cu0b1)
  let c1b0 := O.sub (O.mul O.v5 c3b0) (O.mul O.v4 cu0b0)
  let c3d1 := O.neg al0
  let c3d0 := al1
  let cu0d1 := O.neg (O.mul al1 O.v5)
  let cu0d0 := O.neg (O.add (O.mul al1 O.v4) al0)
  let c2d1 := O.sub cu0d1 (O.mul O.v2 c3d1)
  let c2d0 := O.sub cu0d0 (O.mul O.v2 c3d0)
  let c1d1 := O.sub (O.mul O.v3 c3d1) (O.mul O.v2 cu0d1)
  let c1d0 := O.sub (O.mul O.v3 c3d0) (O.mul O.v2 cu0d0)
  let twoM1 := O.add (twoElimB c3b1 c3b0 c3b1 c3b0) (twoElimD c3d1 c3d0 c3d1 c3d0)
  let twoM2 :=
      O.sub (O.sub (O.scP 10 (O.pow R 2)) (O.scP 2 (O.add (twoElimB c3b1 c3b0 c2b1 c2b0) (twoElimD
      c3d1 c3d0 c2d1 c2d0)))) (O.mul E1 twoM1)
  let twoM3 :=
      O.sub (O.add (O.scP 2 (O.add (twoElimB c3b1 c3b0 c1b1 c1b0) (twoElimD c3d1 c3d0 c1d1 c1d0)))
    (O.add (twoElimB c2b1 c2b0 c2b1 c2b0) (twoElimD c2d1 c2d0 c2d1 c2d0))) (O.add (O.mul E1 twoM2)
      (O.mul E2 twoM1))
  let n11 := O.scP 2 (O.mul c3b1 c3d1)
  let n12 := O.scP 2 (O.mul c3b1 c3d0)
  let n13 := O.scP 2 (O.mul c3b0 c3d1)
  let n14 := O.scP 2 (O.mul c3b0 c3d0)
  let n21 := O.sub (O.neg (O.scP 2 (O.add (O.mul c3b1 c2d1) (O.mul c2b1 c3d1)))) (O.mul E1 n11)
  let n22 := O.sub (O.neg (O.scP 2 (O.add (O.mul c3b1 c2d0) (O.mul c2b1 c3d0)))) (O.mul E1 n12)
  let n23 := O.sub (O.neg (O.scP 2 (O.add (O.mul c3b0 c2d1) (O.mul c2b0 c3d1)))) (O.mul E1 n13)
  let n24 := O.sub (O.neg (O.scP 2 (O.add (O.mul c3b0 c2d0) (O.mul c2b0 c3d0)))) (O.mul E1 n14)
  let n31 :=
      O.sub (O.add (O.scP 2 (O.add (O.mul c3b1 c1d1) (O.mul c1b1 c3d1))) (O.scP 2 (O.mul c2b1
      c2d1))) (O.add (O.mul E1 n21) (O.mul E2 n11))
  let n32 :=
      O.sub (O.add (O.scP 2 (O.add (O.mul c3b1 c1d0) (O.mul c1b1 c3d0))) (O.scP 2 (O.mul c2b1
      c2d0))) (O.add (O.mul E1 n22) (O.mul E2 n12))
  let n33 :=
      O.sub (O.add (O.scP 2 (O.add (O.mul c3b0 c1d1) (O.mul c1b0 c3d1))) (O.scP 2 (O.mul c2b0
      c2d1))) (O.add (O.mul E1 n23) (O.mul E2 n13))
  let n34 :=
      O.sub (O.add (O.scP 2 (O.add (O.mul c3b0 c1d0) (O.mul c1b0 c3d0))) (O.scP 2 (O.mul c2b0
      c2d0))) (O.add (O.mul E1 n24) (O.mul E2 n14))
  ((R, twoM1, twoM2, twoM3, n11, n12, n13, n14),
   (n21, n22, n23, n24, n31, n32, n33, n34),
   (O.lit p1Sm6_pR_lit, O.lit p1Sm6_twoM1_lit, O.lit p1Sm6_twoM2_lit, O.lit p1Sm6_twoM3_lit,
     O.lit p1Sm6_N1_1_lit, O.lit p1Sm6_N1_2_lit, O.lit p1Sm6_N1_3_lit, O.lit p1Sm6_N1_4_lit),
   (O.lit p1Sm6_N2_1_lit, O.lit p1Sm6_N2_2_lit, O.lit p1Sm6_N2_3_lit, O.lit p1Sm6_N2_4_lit,
     O.lit p1Sm6_N3_1_lit, O.lit p1Sm6_N3_2_lit, O.lit p1Sm6_N3_3_lit, O.lit p1Sm6_N3_4_lit))

def p1Sm6_SmallDefsRel {α β : Type} (Rel : α → β →
  Prop) (a : p1Sm6_SmallDefsOut α) (b : p1Sm6_SmallDefsOut β) : Prop :=
  ((Rel a.R b.R) ∧ (Rel a.twoM1 b.twoM1) ∧ (Rel a.twoM2 b.twoM2) ∧ (Rel a.twoM3 b.twoM3) ∧ (Rel
    a.n11 b.n11) ∧ (Rel a.n12 b.n12) ∧ (Rel a.n13 b.n13) ∧ (Rel a.n14 b.n14)) ∧ ((Rel a.n21 b.n21) ∧
    (Rel a.n22 b.n22) ∧ (Rel a.n23 b.n23) ∧ (Rel a.n24 b.n24) ∧ (Rel a.n31 b.n31) ∧ (Rel a.n32
    b.n32) ∧ (Rel a.n33 b.n33) ∧ (Rel a.n34 b.n34)) ∧ ((Rel a.litR b.litR) ∧ (Rel a.litTwoM1
    b.litTwoM1) ∧ (Rel a.litTwoM2 b.litTwoM2) ∧ (Rel a.litTwoM3 b.litTwoM3) ∧ (Rel a.litN11
    b.litN11) ∧ (Rel a.litN12 b.litN12) ∧ (Rel a.litN13 b.litN13) ∧ (Rel a.litN14 b.litN14)) ∧ ((Rel
    a.litN21 b.litN21) ∧ (Rel a.litN22 b.litN22) ∧ (Rel a.litN23 b.litN23) ∧ (Rel a.litN24 b.litN24)
    ∧ (Rel a.litN31 b.litN31) ∧ (Rel a.litN32 b.litN32) ∧ (Rel a.litN33 b.litN33) ∧ (Rel a.litN34
    b.litN34))

def p1Sm6_bd_B1 : ℕ := 2 ^ 40

def p1Sm6_bd_D1 : p1Sm6_Deg6 := (2, 2, 9, 5, 9, 5)

def p1Sm6_bd_x4_1 : ℕ := p1Sm6_kronX4 p1Sm6_bd_B1 p1Sm6_bd_D1

def p1Sm6_bd_y4_1 : ℕ := p1Sm6_kronY4 p1Sm6_bd_B1 p1Sm6_bd_D1

def p1Sm6_bd_s1_1 : ℕ := p1Sm6_kronS1 p1Sm6_bd_B1 p1Sm6_bd_D1

def p1Sm6_bd_s2_1 : ℕ := p1Sm6_kronS2 p1Sm6_bd_B1 p1Sm6_bd_D1

def p1Sm6_bd_t1_1 : ℕ := p1Sm6_kronT1 p1Sm6_bd_B1 p1Sm6_bd_D1

def p1Sm6_bd_t2_1 : ℕ := p1Sm6_kronT2 p1Sm6_bd_B1 p1Sm6_bd_D1

def p1Sm6_bd_B2 : ℕ := 2 ^ 44

def p1Sm6_bd_D2 : p1Sm6_Deg6 := (2, 2, 12, 6, 12, 6)

def p1Sm6_bd_x4_2 : ℕ := p1Sm6_kronX4 p1Sm6_bd_B2 p1Sm6_bd_D2

def p1Sm6_bd_y4_2 : ℕ := p1Sm6_kronY4 p1Sm6_bd_B2 p1Sm6_bd_D2

def p1Sm6_bd_s1_2 : ℕ := p1Sm6_kronS1 p1Sm6_bd_B2 p1Sm6_bd_D2

def p1Sm6_bd_s2_2 : ℕ := p1Sm6_kronS2 p1Sm6_bd_B2 p1Sm6_bd_D2

def p1Sm6_bd_t1_2 : ℕ := p1Sm6_kronT1 p1Sm6_bd_B2 p1Sm6_bd_D2

def p1Sm6_bd_t2_2 : ℕ := p1Sm6_kronT2 p1Sm6_bd_B2 p1Sm6_bd_D2

def p1Sm6_defsPC1 :=
  p1Sm6_evalSmallDefsOf (p1Sm6_pcOps p1Sm6_bd_x4_1 p1Sm6_bd_y4_1 p1Sm6_bd_s1_1 p1Sm6_bd_s2_1
  p1Sm6_bd_t1_1 p1Sm6_bd_t2_1)

noncomputable def p1Sm6_defsMV := p1Sm6_evalSmallDefsOf p1Sm6_mvOps

def p1Sm6_chkDefsSmall : Bool :=
  let d := p1Sm6_defsPC1
  let eq (a b : p1Sm6_PC) := p1Sm6_pcEqB p1Sm6_bd_D1 p1Sm6_bd_B1 a b
  eq d.R d.litR &&
  eq d.twoM1 d.litTwoM1 && eq d.twoM2 d.litTwoM2 && eq d.twoM3 d.litTwoM3 &&
  eq d.n11 d.litN11 && eq d.n12 d.litN12 && eq d.n13 d.litN13 && eq d.n14 d.litN14 &&
  eq d.n21 d.litN21 && eq d.n22 d.litN22 && eq d.n23 d.litN23 && eq d.n24 d.litN24 &&
  eq d.n31 d.litN31 && eq d.n32 d.litN32 && eq d.n33 d.litN33 && eq d.n34 d.litN34

def p1Sm6_Small6Out (α : Type) : Type :=
  (α × α × α × α × α × α) × (α × α × α × α × α × α) × (α × α × α × α × α × α)
def p1Sm6_Small6Out.b11m {α : Type} (x : p1Sm6_Small6Out α) : α := x.1.1
def p1Sm6_Small6Out.b12m {α : Type} (x : p1Sm6_Small6Out α) : α := x.1.2.1
def p1Sm6_Small6Out.b13m {α : Type} (x : p1Sm6_Small6Out α) : α := x.1.2.2.1
def p1Sm6_Small6Out.b22m {α : Type} (x : p1Sm6_Small6Out α) : α := x.1.2.2.2.1
def p1Sm6_Small6Out.b23m {α : Type} (x : p1Sm6_Small6Out α) : α := x.1.2.2.2.2.1
def p1Sm6_Small6Out.b33m {α : Type} (x : p1Sm6_Small6Out α) : α := x.1.2.2.2.2.2
def p1Sm6_Small6Out.l11 {α : Type} (x : p1Sm6_Small6Out α) : α := x.2.1.1
def p1Sm6_Small6Out.r11 {α : Type} (x : p1Sm6_Small6Out α) : α := x.2.1.2.1
def p1Sm6_Small6Out.l12 {α : Type} (x : p1Sm6_Small6Out α) : α := x.2.1.2.2.1
def p1Sm6_Small6Out.r12 {α : Type} (x : p1Sm6_Small6Out α) : α := x.2.1.2.2.2.1
def p1Sm6_Small6Out.l13 {α : Type} (x : p1Sm6_Small6Out α) : α := x.2.1.2.2.2.2.1
def p1Sm6_Small6Out.r13 {α : Type} (x : p1Sm6_Small6Out α) : α := x.2.1.2.2.2.2.2
def p1Sm6_Small6Out.l22 {α : Type} (x : p1Sm6_Small6Out α) : α := x.2.2.1
def p1Sm6_Small6Out.r22 {α : Type} (x : p1Sm6_Small6Out α) : α := x.2.2.2.1
def p1Sm6_Small6Out.l23 {α : Type} (x : p1Sm6_Small6Out α) : α := x.2.2.2.2.1
def p1Sm6_Small6Out.r23 {α : Type} (x : p1Sm6_Small6Out α) : α := x.2.2.2.2.2.1
def p1Sm6_Small6Out.l33 {α : Type} (x : p1Sm6_Small6Out α) : α := x.2.2.2.2.2.2.1
def p1Sm6_Small6Out.r33 {α : Type} (x : p1Sm6_Small6Out α) : α := x.2.2.2.2.2.2.2

def p1Sm6_evalSmall6Of {α : Type} (O : p1Sm6_POps α) : p1Sm6_Small6Out α :=
  let bd := p1Sm6_opBData O O.v0 O.v2 O.v3
  let b11 := O.scP 2 bd.1
  let b10 := bd.2.1
  let b00 := O.scP 2 bd.2.2
  let dd := p1Sm6_opBData O O.v1 O.v4 O.v5
  let d11 := O.scP 2 dd.1
  let d10 := dd.2.1
  let d00 := O.scP 2 dd.2.2
  let fel := p1Sm6_opFel O b11 b10 b00 d11 d10 d00
  let r2 := O.pow (O.lit p1Sm6_pR_lit) 2
  let m1 := O.lit p1Sm6_twoM1_lit
  let m2 := O.lit p1Sm6_twoM2_lit
  let m3 := O.lit p1Sm6_twoM3_lit
  let n1 := (O.lit p1Sm6_N1_1_lit, O.lit p1Sm6_N1_2_lit, O.lit p1Sm6_N1_3_lit, O.lit p1Sm6_N1_4_lit)
  let n2 := (O.lit p1Sm6_N2_1_lit, O.lit p1Sm6_N2_2_lit, O.lit p1Sm6_N2_3_lit, O.lit p1Sm6_N2_4_lit)
  let n3 := (O.lit p1Sm6_N3_1_lit, O.lit p1Sm6_N3_2_lit, O.lit p1Sm6_N3_3_lit, O.lit p1Sm6_N3_4_lit)
  let b11m := p1Sm6_opB11m O
  let b12m := p1Sm6_opB12m O
  let b13m := p1Sm6_opB13m O
  let b22m := p1Sm6_opB22m O
  let b23m := p1Sm6_opB23m O
  let b33m := p1Sm6_opB33m O
  ((b11m, b12m, b13m, b22m, b23m, b33m),
   (O.mul m1 m1, O.add (fel n1 n1) (O.scP 100 (O.mul r2 b11m)), O.mul m1 m2,
     O.add (fel n1 n2) (O.scP 100 (O.mul r2 b12m)), O.mul m1 m3,
     O.add (fel n1 n3) (O.scP 100 (O.mul r2 b13m))),
   (O.mul m2 m2, O.add (fel n2 n2) (O.scP 100 (O.mul r2 b22m)), O.mul m2 m3,
     O.add (fel n2 n3) (O.scP 100 (O.mul r2 b23m)), O.mul m3 m3,
     O.add (fel n3 n3) (O.scP 100 (O.mul r2 b33m))))

def p1Sm6_Small6Rel {α β : Type} (Rel : α → β →
  Prop) (a : p1Sm6_Small6Out α) (b : p1Sm6_Small6Out β) : Prop :=
  ((Rel a.b11m b.b11m) ∧ (Rel a.b12m b.b12m) ∧ (Rel a.b13m b.b13m) ∧ (Rel a.b22m b.b22m) ∧ (Rel
    a.b23m b.b23m) ∧ (Rel a.b33m b.b33m)) ∧ ((Rel a.l11 b.l11) ∧ (Rel a.r11 b.r11) ∧ (Rel a.l12
    b.l12) ∧ (Rel a.r12 b.r12) ∧ (Rel a.l13 b.l13) ∧ (Rel a.r13 b.r13)) ∧ ((Rel a.l22 b.l22) ∧ (Rel
    a.r22 b.r22) ∧ (Rel a.l23 b.l23) ∧ (Rel a.r23 b.r23) ∧ (Rel a.l33 b.l33) ∧ (Rel a.r33 b.r33))

def p1Sm6_small6PC2 :=
  p1Sm6_evalSmall6Of (p1Sm6_pcOps p1Sm6_bd_x4_2 p1Sm6_bd_y4_2 p1Sm6_bd_s1_2 p1Sm6_bd_s2_2
  p1Sm6_bd_t1_2 p1Sm6_bd_t2_2)

noncomputable def p1Sm6_small6MV := p1Sm6_evalSmall6Of p1Sm6_mvOps

def p1Sm6_chkSmall6 : Bool :=
  let s := p1Sm6_small6PC2
  p1Sm6_pcEqB p1Sm6_bd_D2 p1Sm6_bd_B2 s.l11 s.r11 &&
  p1Sm6_pcEqB p1Sm6_bd_D2 p1Sm6_bd_B2 s.l12 s.r12 &&
  p1Sm6_pcEqB p1Sm6_bd_D2 p1Sm6_bd_B2 s.l13 s.r13 &&
  p1Sm6_pcEqB p1Sm6_bd_D2 p1Sm6_bd_B2 s.l22 s.r22 &&
  p1Sm6_pcEqB p1Sm6_bd_D2 p1Sm6_bd_B2 s.l23 s.r23 &&
  p1Sm6_pcEqB p1Sm6_bd_D2 p1Sm6_bd_B2 s.l33 s.r33

def p1Sm6_eval4 (b1 b0 d1 d0 : ℚ) (p : ℚ × ℚ × ℚ × ℚ) : ℚ :=
  p.1 * (b1 * d1) + p.2.1 * (b1 * d0) + p.2.2.1 * (b0 * d1) + p.2.2.2 * (b0 * d0)

set_option maxHeartbeats 2000000 in
-- Ported proof from LEMMA proof graph.
theorem j45_coprime_deg2_biquad_small6 (s₁ s₂ b₁ b₀ t₁ t₂ d₁ d₀ : ℚ)
    (hR : (s₁ - t₁) ^ 2 * s₂ + (s₁ - t₁) * (t₂ - s₂) * s₁ + (t₂ - s₂) ^ 2 ≠ 0)
    (hb1 : 2 * b₁ * b₀ = 5 * (s₁ ^ 4 - 3 * s₁ ^ 2 * s₂ + s₂ ^ 2 - 5 * s₁ ^ 2 + 5 * s₂ +
      4) - s₁ * b₁ ^ 2)
    (hb0 : b₀ ^ 2 = 5 * (-s₁ ^ 3 * s₂ + 2 * s₁ * s₂ ^ 2 + 5 * s₁ * s₂ + 5) + s₂ * b₁ ^ 2)
    (hd1 : 2 * d₁ * d₀ = 5 * (t₁ ^ 4 - 3 * t₁ ^ 2 * t₂ + t₂ ^ 2 - 5 * t₁ ^ 2 + 5 * t₂ +
      4) - t₁ * d₁ ^ 2)
    (hd0 : d₀ ^ 2 = 5 * (-t₁ ^ 3 * t₂ + 2 * t₁ * t₂ ^ 2 + 5 * t₁ * t₂ + 5) + t₂ * d₁ ^ 2) :
    let R : ℚ := (s₁ - t₁) ^ 2 * s₂ + (s₁ - t₁) * (t₂ - s₂) * s₁ + (t₂ - s₂) ^ 2
    let U4p := j45CoprimeU4 s₁ s₂ b₁ b₀ t₁ t₂ d₁ d₀ 1
    let U4m := j45CoprimeU4 s₁ s₂ b₁ b₀ t₁ t₂ d₁ d₀ (-1)
    let X : Fin 4 → ℚ := ![1, s₁, s₂, (1 / 5 : ℚ) * b₁ ^ 2 - s₁ * (s₁ ^ 2 - s₂ - 5)]
    let Y : Fin 4 → ℚ := ![1, t₁, t₂, (1 / 5 : ℚ) * d₁ ^ 2 - t₁ * (t₁ ^ 2 - t₂ - 5)]
    ∀ i j : Fin 3,
      U4p i.castSucc * U4m j.castSucc + U4p j.castSucc * U4m i.castSucc =
        50 * R ^ 2 * rkummerBiquad45 i.castSucc j.castSucc X Y := by
  have p1Sm6_rat_small6_identities (x4 y4 s1 s2 t1 t2 : ℚ) :
      let r := p1Sm6_evalSmallDefsOf (p1Sm6_ratOps x4 y4 s1 s2 t1 t2)
      let s := p1Sm6_evalSmall6Of (p1Sm6_ratOps x4 y4 s1 s2 t1 t2)
      s.l11 = s.r11 ∧ s.l12 = s.r12 ∧ s.l13 = s.r13 ∧
      s.l22 = s.r22 ∧ s.l23 = s.r23 ∧ s.l33 = s.r33 ∧
      MvPolynomial.aeval ![x4, y4, s1, s2, t1, t2] (p1Sm6_q3Mv p1Sm6_twoM1_lit) = r.twoM1 ∧
      MvPolynomial.aeval ![x4, y4, s1, s2, t1, t2] (p1Sm6_q3Mv p1Sm6_twoM2_lit) = r.twoM2 ∧
      MvPolynomial.aeval ![x4, y4, s1, s2, t1, t2] (p1Sm6_q3Mv p1Sm6_twoM3_lit) = r.twoM3 ∧
      MvPolynomial.aeval ![x4, y4, s1, s2, t1, t2] (p1Sm6_q3Mv p1Sm6_N1_1_lit) = r.n11 ∧
      MvPolynomial.aeval ![x4, y4, s1, s2, t1, t2] (p1Sm6_q3Mv p1Sm6_N1_2_lit) = r.n12 ∧
      MvPolynomial.aeval ![x4, y4, s1, s2, t1, t2] (p1Sm6_q3Mv p1Sm6_N1_3_lit) = r.n13 ∧
      MvPolynomial.aeval ![x4, y4, s1, s2, t1, t2] (p1Sm6_q3Mv p1Sm6_N1_4_lit) = r.n14 ∧
      MvPolynomial.aeval ![x4, y4, s1, s2, t1, t2] (p1Sm6_q3Mv p1Sm6_N2_1_lit) = r.n21 ∧
      MvPolynomial.aeval ![x4, y4, s1, s2, t1, t2] (p1Sm6_q3Mv p1Sm6_N2_2_lit) = r.n22 ∧
      MvPolynomial.aeval ![x4, y4, s1, s2, t1, t2] (p1Sm6_q3Mv p1Sm6_N2_3_lit) = r.n23 ∧
      MvPolynomial.aeval ![x4, y4, s1, s2, t1, t2] (p1Sm6_q3Mv p1Sm6_N2_4_lit) = r.n24 ∧
      MvPolynomial.aeval ![x4, y4, s1, s2, t1, t2] (p1Sm6_q3Mv p1Sm6_N3_1_lit) = r.n31 ∧
      MvPolynomial.aeval ![x4, y4, s1, s2, t1, t2] (p1Sm6_q3Mv p1Sm6_N3_2_lit) = r.n32 ∧
      MvPolynomial.aeval ![x4, y4, s1, s2, t1, t2] (p1Sm6_q3Mv p1Sm6_N3_3_lit) = r.n33 ∧
      MvPolynomial.aeval ![x4, y4, s1, s2, t1, t2] (p1Sm6_q3Mv p1Sm6_N3_4_lit) = r.n34 ∧
      MvPolynomial.aeval ![x4, y4, s1, s2, t1, t2] (p1Sm6_q3Mv p1Sm6_pR_lit) = r.R := by
    clear s₁ s₂ b₁ b₀ t₁ t₂ d₁ d₀ hR hb1 hb0 hd1 hd0
    have p1Sm6_nnInt_add (a b : p1Sm6_NN) : p1Sm6_nnInt (p1Sm6_nnAdd a b) =
        p1Sm6_nnInt a + p1Sm6_nnInt b := by
      unfold p1Sm6_nnAdd p1Sm6_nnInt; push_cast; ring
    have p1Sm6_nnInt_neg (a : p1Sm6_NN) : p1Sm6_nnInt (p1Sm6_nnNeg a) = - p1Sm6_nnInt a := by
      unfold p1Sm6_nnNeg p1Sm6_nnInt; push_cast; ring
    have p1Sm6_nnInt_sub (a b : p1Sm6_NN) : p1Sm6_nnInt (p1Sm6_nnSub a b) =
        p1Sm6_nnInt a - p1Sm6_nnInt b := by
      unfold p1Sm6_nnSub p1Sm6_nnInt; push_cast; ring
    have p1Sm6_nnInt_mul (a b : p1Sm6_NN) : p1Sm6_nnInt (p1Sm6_nnMul a b) =
        p1Sm6_nnInt a * p1Sm6_nnInt b := by
      unfold p1Sm6_nnMul p1Sm6_nnInt; push_cast; ring
    have p1Sm6_nnInt_scP (c : ℕ) (a : p1Sm6_NN) : p1Sm6_nnInt (p1Sm6_nnScP c a) =
        (c : ℤ) * p1Sm6_nnInt a := by
      unfold p1Sm6_nnScP p1Sm6_nnInt; push_cast; ring
    have p1Sm6_nnInt_scN (c : ℕ) (a : p1Sm6_NN) : p1Sm6_nnInt (p1Sm6_nnScN c a) =
        -((c : ℤ) * p1Sm6_nnInt a) := by
      unfold p1Sm6_nnScN p1Sm6_nnInt; push_cast; ring
    have p1Sm6_nnInt_pow (a : p1Sm6_NN) (n : ℕ) : p1Sm6_nnInt (p1Sm6_nnPow a n) =
        (p1Sm6_nnInt a) ^ n := by
      induction n with
      | zero => simp [p1Sm6_nnPow, p1Sm6_nnInt]
      | succ n ih => simp [p1Sm6_nnPow, p1Sm6_nnInt_mul, ih, pow_succ']
    have p1Sm6_nnEq_sound {a b : p1Sm6_NN} (h : p1Sm6_nnEq a b = true) : p1Sm6_nnInt a =
        p1Sm6_nnInt b := by
      unfold p1Sm6_nnEq at h
      have : a.1 + b.2 = a.2 + b.1 := Nat.beq_eq.mp h
      unfold p1Sm6_nnInt; omega
    have p1Sm6_nnInt_evalQ1 (x4 y4 s1 s2 t1 t2 : ℕ) (q : p1Sm6_Q1) :
        p1Sm6_nnInt (p1Sm6_evalQ1_nn t1 t2 q) =
          MvPolynomial.eval (p1Sm6_ptOf x4 y4 s1 s2 t1 t2) (p1Sm6_q1Mv q) := by
      induction q with
      | nil => simp [p1Sm6_evalQ1_nn, p1Sm6_q1Mv, p1Sm6_nnInt]
      | cons hd tl ih =>
        rcases hd with ⟨d, ⟨sg, n⟩⟩
        cases sg
        · simp only [p1Sm6_evalQ1_nn, p1Sm6_q1Mv, p1Sm6_nnInt_add, ih, p1Sm6_ptOf, map_add,
            map_mul, map_pow,
            MvPolynomial.eval_X, MvPolynomial.eval_C]
          simp [p1Sm6_nnInt]
          ring
        · simp only [p1Sm6_evalQ1_nn, p1Sm6_q1Mv, p1Sm6_nnInt_add, ih, p1Sm6_ptOf, map_add,
            map_neg, map_mul, map_pow,
            MvPolynomial.eval_X, MvPolynomial.eval_C]
          simp [p1Sm6_nnInt]
          ring
    have p1Sm6_nnInt_evalQ2 (x4 y4 s1 s2 t1 t2 : ℕ) (q : p1Sm6_Q2) :
        p1Sm6_nnInt (p1Sm6_evalQ2_nn s1 s2 t1 t2 q) =
          MvPolynomial.eval (p1Sm6_ptOf x4 y4 s1 s2 t1 t2) (p1Sm6_q2Mv q) := by
      induction q with
      | nil => simp [p1Sm6_evalQ2_nn, p1Sm6_q2Mv, p1Sm6_nnInt]
      | cons hd tl ih =>
        rcases hd with ⟨d, c⟩
        simp [p1Sm6_evalQ2_nn, p1Sm6_q2Mv, p1Sm6_nnInt_add, p1Sm6_nnInt_scP, ih,
            p1Sm6_nnInt_evalQ1 x4 y4 s1 s2 t1 t2 c,
          p1Sm6_ptOf, MvPolynomial.eval_X]
    have p1Sm6_nnInt_evalQ3 (x4 y4 s1 s2 t1 t2 : ℕ) (q : p1Sm6_Q3) :
        p1Sm6_nnInt (p1Sm6_evalQ3_nn x4 y4 s1 s2 t1 t2 q) =
          MvPolynomial.eval (p1Sm6_ptOf x4 y4 s1 s2 t1 t2) (p1Sm6_q3Mv q) := by
      induction q with
      | nil => simp [p1Sm6_evalQ3_nn, p1Sm6_q3Mv, p1Sm6_nnInt]
      | cons hd tl ih =>
        rcases hd with ⟨d, c⟩
        simp [p1Sm6_evalQ3_nn, p1Sm6_q3Mv, p1Sm6_nnInt_add, p1Sm6_nnInt_scP, ih,
            p1Sm6_nnInt_evalQ2 x4 y4 s1 s2 t1 t2 c,
          p1Sm6_ptOf, MvPolynomial.eval_X]
    have p1Sm6_mvNorm1_zero : p1Sm6_mvNorm1 0 = 0 := by simp [p1Sm6_mvNorm1]
    have p1Sm6_mvNorm1_neg (p : MvPolynomial (Fin 6) ℤ) : p1Sm6_mvNorm1 (-p) = p1Sm6_mvNorm1 p := by
      simp [p1Sm6_mvNorm1, MvPolynomial.support_neg]
    have p1Sm6_mvNorm1_add (p q : MvPolynomial (Fin 6) ℤ) : p1Sm6_mvNorm1 (p + q) ≤
        p1Sm6_mvNorm1 p + p1Sm6_mvNorm1 q := by
      unfold p1Sm6_mvNorm1
      have h1 : (p + q).support ⊆ p.support ∪ q.support := MvPolynomial.support_add
      calc
        ∑ m ∈ (p + q).support, ((p + q).coeff m).natAbs
          ≤ ∑ m ∈ p.support ∪ q.support, ((p + q).coeff m).natAbs :=
            Finset.sum_le_sum_of_subset h1
        _ ≤ ∑ m ∈ p.support ∪ q.support, ((p.coeff m).natAbs + (q.coeff m).natAbs) := by
            refine Finset.sum_le_sum (fun m _ => ?_)
            rw [MvPolynomial.coeff_add]
            exact Int.natAbs_add_le _ _
        _ = (∑ m ∈ p.support ∪ q.support, (p.coeff m).natAbs) +
            (∑ m ∈ p.support ∪ q.support, (q.coeff m).natAbs) := Finset.sum_add_distrib
        _ = (∑ m ∈ p.support, (p.coeff m).natAbs) + (∑ m ∈ q.support, (q.coeff m).natAbs) := by
            congr 1
            · refine (Finset.sum_subset Finset.subset_union_left (fun m _ hm => ?_)).symm
              rw [MvPolynomial.notMem_support_iff.mp hm, Int.natAbs_zero]
            · refine (Finset.sum_subset Finset.subset_union_right (fun m _ hm => ?_)).symm
              rw [MvPolynomial.notMem_support_iff.mp hm, Int.natAbs_zero]
    have p1Sm6_mvNorm1_sub (p q : MvPolynomial (Fin 6) ℤ) : p1Sm6_mvNorm1 (p - q) ≤
        p1Sm6_mvNorm1 p + p1Sm6_mvNorm1 q := by
      rw [sub_eq_add_neg]
      exact (p1Sm6_mvNorm1_add p (-q)).trans_eq (by rw [p1Sm6_mvNorm1_neg])
    have p1Sm6_mvNorm1_C (c : ℤ) : p1Sm6_mvNorm1 (MvPolynomial.C c) ≤ c.natAbs := by
      unfold p1Sm6_mvNorm1
      rw [MvPolynomial.C_apply, MvPolynomial.support_monomial]
      split_ifs
      · simp
      · rw [Finset.sum_singleton, MvPolynomial.coeff_monomial]
        simp
    have p1Sm6_mvNorm1_X (i : Fin 6) : p1Sm6_mvNorm1 (MvPolynomial.X i) = 1 := by
      unfold p1Sm6_mvNorm1
      rw [MvPolynomial.support_X, Finset.sum_singleton, MvPolynomial.coeff_X]
      simp
    have p1Sm6_natAbs_sum_le {ι : Type} (s : Finset ι) (f : ι → ℤ) :
        (∑ x ∈ s, f x).natAbs ≤ ∑ x ∈ s, (f x).natAbs := by
      classical
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha]
        exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add_left ih _)
    have p1Sm6_mvNorm1_mul (p q : MvPolynomial (Fin 6) ℤ) : p1Sm6_mvNorm1 (p * q) ≤
        p1Sm6_mvNorm1 p * p1Sm6_mvNorm1 q := by
      have hmul : p * q = ∑ a ∈ p.support, ∑ b ∈ q.support, MvPolynomial.monomial (a +
          b) (p.coeff a * q.coeff b) := by
        conv_lhs => rw [p.as_sum, q.as_sum]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl (fun a _ => ?_)
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun b _ => MvPolynomial.monomial_mul)
      unfold p1Sm6_mvNorm1
      calc
        ∑ m ∈ (p * q).support, ((p * q).coeff m).natAbs
          ≤ ∑ m ∈ (p * q).support, ∑ a ∈ p.support, ∑ b ∈ q.support,
              if a + b = m then (p.coeff a).natAbs * (q.coeff b).natAbs else 0 := by
            refine Finset.sum_le_sum (fun m _ => ?_)
            rw [hmul, MvPolynomial.coeff_sum]
            refine (p1Sm6_natAbs_sum_le _ _).trans ?_
            refine Finset.sum_le_sum (fun a _ => ?_)
            rw [MvPolynomial.coeff_sum]
            refine (p1Sm6_natAbs_sum_le _ _).trans ?_
            refine Finset.sum_le_sum (fun b _ => ?_)
            rw [MvPolynomial.coeff_monomial]
            split_ifs with h
            · rw [Int.natAbs_mul]
            · simp
        _ = ∑ a ∈ p.support, ∑ b ∈ q.support, ∑ m ∈ (p * q).support,
              if m = a + b then (p.coeff a).natAbs * (q.coeff b).natAbs else 0 := by
            simp_rw [eq_comm (a := _ + _)]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl (fun a _ => Finset.sum_comm)
        _ ≤ ∑ a ∈ p.support, ∑ b ∈ q.support, (p.coeff a).natAbs * (q.coeff b).natAbs := by
            refine Finset.sum_le_sum (fun a _ => Finset.sum_le_sum (fun b _ => ?_))
            rw [Finset.sum_ite_eq']
            split_ifs <;> simp
        _ = (∑ a ∈ p.support, (p.coeff a).natAbs) * (∑ b ∈ q.support, (q.coeff b).natAbs) := by
            simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    have p1Sm6_mvNorm1_pow (p : MvPolynomial (Fin 6) ℤ) (n : ℕ) : p1Sm6_mvNorm1 (p ^ n) ≤
        (p1Sm6_mvNorm1 p) ^ n := by
      induction n with
      | zero => simpa [pow_zero] using (p1Sm6_mvNorm1_C 1)
      | succ n ih =>
        rw [pow_succ, pow_succ]
        exact (p1Sm6_mvNorm1_mul (p ^ n) p).trans (Nat.mul_le_mul_right _ ih)
    have p1Sm6_mvNorm1_int_mul (c : ℤ) (p : MvPolynomial (Fin 6) ℤ) :
        p1Sm6_mvNorm1 (MvPolynomial.C c * p) ≤ c.natAbs * p1Sm6_mvNorm1 p :=
      (p1Sm6_mvNorm1_mul _ _).trans (Nat.mul_le_mul_right _ (p1Sm6_mvNorm1_C c))
    have p1Sm6_mvNorm1_X_pow (i : Fin 6) (k : ℕ) : p1Sm6_mvNorm1 (MvPolynomial.X i ^ k) ≤ 1 := by
      simpa [p1Sm6_mvNorm1_X] using p1Sm6_mvNorm1_pow (MvPolynomial.X i) k
    have p1Sm6_mvNorm1_q1 (q : p1Sm6_Q1) : p1Sm6_mvNorm1 (p1Sm6_q1Mv q) ≤ p1Sm6_q1Norm1 q := by
      induction q with
      | nil => simp [p1Sm6_q1Mv, p1Sm6_q1Norm1, p1Sm6_mvNorm1]
      | cons hd tl ih =>
        rcases hd with ⟨d, ⟨sg, n⟩⟩
        have hmon : p1Sm6_mvNorm1 (MvPolynomial.C (n : ℤ) * MvPolynomial.X 4 ^ d.1 *
            MvPolynomial.X 5 ^ d.2) ≤ n := by
          calc p1Sm6_mvNorm1 (MvPolynomial.C (n : ℤ) * MvPolynomial.X 4 ^ d.1 *
              MvPolynomial.X 5 ^ d.2)
              ≤ p1Sm6_mvNorm1 (MvPolynomial.C (n : ℤ) * MvPolynomial.X 4 ^ d.1) *
                p1Sm6_mvNorm1 (MvPolynomial.X 5 ^ d.2) := p1Sm6_mvNorm1_mul _ _
            _ ≤ (n * 1) * 1 :=
              Nat.mul_le_mul ((p1Sm6_mvNorm1_int_mul _ _).trans (Nat.mul_le_mul_left _
              (p1Sm6_mvNorm1_X_pow 4 d.1))) (p1Sm6_mvNorm1_X_pow 5 d.2)
            _ = n := by ring
        cases sg
        · simp only [p1Sm6_q1Mv, p1Sm6_q1Norm1]
          exact (p1Sm6_mvNorm1_add _ _).trans (Nat.add_le_add hmon ih)
        · simp only [p1Sm6_q1Mv, p1Sm6_q1Norm1]
          refine (p1Sm6_mvNorm1_add _ _).trans ?_
          rw [p1Sm6_mvNorm1_neg]
          exact Nat.add_le_add hmon ih
    have p1Sm6_mvNorm1_q2 (q : p1Sm6_Q2) : p1Sm6_mvNorm1 (p1Sm6_q2Mv q) ≤ p1Sm6_q2Norm1 q := by
      induction q with
      | nil => simp [p1Sm6_q2Mv, p1Sm6_q2Norm1, p1Sm6_mvNorm1]
      | cons hd tl ih =>
        rcases hd with ⟨d, c⟩
        simp only [p1Sm6_q2Mv, p1Sm6_q2Norm1]
        have hmon : p1Sm6_mvNorm1 (MvPolynomial.X 2 ^ d.1 * MvPolynomial.X 3 ^ d.2 *
            p1Sm6_q1Mv c) ≤ p1Sm6_q1Norm1 c := by
          calc p1Sm6_mvNorm1 (MvPolynomial.X 2 ^ d.1 * MvPolynomial.X 3 ^ d.2 * p1Sm6_q1Mv c)
              ≤ (p1Sm6_mvNorm1 (MvPolynomial.X 2 ^ d.1) * p1Sm6_mvNorm1 (MvPolynomial.X 3 ^ d.2)) *
                p1Sm6_mvNorm1 (p1Sm6_q1Mv c) :=
                (p1Sm6_mvNorm1_mul _ _).trans (Nat.mul_le_mul_right _ (p1Sm6_mvNorm1_mul _ _))
            _ ≤ (1 * 1) * p1Sm6_q1Norm1 c :=
                Nat.mul_le_mul (Nat.mul_le_mul (p1Sm6_mvNorm1_X_pow 2 d.1) (p1Sm6_mvNorm1_X_pow 3
                  d.2)) (p1Sm6_mvNorm1_q1 c)
            _ = p1Sm6_q1Norm1 c := by ring
        exact (p1Sm6_mvNorm1_add _ _).trans (Nat.add_le_add hmon ih)
    have p1Sm6_mvNorm1_q3 (q : p1Sm6_Q3) : p1Sm6_mvNorm1 (p1Sm6_q3Mv q) ≤ p1Sm6_q3Norm1 q := by
      induction q with
      | nil => simp [p1Sm6_q3Mv, p1Sm6_q3Norm1, p1Sm6_mvNorm1]
      | cons hd tl ih =>
        rcases hd with ⟨d, c⟩
        simp only [p1Sm6_q3Mv, p1Sm6_q3Norm1]
        have hmon : p1Sm6_mvNorm1 (MvPolynomial.X 0 ^ d.1 * MvPolynomial.X 1 ^ d.2 *
            p1Sm6_q2Mv c) ≤ p1Sm6_q2Norm1 c := by
          calc p1Sm6_mvNorm1 (MvPolynomial.X 0 ^ d.1 * MvPolynomial.X 1 ^ d.2 * p1Sm6_q2Mv c)
              ≤ (p1Sm6_mvNorm1 (MvPolynomial.X 0 ^ d.1) * p1Sm6_mvNorm1 (MvPolynomial.X 1 ^ d.2)) *
                p1Sm6_mvNorm1 (p1Sm6_q2Mv c) :=
                (p1Sm6_mvNorm1_mul _ _).trans (Nat.mul_le_mul_right _ (p1Sm6_mvNorm1_mul _ _))
            _ ≤ (1 * 1) * p1Sm6_q2Norm1 c :=
                Nat.mul_le_mul (Nat.mul_le_mul (p1Sm6_mvNorm1_X_pow 0 d.1) (p1Sm6_mvNorm1_X_pow 1
                  d.2)) (p1Sm6_mvNorm1_q2 c)
            _ = p1Sm6_q2Norm1 c := by ring
        exact (p1Sm6_mvNorm1_add _ _).trans (Nat.add_le_add hmon ih)
    have p1Sm6_mvDegBound_zero (d : Fin 6 → ℕ) : p1Sm6_mvDegBound d 0 := by
      intro m hm; simp at hm
    have p1Sm6_mvDegBound_C (d : Fin 6 → ℕ) (c : ℤ) : p1Sm6_mvDegBound d (MvPolynomial.C c) := by
      intro m hm i
      rw [MvPolynomial.C_apply, MvPolynomial.support_monomial] at hm
      split_ifs at hm
      · simp at hm
      · simp_all
    have p1Sm6_mvDegBound_X (d : Fin 6 → ℕ) (j : Fin 6) (hd : 1 ≤
        d j) : p1Sm6_mvDegBound d (MvPolynomial.X j) := by
      intro m hm i
      rw [MvPolynomial.support_X, Finset.mem_singleton] at hm
      subst hm
      by_cases hij : i = j
      · subst hij; simpa using hd
      · simp [Ne.symm hij]
    have p1Sm6_mvDegBound_neg {d : Fin 6 →
        ℕ} {p : MvPolynomial (Fin 6) ℤ} (hp : p1Sm6_mvDegBound d p) :
        p1Sm6_mvDegBound d (-p) := by
      intro m hm
      rw [MvPolynomial.support_neg] at hm
      exact hp m hm
    have p1Sm6_mvDegBound_add {d : Fin 6 → ℕ} {p q : MvPolynomial (Fin 6) ℤ}
        (hp : p1Sm6_mvDegBound d p) (hq : p1Sm6_mvDegBound d q) : p1Sm6_mvDegBound d (p + q) := by
      intro m hm
      rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with h | h
      · exact hp m h
      · exact hq m h
    have p1Sm6_mvDegBound_sub {d : Fin 6 → ℕ} {p q : MvPolynomial (Fin 6) ℤ}
        (hp : p1Sm6_mvDegBound d p) (hq : p1Sm6_mvDegBound d q) : p1Sm6_mvDegBound d (p - q) := by
      rw [sub_eq_add_neg]
      exact p1Sm6_mvDegBound_add hp (p1Sm6_mvDegBound_neg hq)
    have p1Sm6_mvDegBound_mul {d₁ d₂ : Fin 6 → ℕ} {p q : MvPolynomial (Fin 6) ℤ}
        (hp : p1Sm6_mvDegBound d₁ p) (hq : p1Sm6_mvDegBound d₂ q) : p1Sm6_mvDegBound (fun i => d₁ i
          + d₂ i) (p * q) := by
      intro m hm i
      have hsub := MvPolynomial.support_mul p q hm
      rcases Finset.mem_add.mp hsub with ⟨a, ha, b, hb, hab⟩
      rw [← hab, Finsupp.add_apply]
      exact Nat.add_le_add (hp a ha i) (hq b hb i)
    have p1Sm6_mvDegBound_pow {d : Fin 6 → ℕ} {p : MvPolynomial (Fin 6) ℤ} (n : ℕ)
        (hp : p1Sm6_mvDegBound d p) : p1Sm6_mvDegBound (fun i => n * d i) (p ^ n) := by
      induction n with
      | zero => simpa using p1Sm6_mvDegBound_C _ 1
      | succ n ih =>
        rw [pow_succ]
        have hmul := p1Sm6_mvDegBound_mul ih hp
        intro m hm i
        have := hmul m hm i
        linarith
    have p1Sm6_mvDegBound_mono {d₁ d₂ : Fin 6 → ℕ} {p : MvPolynomial (Fin 6) ℤ}
        (hd : ∀ i, d₁ i ≤ d₂ i) (hp : p1Sm6_mvDegBound d₁ p) : p1Sm6_mvDegBound d₂ p :=
      fun m hm i => (hp m hm i).trans (hd i)
    have p1Sm6_mvDegBound_X_pow (j : Fin 6) (k : ℕ) :
        p1Sm6_mvDegBound (fun i => if i = j then k else 0) (MvPolynomial.X j ^ k) := by
      have h1 : p1Sm6_mvDegBound (fun i => if i = j then 1 else 0) (MvPolynomial.X j) :=
        p1Sm6_mvDegBound_X _ j (by simp)
      simpa using p1Sm6_mvDegBound_pow k h1
    have p1Sm6_d6Le_sound {a b : p1Sm6_Deg6} (h : p1Sm6_d6Le a b =
        true) (i : Fin 6) : p1Sm6_d6Fn a i ≤ p1Sm6_d6Fn b i := by
      simp only [p1Sm6_d6Le, Bool.and_eq_true, Nat.ble_eq] at h
      rcases h with ⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩
      fin_cases i <;> simp [p1Sm6_d6Fn] <;> omega
    have p1Sm6_d6Fn_d6Max_left (a b : p1Sm6_Deg6) (i : Fin 6) : p1Sm6_d6Fn a i ≤
        p1Sm6_d6Fn (p1Sm6_d6Max a b) i := by
      fin_cases i <;> simp [p1Sm6_d6Fn, p1Sm6_d6Max]
    have p1Sm6_d6Fn_d6Max_right (a b : p1Sm6_Deg6) (i : Fin 6) : p1Sm6_d6Fn b i ≤
        p1Sm6_d6Fn (p1Sm6_d6Max a b) i := by
      fin_cases i <;> simp [p1Sm6_d6Fn, p1Sm6_d6Max]
    have p1Sm6_mvDegBound_q1_mul (x4 y4 s1 s2 : ℕ) (q : p1Sm6_Q1) :
        p1Sm6_mvDegBound (p1Sm6_d6Fn (p1Sm6_q1Deg x4 y4 s1 s2 q))
          (MvPolynomial.X 0 ^ x4 * MvPolynomial.X 1 ^ y4 * MvPolynomial.X 2 ^ s1 *
            MvPolynomial.X 3 ^ s2 * p1Sm6_q1Mv q) := by
      induction q with
      | nil => simp [p1Sm6_q1Mv, p1Sm6_mvDegBound_zero]
      | cons hd tl ih =>
        rcases hd with ⟨d, ⟨sg, n⟩⟩
        have hmon : p1Sm6_mvDegBound (p1Sm6_d6Fn (x4, y4, s1, s2, d.1, d.2))
            (MvPolynomial.X 0 ^ x4 * MvPolynomial.X 1 ^ y4 * MvPolynomial.X 2 ^ s1 *
              MvPolynomial.X 3 ^ s2 *
              (MvPolynomial.C (n : ℤ) * MvPolynomial.X 4 ^ d.1 * MvPolynomial.X 5 ^ d.2)) := by
          have hx0 := p1Sm6_mvDegBound_X_pow 0 x4
          have hx1 := p1Sm6_mvDegBound_X_pow 1 y4
          have hx2 := p1Sm6_mvDegBound_X_pow 2 s1
          have hx3 := p1Sm6_mvDegBound_X_pow 3 s2
          have hx4 := p1Sm6_mvDegBound_X_pow 4 d.1
          have hx5 := p1Sm6_mvDegBound_X_pow 5 d.2
          have hc := p1Sm6_mvDegBound_C (fun _ => 0) (n : ℤ)
          have h01 := p1Sm6_mvDegBound_mul hx0 hx1
          have h012 := p1Sm6_mvDegBound_mul h01 hx2
          have h0123 := p1Sm6_mvDegBound_mul h012 hx3
          have hc4 := p1Sm6_mvDegBound_mul hc hx4
          have hc45 := p1Sm6_mvDegBound_mul hc4 hx5
          have hall := p1Sm6_mvDegBound_mul h0123 hc45
          refine p1Sm6_mvDegBound_mono (fun i => ?_) hall
          fin_cases i <;> simp [p1Sm6_d6Fn]
        cases sg
        · simp only [p1Sm6_q1Mv, mul_add]
          exact p1Sm6_mvDegBound_add (p1Sm6_mvDegBound_mono (p1Sm6_d6Fn_d6Max_left _ _) hmon)
            (p1Sm6_mvDegBound_mono (p1Sm6_d6Fn_d6Max_right _ _) ih)
        · simp only [p1Sm6_q1Mv, mul_add, mul_neg]
          exact p1Sm6_mvDegBound_add (p1Sm6_mvDegBound_neg (p1Sm6_mvDegBound_mono
              (p1Sm6_d6Fn_d6Max_left _ _) hmon))
            (p1Sm6_mvDegBound_mono (p1Sm6_d6Fn_d6Max_right _ _) ih)
    have p1Sm6_mvDegBound_q2_mul (x4 y4 : ℕ) (q : p1Sm6_Q2) :
        p1Sm6_mvDegBound (p1Sm6_d6Fn (p1Sm6_q2Deg x4 y4 q)) (MvPolynomial.X 0 ^ x4 *
          MvPolynomial.X 1 ^ y4 * p1Sm6_q2Mv q) := by
      induction q with
      | nil => simp [p1Sm6_q2Mv, p1Sm6_mvDegBound_zero]
      | cons hd tl ih =>
        rcases hd with ⟨d, c⟩
        simp only [p1Sm6_q2Mv, p1Sm6_q2Deg, mul_add]
        have h1 : p1Sm6_mvDegBound (p1Sm6_d6Fn (p1Sm6_q1Deg x4 y4 d.1 d.2 c))
            (MvPolynomial.X 0 ^ x4 * MvPolynomial.X 1 ^ y4 * (MvPolynomial.X 2 ^ d.1 *
              MvPolynomial.X 3 ^ d.2 * p1Sm6_q1Mv c)) := by
          have := p1Sm6_mvDegBound_q1_mul x4 y4 d.1 d.2 c
          simpa [mul_assoc] using this
        exact p1Sm6_mvDegBound_add (p1Sm6_mvDegBound_mono (p1Sm6_d6Fn_d6Max_left _ _) h1)
            (p1Sm6_mvDegBound_mono (p1Sm6_d6Fn_d6Max_right _ _) ih)
    have p1Sm6_mvDegBound_q3 (q : p1Sm6_Q3) : p1Sm6_mvDegBound (p1Sm6_d6Fn (p1Sm6_q3Deg q))
        (p1Sm6_q3Mv q) := by
      induction q with
      | nil => simp [p1Sm6_q3Mv, p1Sm6_mvDegBound_zero]
      | cons hd tl ih =>
        rcases hd with ⟨d, c⟩
        simp only [p1Sm6_q3Mv, p1Sm6_q3Deg]
        exact p1Sm6_mvDegBound_add (p1Sm6_mvDegBound_mono (p1Sm6_d6Fn_d6Max_left _ _)
            (p1Sm6_mvDegBound_q2_mul d.1 d.2 c))
          (p1Sm6_mvDegBound_mono (p1Sm6_d6Fn_d6Max_right _ _) ih)
    have p1Sm6_nat_mixed_step {a₁ a₂ b₁ b₂ M : ℕ} (ha₁ : a₁ < M) (ha₂ : a₂ < M)
        (h : a₁ + M * b₁ = a₂ + M * b₂) : a₁ = a₂ ∧ b₁ = b₂ := by
      have hM : 0 < M := Nat.zero_lt_of_lt ha₁
      have hmod : (a₁ + M * b₁) % M = (a₂ + M * b₂) % M := congrArg (· % M) h
      rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
          Nat.mod_eq_of_lt ha₁, Nat.mod_eq_of_lt ha₂] at hmod
      refine ⟨hmod, ?_⟩
      subst hmod
      exact Nat.eq_of_mul_eq_mul_left hM (by omega)
    have p1Sm6_kronIdx_inj {M : Fin 6 → ℕ} {m₁ m₂ : Fin 6 →₀ ℕ}
        (hm₁ : ∀ i, m₁ i < M i) (hm₂ : ∀ i, m₂ i < M i)
        (h : p1Sm6_kronIdx M m₁ = p1Sm6_kronIdx M m₂) : m₁ = m₂ := by
      have hexp (m : Fin 6 →₀ ℕ) :
          p1Sm6_kronIdx M m = m 5 + M 5 * (m 4 + M 4 * (m 3 + M 3 * (m 2 + M 2 * (m 1 +
            M 1 * m 0)))) := by
        unfold p1Sm6_kronIdx
        rw [Fin.sum_univ_six]
        simp only [p1Sm6_kronW]
        ring
      rw [hexp m₁, hexp m₂] at h
      obtain ⟨h5, h⟩ := p1Sm6_nat_mixed_step (hm₁ 5) (hm₂ 5) h
      obtain ⟨h4, h⟩ := p1Sm6_nat_mixed_step (hm₁ 4) (hm₂ 4) h
      obtain ⟨h3, h⟩ := p1Sm6_nat_mixed_step (hm₁ 3) (hm₂ 3) h
      obtain ⟨h2, h⟩ := p1Sm6_nat_mixed_step (hm₁ 2) (hm₂ 2) h
      obtain ⟨h1, h0⟩ := p1Sm6_nat_mixed_step (hm₁ 1) (hm₂ 1) h
      ext i
      fin_cases i <;> assumption
    have p1Sm6_kronPt_eq_ptOf (B : ℕ) (d : p1Sm6_Deg6) :
        p1Sm6_kronPt B d =
          p1Sm6_ptOf (p1Sm6_kronX4 B d) (p1Sm6_kronY4 B d) (p1Sm6_kronS1 B d) (p1Sm6_kronS2 B d)
          (p1Sm6_kronT1 B d) (p1Sm6_kronT2 B d) := by
      ext i
      fin_cases i <;> simp [p1Sm6_kronPt, p1Sm6_ptOf, p1Sm6_kronW, p1Sm6_kronT2, p1Sm6_kronT1,
        p1Sm6_kronS2, p1Sm6_kronS1, p1Sm6_kronY4, p1Sm6_kronX4, ← pow_mul, mul_comm]
    have p1Sm6_kronecker_zero_of_mv {B : ℕ} {d : p1Sm6_Deg6} {p : MvPolynomial (Fin 6) ℤ}
        (hB : 0 < B) (hdeg : p1Sm6_mvDegBound (p1Sm6_d6Fn d) p) (hnorm : p1Sm6_mvNorm1 p < B)
        (heval : MvPolynomial.eval (p1Sm6_kronPt B d) p = 0) : p = 0 := by
      by_contra hp
      have hne : p.support.Nonempty := MvPolynomial.support_nonempty.mpr hp
      let M : Fin 6 → ℕ := ![d.1 + 1, d.2.1 + 1, d.2.2.1 + 1, d.2.2.2.1 + 1, d.2.2.2.2.1 + 1,
          d.2.2.2.2.2 + 1]
      obtain ⟨m₀, hm₀, hmin⟩ := Finset.exists_min_image p.support (p1Sm6_kronIdx M) hne
      have hm_lt : ∀ m ∈ p.support, ∀ i, m i < M i := by
        intro m hm i
        have hmi := hdeg m hm i
        fin_cases i <;> simp [M, p1Sm6_d6Fn] at hmi ⊢ <;> omega
      have hprod (m : Fin 6 →₀ ℕ) : (∏ i : Fin 6, (p1Sm6_kronPt B d i) ^ m i) =
          (B : ℤ) ^ p1Sm6_kronIdx M m := by
        unfold p1Sm6_kronIdx p1Sm6_kronPt
        simp_rw [← pow_mul]
        rw [Finset.prod_pow_eq_pow_sum]
        congr 1
        refine Finset.sum_congr rfl (fun i _ => ?_)
        change p1Sm6_kronW M i * m i = m i * p1Sm6_kronW M i
        exact mul_comm _ _
      have heval_sum : MvPolynomial.eval (p1Sm6_kronPt B d) p =
          ∑ m ∈ p.support, p.coeff m * (B : ℤ) ^ p1Sm6_kronIdx M m := by
        rw [MvPolynomial.eval_eq']
        refine Finset.sum_congr rfl (fun m _ => ?_)
        congr 1
        exact hprod m
      have hdvd_sum : (B : ℤ) ^ (p1Sm6_kronIdx M m₀ + 1) ∣
          ∑ m ∈ p.support.erase m₀, p.coeff m * (B : ℤ) ^ p1Sm6_kronIdx M m := by
        refine Finset.dvd_sum (fun m hm => ?_)
        rcases Finset.mem_erase.mp hm with ⟨hm_ne, hm_sup⟩
        have hk_ne : p1Sm6_kronIdx M m ≠ p1Sm6_kronIdx M m₀ := fun h =>
          hm_ne (p1Sm6_kronIdx_inj (hm_lt m hm_sup) (hm_lt m₀ hm₀) h)
        have hk_le : p1Sm6_kronIdx M m₀ ≤ p1Sm6_kronIdx M m := hmin m hm_sup
        have hk_succ : p1Sm6_kronIdx M m₀ + 1 ≤ p1Sm6_kronIdx M m :=
            Nat.lt_of_le_of_ne hk_le (Ne.symm hk_ne)
        exact dvd_mul_of_dvd_right (pow_dvd_pow (B : ℤ) hk_succ) _
      have he_sum := Finset.add_sum_erase p.support (fun m => p.coeff m *
          (B : ℤ) ^ p1Sm6_kronIdx M m) hm₀
      have hsplit : p.coeff m₀ * (B : ℤ) ^ p1Sm6_kronIdx M m₀ +
          ∑ m ∈ p.support.erase m₀, p.coeff m * (B : ℤ) ^ p1Sm6_kronIdx M m = 0 :=
        he_sum.trans (heval_sum.symm.trans heval)
      have hdvd_m0 : (B : ℤ) ^ (p1Sm6_kronIdx M m₀ + 1) ∣ p.coeff m₀ *
          (B : ℤ) ^ p1Sm6_kronIdx M m₀ := by
        have hneg : p.coeff m₀ * (B : ℤ) ^ p1Sm6_kronIdx M m₀ =
            -(∑ m ∈ p.support.erase m₀, p.coeff m * (B : ℤ) ^ p1Sm6_kronIdx M m) := by linarith
        rw [hneg]
        exact hdvd_sum.neg_right
      have hdvd : (B : ℤ) ∣ p.coeff m₀ := by
        rw [pow_succ', mul_comm (B : ℤ)] at hdvd_m0
        have hpow_ne : (B : ℤ) ^ p1Sm6_kronIdx M m₀ ≠ 0 :=
            pow_ne_zero _ (Int.natCast_ne_zero.mpr hB.ne')
        rcases hdvd_m0 with ⟨q, hq⟩
        refine ⟨q, ?_⟩
        apply mul_right_cancel₀ hpow_ne
        linarith
      have hc_ne : p.coeff m₀ ≠ 0 := MvPolynomial.mem_support_iff.mp hm₀
      have hc_le : (p.coeff m₀).natAbs ≤ p1Sm6_mvNorm1 p :=
        Finset.single_le_sum (f := fun m => (p.coeff m).natAbs) (fun _ _ => Nat.zero_le _) hm₀
      have hdvd_nat : B ∣ (p.coeff m₀).natAbs := Int.natCast_dvd.mp hdvd
      have hB_le_nat : B ≤ (p.coeff m₀).natAbs := Nat.le_of_dvd (Int.natAbs_pos.mpr hc_ne) hdvd_nat
      omega
    have p1Sm6_pcEq_sound {B : ℕ} {D : p1Sm6_Deg6} {a b : p1Sm6_PC} {ma mb : MvPolynomial (Fin 6) ℤ}
        (hB : 0 < B)
        (ha : p1Sm6_PCInv (p1Sm6_kronX4 B D) (p1Sm6_kronY4 B D) (p1Sm6_kronS1 B D) (p1Sm6_kronS2 B
          D) (p1Sm6_kronT1 B D) (p1Sm6_kronT2 B D) a ma)
        (hb : p1Sm6_PCInv (p1Sm6_kronX4 B D) (p1Sm6_kronY4 B D) (p1Sm6_kronS1 B D) (p1Sm6_kronS2 B
          D) (p1Sm6_kronT1 B D) (p1Sm6_kronT2 B D) b mb)
        (hchk : p1Sm6_pcEqB D B a b = true) : ma = mb := by
      simp only [p1Sm6_pcEqB, Bool.and_eq_true, Nat.blt_eq] at hchk
      rcases hchk with ⟨⟨⟨hd1, hd2⟩, hnorm⟩, hnn⟩
      have hsub_deg : p1Sm6_mvDegBound (p1Sm6_d6Fn D) (ma - mb) :=
        p1Sm6_mvDegBound_sub (p1Sm6_mvDegBound_mono (p1Sm6_d6Le_sound hd1) ha.2.1)
          (p1Sm6_mvDegBound_mono (p1Sm6_d6Le_sound hd2) hb.2.1)
      have hsub_norm : p1Sm6_mvNorm1 (ma - mb) < B :=
        (p1Sm6_mvNorm1_sub ma mb).trans_lt ((Nat.add_le_add ha.2.2 hb.2.2).trans_lt hnorm)
      have hsub_eval : MvPolynomial.eval (p1Sm6_kronPt B D) (ma - mb) = 0 := by
        rw [p1Sm6_kronPt_eq_ptOf B D]
        rw [map_sub, ← ha.1, ← hb.1, p1Sm6_nnEq_sound hnn, sub_self]
      exact sub_eq_zero.mp (p1Sm6_kronecker_zero_of_mv hB hsub_deg hsub_norm hsub_eval)
    have p1Sm6_pcOps_mvOps_rel (x4 y4 s1 s2 t1 t2 : ℕ) :
        p1Sm6_POpsRel (p1Sm6_PCInv x4 y4 s1 s2 t1 t2) (p1Sm6_pcOps x4 y4 s1 s2 t1 t2) p1Sm6_mvOps :=
          by
      refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩
      · intro n
        refine ⟨?_, p1Sm6_mvDegBound_C _ _, (p1Sm6_mvNorm1_C (n : ℤ)).trans (Nat.le_refl _)⟩
        change p1Sm6_nnInt (n, 0) =
            MvPolynomial.eval (p1Sm6_ptOf x4 y4 s1 s2 t1 t2) (MvPolynomial.C (n : ℤ))
        simp only [p1Sm6_nnInt, Int.ofNat_zero, sub_zero, MvPolynomial.eval_C]
      · intro n
        refine ⟨?_, p1Sm6_mvDegBound_neg (p1Sm6_mvDegBound_C _ _), ?_⟩
        · change p1Sm6_nnInt (0, n) =
            MvPolynomial.eval (p1Sm6_ptOf x4 y4 s1 s2 t1 t2) (-MvPolynomial.C (n : ℤ))
          simp only [p1Sm6_nnInt, Int.ofNat_zero, zero_sub, map_neg, MvPolynomial.eval_C]
        · change p1Sm6_mvNorm1 (-MvPolynomial.C (n : ℤ)) ≤ n
          rw [p1Sm6_mvNorm1_neg]; exact (p1Sm6_mvNorm1_C (n : ℤ)).trans (by simp)
      · refine ⟨?_, p1Sm6_mvDegBound_X _ 0
          (by simp [p1Sm6_pcOps, p1Sm6_POps.v0, p1Sm6_d6Fn]), (p1Sm6_mvNorm1_X 0).le⟩
        change p1Sm6_nnInt (x4, 0) =
            MvPolynomial.eval (p1Sm6_ptOf x4 y4 s1 s2 t1 t2) (MvPolynomial.X 0)
        simp [p1Sm6_nnInt, MvPolynomial.eval_X, p1Sm6_ptOf]
      · refine ⟨?_, p1Sm6_mvDegBound_X _ 1
          (by simp [p1Sm6_pcOps, p1Sm6_POps.v1, p1Sm6_d6Fn]), (p1Sm6_mvNorm1_X 1).le⟩
        change p1Sm6_nnInt (y4, 0) =
            MvPolynomial.eval (p1Sm6_ptOf x4 y4 s1 s2 t1 t2) (MvPolynomial.X 1)
        simp [p1Sm6_nnInt, MvPolynomial.eval_X, p1Sm6_ptOf]
      · refine ⟨?_, p1Sm6_mvDegBound_X _ 2
          (by simp [p1Sm6_pcOps, p1Sm6_POps.v2, p1Sm6_d6Fn]), (p1Sm6_mvNorm1_X 2).le⟩
        change p1Sm6_nnInt (s1, 0) =
            MvPolynomial.eval (p1Sm6_ptOf x4 y4 s1 s2 t1 t2) (MvPolynomial.X 2)
        simp [p1Sm6_nnInt, MvPolynomial.eval_X, p1Sm6_ptOf]
      · refine ⟨?_, p1Sm6_mvDegBound_X _ 3
          (by simp [p1Sm6_pcOps, p1Sm6_POps.v3, p1Sm6_d6Fn]), (p1Sm6_mvNorm1_X 3).le⟩
        change p1Sm6_nnInt (s2, 0) =
            MvPolynomial.eval (p1Sm6_ptOf x4 y4 s1 s2 t1 t2) (MvPolynomial.X 3)
        simp [p1Sm6_nnInt, MvPolynomial.eval_X, p1Sm6_ptOf]
      · refine ⟨?_, p1Sm6_mvDegBound_X _ 4
          (by simp [p1Sm6_pcOps, p1Sm6_POps.v4, p1Sm6_d6Fn]), (p1Sm6_mvNorm1_X 4).le⟩
        change p1Sm6_nnInt (t1, 0) =
            MvPolynomial.eval (p1Sm6_ptOf x4 y4 s1 s2 t1 t2) (MvPolynomial.X 4)
        simp [p1Sm6_nnInt, MvPolynomial.eval_X, p1Sm6_ptOf]
      · refine ⟨?_, p1Sm6_mvDegBound_X _ 5
          (by simp [p1Sm6_pcOps, p1Sm6_POps.v5, p1Sm6_d6Fn]), (p1Sm6_mvNorm1_X 5).le⟩
        change p1Sm6_nnInt (t2, 0) =
            MvPolynomial.eval (p1Sm6_ptOf x4 y4 s1 s2 t1 t2) (MvPolynomial.X 5)
        simp [p1Sm6_nnInt, MvPolynomial.eval_X, p1Sm6_ptOf]
      · intro q; exact ⟨p1Sm6_nnInt_evalQ3 x4 y4 s1 s2 t1 t2 q, p1Sm6_mvDegBound_q3 q,
          p1Sm6_mvNorm1_q3 q⟩
      · intro a b ha
        refine ⟨?_, p1Sm6_mvDegBound_neg ha.2.1, (p1Sm6_mvNorm1_neg _).trans_le ha.2.2⟩
        change p1Sm6_nnInt (p1Sm6_nnNeg a.1) = MvPolynomial.eval (p1Sm6_ptOf x4 y4 s1 s2 t1 t2) (-b)
        rw [p1Sm6_nnInt_neg, ha.1, map_neg]
      · intro a₁ a₂ b₁ b₂ h₁ h₂
        refine ⟨?_,
            p1Sm6_mvDegBound_add (p1Sm6_mvDegBound_mono (p1Sm6_d6Fn_d6Max_left _ _) h₁.2.1)
            (p1Sm6_mvDegBound_mono (p1Sm6_d6Fn_d6Max_right _ _) h₂.2.1),
            (p1Sm6_mvNorm1_add _ _).trans (Nat.add_le_add h₁.2.2 h₂.2.2)⟩
        change p1Sm6_nnInt (p1Sm6_nnAdd a₁.1 a₂.1) =
            MvPolynomial.eval (p1Sm6_ptOf x4 y4 s1 s2 t1 t2) (b₁ + b₂)
        rw [p1Sm6_nnInt_add, h₁.1, h₂.1, map_add]
      · intro a₁ a₂ b₁ b₂ h₁ h₂
        refine ⟨?_,
            p1Sm6_mvDegBound_sub (p1Sm6_mvDegBound_mono (p1Sm6_d6Fn_d6Max_left _ _) h₁.2.1)
            (p1Sm6_mvDegBound_mono (p1Sm6_d6Fn_d6Max_right _ _) h₂.2.1),
            (p1Sm6_mvNorm1_sub _ _).trans (Nat.add_le_add h₁.2.2 h₂.2.2)⟩
        change p1Sm6_nnInt (p1Sm6_nnSub a₁.1 a₂.1) =
            MvPolynomial.eval (p1Sm6_ptOf x4 y4 s1 s2 t1 t2) (b₁ - b₂)
        rw [p1Sm6_nnInt_sub, h₁.1, h₂.1, map_sub]
      · intro a₁ a₂ b₁ b₂ h₁ h₂
        refine ⟨?_, p1Sm6_mvDegBound_mono (fun i => by
            fin_cases i <;> simp [p1Sm6_pcOps, p1Sm6_POps.mul, p1Sm6_d6Fn,
              p1Sm6_d6Add]) (p1Sm6_mvDegBound_mul h₁.2.1 h₂.2.1),
              (p1Sm6_mvNorm1_mul _ _).trans (Nat.mul_le_mul h₁.2.2 h₂.2.2)⟩
        change p1Sm6_nnInt (p1Sm6_nnMul a₁.1 a₂.1) =
            MvPolynomial.eval (p1Sm6_ptOf x4 y4 s1 s2 t1 t2) (b₁ * b₂)
        rw [p1Sm6_nnInt_mul, h₁.1, h₂.1, map_mul]
      · intro c a b ha
        refine ⟨?_, p1Sm6_mvDegBound_mono (fun i => by
            simp [p1Sm6_pcOps,
                p1Sm6_POps.scP]) (p1Sm6_mvDegBound_mul (p1Sm6_mvDegBound_C (fun _ => 0) (c : ℤ))
                ha.2.1), ?_⟩
        · change p1Sm6_nnInt (p1Sm6_nnScP c a.1) =
            MvPolynomial.eval (p1Sm6_ptOf x4 y4 s1 s2 t1 t2) (MvPolynomial.C (c : ℤ) * b)
          rw [p1Sm6_nnInt_scP, ha.1, map_mul, MvPolynomial.eval_C]
        · change p1Sm6_mvNorm1 (MvPolynomial.C (c : ℤ) * b) ≤ c * a.2.2
          exact (p1Sm6_mvNorm1_int_mul (c : ℤ) b).trans
              (by simp only [Int.natAbs_natCast]; exact Nat.mul_le_mul_left c ha.2.2)
      · intro c a b ha
        refine ⟨?_, p1Sm6_mvDegBound_neg (p1Sm6_mvDegBound_mono (fun i => by
            simp [p1Sm6_pcOps,
                p1Sm6_POps.scN]) (p1Sm6_mvDegBound_mul (p1Sm6_mvDegBound_C (fun _ => 0) (c : ℤ))
                ha.2.1)), ?_⟩
        · change p1Sm6_nnInt (p1Sm6_nnScN c a.1) =
            MvPolynomial.eval (p1Sm6_ptOf x4 y4 s1 s2 t1 t2) (-(MvPolynomial.C (c : ℤ) * b))
          rw [p1Sm6_nnInt_scN, ha.1, map_neg, map_mul, MvPolynomial.eval_C]
        · change p1Sm6_mvNorm1 (-(MvPolynomial.C (c : ℤ) * b)) ≤ c * a.2.2
          rw [p1Sm6_mvNorm1_neg]
          exact (p1Sm6_mvNorm1_int_mul (c : ℤ) b).trans
              (by simp only [Int.natAbs_natCast]; exact Nat.mul_le_mul_left c ha.2.2)
      · intro a b n ha
        refine ⟨?_, p1Sm6_mvDegBound_mono (fun i => by
            fin_cases i <;> simp [p1Sm6_pcOps, p1Sm6_POps.pow, p1Sm6_d6Fn,
              p1Sm6_d6Scale]) (p1Sm6_mvDegBound_pow n ha.2.1),
              (p1Sm6_mvNorm1_pow _ _).trans (Nat.pow_le_pow_left ha.2.2 n)⟩
        change p1Sm6_nnInt (p1Sm6_nnPow a.1 n) =
            MvPolynomial.eval (p1Sm6_ptOf x4 y4 s1 s2 t1 t2) (b ^ n)
        rw [p1Sm6_nnInt_pow, ha.1, map_pow]
    have p1Sm6_mvOps_ratOps_rel (x4 y4 s1 s2 t1 t2 : ℚ) :
        p1Sm6_POpsRel (fun p q => MvPolynomial.aeval ![x4, y4, s1, s2, t1, t2] p =
          q) p1Sm6_mvOps (p1Sm6_ratOps x4 y4 s1 s2 t1 t2) := by
      refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩
      · intro n; change MvPolynomial.aeval ![x4, y4, s1, s2, t1, t2] (MvPolynomial.C (n : ℤ)) =
          (n : ℚ); simp
      · intro n; change MvPolynomial.aeval ![x4, y4, s1, s2, t1, t2] (-MvPolynomial.C (n : ℤ)) =
          -(n : ℚ); simp
      · change MvPolynomial.aeval ![x4, y4, s1, s2, t1, t2] (MvPolynomial.X 0) = x4; simp
      · change MvPolynomial.aeval ![x4, y4, s1, s2, t1, t2] (MvPolynomial.X 1) = y4; simp
      · change MvPolynomial.aeval ![x4, y4, s1, s2, t1, t2] (MvPolynomial.X 2) = s1; simp
      · change MvPolynomial.aeval ![x4, y4, s1, s2, t1, t2] (MvPolynomial.X 3) = s2; simp
      · change MvPolynomial.aeval ![x4, y4, s1, s2, t1, t2] (MvPolynomial.X 4) = t1; simp
      · change MvPolynomial.aeval ![x4, y4, s1, s2, t1, t2] (MvPolynomial.X 5) = t2; simp
      · intro _; rfl
      · intro a b ha; change MvPolynomial.aeval ![x4, y4, s1, s2, t1, t2] (-a) =
          -b; rw [map_neg, ha]
      · intro a₁ a₂ b₁ b₂ ha hb; change MvPolynomial.aeval ![x4, y4, s1, s2, t1, t2] (a₁ + a₂) =
          b₁ + b₂; rw [map_add, ha, hb]
      · intro a₁ a₂ b₁ b₂ ha hb; change MvPolynomial.aeval ![x4, y4, s1, s2, t1, t2] (a₁ - a₂) =
          b₁ - b₂; rw [map_sub, ha, hb]
      · intro a₁ a₂ b₁ b₂ ha hb; change MvPolynomial.aeval ![x4, y4, s1, s2, t1, t2] (a₁ * a₂) =
          b₁ * b₂; rw [map_mul, ha, hb]
      · intro c a b ha; change MvPolynomial.aeval ![x4, y4, s1, s2, t1,
          t2] (MvPolynomial.C (c : ℤ) * a) = (c : ℚ) * b; simp [ha]
      · intro c a b ha; change MvPolynomial.aeval ![x4, y4, s1, s2, t1,
          t2] (-(MvPolynomial.C (c : ℤ) * a)) = -((c : ℚ) * b); simp [ha]
      · intro a b n ha; change MvPolynomial.aeval ![x4, y4, s1, s2, t1, t2] (a ^ n) =
          b ^ n; rw [map_pow, ha]
    have p1Sm6_opBData_rel {α β : Type} {R : α → β →
        Prop} {A : p1Sm6_POps α} {B : p1Sm6_POps β} (h : p1Sm6_POpsRel R A B)
        {k4a k2a k3a k4b k2b k3b} (h4 : R k4a k4b) (h2 : R k2a k2b) (h3 : R k3a k3b) :
        let pa := p1Sm6_opBData A k4a k2a k3a
        let pb := p1Sm6_opBData B k4b k2b k3b
        R pa.1 pb.1 ∧ R pa.2.1 pb.2.1 ∧ R pa.2.2 pb.2.2 := by
      have hs1 : R (p1Sm6_opBData A k4a k2a k3a).1 (p1Sm6_opBData B k4b k2b k3b).1 :=
        h.2.2.2.2.1 5 (h.2.2.1.2.2.1 h4 (h.2.2.2.1 h2 (h.2.2.1.2.2.2 (h.2.2.1.2.2.2 (h.2.2.2.2.2.2 2
          h2) h3) (h.1.1 5))))
      refine ⟨hs1, ?_, ?_⟩
      · exact h.2.2.1.2.2.2 (h.2.2.1.2.2.1 (h.2.2.1.2.2.2 (h.2.2.2.2.1 5 (h.2.2.2.2.2.2 4 h2))
          (h.2.2.2.1 (h.2.2.1.2.2.1 (h.2.2.2.2.1 15 h3) (h.1.1 25)) (h.2.2.2.2.2.2 2 h2)))
          (h.2.2.1.2.2.1 (h.2.2.2.2.1 5 (h.2.2.2.2.2.2 2 h3)) (h.2.2.1.2.2.1 (h.2.2.2.2.1 25 h3)
            (h.1.1 20)))) (h.2.2.2.1 h2 hs1)
      · exact h.2.2.1.2.2.1 (h.2.2.1.2.2.1 (h.2.2.1.2.2.1 (h.2.2.2.2.2.1 5 (h.2.2.2.1 h3
          (h.2.2.2.2.2.2 3 h2)))
          (h.2.2.2.1 (h.2.2.1.2.2.1 (h.2.2.2.2.1 10 (h.2.2.2.2.2.2 2 h3)) (h.2.2.2.2.1 25 h3)) h2))
            (h.1.1 25)) (h.2.2.2.1 h3 hs1)
    have p1Sm6_opTwoElim_rel {α β : Type} {R : α → β →
        Prop} {A : p1Sm6_POps α} {B : p1Sm6_POps β} (h : p1Sm6_POpsRel R A B)
        {sq1a mid2a sq0a A1a A0a C1a C0a sq1b mid2b sq0b A1b A0b C1b C0b}
        (hsq1 : R sq1a sq1b) (hmid2 : R mid2a mid2b) (hsq0 : R sq0a sq0b)
        (hA1 : R A1a A1b) (hA0 : R A0a A0b) (hC1 : R C1a C1b) (hC0 : R C0a C0b) :
        R (p1Sm6_opTwoElim A sq1a mid2a sq0a A1a A0a C1a C0a) (p1Sm6_opTwoElim B sq1b mid2b sq0b A1b
          A0b C1b C0b) :=
      h.2.2.1.2.2.1 (h.2.2.1.2.2.1 (h.2.2.2.2.1 2 (h.2.2.2.1 (h.2.2.2.1 hA1 hC1) hsq1))
        (h.2.2.2.1 (h.2.2.1.2.2.1 (h.2.2.2.1 hA1 hC0) (h.2.2.2.1 hA0 hC1)) hmid2))
        (h.2.2.2.2.1 2 (h.2.2.2.1 (h.2.2.2.1 hA0 hC0) hsq0))
    have p1Sm6_opFel_rel {α β : Type} {R : α → β →
        Prop} {A : p1Sm6_POps α} {B : p1Sm6_POps β} (h : p1Sm6_POpsRel R A B)
        {b11a b10a b00a d11a d10a d00a b11b b10b b00b d11b d10b d00b}
        {p11a p10a p01a p00a p11b p10b p01b p00b}
        {q11a q10a q01a q00a q11b q10b q01b q00b}
        (hb11 : R b11a b11b) (hb10 : R b10a b10b) (hb00 : R b00a b00b)
        (hd11 : R d11a d11b) (hd10 : R d10a d10b) (hd00 : R d00a d00b)
        (hP11 : R p11a p11b) (hP10 : R p10a p10b) (hP01 : R p01a p01b) (hP00 : R p00a p00b)
        (hQ11 : R q11a q11b) (hQ10 : R q10a q10b) (hQ01 : R q01a q01b) (hQ00 : R q00a q00b) :
        R (p1Sm6_opFel A b11a b10a b00a d11a d10a d00a (p11a, p10a, p01a, p00a) (q11a, q10a, q01a,
          q00a))
          (p1Sm6_opFel B b11b b10b b00b d11b d10b d00b (p11b, p10b, p01b, p00b) (q11b, q10b, q01b,
            q00b)) := by
      dsimp only [p1Sm6_opFel]
      refine h.2.2.1.2.2.1 (h.2.2.1.2.2.1 ?_ ?_) ?_
      · exact h.2.2.2.1 hb11 (h.2.2.1.2.2.1 (h.2.2.1.2.2.1 (h.2.2.2.1 hd11 (h.2.2.2.1 hP11 hQ11))
          (h.2.2.2.1 hd10 (h.2.2.1.2.2.1 (h.2.2.2.1 hP11 hQ10) (h.2.2.2.1 hP10 hQ11)))) (h.2.2.2.1
            hd00 (h.2.2.2.1 hP10 hQ10)))
      · exact h.2.2.2.1 hb10 (h.2.2.1.2.2.1 (h.2.2.1.2.2.1 (h.2.2.2.1 hd11 (h.2.2.1.2.2.1 (h.2.2.2.1
          hP11 hQ01) (h.2.2.2.1 hP01 hQ11)))
          (h.2.2.2.1 hd10 (h.2.2.1.2.2.1 (h.2.2.1.2.2.1 (h.2.2.2.1 hP11 hQ00) (h.2.2.2.1 hP10 hQ01))
            (h.2.2.1.2.2.1 (h.2.2.2.1 hP01 hQ10) (h.2.2.2.1 hP00 hQ11)))))
          (h.2.2.2.1 hd00 (h.2.2.1.2.2.1 (h.2.2.2.1 hP10 hQ00) (h.2.2.2.1 hP00 hQ10))))
      · exact h.2.2.2.1 hb00 (h.2.2.1.2.2.1 (h.2.2.1.2.2.1 (h.2.2.2.1 hd11 (h.2.2.2.1 hP01 hQ01))
          (h.2.2.2.1 hd10 (h.2.2.1.2.2.1 (h.2.2.2.1 hP01 hQ00) (h.2.2.2.1 hP00 hQ01)))) (h.2.2.2.1
            hd00 (h.2.2.2.1 hP00 hQ00)))
    have p1Sm6_opVX_rel {α β : Type} {R : α → β →
        Prop} {A : p1Sm6_POps α} {B : p1Sm6_POps β} (h : p1Sm6_POpsRel R A B) (t : ℕ) :
        R (p1Sm6_opVX A t) (p1Sm6_opVX B t) := by
      rcases t with _ | _ | _ | t
      · exact h.1.1 1
      · exact h.2.1.1
      · exact h.2.1.2.1
      · exact h.1.2.2.1
    have p1Sm6_opVY_rel {α β : Type} {R : α → β →
        Prop} {A : p1Sm6_POps α} {B : p1Sm6_POps β} (h : p1Sm6_POpsRel R A B) (t : ℕ) :
        R (p1Sm6_opVY A t) (p1Sm6_opVY B t) := by
      rcases t with _ | _ | _ | t
      · exact h.1.1 1
      · exact h.2.1.2.2.1
      · exact h.2.1.2.2.2
      · exact h.1.2.2.2
    have p1Sm6_opPS_rel {α β : Type} {R : α → β →
        Prop} {A : p1Sm6_POps α} {B : p1Sm6_POps β} (h : p1Sm6_POpsRel R A B) (a b c d : ℕ) :
        R (p1Sm6_opPS A a b c d) (p1Sm6_opPS B a b c d) :=
      h.2.2.1.2.2.1 (h.2.2.2.1 (h.2.2.2.1 (p1Sm6_opVX_rel h a) (p1Sm6_opVX_rel h b)) (h.2.2.2.1
        (p1Sm6_opVY_rel h c) (p1Sm6_opVY_rel h d)))
        (h.2.2.2.1 (h.2.2.2.1 (p1Sm6_opVX_rel h c) (p1Sm6_opVX_rel h d)) (h.2.2.2.1 (p1Sm6_opVY_rel
          h a) (p1Sm6_opVY_rel h b)))
    have p1Sm6_opPD_rel {α β : Type} {R : α → β →
        Prop} {A : p1Sm6_POps α} {B : p1Sm6_POps β} (h : p1Sm6_POpsRel R A B) (a b : ℕ) :
        R (p1Sm6_opPD A a b) (p1Sm6_opPD B a b) :=
      h.2.2.2.1 (h.2.2.2.1 (p1Sm6_opVX_rel h a) (p1Sm6_opVX_rel h b)) (h.2.2.2.1 (p1Sm6_opVY_rel h
        a) (p1Sm6_opVY_rel h b))
    have p1Sm6_opB11m_rel {α β : Type} {R : α → β →
        Prop} {A : p1Sm6_POps α} {B : p1Sm6_POps β} (h : p1Sm6_POpsRel R A B) :
        R (p1Sm6_opB11m A) (p1Sm6_opB11m B) := by
      dsimp only [p1Sm6_opB11m]
      repeat
        first
        | exact p1Sm6_opPS_rel h _ _ _ _
        | exact p1Sm6_opPD_rel h _ _
        | apply h.2.2.1.2.2.1
        | apply h.2.2.1.2.2.2
        | apply h.2.2.2.2.1
        | apply h.2.2.2.2.2.1
    have p1Sm6_opB12m_rel {α β : Type} {R : α → β →
        Prop} {A : p1Sm6_POps α} {B : p1Sm6_POps β} (h : p1Sm6_POpsRel R A B) :
        R (p1Sm6_opB12m A) (p1Sm6_opB12m B) := by
      dsimp only [p1Sm6_opB12m]
      repeat
        first
        | exact p1Sm6_opPS_rel h _ _ _ _
        | exact p1Sm6_opPD_rel h _ _
        | apply h.2.2.1.2.2.1
        | apply h.2.2.2.2.1
        | apply h.2.2.2.2.2.1
    have p1Sm6_opB13m_rel {α β : Type} {R : α → β →
        Prop} {A : p1Sm6_POps α} {B : p1Sm6_POps β} (h : p1Sm6_POpsRel R A B) :
        R (p1Sm6_opB13m A) (p1Sm6_opB13m B) := by
      dsimp only [p1Sm6_opB13m]
      repeat
        first
        | exact p1Sm6_opPS_rel h _ _ _ _
        | exact p1Sm6_opPD_rel h _ _
        | apply h.2.2.1.2.2.1
        | apply h.2.2.2.2.1
        | apply h.2.2.2.2.2.1
    have p1Sm6_opB22m_rel {α β : Type} {R : α → β →
        Prop} {A : p1Sm6_POps α} {B : p1Sm6_POps β} (h : p1Sm6_POpsRel R A B) :
        R (p1Sm6_opB22m A) (p1Sm6_opB22m B) := by
      dsimp only [p1Sm6_opB22m]
      repeat
        first
        | exact p1Sm6_opPS_rel h _ _ _ _
        | exact p1Sm6_opPD_rel h _ _
        | apply h.2.2.1.2.2.1
        | apply h.2.2.2.2.1
        | apply h.2.2.2.2.2.1
    have p1Sm6_opB23m_rel {α β : Type} {R : α → β →
        Prop} {A : p1Sm6_POps α} {B : p1Sm6_POps β} (h : p1Sm6_POpsRel R A B) :
        R (p1Sm6_opB23m A) (p1Sm6_opB23m B) := by
      dsimp only [p1Sm6_opB23m]
      repeat
        first
        | exact p1Sm6_opPS_rel h _ _ _ _
        | exact p1Sm6_opPD_rel h _ _
        | apply h.2.2.1.2.2.1
        | apply h.2.2.2.2.1
        | apply h.2.2.2.2.2.1
    have p1Sm6_opB33m_rel {α β : Type} {R : α → β →
        Prop} {A : p1Sm6_POps α} {B : p1Sm6_POps β} (h : p1Sm6_POpsRel R A B) :
        R (p1Sm6_opB33m A) (p1Sm6_opB33m B) := by
      dsimp only [p1Sm6_opB33m]
      repeat
        first
        | exact p1Sm6_opPS_rel h _ _ _ _
        | exact p1Sm6_opPD_rel h _ _
        | apply h.2.2.1.2.2.1
        | apply h.2.2.2.2.1
        | apply h.2.2.2.2.2.1
    have p1Sm6_evalSmallDefsOf_rel {α β : Type} {Rel : α → β →
        Prop} {A : p1Sm6_POps α} {B : p1Sm6_POps β}
        (h : p1Sm6_POpsRel Rel A B) : p1Sm6_SmallDefsRel Rel (p1Sm6_evalSmallDefsOf A)
          (p1Sm6_evalSmallDefsOf B) := by
      have hb := p1Sm6_opBData_rel h h.1.2.2.1 h.2.1.1 h.2.1.2.1
      have hd := p1Sm6_opBData_rel h h.1.2.2.2 h.2.1.2.2.1 h.2.1.2.2.2
      have hal1 := h.2.2.1.2.2.2 h.2.1.1 h.2.1.2.2.1
      have hal0 :=
          h.2.2.1.2.2.2 h.2.1.2.2.2 h.2.1.2.1
      have hR :=
          h.2.2.1.2.2.1 (h.2.2.1.2.2.1 (h.2.2.2.1 (h.2.2.2.2.2.2 2 hal1) h.2.1.2.1) (h.2.2.2.1
          (h.2.2.2.1 hal1 hal0) h.2.1.1)) (h.2.2.2.2.2.2 2 hal0)
      have hE1 := h.2.2.1.2.2.1 h.2.1.1 h.2.1.2.2.1
      have hE2 :=
          h.2.2.1.2.2.1 (h.2.2.1.2.2.1 h.2.1.2.1 h.2.1.2.2.2) (h.2.2.2.1 h.2.1.1 h.2.1.2.2.1)
      have hc3b1 := hal0; have hc3b0 := h.2.2.1.2.1 hal1
      have hcu0b1 := h.2.2.2.1 hal1 h.2.1.2.1
      have hcu0b0 :=
          h.2.2.1.2.2.1 (h.2.2.2.1 hal1 h.2.1.1) hal0
      have hc2b1 := h.2.2.1.2.2.2 hcu0b1 (h.2.2.2.1 h.2.1.2.2.1 hc3b1)
      have hc2b0 :=
          h.2.2.1.2.2.2 hcu0b0 (h.2.2.2.1 h.2.1.2.2.1 hc3b0)
      have hc1b1 :=
          h.2.2.1.2.2.2 (h.2.2.2.1 h.2.1.2.2.2 hc3b1) (h.2.2.2.1 h.2.1.2.2.1 hcu0b1)
      have hc1b0 :=
          h.2.2.1.2.2.2 (h.2.2.2.1 h.2.1.2.2.2 hc3b0) (h.2.2.2.1 h.2.1.2.2.1 hcu0b0)
      have hc3d1 := h.2.2.1.2.1 hal0; have hc3d0 := hal1
      have hcu0d1 := h.2.2.1.2.1 (h.2.2.2.1 hal1 h.2.1.2.2.2)
      have hcu0d0 :=
          h.2.2.1.2.1 (h.2.2.1.2.2.1 (h.2.2.2.1 hal1 h.2.1.2.2.1) hal0)
      have hc2d1 := h.2.2.1.2.2.2 hcu0d1 (h.2.2.2.1 h.2.1.1 hc3d1)
      have hc2d0 :=
          h.2.2.1.2.2.2 hcu0d0 (h.2.2.2.1 h.2.1.1 hc3d0)
      have hc1d1 :=
          h.2.2.1.2.2.2 (h.2.2.2.1 h.2.1.2.1 hc3d1) (h.2.2.2.1 h.2.1.1 hcu0d1)
      have hc1d0 :=
          h.2.2.1.2.2.2 (h.2.2.2.1 h.2.1.2.1 hc3d0) (h.2.2.2.1 h.2.1.1 hcu0d0)
      have htwoM1 :=
          h.2.2.1.2.2.1 (p1Sm6_opTwoElim_rel h hb.1 hb.2.1 hb.2.2 hc3b1 hc3b0 hc3b1 hc3b0)
        (p1Sm6_opTwoElim_rel h hd.1 hd.2.1 hd.2.2 hc3d1 hc3d0 hc3d1 hc3d0)
      have htwoM2 := h.2.2.1.2.2.2 (h.2.2.1.2.2.2 (h.2.2.2.2.1 10 (h.2.2.2.2.2.2 2 hR))
        (h.2.2.2.2.1 2 (h.2.2.1.2.2.1 (p1Sm6_opTwoElim_rel h hb.1 hb.2.1 hb.2.2 hc3b1 hc3b0 hc2b1
          hc2b0)
          (p1Sm6_opTwoElim_rel h hd.1 hd.2.1 hd.2.2 hc3d1 hc3d0 hc2d1 hc2d0)))) (h.2.2.2.1 hE1
            htwoM1)
      have htwoM3 :=
          h.2.2.1.2.2.2 (h.2.2.1.2.2.1 (h.2.2.2.2.1 2 (h.2.2.1.2.2.1 (p1Sm6_opTwoElim_rel h hb.1
          hb.2.1 hb.2.2 hc3b1 hc3b0 hc1b1 hc1b0)
          (p1Sm6_opTwoElim_rel h hd.1 hd.2.1 hd.2.2 hc3d1 hc3d0 hc1d1 hc1d0)))
        (h.2.2.1.2.2.1 (p1Sm6_opTwoElim_rel h hb.1 hb.2.1 hb.2.2 hc2b1 hc2b0 hc2b1 hc2b0)
          (p1Sm6_opTwoElim_rel h hd.1 hd.2.1 hd.2.2 hc2d1 hc2d0 hc2d1 hc2d0)))
        (h.2.2.1.2.2.1 (h.2.2.2.1 hE1 htwoM2) (h.2.2.2.1 hE2 htwoM1))
      have hn11 := h.2.2.2.2.1 2 (h.2.2.2.1 hc3b1 hc3d1)
      have hn12 :=
          h.2.2.2.2.1 2 (h.2.2.2.1 hc3b1 hc3d0)
      have hn13 := h.2.2.2.2.1 2 (h.2.2.2.1 hc3b0 hc3d1)
      have hn14 :=
          h.2.2.2.2.1 2 (h.2.2.2.1 hc3b0 hc3d0)
      have hn21 :=
          h.2.2.1.2.2.2 (h.2.2.1.2.1 (h.2.2.2.2.1 2 (h.2.2.1.2.2.1 (h.2.2.2.1 hc3b1 hc2d1)
          (h.2.2.2.1 hc2b1 hc3d1)))) (h.2.2.2.1 hE1 hn11)
      have hn22 :=
          h.2.2.1.2.2.2 (h.2.2.1.2.1 (h.2.2.2.2.1 2 (h.2.2.1.2.2.1 (h.2.2.2.1 hc3b1 hc2d0)
          (h.2.2.2.1 hc2b1 hc3d0)))) (h.2.2.2.1 hE1 hn12)
      have hn23 :=
          h.2.2.1.2.2.2 (h.2.2.1.2.1 (h.2.2.2.2.1 2 (h.2.2.1.2.2.1 (h.2.2.2.1 hc3b0 hc2d1)
          (h.2.2.2.1 hc2b0 hc3d1)))) (h.2.2.2.1 hE1 hn13)
      have hn24 :=
          h.2.2.1.2.2.2 (h.2.2.1.2.1 (h.2.2.2.2.1 2 (h.2.2.1.2.2.1 (h.2.2.2.1 hc3b0 hc2d0)
          (h.2.2.2.1 hc2b0 hc3d0)))) (h.2.2.2.1 hE1 hn14)
      have hn31 :=
          h.2.2.1.2.2.2 (h.2.2.1.2.2.1 (h.2.2.2.2.1 2 (h.2.2.1.2.2.1 (h.2.2.2.1 hc3b1 hc1d1)
          (h.2.2.2.1 hc1b1 hc3d1))) (h.2.2.2.2.1 2 (h.2.2.2.1 hc2b1 hc2d1))) (h.2.2.1.2.2.1
          (h.2.2.2.1 hE1 hn21) (h.2.2.2.1 hE2 hn11))
      have hn32 :=
          h.2.2.1.2.2.2 (h.2.2.1.2.2.1 (h.2.2.2.2.1 2 (h.2.2.1.2.2.1 (h.2.2.2.1 hc3b1 hc1d0)
          (h.2.2.2.1 hc1b1 hc3d0))) (h.2.2.2.2.1 2 (h.2.2.2.1 hc2b1 hc2d0))) (h.2.2.1.2.2.1
          (h.2.2.2.1 hE1 hn22) (h.2.2.2.1 hE2 hn12))
      have hn33 :=
          h.2.2.1.2.2.2 (h.2.2.1.2.2.1 (h.2.2.2.2.1 2 (h.2.2.1.2.2.1 (h.2.2.2.1 hc3b0 hc1d1)
          (h.2.2.2.1 hc1b0 hc3d1))) (h.2.2.2.2.1 2 (h.2.2.2.1 hc2b0 hc2d1))) (h.2.2.1.2.2.1
          (h.2.2.2.1 hE1 hn23) (h.2.2.2.1 hE2 hn13))
      have hn34 :=
          h.2.2.1.2.2.2 (h.2.2.1.2.2.1 (h.2.2.2.2.1 2 (h.2.2.1.2.2.1 (h.2.2.2.1 hc3b0 hc1d0)
          (h.2.2.2.1 hc1b0 hc3d0))) (h.2.2.2.2.1 2 (h.2.2.2.1 hc2b0 hc2d0))) (h.2.2.1.2.2.1
          (h.2.2.2.1 hE1 hn24) (h.2.2.2.1 hE2 hn14))
      exact ⟨⟨hR, htwoM1, htwoM2, htwoM3, hn11, hn12, hn13, hn14⟩,
        ⟨hn21, hn22, hn23, hn24, hn31, hn32, hn33, hn34⟩,
        ⟨h.2.2.1.1 p1Sm6_pR_lit, h.2.2.1.1 p1Sm6_twoM1_lit, h.2.2.1.1 p1Sm6_twoM2_lit,
          h.2.2.1.1 p1Sm6_twoM3_lit, h.2.2.1.1 p1Sm6_N1_1_lit, h.2.2.1.1 p1Sm6_N1_2_lit,
          h.2.2.1.1 p1Sm6_N1_3_lit, h.2.2.1.1 p1Sm6_N1_4_lit⟩,
        ⟨h.2.2.1.1 p1Sm6_N2_1_lit, h.2.2.1.1 p1Sm6_N2_2_lit, h.2.2.1.1 p1Sm6_N2_3_lit,
          h.2.2.1.1 p1Sm6_N2_4_lit, h.2.2.1.1 p1Sm6_N3_1_lit, h.2.2.1.1 p1Sm6_N3_2_lit,
          h.2.2.1.1 p1Sm6_N3_3_lit, h.2.2.1.1 p1Sm6_N3_4_lit⟩⟩
    have p1Sm6_chk_defs_small_ok : p1Sm6_chkDefsSmall = true := by
      clear * -
      as_aux_lemma => decide +kernel
    have p1Sm6_opFel_bd_rel {α β : Type} {Rel : α → β →
        Prop} {A : p1Sm6_POps α} {B : p1Sm6_POps β} (h : p1Sm6_POpsRel Rel A B)
        {p11a p10a p01a p00a p11b p10b p01b p00b q11a q10a q01a q00a q11b q10b q01b q00b}
        (hp11 : Rel p11a p11b) (hp10 : Rel p10a p10b) (hp01 : Rel p01a p01b) (hp00 : Rel p00a p00b)
        (hq11 : Rel q11a q11b) (hq10 : Rel q10a q10b) (hq01 : Rel q01a q01b) (hq00 : Rel q00a q00b)
          :
        Rel (p1Sm6_opFel A (A.scP 2 (p1Sm6_opBData A A.v0 A.v2 A.v3).1) (p1Sm6_opBData A A.v0 A.v2
          A.v3).2.1 (A.scP 2 (p1Sm6_opBData A A.v0 A.v2 A.v3).2.2)
              (A.scP 2 (p1Sm6_opBData A A.v1 A.v4 A.v5).1) (p1Sm6_opBData A A.v1 A.v4 A.v5).2.1
                (A.scP 2 (p1Sm6_opBData A A.v1 A.v4 A.v5).2.2)
              (p11a, p10a, p01a, p00a) (q11a, q10a, q01a, q00a))
            (p1Sm6_opFel B (B.scP 2 (p1Sm6_opBData B B.v0 B.v2 B.v3).1) (p1Sm6_opBData B B.v0 B.v2
              B.v3).2.1 (B.scP 2 (p1Sm6_opBData B B.v0 B.v2 B.v3).2.2)
              (B.scP 2 (p1Sm6_opBData B B.v1 B.v4 B.v5).1) (p1Sm6_opBData B B.v1 B.v4 B.v5).2.1
                (B.scP 2 (p1Sm6_opBData B B.v1 B.v4 B.v5).2.2)
              (p11b, p10b, p01b, p00b) (q11b, q10b, q01b, q00b)) := by
      have hb := p1Sm6_opBData_rel h h.1.2.2.1 h.2.1.1 h.2.1.2.1
      have hd := p1Sm6_opBData_rel h h.1.2.2.2 h.2.1.2.2.1 h.2.1.2.2.2
      exact p1Sm6_opFel_rel h (h.2.2.2.2.1 2 hb.1) hb.2.1 (h.2.2.2.2.1 2 hb.2.2) (h.2.2.2.2.1 2
          hd.1) hd.2.1 (h.2.2.2.2.1 2 hd.2.2)
        hp11 hp10 hp01 hp00 hq11 hq10 hq01 hq00
    have p1Sm6_evalSmall6Of_rel {α β : Type} {Rel : α → β →
        Prop} {A : p1Sm6_POps α} {B : p1Sm6_POps β}
        (h : p1Sm6_POpsRel Rel A B) : p1Sm6_Small6Rel Rel (p1Sm6_evalSmall6Of A) (p1Sm6_evalSmall6Of
          B) := by
      have hr2 := h.2.2.2.2.2.2 2 (h.2.2.1.1 p1Sm6_pR_lit)
      have hm1 := h.2.2.1.1 p1Sm6_twoM1_lit
      have hm2 := h.2.2.1.1 p1Sm6_twoM2_lit; have hm3 :=
          h.2.2.1.1 p1Sm6_twoM3_lit
      have hn11 := h.2.2.1.1 p1Sm6_N1_1_lit
      have hn12 := h.2.2.1.1 p1Sm6_N1_2_lit; have hn13 :=
          h.2.2.1.1 p1Sm6_N1_3_lit; have hn14 := h.2.2.1.1 p1Sm6_N1_4_lit
      have hn21 := h.2.2.1.1 p1Sm6_N2_1_lit
      have hn22 := h.2.2.1.1 p1Sm6_N2_2_lit; have hn23 :=
          h.2.2.1.1 p1Sm6_N2_3_lit; have hn24 := h.2.2.1.1 p1Sm6_N2_4_lit
      have hn31 := h.2.2.1.1 p1Sm6_N3_1_lit
      have hn32 := h.2.2.1.1 p1Sm6_N3_2_lit; have hn33 :=
          h.2.2.1.1 p1Sm6_N3_3_lit; have hn34 := h.2.2.1.1 p1Sm6_N3_4_lit
      have hb11 := p1Sm6_opB11m_rel h
      have hb12 := p1Sm6_opB12m_rel h; have hb13 :=
          p1Sm6_opB13m_rel h
      have hb22 := p1Sm6_opB22m_rel h
      have hb23 := p1Sm6_opB23m_rel h; have hb33 :=
          p1Sm6_opB33m_rel h
      exact ⟨⟨hb11, hb12, hb13, hb22, hb23, hb33⟩,
        ⟨h.2.2.2.1 hm1 hm1,
          h.2.2.1.2.2.1 (p1Sm6_opFel_bd_rel h hn11 hn12 hn13 hn14 hn11 hn12 hn13 hn14) (h.2.2.2.2.1
          100 (h.2.2.2.1 hr2 hb11)), h.2.2.2.1 hm1 hm2,
          h.2.2.1.2.2.1 (p1Sm6_opFel_bd_rel h hn11 hn12 hn13 hn14 hn21 hn22 hn23 hn24) (h.2.2.2.2.1
          100 (h.2.2.2.1 hr2 hb12)), h.2.2.2.1 hm1 hm3,
          h.2.2.1.2.2.1 (p1Sm6_opFel_bd_rel h hn11 hn12 hn13 hn14 hn31 hn32 hn33 hn34) (h.2.2.2.2.1
          100 (h.2.2.2.1 hr2 hb13))⟩,
        ⟨h.2.2.2.1 hm2 hm2,
          h.2.2.1.2.2.1 (p1Sm6_opFel_bd_rel h hn21 hn22 hn23 hn24 hn21 hn22 hn23 hn24) (h.2.2.2.2.1
          100 (h.2.2.2.1 hr2 hb22)), h.2.2.2.1 hm2 hm3,
          h.2.2.1.2.2.1 (p1Sm6_opFel_bd_rel h hn21 hn22 hn23 hn24 hn31 hn32 hn33 hn34) (h.2.2.2.2.1
          100 (h.2.2.2.1 hr2 hb23)), h.2.2.2.1 hm3 hm3,
          h.2.2.1.2.2.1 (p1Sm6_opFel_bd_rel h hn31 hn32 hn33 hn34 hn31 hn32 hn33 hn34) (h.2.2.2.2.1
          100 (h.2.2.2.1 hr2 hb33))⟩⟩
    have p1Sm6_chk_small6_ok : p1Sm6_chkSmall6 = true := by
      clear * -
      as_aux_lemma => decide +kernel
    have p1Sm6_defs_small_mv_eqs :
        let d := p1Sm6_defsMV
        d.R = p1Sm6_q3Mv p1Sm6_pR_lit ∧
        d.twoM1 = p1Sm6_q3Mv p1Sm6_twoM1_lit ∧ d.twoM2 = p1Sm6_q3Mv p1Sm6_twoM2_lit ∧ d.twoM3 =
          p1Sm6_q3Mv p1Sm6_twoM3_lit ∧
        d.n11 = p1Sm6_q3Mv p1Sm6_N1_1_lit ∧ d.n12 = p1Sm6_q3Mv p1Sm6_N1_2_lit ∧ d.n13 =
          p1Sm6_q3Mv p1Sm6_N1_3_lit ∧ d.n14 = p1Sm6_q3Mv p1Sm6_N1_4_lit ∧
        d.n21 = p1Sm6_q3Mv p1Sm6_N2_1_lit ∧ d.n22 = p1Sm6_q3Mv p1Sm6_N2_2_lit ∧ d.n23 =
          p1Sm6_q3Mv p1Sm6_N2_3_lit ∧ d.n24 = p1Sm6_q3Mv p1Sm6_N2_4_lit ∧
        d.n31 = p1Sm6_q3Mv p1Sm6_N3_1_lit ∧ d.n32 = p1Sm6_q3Mv p1Sm6_N3_2_lit ∧ d.n33 =
          p1Sm6_q3Mv p1Sm6_N3_3_lit ∧ d.n34 = p1Sm6_q3Mv p1Sm6_N3_4_lit := by
      have h := p1Sm6_chk_defs_small_ok
      unfold p1Sm6_chkDefsSmall at h
      simp only [Bool.and_eq_true] at h
      rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩,
          h13⟩, h14⟩, h15⟩, h16⟩
      have hB : 0 < p1Sm6_bd_B1 := by unfold p1Sm6_bd_B1; positivity
      have hrel :=
          p1Sm6_evalSmallDefsOf_rel (p1Sm6_pcOps_mvOps_rel p1Sm6_bd_x4_1 p1Sm6_bd_y4_1 p1Sm6_bd_s1_1
          p1Sm6_bd_s2_1 p1Sm6_bd_t1_1 p1Sm6_bd_t2_1)
      change p1Sm6_SmallDefsRel _ p1Sm6_defsPC1 p1Sm6_defsMV at hrel
      exact ⟨p1Sm6_pcEq_sound hB hrel.1.1 hrel.2.2.1.1 h1,
        p1Sm6_pcEq_sound hB hrel.1.2.1 hrel.2.2.1.2.1 h2,
        p1Sm6_pcEq_sound hB hrel.1.2.2.1 hrel.2.2.1.2.2.1 h3,
        p1Sm6_pcEq_sound hB hrel.1.2.2.2.1 hrel.2.2.1.2.2.2.1 h4,
        p1Sm6_pcEq_sound hB hrel.1.2.2.2.2.1 hrel.2.2.1.2.2.2.2.1 h5,
        p1Sm6_pcEq_sound hB hrel.1.2.2.2.2.2.1 hrel.2.2.1.2.2.2.2.2.1 h6,
        p1Sm6_pcEq_sound hB hrel.1.2.2.2.2.2.2.1 hrel.2.2.1.2.2.2.2.2.2.1 h7,
        p1Sm6_pcEq_sound hB hrel.1.2.2.2.2.2.2.2 hrel.2.2.1.2.2.2.2.2.2.2 h8,
        p1Sm6_pcEq_sound hB hrel.2.1.1 hrel.2.2.2.1 h9,
        p1Sm6_pcEq_sound hB hrel.2.1.2.1 hrel.2.2.2.2.1 h10,
        p1Sm6_pcEq_sound hB hrel.2.1.2.2.1 hrel.2.2.2.2.2.1 h11,
        p1Sm6_pcEq_sound hB hrel.2.1.2.2.2.1 hrel.2.2.2.2.2.2.1 h12,
        p1Sm6_pcEq_sound hB hrel.2.1.2.2.2.2.1 hrel.2.2.2.2.2.2.2.1 h13,
        p1Sm6_pcEq_sound hB hrel.2.1.2.2.2.2.2.1 hrel.2.2.2.2.2.2.2.2.1 h14,
        p1Sm6_pcEq_sound hB hrel.2.1.2.2.2.2.2.2.1 hrel.2.2.2.2.2.2.2.2.2.1 h15,
        p1Sm6_pcEq_sound hB hrel.2.1.2.2.2.2.2.2.2 hrel.2.2.2.2.2.2.2.2.2.2 h16⟩
    have p1Sm6_small6_mv_eqs :
        let s := p1Sm6_small6MV
        s.l11 = s.r11 ∧ s.l12 = s.r12 ∧ s.l13 = s.r13 ∧
        s.l22 = s.r22 ∧ s.l23 = s.r23 ∧ s.l33 = s.r33 := by
      have h := p1Sm6_chk_small6_ok
      unfold p1Sm6_chkSmall6 at h
      simp only [Bool.and_eq_true] at h
      rcases h with ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩
      have hB : 0 < p1Sm6_bd_B2 := by unfold p1Sm6_bd_B2; positivity
      have hrel :=
          p1Sm6_evalSmall6Of_rel (p1Sm6_pcOps_mvOps_rel p1Sm6_bd_x4_2 p1Sm6_bd_y4_2 p1Sm6_bd_s1_2
          p1Sm6_bd_s2_2 p1Sm6_bd_t1_2 p1Sm6_bd_t2_2)
      change p1Sm6_Small6Rel _ p1Sm6_small6PC2 p1Sm6_small6MV at hrel
      exact ⟨p1Sm6_pcEq_sound hB hrel.2.1.1 hrel.2.1.2.1 h1,
        p1Sm6_pcEq_sound hB hrel.2.1.2.2.1 hrel.2.1.2.2.2.1 h2,
        p1Sm6_pcEq_sound hB hrel.2.1.2.2.2.2.1 hrel.2.1.2.2.2.2.2 h3,
        p1Sm6_pcEq_sound hB hrel.2.2.1 hrel.2.2.2.1 h4,
        p1Sm6_pcEq_sound hB hrel.2.2.2.2.1 hrel.2.2.2.2.2.1 h5,
        p1Sm6_pcEq_sound hB hrel.2.2.2.2.2.2.1 hrel.2.2.2.2.2.2.2 h6⟩
    let pt : Fin 6 → ℚ := ![x4, y4, s1, s2, t1, t2]
    let φ : MvPolynomial (Fin 6) ℤ →ₐ[ℤ] ℚ := MvPolynomial.aeval pt
    have hrel := p1Sm6_mvOps_ratOps_rel x4 y4 s1 s2 t1 t2
    have hd := p1Sm6_evalSmallDefsOf_rel hrel
    have hs := p1Sm6_evalSmall6Of_rel hrel
    change p1Sm6_SmallDefsRel _ p1Sm6_defsMV _ at hd
    change p1Sm6_Small6Rel _ p1Sm6_small6MV _ at hs
    obtain ⟨hR, hm1, hm2, hm3, hn11, hn12, hn13, hn14, hn21, hn22, hn23, hn24,
            hn31, hn32, hn33, hn34⟩ := p1Sm6_defs_small_mv_eqs
    obtain ⟨hs11, hs12, hs13, hs22, hs23, hs33⟩ := p1Sm6_small6_mv_eqs
    exact ⟨hs.2.1.1.symm.trans ((congrArg φ hs11).trans hs.2.1.2.1),
      hs.2.1.2.2.1.symm.trans ((congrArg φ hs12).trans hs.2.1.2.2.2.1),
      hs.2.1.2.2.2.2.1.symm.trans ((congrArg φ hs13).trans hs.2.1.2.2.2.2.2),
      hs.2.2.1.symm.trans ((congrArg φ hs22).trans hs.2.2.2.1),
      hs.2.2.2.2.1.symm.trans ((congrArg φ hs23).trans hs.2.2.2.2.2.1),
      hs.2.2.2.2.2.2.1.symm.trans ((congrArg φ hs33).trans hs.2.2.2.2.2.2.2),
      (congrArg φ hm1).symm.trans hd.1.2.1,
      (congrArg φ hm2).symm.trans hd.1.2.2.1,
      (congrArg φ hm3).symm.trans hd.1.2.2.2.1,
      (congrArg φ hn11).symm.trans hd.1.2.2.2.2.1,
      (congrArg φ hn12).symm.trans hd.1.2.2.2.2.2.1,
      (congrArg φ hn13).symm.trans hd.1.2.2.2.2.2.2.1,
      (congrArg φ hn14).symm.trans hd.1.2.2.2.2.2.2.2,
      (congrArg φ hn21).symm.trans hd.2.1.1,
      (congrArg φ hn22).symm.trans hd.2.1.2.1,
      (congrArg φ hn23).symm.trans hd.2.1.2.2.1,
      (congrArg φ hn24).symm.trans hd.2.1.2.2.2.1,
      (congrArg φ hn31).symm.trans hd.2.1.2.2.2.2.1,
      (congrArg φ hn32).symm.trans hd.2.1.2.2.2.2.2.1,
      (congrArg φ hn33).symm.trans hd.2.1.2.2.2.2.2.2.1,
      (congrArg φ hn34).symm.trans hd.2.1.2.2.2.2.2.2.2,
      (congrArg φ hR).symm.trans hd.1.1⟩
  have p1Sm6_opFel_eq (x4 y4 s1 s2 t1 t2 b1 b0 d1 d0 : ℚ)
      (P Q : ℚ × ℚ × ℚ × ℚ) :
      p1Sm6_opFel (p1Sm6_ratOps x4 y4 s1 s2 t1 t2)
        (2 * b1 ^ 2) (2 * b1 * b0) (2 * b0 ^ 2)
        (2 * d1 ^ 2) (2 * d1 * d0) (2 * d0 ^ 2) P Q =
      4 * p1Sm6_eval4 b1 b0 d1 d0 P * p1Sm6_eval4 b1 b0 d1 d0 Q := by
    rcases P with ⟨p11, p10, p01, p00⟩
    rcases Q with ⟨q11, q10, q01, q00⟩
    dsimp only [p1Sm6_opFel, p1Sm6_ratOps, p1Sm6_POps.mul, p1Sm6_POps.add, p1Sm6_eval4]
    ring
  have p1Sm6_rkB11_eq (x4 y4 s1 s2 t1 t2 : ℚ) (X Y : Fin 4 → ℚ)
      (hX0 : X 0 = 1) (hX1 : X 1 = s1) (hX2 : X 2 = s2) (hX3 : X 3 = x4)
      (hY0 : Y 0 = 1) (hY1 : Y 1 = t1) (hY2 : Y 2 = t2) (hY3 : Y 3 = y4) :
      rkummerB11_45 X Y = p1Sm6_opB11m (p1Sm6_ratOps x4 y4 s1 s2 t1 t2) := by
    clear s₁ s₂ b₁ b₀ t₁ t₂ d₁ d₀ hR hb1 hb0 hd1 hd0 p1Sm6_rat_small6_identities p1Sm6_opFel_eq
    let O := p1Sm6_ratOps x4 y4 s1 s2 t1 t2
    have hPS : ∀ a b c d : Fin 4, rkummerSymPair45 X Y a b c d = p1Sm6_opPS O a.1 b.1 c.1 d.1 := by
      intro a b c d
      have hVX : ∀ i : Fin 4, X i = p1Sm6_opVX O i.1 := fun i => by
          fin_cases i <;> [exact hX0; exact hX1; exact hX2; exact hX3]
      have hVY : ∀ i : Fin 4, Y i = p1Sm6_opVY O i.1 := fun i => by
          fin_cases i <;> [exact hY0; exact hY1; exact hY2; exact hY3]
      dsimp only [rkummerSymPair45, p1Sm6_opPS]
      rw [hVX a, hVX b, hVX c, hVX d, hVY a, hVY b, hVY c, hVY d]; rfl
    have hPD : ∀ a b : Fin 4, rkummerDiagPair45 X Y a b = p1Sm6_opPD O a.1 b.1 := by
      intro a b
      have hVX : ∀ i : Fin 4, X i = p1Sm6_opVX O i.1 := fun i => by
          fin_cases i <;> [exact hX0; exact hX1; exact hX2; exact hX3]
      have hVY : ∀ i : Fin 4, Y i = p1Sm6_opVY O i.1 := fun i => by
          fin_cases i <;> [exact hY0; exact hY1; exact hY2; exact hY3]
      dsimp only [rkummerDiagPair45, p1Sm6_opPD]
      rw [hVX a, hVX b, hVY a, hVY b]; rfl
    unfold rkummerB11_45 p1Sm6_opB11m
    dsimp only
    rw [hPS 0 0 3 3, hPS 0 1 2 3, hPS 0 2 1 3, hPD 0 3, hPS 1 1 2 2, hPD 1 2]
    change p1Sm6_opPS O 0 0 3 3 - 2 * p1Sm6_opPS O 0 1 2 3 + 2 * p1Sm6_opPS O 0 2 1 3 -
        2 * p1Sm6_opPD O 0 3 + p1Sm6_opPS O 1 1 2 2 - 2 * p1Sm6_opPD O 1 2 =
      ((p1Sm6_opPS O 0 0 3 3 + (2 : ℕ) * p1Sm6_opPS O 0 2 1 3) - (2 : ℕ) * p1Sm6_opPS O 0 1 2 3 +
        p1Sm6_opPS O 1 1 2 2) - ((2 : ℕ) * p1Sm6_opPD O 0 3 + (2 : ℕ) * p1Sm6_opPD O 1 2)
    push_cast; ring
  have p1Sm6_rkB12_eq (x4 y4 s1 s2 t1 t2 : ℚ) (X Y : Fin 4 → ℚ)
      (hX0 : X 0 = 1) (hX1 : X 1 = s1) (hX2 : X 2 = s2) (hX3 : X 3 = x4)
      (hY0 : Y 0 = 1) (hY1 : Y 1 = t1) (hY2 : Y 2 = t2) (hY3 : Y 3 = y4) :
      rkummerB12_45 X Y = p1Sm6_opB12m (p1Sm6_ratOps x4 y4 s1 s2 t1 t2) := by
    clear s₁ s₂ b₁ b₀ t₁ t₂ d₁ d₀ hR hb1 hb0 hd1 hd0 p1Sm6_rat_small6_identities p1Sm6_opFel_eq
    let O := p1Sm6_ratOps x4 y4 s1 s2 t1 t2
    have hPS : ∀ a b c d : Fin 4, rkummerSymPair45 X Y a b c d = p1Sm6_opPS O a.1 b.1 c.1 d.1 := by
      intro a b c d
      have hVX : ∀ i : Fin 4, X i = p1Sm6_opVX O i.1 := fun i => by
          fin_cases i <;> [exact hX0; exact hX1; exact hX2; exact hX3]
      have hVY : ∀ i : Fin 4, Y i = p1Sm6_opVY O i.1 := fun i => by
          fin_cases i <;> [exact hY0; exact hY1; exact hY2; exact hY3]
      dsimp only [rkummerSymPair45, p1Sm6_opPS]
      rw [hVX a, hVX b, hVX c, hVX d, hVY a, hVY b, hVY c, hVY d]; rfl
    have hPD : ∀ a b : Fin 4, rkummerDiagPair45 X Y a b = p1Sm6_opPD O a.1 b.1 := by
      intro a b
      have hVX : ∀ i : Fin 4, X i = p1Sm6_opVX O i.1 := fun i => by
          fin_cases i <;> [exact hX0; exact hX1; exact hX2; exact hX3]
      have hVY : ∀ i : Fin 4, Y i = p1Sm6_opVY O i.1 := fun i => by
          fin_cases i <;> [exact hY0; exact hY1; exact hY2; exact hY3]
      dsimp only [rkummerDiagPair45, p1Sm6_opPD]
      rw [hVX a, hVX b, hVY a, hVY b]; rfl
    unfold rkummerB12_45
    dsimp only
    rw [hPS 0 0 1 1, hPS 0 0 1 2, hPS 0 0 2 3, hPS 0 1 0 2, hPS 0 1 2 2, hPS 0 1 3 3, hPS 0 2 0 3,
        hPS 0 2 1 2, hPS 0 2 2 3, hPS 0 3 1 3, hPS 0 3 2 2, hPS 1 1 2 3, hPS 1 2 1 3, hPD 0 1]
    have hv0 : ((0 : Fin 4) : ℕ) = 0 := rfl
    have hv1 : ((1 : Fin 4) : ℕ) = 1 := rfl
    have hv2 : ((2 : Fin 4) : ℕ) = 2 := rfl
    have hv3 : ((3 : Fin 4) : ℕ) = 3 := rfl
    have hadd : ∀ a b : ℚ, p1Sm6_POps.add O a b = a + b := fun _ _ => rfl
    have hscP : ∀ (c : ℕ) (a : ℚ), p1Sm6_POps.scP O c a = (c : ℚ) * a := fun _ _ => rfl
    have hscN : ∀ (c : ℕ) (a : ℚ), p1Sm6_POps.scN O c a = -((c : ℚ) * a) := fun _ _ => rfl
    change _ = p1Sm6_opB12m O
    dsimp only [p1Sm6_opB12m]
    simp only [hadd, hscP, hscN, hv0, hv1, hv2, hv3]
    push_cast
    ring
  have p1Sm6_rkB13_eq (x4 y4 s1 s2 t1 t2 : ℚ) (X Y : Fin 4 → ℚ)
      (hX0 : X 0 = 1) (hX1 : X 1 = s1) (hX2 : X 2 = s2) (hX3 : X 3 = x4)
      (hY0 : Y 0 = 1) (hY1 : Y 1 = t1) (hY2 : Y 2 = t2) (hY3 : Y 3 = y4) :
      rkummerB13_45 X Y = p1Sm6_opB13m (p1Sm6_ratOps x4 y4 s1 s2 t1 t2) := by
    clear s₁ s₂ b₁ b₀ t₁ t₂ d₁ d₀ hR hb1 hb0 hd1 hd0 p1Sm6_rat_small6_identities p1Sm6_opFel_eq
    let O := p1Sm6_ratOps x4 y4 s1 s2 t1 t2
    have hPS : ∀ a b c d : Fin 4, rkummerSymPair45 X Y a b c d = p1Sm6_opPS O a.1 b.1 c.1 d.1 := by
      intro a b c d
      have hVX : ∀ i : Fin 4, X i = p1Sm6_opVX O i.1 := fun i => by
          fin_cases i <;> [exact hX0; exact hX1; exact hX2; exact hX3]
      have hVY : ∀ i : Fin 4, Y i = p1Sm6_opVY O i.1 := fun i => by
          fin_cases i <;> [exact hY0; exact hY1; exact hY2; exact hY3]
      dsimp only [rkummerSymPair45, p1Sm6_opPS]
      rw [hVX a, hVX b, hVX c, hVX d, hVY a, hVY b, hVY c, hVY d]; rfl
    have hPD : ∀ a b : Fin 4, rkummerDiagPair45 X Y a b = p1Sm6_opPD O a.1 b.1 := by
      intro a b
      have hVX : ∀ i : Fin 4, X i = p1Sm6_opVX O i.1 := fun i => by
          fin_cases i <;> [exact hX0; exact hX1; exact hX2; exact hX3]
      have hVY : ∀ i : Fin 4, Y i = p1Sm6_opVY O i.1 := fun i => by
          fin_cases i <;> [exact hY0; exact hY1; exact hY2; exact hY3]
      dsimp only [rkummerDiagPair45, p1Sm6_opPD]
      rw [hVX a, hVX b, hVY a, hVY b]; rfl
    unfold rkummerB13_45
    dsimp only
    rw [hPS 0 0 0 1, hPS 0 0 0 2, hPS 0 0 0 3, hPS 0 0 1 2, hPS 0 0 2 2, hPS 0 1 0 3, hPS 0 1 1 1,
        hPS 0 1 1 2, hPS 0 2 1 1, hPS 0 2 1 3, hPS 0 2 2 2, hPS 0 2 3 3, hPS 0 3 2 3, hPS 1 2 2 3,
        hPD 0 0, hPD 0 2, hPD 1 3, hPD 2 2]
    have hv0 : ((0 : Fin 4) : ℕ) = 0 := rfl
    have hv1 : ((1 : Fin 4) : ℕ) = 1 := rfl
    have hv2 : ((2 : Fin 4) : ℕ) = 2 := rfl
    have hv3 : ((3 : Fin 4) : ℕ) = 3 := rfl
    have hadd : ∀ a b : ℚ, p1Sm6_POps.add O a b = a + b := fun _ _ => rfl
    have hscP : ∀ (c : ℕ) (a : ℚ), p1Sm6_POps.scP O c a = (c : ℚ) * a := fun _ _ => rfl
    have hscN : ∀ (c : ℕ) (a : ℚ), p1Sm6_POps.scN O c a = -((c : ℚ) * a) := fun _ _ => rfl
    change _ = p1Sm6_opB13m O
    dsimp only [p1Sm6_opB13m]
    simp only [hadd, hscP, hscN, hv0, hv1, hv2, hv3]
    push_cast
    ring
  have p1Sm6_rkB22_eq (x4 y4 s1 s2 t1 t2 : ℚ) (X Y : Fin 4 → ℚ)
      (hX0 : X 0 = 1) (hX1 : X 1 = s1) (hX2 : X 2 = s2) (hX3 : X 3 = x4)
      (hY0 : Y 0 = 1) (hY1 : Y 1 = t1) (hY2 : Y 2 = t2) (hY3 : Y 3 = y4) :
      rkummerB22_45 X Y = p1Sm6_opB22m (p1Sm6_ratOps x4 y4 s1 s2 t1 t2) := by
    clear s₁ s₂ b₁ b₀ t₁ t₂ d₁ d₀ hR hb1 hb0 hd1 hd0 p1Sm6_rat_small6_identities p1Sm6_opFel_eq
    let O := p1Sm6_ratOps x4 y4 s1 s2 t1 t2
    have hPS : ∀ a b c d : Fin 4, rkummerSymPair45 X Y a b c d = p1Sm6_opPS O a.1 b.1 c.1 d.1 := by
      intro a b c d
      have hVX : ∀ i : Fin 4, X i = p1Sm6_opVX O i.1 := fun i => by
          fin_cases i <;> [exact hX0; exact hX1; exact hX2; exact hX3]
      have hVY : ∀ i : Fin 4, Y i = p1Sm6_opVY O i.1 := fun i => by
          fin_cases i <;> [exact hY0; exact hY1; exact hY2; exact hY3]
      dsimp only [rkummerSymPair45, p1Sm6_opPS]
      rw [hVX a, hVX b, hVX c, hVX d, hVY a, hVY b, hVY c, hVY d]; rfl
    have hPD : ∀ a b : Fin 4, rkummerDiagPair45 X Y a b = p1Sm6_opPD O a.1 b.1 := by
      intro a b
      have hVX : ∀ i : Fin 4, X i = p1Sm6_opVX O i.1 := fun i => by
          fin_cases i <;> [exact hX0; exact hX1; exact hX2; exact hX3]
      have hVY : ∀ i : Fin 4, Y i = p1Sm6_opVY O i.1 := fun i => by
          fin_cases i <;> [exact hY0; exact hY1; exact hY2; exact hY3]
      dsimp only [rkummerDiagPair45, p1Sm6_opPD]
      rw [hVX a, hVX b, hVY a, hVY b]; rfl
    unfold rkummerB22_45
    dsimp only
    rw [hPS 0 0 0 1, hPS 0 0 0 2, hPS 0 0 0 3, hPS 0 0 1 2, hPS 0 0 1 3, hPS 0 0 2 2, hPS 0 1 0 2,
        hPS 0 1 1 1, hPS 0 1 1 2, hPS 0 1 2 3, hPS 0 2 1 3, hPS 0 2 2 2, hPS 0 3 1 2, hPS 0 3 2 3,
        hPS 1 1 3 3, hPS 1 3 2 2, hPD 0 0, hPD 0 2, hPD 2 2]
    have hv0 : ((0 : Fin 4) : ℕ) = 0 := rfl
    have hv1 : ((1 : Fin 4) : ℕ) = 1 := rfl
    have hv2 : ((2 : Fin 4) : ℕ) = 2 := rfl
    have hv3 : ((3 : Fin 4) : ℕ) = 3 := rfl
    have hadd : ∀ a b : ℚ, p1Sm6_POps.add O a b = a + b := fun _ _ => rfl
    have hscP : ∀ (c : ℕ) (a : ℚ), p1Sm6_POps.scP O c a = (c : ℚ) * a := fun _ _ => rfl
    have hscN : ∀ (c : ℕ) (a : ℚ), p1Sm6_POps.scN O c a = -((c : ℚ) * a) := fun _ _ => rfl
    change _ = p1Sm6_opB22m O
    dsimp only [p1Sm6_opB22m]
    simp only [hadd, hscP, hscN, hv0, hv1, hv2, hv3]
    push_cast
    ring
  have p1Sm6_rkB23_eq (x4 y4 s1 s2 t1 t2 : ℚ) (X Y : Fin 4 → ℚ)
      (hX0 : X 0 = 1) (hX1 : X 1 = s1) (hX2 : X 2 = s2) (hX3 : X 3 = x4)
      (hY0 : Y 0 = 1) (hY1 : Y 1 = t1) (hY2 : Y 2 = t2) (hY3 : Y 3 = y4) :
      rkummerB23_45 X Y = p1Sm6_opB23m (p1Sm6_ratOps x4 y4 s1 s2 t1 t2) := by
    clear s₁ s₂ b₁ b₀ t₁ t₂ d₁ d₀ hR hb1 hb0 hd1 hd0 p1Sm6_rat_small6_identities p1Sm6_opFel_eq
    let O := p1Sm6_ratOps x4 y4 s1 s2 t1 t2
    have hPS : ∀ a b c d : Fin 4, rkummerSymPair45 X Y a b c d = p1Sm6_opPS O a.1 b.1 c.1 d.1 := by
      intro a b c d
      have hVX : ∀ i : Fin 4, X i = p1Sm6_opVX O i.1 := fun i => by
          fin_cases i <;> [exact hX0; exact hX1; exact hX2; exact hX3]
      have hVY : ∀ i : Fin 4, Y i = p1Sm6_opVY O i.1 := fun i => by
          fin_cases i <;> [exact hY0; exact hY1; exact hY2; exact hY3]
      dsimp only [rkummerSymPair45, p1Sm6_opPS]
      rw [hVX a, hVX b, hVX c, hVX d, hVY a, hVY b, hVY c, hVY d]; rfl
    have hPD : ∀ a b : Fin 4, rkummerDiagPair45 X Y a b = p1Sm6_opPD O a.1 b.1 := by
      intro a b
      have hVX : ∀ i : Fin 4, X i = p1Sm6_opVX O i.1 := fun i => by
          fin_cases i <;> [exact hX0; exact hX1; exact hX2; exact hX3]
      have hVY : ∀ i : Fin 4, Y i = p1Sm6_opVY O i.1 := fun i => by
          fin_cases i <;> [exact hY0; exact hY1; exact hY2; exact hY3]
      dsimp only [rkummerDiagPair45, p1Sm6_opPD]
      rw [hVX a, hVX b, hVY a, hVY b]; rfl
    unfold rkummerB23_45
    dsimp only
    rw [hPS 0 0 1 1, hPS 0 0 1 2, hPS 0 0 1 3, hPS 0 0 2 2, hPS 0 0 2 3, hPS 0 1 0 2, hPS 0 1 0 3,
        hPS 0 1 1 2, hPS 0 1 1 3, hPS 0 1 2 2, hPS 0 2 0 3, hPS 0 2 1 1, hPS 0 2 1 2, hPS 0 2 2 3,
        hPS 0 3 1 1, hPS 0 3 2 2, hPS 1 2 3 3, hPS 1 3 2 3, hPD 0 1, hPD 0 2]
    have hv0 : ((0 : Fin 4) : ℕ) = 0 := rfl
    have hv1 : ((1 : Fin 4) : ℕ) = 1 := rfl
    have hv2 : ((2 : Fin 4) : ℕ) = 2 := rfl
    have hv3 : ((3 : Fin 4) : ℕ) = 3 := rfl
    have hadd : ∀ a b : ℚ, p1Sm6_POps.add O a b = a + b := fun _ _ => rfl
    have hscP : ∀ (c : ℕ) (a : ℚ), p1Sm6_POps.scP O c a = (c : ℚ) * a := fun _ _ => rfl
    have hscN : ∀ (c : ℕ) (a : ℚ), p1Sm6_POps.scN O c a = -((c : ℚ) * a) := fun _ _ => rfl
    change _ = p1Sm6_opB23m O
    dsimp only [p1Sm6_opB23m]
    simp only [hadd, hscP, hscN, hv0, hv1, hv2, hv3]
    push_cast
    ring
  have p1Sm6_rkB33_eq (x4 y4 s1 s2 t1 t2 : ℚ) (X Y : Fin 4 → ℚ)
      (hX0 : X 0 = 1) (hX1 : X 1 = s1) (hX2 : X 2 = s2) (hX3 : X 3 = x4)
      (hY0 : Y 0 = 1) (hY1 : Y 1 = t1) (hY2 : Y 2 = t2) (hY3 : Y 3 = y4) :
      rkummerB33_45 X Y = p1Sm6_opB33m (p1Sm6_ratOps x4 y4 s1 s2 t1 t2) := by
    clear s₁ s₂ b₁ b₀ t₁ t₂ d₁ d₀ hR hb1 hb0 hd1 hd0 p1Sm6_rat_small6_identities p1Sm6_opFel_eq
    let O := p1Sm6_ratOps x4 y4 s1 s2 t1 t2
    have hPS : ∀ a b c d : Fin 4, rkummerSymPair45 X Y a b c d = p1Sm6_opPS O a.1 b.1 c.1 d.1 := by
      intro a b c d
      have hVX : ∀ i : Fin 4, X i = p1Sm6_opVX O i.1 := fun i => by
          fin_cases i <;> [exact hX0; exact hX1; exact hX2; exact hX3]
      have hVY : ∀ i : Fin 4, Y i = p1Sm6_opVY O i.1 := fun i => by
          fin_cases i <;> [exact hY0; exact hY1; exact hY2; exact hY3]
      dsimp only [rkummerSymPair45, p1Sm6_opPS]
      rw [hVX a, hVX b, hVX c, hVX d, hVY a, hVY b, hVY c, hVY d]; rfl
    have hPD : ∀ a b : Fin 4, rkummerDiagPair45 X Y a b = p1Sm6_opPD O a.1 b.1 := by
      intro a b
      have hVX : ∀ i : Fin 4, X i = p1Sm6_opVX O i.1 := fun i => by
          fin_cases i <;> [exact hX0; exact hX1; exact hX2; exact hX3]
      have hVY : ∀ i : Fin 4, Y i = p1Sm6_opVY O i.1 := fun i => by
          fin_cases i <;> [exact hY0; exact hY1; exact hY2; exact hY3]
      dsimp only [rkummerDiagPair45, p1Sm6_opPD]
      rw [hVX a, hVX b, hVY a, hVY b]; rfl
    unfold rkummerB33_45
    dsimp only
    rw [hPS 0 0 1 1, hPS 0 0 1 2, hPS 0 0 2 3, hPS 0 1 0 2, hPS 0 1 1 3, hPS 0 1 2 2, hPS 0 2 0 3,
        hPS 0 2 1 2, hPS 0 2 1 3, hPS 0 3 1 1, hPS 0 3 1 2, hPS 2 2 3 3, hPD 0 1, hPD 2 3]
    have hv0 : ((0 : Fin 4) : ℕ) = 0 := rfl
    have hv1 : ((1 : Fin 4) : ℕ) = 1 := rfl
    have hv2 : ((2 : Fin 4) : ℕ) = 2 := rfl
    have hv3 : ((3 : Fin 4) : ℕ) = 3 := rfl
    have hadd : ∀ a b : ℚ, p1Sm6_POps.add O a b = a + b := fun _ _ => rfl
    have hscP : ∀ (c : ℕ) (a : ℚ), p1Sm6_POps.scP O c a = (c : ℚ) * a := fun _ _ => rfl
    have hscN : ∀ (c : ℕ) (a : ℚ), p1Sm6_POps.scN O c a = -((c : ℚ) * a) := fun _ _ => rfl
    change _ = p1Sm6_opB33m O
    dsimp only [p1Sm6_opB33m]
    simp only [hadd, hscP, hscN, hv0, hv1, hv2, hv3]
    push_cast
    ring
  have p1Sm6_rat_small6_direct (x4 y4 s1 s2 t1 t2 b1 b0 d1 d0 : ℚ)
      (hbd_b1 : (p1Sm6_opBData (p1Sm6_ratOps x4 y4 s1 s2 t1 t2) x4 s1 s2).1 = b1 ^ 2)
      (hbd_bm : (p1Sm6_opBData (p1Sm6_ratOps x4 y4 s1 s2 t1 t2) x4 s1 s2).2.1 = 2 * b1 * b0)
      (hbd_b0 : (p1Sm6_opBData (p1Sm6_ratOps x4 y4 s1 s2 t1 t2) x4 s1 s2).2.2 = b0 ^ 2)
      (hbd_d1 : (p1Sm6_opBData (p1Sm6_ratOps x4 y4 s1 s2 t1 t2) y4 t1 t2).1 = d1 ^ 2)
      (hbd_dm : (p1Sm6_opBData (p1Sm6_ratOps x4 y4 s1 s2 t1 t2) y4 t1 t2).2.1 = 2 * d1 * d0)
      (hbd_d0 : (p1Sm6_opBData (p1Sm6_ratOps x4 y4 s1 s2 t1 t2) y4 t1 t2).2.2 = d0 ^ 2) :
      (p1Sm6_evalSmallDefsOf (p1Sm6_ratOps x4 y4 s1 s2 t1 t2)).twoM1 *
        (p1Sm6_evalSmallDefsOf (p1Sm6_ratOps x4 y4 s1 s2 t1 t2)).twoM1 =
        4 * p1Sm6_eval4 b1 b0 d1 d0 ((p1Sm6_evalSmallDefsOf (p1Sm6_ratOps x4 y4 s1 s2 t1 t2)).n11,
          (p1Sm6_evalSmallDefsOf (p1Sm6_ratOps x4 y4 s1 s2 t1 t2)).n12,
          (p1Sm6_evalSmallDefsOf (p1Sm6_ratOps x4 y4 s1 s2 t1 t2)).n13,
          (p1Sm6_evalSmallDefsOf (p1Sm6_ratOps x4 y4 s1 s2 t1 t2)).n14) *
            p1Sm6_eval4 b1 b0 d1 d0 ((p1Sm6_evalSmallDefsOf (p1Sm6_ratOps x4 y4 s1 s2 t1 t2)).n11,
              (p1Sm6_evalSmallDefsOf (p1Sm6_ratOps x4 y4 s1 s2 t1 t2)).n12,
              (p1Sm6_evalSmallDefsOf (p1Sm6_ratOps x4 y4 s1 s2 t1 t2)).n13,
              (p1Sm6_evalSmallDefsOf (p1Sm6_ratOps x4 y4 s1 s2 t1 t2)).n14) +
        100 * ((p1Sm6_evalSmallDefsOf (p1Sm6_ratOps x4 y4 s1 s2 t1 t2)).R ^ 2 *
          p1Sm6_opB11m (p1Sm6_ratOps x4 y4 s1 s2 t1 t2)) ∧
      (p1Sm6_evalSmallDefsOf (p1Sm6_ratOps x4 y4 s1 s2 t1 t2)).twoM1 *
        (p1Sm6_evalSmallDefsOf (p1Sm6_ratOps x4 y4 s1 s2 t1 t2)).twoM2 =
        4 * p1Sm6_eval4 b1 b0 d1 d0 ((p1Sm6_evalSmallDefsOf (p1Sm6_ratOps x4 y4 s1 s2 t1 t2)).n11,
          (p1Sm6_evalSmallDefsOf (p1Sm6_ratOps x4 y4 s1 s2 t1 t2)).n12,
          (p1Sm6_evalSmallDefsOf (p1Sm6_ratOps x4 y4 s1 s2 t1 t2)).n13,
          (p1Sm6_evalSmallDefsOf (p1Sm6_ratOps x4 y4 s1 s2 t1 t2)).n14) *
            p1Sm6_eval4 b1 b0 d1 d0 ((p1Sm6_evalSmallDefsOf (p1Sm6_ratOps x4 y4 s1 s2 t1 t2)).n21,
              (p1Sm6_evalSmallDefsOf (p1Sm6_ratOps x4 y4 s1 s2 t1 t2)).n22,
              (p1Sm6_evalSmallDefsOf (p1Sm6_ratOps x4 y4 s1 s2 t1 t2)).n23,
              (p1Sm6_evalSmallDefsOf (p1Sm6_ratOps x4 y4 s1 s2 t1 t2)).n24) +
        100 * ((p1Sm6_evalSmallDefsOf (p1Sm6_ratOps x4 y4 s1 s2 t1 t2)).R ^ 2 *
          p1Sm6_opB12m (p1Sm6_ratOps x4 y4 s1 s2 t1 t2)) ∧
      (p1Sm6_evalSmallDefsOf (p1Sm6_ratOps x4 y4 s1 s2 t1 t2)).twoM1 *
        (p1Sm6_evalSmallDefsOf (p1Sm6_ratOps x4 y4 s1 s2 t1 t2)).twoM3 =
        4 * p1Sm6_eval4 b1 b0 d1 d0 ((p1Sm6_evalSmallDefsOf (p1Sm6_ratOps x4 y4 s1 s2 t1 t2)).n11,
          (p1Sm6_evalSmallDefsOf (p1Sm6_ratOps x4 y4 s1 s2 t1 t2)).n12,
          (p1Sm6_evalSmallDefsOf (p1Sm6_ratOps x4 y4 s1 s2 t1 t2)).n13,
          (p1Sm6_evalSmallDefsOf (p1Sm6_ratOps x4 y4 s1 s2 t1 t2)).n14) *
            p1Sm6_eval4 b1 b0 d1 d0 ((p1Sm6_evalSmallDefsOf (p1Sm6_ratOps x4 y4 s1 s2 t1 t2)).n31,
              (p1Sm6_evalSmallDefsOf (p1Sm6_ratOps x4 y4 s1 s2 t1 t2)).n32,
              (p1Sm6_evalSmallDefsOf (p1Sm6_ratOps x4 y4 s1 s2 t1 t2)).n33,
              (p1Sm6_evalSmallDefsOf (p1Sm6_ratOps x4 y4 s1 s2 t1 t2)).n34) +
        100 * ((p1Sm6_evalSmallDefsOf (p1Sm6_ratOps x4 y4 s1 s2 t1 t2)).R ^ 2 *
          p1Sm6_opB13m (p1Sm6_ratOps x4 y4 s1 s2 t1 t2)) ∧
      (p1Sm6_evalSmallDefsOf (p1Sm6_ratOps x4 y4 s1 s2 t1 t2)).twoM2 *
        (p1Sm6_evalSmallDefsOf (p1Sm6_ratOps x4 y4 s1 s2 t1 t2)).twoM2 =
        4 * p1Sm6_eval4 b1 b0 d1 d0 ((p1Sm6_evalSmallDefsOf (p1Sm6_ratOps x4 y4 s1 s2 t1 t2)).n21,
          (p1Sm6_evalSmallDefsOf (p1Sm6_ratOps x4 y4 s1 s2 t1 t2)).n22,
          (p1Sm6_evalSmallDefsOf (p1Sm6_ratOps x4 y4 s1 s2 t1 t2)).n23,
          (p1Sm6_evalSmallDefsOf (p1Sm6_ratOps x4 y4 s1 s2 t1 t2)).n24) *
            p1Sm6_eval4 b1 b0 d1 d0 ((p1Sm6_evalSmallDefsOf (p1Sm6_ratOps x4 y4 s1 s2 t1 t2)).n21,
              (p1Sm6_evalSmallDefsOf (p1Sm6_ratOps x4 y4 s1 s2 t1 t2)).n22,
              (p1Sm6_evalSmallDefsOf (p1Sm6_ratOps x4 y4 s1 s2 t1 t2)).n23,
              (p1Sm6_evalSmallDefsOf (p1Sm6_ratOps x4 y4 s1 s2 t1 t2)).n24) +
        100 * ((p1Sm6_evalSmallDefsOf (p1Sm6_ratOps x4 y4 s1 s2 t1 t2)).R ^ 2 *
          p1Sm6_opB22m (p1Sm6_ratOps x4 y4 s1 s2 t1 t2)) ∧
      (p1Sm6_evalSmallDefsOf (p1Sm6_ratOps x4 y4 s1 s2 t1 t2)).twoM2 *
        (p1Sm6_evalSmallDefsOf (p1Sm6_ratOps x4 y4 s1 s2 t1 t2)).twoM3 =
        4 * p1Sm6_eval4 b1 b0 d1 d0 ((p1Sm6_evalSmallDefsOf (p1Sm6_ratOps x4 y4 s1 s2 t1 t2)).n21,
          (p1Sm6_evalSmallDefsOf (p1Sm6_ratOps x4 y4 s1 s2 t1 t2)).n22,
          (p1Sm6_evalSmallDefsOf (p1Sm6_ratOps x4 y4 s1 s2 t1 t2)).n23,
          (p1Sm6_evalSmallDefsOf (p1Sm6_ratOps x4 y4 s1 s2 t1 t2)).n24) *
            p1Sm6_eval4 b1 b0 d1 d0 ((p1Sm6_evalSmallDefsOf (p1Sm6_ratOps x4 y4 s1 s2 t1 t2)).n31,
              (p1Sm6_evalSmallDefsOf (p1Sm6_ratOps x4 y4 s1 s2 t1 t2)).n32,
              (p1Sm6_evalSmallDefsOf (p1Sm6_ratOps x4 y4 s1 s2 t1 t2)).n33,
              (p1Sm6_evalSmallDefsOf (p1Sm6_ratOps x4 y4 s1 s2 t1 t2)).n34) +
        100 * ((p1Sm6_evalSmallDefsOf (p1Sm6_ratOps x4 y4 s1 s2 t1 t2)).R ^ 2 *
          p1Sm6_opB23m (p1Sm6_ratOps x4 y4 s1 s2 t1 t2)) ∧
      (p1Sm6_evalSmallDefsOf (p1Sm6_ratOps x4 y4 s1 s2 t1 t2)).twoM3 *
        (p1Sm6_evalSmallDefsOf (p1Sm6_ratOps x4 y4 s1 s2 t1 t2)).twoM3 =
        4 * p1Sm6_eval4 b1 b0 d1 d0 ((p1Sm6_evalSmallDefsOf (p1Sm6_ratOps x4 y4 s1 s2 t1 t2)).n31,
          (p1Sm6_evalSmallDefsOf (p1Sm6_ratOps x4 y4 s1 s2 t1 t2)).n32,
          (p1Sm6_evalSmallDefsOf (p1Sm6_ratOps x4 y4 s1 s2 t1 t2)).n33,
          (p1Sm6_evalSmallDefsOf (p1Sm6_ratOps x4 y4 s1 s2 t1 t2)).n34) *
            p1Sm6_eval4 b1 b0 d1 d0 ((p1Sm6_evalSmallDefsOf (p1Sm6_ratOps x4 y4 s1 s2 t1 t2)).n31,
              (p1Sm6_evalSmallDefsOf (p1Sm6_ratOps x4 y4 s1 s2 t1 t2)).n32,
              (p1Sm6_evalSmallDefsOf (p1Sm6_ratOps x4 y4 s1 s2 t1 t2)).n33,
              (p1Sm6_evalSmallDefsOf (p1Sm6_ratOps x4 y4 s1 s2 t1 t2)).n34) +
        100 * ((p1Sm6_evalSmallDefsOf (p1Sm6_ratOps x4 y4 s1 s2 t1 t2)).R ^ 2 *
          p1Sm6_opB33m (p1Sm6_ratOps x4 y4 s1 s2 t1 t2)) := by
    have h2 : ((2 : ℕ) : ℚ) = 2 := by norm_num
    have h100 : ((100 : ℕ) : ℚ) = 100 := by norm_num
    have hfel : ∀ P Q : ℚ × ℚ × ℚ × ℚ,
        p1Sm6_opFel (p1Sm6_ratOps x4 y4 s1 s2 t1 t2)
          (((2 : ℕ) : ℚ) * (p1Sm6_opBData (p1Sm6_ratOps x4 y4 s1 s2 t1 t2) x4 s1 s2).1)
          (p1Sm6_opBData (p1Sm6_ratOps x4 y4 s1 s2 t1 t2) x4 s1 s2).2.1
          (((2 : ℕ) : ℚ) * (p1Sm6_opBData (p1Sm6_ratOps x4 y4 s1 s2 t1 t2) x4 s1 s2).2.2)
          (((2 : ℕ) : ℚ) * (p1Sm6_opBData (p1Sm6_ratOps x4 y4 s1 s2 t1 t2) y4 t1 t2).1)
          (p1Sm6_opBData (p1Sm6_ratOps x4 y4 s1 s2 t1 t2) y4 t1 t2).2.1
          (((2 : ℕ) : ℚ) * (p1Sm6_opBData (p1Sm6_ratOps x4 y4 s1 s2 t1 t2) y4 t1 t2).2.2) P Q =
        4 * p1Sm6_eval4 b1 b0 d1 d0 P * p1Sm6_eval4 b1 b0 d1 d0 Q := by
      intro P Q
      rw [h2, hbd_b1, hbd_bm, hbd_b0, hbd_d1, hbd_dm, hbd_d0]
      exact p1Sm6_opFel_eq x4 y4 s1 s2 t1 t2 b1 b0 d1 d0 P Q
    obtain ⟨hs11, hs12, hs13, hs22, hs23, hs33,
            hm1, hm2, hm3, hn11, hn12, hn13, hn14, hn21, hn22, hn23, hn24,
            hn31, hn32, hn33, hn34, hR⟩ := p1Sm6_rat_small6_identities x4 y4 s1 s2 t1 t2
    let O := p1Sm6_ratOps x4 y4 s1 s2 t1 t2
    let fel := p1Sm6_opFel O (((2 : ℕ) : ℚ) *
        (p1Sm6_opBData O x4 s1 s2).1) (p1Sm6_opBData O x4 s1 s2).2.1
      (((2 : ℕ) : ℚ) * (p1Sm6_opBData O x4 s1 s2).2.2) (((2 : ℕ) : ℚ) *
        (p1Sm6_opBData O y4 t1 t2).1)
      (p1Sm6_opBData O y4 t1 t2).2.1 (((2 : ℕ) : ℚ) * (p1Sm6_opBData O y4 t1 t2).2.2)
    let ev : MvPolynomial (Fin 6) ℤ →ₐ[ℤ] ℚ := MvPolynomial.aeval ![x4, y4, s1, s2, t1, t2]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · have h : ev (p1Sm6_q3Mv p1Sm6_twoM1_lit) * ev (p1Sm6_q3Mv p1Sm6_twoM1_lit) =
          fel (ev (p1Sm6_q3Mv p1Sm6_N1_1_lit), ev (p1Sm6_q3Mv p1Sm6_N1_2_lit),
            ev (p1Sm6_q3Mv p1Sm6_N1_3_lit), ev (p1Sm6_q3Mv p1Sm6_N1_4_lit))
              (ev (p1Sm6_q3Mv p1Sm6_N1_1_lit), ev (p1Sm6_q3Mv p1Sm6_N1_2_lit),
                ev (p1Sm6_q3Mv p1Sm6_N1_3_lit), ev (p1Sm6_q3Mv p1Sm6_N1_4_lit)) +
          ((100 : ℕ) : ℚ) * (ev (p1Sm6_q3Mv p1Sm6_pR_lit) ^ 2 * p1Sm6_opB11m O) := hs11
      dsimp only [ev, fel, O] at h
      rw [hm1, hn11, hn12, hn13, hn14, hR, h100, hfel] at h; exact h
    · have h : ev (p1Sm6_q3Mv p1Sm6_twoM1_lit) * ev (p1Sm6_q3Mv p1Sm6_twoM2_lit) =
          fel (ev (p1Sm6_q3Mv p1Sm6_N1_1_lit), ev (p1Sm6_q3Mv p1Sm6_N1_2_lit),
            ev (p1Sm6_q3Mv p1Sm6_N1_3_lit), ev (p1Sm6_q3Mv p1Sm6_N1_4_lit))
              (ev (p1Sm6_q3Mv p1Sm6_N2_1_lit), ev (p1Sm6_q3Mv p1Sm6_N2_2_lit),
                ev (p1Sm6_q3Mv p1Sm6_N2_3_lit), ev (p1Sm6_q3Mv p1Sm6_N2_4_lit)) +
          ((100 : ℕ) : ℚ) * (ev (p1Sm6_q3Mv p1Sm6_pR_lit) ^ 2 * p1Sm6_opB12m O) := hs12
      dsimp only [ev, fel, O] at h
      rw [hm1, hm2, hn11, hn12, hn13, hn14, hn21, hn22, hn23, hn24, hR, h100, hfel] at h; exact h
    · have h : ev (p1Sm6_q3Mv p1Sm6_twoM1_lit) * ev (p1Sm6_q3Mv p1Sm6_twoM3_lit) =
          fel (ev (p1Sm6_q3Mv p1Sm6_N1_1_lit), ev (p1Sm6_q3Mv p1Sm6_N1_2_lit),
            ev (p1Sm6_q3Mv p1Sm6_N1_3_lit), ev (p1Sm6_q3Mv p1Sm6_N1_4_lit))
              (ev (p1Sm6_q3Mv p1Sm6_N3_1_lit), ev (p1Sm6_q3Mv p1Sm6_N3_2_lit),
                ev (p1Sm6_q3Mv p1Sm6_N3_3_lit), ev (p1Sm6_q3Mv p1Sm6_N3_4_lit)) +
          ((100 : ℕ) : ℚ) * (ev (p1Sm6_q3Mv p1Sm6_pR_lit) ^ 2 * p1Sm6_opB13m O) := hs13
      dsimp only [ev, fel, O] at h
      rw [hm1, hm3, hn11, hn12, hn13, hn14, hn31, hn32, hn33, hn34, hR, h100, hfel] at h; exact h
    · have h : ev (p1Sm6_q3Mv p1Sm6_twoM2_lit) * ev (p1Sm6_q3Mv p1Sm6_twoM2_lit) =
          fel (ev (p1Sm6_q3Mv p1Sm6_N2_1_lit), ev (p1Sm6_q3Mv p1Sm6_N2_2_lit),
            ev (p1Sm6_q3Mv p1Sm6_N2_3_lit), ev (p1Sm6_q3Mv p1Sm6_N2_4_lit))
              (ev (p1Sm6_q3Mv p1Sm6_N2_1_lit), ev (p1Sm6_q3Mv p1Sm6_N2_2_lit),
                ev (p1Sm6_q3Mv p1Sm6_N2_3_lit), ev (p1Sm6_q3Mv p1Sm6_N2_4_lit)) +
          ((100 : ℕ) : ℚ) * (ev (p1Sm6_q3Mv p1Sm6_pR_lit) ^ 2 * p1Sm6_opB22m O) := hs22
      dsimp only [ev, fel, O] at h
      rw [hm2, hn21, hn22, hn23, hn24, hR, h100, hfel] at h; exact h
    · have h : ev (p1Sm6_q3Mv p1Sm6_twoM2_lit) * ev (p1Sm6_q3Mv p1Sm6_twoM3_lit) =
          fel (ev (p1Sm6_q3Mv p1Sm6_N2_1_lit), ev (p1Sm6_q3Mv p1Sm6_N2_2_lit),
            ev (p1Sm6_q3Mv p1Sm6_N2_3_lit), ev (p1Sm6_q3Mv p1Sm6_N2_4_lit))
              (ev (p1Sm6_q3Mv p1Sm6_N3_1_lit), ev (p1Sm6_q3Mv p1Sm6_N3_2_lit),
                ev (p1Sm6_q3Mv p1Sm6_N3_3_lit), ev (p1Sm6_q3Mv p1Sm6_N3_4_lit)) +
          ((100 : ℕ) : ℚ) * (ev (p1Sm6_q3Mv p1Sm6_pR_lit) ^ 2 * p1Sm6_opB23m O) := hs23
      dsimp only [ev, fel, O] at h
      rw [hm2, hm3, hn21, hn22, hn23, hn24, hn31, hn32, hn33, hn34, hR, h100, hfel] at h; exact h
    · have h : ev (p1Sm6_q3Mv p1Sm6_twoM3_lit) * ev (p1Sm6_q3Mv p1Sm6_twoM3_lit) =
          fel (ev (p1Sm6_q3Mv p1Sm6_N3_1_lit), ev (p1Sm6_q3Mv p1Sm6_N3_2_lit),
            ev (p1Sm6_q3Mv p1Sm6_N3_3_lit), ev (p1Sm6_q3Mv p1Sm6_N3_4_lit))
              (ev (p1Sm6_q3Mv p1Sm6_N3_1_lit), ev (p1Sm6_q3Mv p1Sm6_N3_2_lit),
                ev (p1Sm6_q3Mv p1Sm6_N3_3_lit), ev (p1Sm6_q3Mv p1Sm6_N3_4_lit)) +
          ((100 : ℕ) : ℚ) * (ev (p1Sm6_q3Mv p1Sm6_pR_lit) ^ 2 * p1Sm6_opB33m O) := hs33
      dsimp only [ev, fel, O] at h
      rw [hm3, hn31, hn32, hn33, hn34, hR, h100, hfel] at h; exact h
  have p1Sm6_u4_alg (E1 E2 R C3b C2b C1b C3d C2d C1d eps : ℚ) (heps : eps = 1 ∨ eps = -1) :
      let C3 := C3b + eps * C3d
      let C2 := C2b + eps * C2d
      let C1 := C1b + eps * C1d
      let twoM1 := 2 * (C3b ^ 2 + C3d ^ 2)
      let N0 := 2 * C3b * C3d
      let twoM2 := 10 * R ^ 2 - 4 * (C3b * C2b + C3d * C2d) - E1 * twoM1
      let N1 := -2 * (C3b * C2d + C2b * C3d) - E1 * N0
      let twoM3 := 4 * (C3b * C1b + C3d * C1d) + 2 * (C2b ^ 2 + C2d ^ 2) - (E1 * twoM2 + E2 * twoM1)
      let N2 := 2 * (C3b * C1d + C1b * C3d) + 2 * C2b * C2d - (E1 * N1 + E2 * N0)
      C3 ^ 2 = twoM1 / 2 + eps * N0 ∧
      5 * R ^ 2 - 2 * C3 * C2 - E1 * C3 ^ 2 = twoM2 / 2 + eps * N1 ∧
      let z2 := 5 * R ^ 2 - 2 * C3 * C2 - E1 * C3 ^ 2
      C2 ^ 2 + 2 * C3 * C1 - E1 * z2 - E2 * C3 ^ 2 = twoM3 / 2 + eps * N2 := by
    dsimp only
    rcases heps with rfl | rfl <;> exact ⟨by ring, by ring, by ring⟩
  have p1Sm6_final_diag_j (R twoM N B : ℚ) (h : twoM * twoM = 4 * N * N + 100 * (R ^ 2 * B)) :
      (twoM / 2 + 1 * N) * (twoM / 2 + (-1) * N) + (twoM / 2 + 1 * N) * (twoM / 2 + (-1) * N) =
        50 * R ^ 2 * B := by
    linear_combination h / 2
  have p1Sm6_final_off_j (R twoMa twoMb Na Nb B : ℚ) (h : twoMa * twoMb =
      4 * Na * Nb + 100 * (R ^ 2 * B)) :
      (twoMa / 2 + 1 * Na) * (twoMb / 2 + (-1) * Nb) + (twoMb / 2 + 1 * Nb) * (twoMa / 2 +
        (-1) * Na) =
        50 * R ^ 2 * B := by
    linear_combination h / 2
  have p1Sm6_final_off_sym_j (R twoMa twoMb Na Nb B : ℚ) (h : twoMa * twoMb =
      4 * Na * Nb + 100 * (R ^ 2 * B)) :
      (twoMb / 2 + 1 * Nb) * (twoMa / 2 + (-1) * Na) + (twoMa / 2 + 1 * Na) * (twoMb / 2 +
        (-1) * Nb) =
        50 * R ^ 2 * B := by
    linear_combination h / 2
  intro R U4p U4m X Y i j
  let x₄ : ℚ := (1 / 5 : ℚ) * b₁ ^ 2 - s₁ * (s₁ ^ 2 - s₂ - 5)
  let y₄ : ℚ := (1 / 5 : ℚ) * d₁ ^ 2 - t₁ * (t₁ ^ 2 - t₂ - 5)
  let O := p1Sm6_ratOps x₄ y₄ s₁ s₂ t₁ t₂
  let r := p1Sm6_evalSmallDefsOf O
  have hbd_b1 : (p1Sm6_opBData O x₄ s₁ s₂).1 = b₁ ^ 2 := by
    dsimp only [p1Sm6_opBData, O, p1Sm6_ratOps, p1Sm6_POps.scP, p1Sm6_POps.add, p1Sm6_POps.mul,
      p1Sm6_POps.sub, p1Sm6_POps.pow, p1Sm6_POps.cstP, p1Sm6_POps.v0, p1Sm6_POps.v2, p1Sm6_POps.v3]
    dsimp only [x₄]; ring
  have hbd_bm : (p1Sm6_opBData O x₄ s₁ s₂).2.1 = 2 * b₁ * b₀ := by
    dsimp only [p1Sm6_opBData, O, p1Sm6_ratOps, p1Sm6_POps.scP, p1Sm6_POps.add, p1Sm6_POps.mul,
      p1Sm6_POps.sub, p1Sm6_POps.pow, p1Sm6_POps.cstP, p1Sm6_POps.v0, p1Sm6_POps.v2, p1Sm6_POps.v3]
    dsimp only [x₄]; linear_combination -hb1
  have hbd_b0 : (p1Sm6_opBData O x₄ s₁ s₂).2.2 = b₀ ^ 2 := by
    dsimp only [p1Sm6_opBData, O, p1Sm6_ratOps, p1Sm6_POps.scP, p1Sm6_POps.scN, p1Sm6_POps.add,
      p1Sm6_POps.mul, p1Sm6_POps.sub, p1Sm6_POps.pow, p1Sm6_POps.cstP, p1Sm6_POps.v0,
      p1Sm6_POps.v2, p1Sm6_POps.v3]
    dsimp only [x₄]; linear_combination -hb0
  have hbd_d1 : (p1Sm6_opBData O y₄ t₁ t₂).1 = d₁ ^ 2 := by
    dsimp only [p1Sm6_opBData, O, p1Sm6_ratOps, p1Sm6_POps.scP, p1Sm6_POps.add, p1Sm6_POps.mul,
      p1Sm6_POps.sub, p1Sm6_POps.pow, p1Sm6_POps.cstP, p1Sm6_POps.v1, p1Sm6_POps.v4, p1Sm6_POps.v5]
    dsimp only [y₄]; ring
  have hbd_dm : (p1Sm6_opBData O y₄ t₁ t₂).2.1 = 2 * d₁ * d₀ := by
    dsimp only [p1Sm6_opBData, O, p1Sm6_ratOps, p1Sm6_POps.scP, p1Sm6_POps.add, p1Sm6_POps.mul,
      p1Sm6_POps.sub, p1Sm6_POps.pow, p1Sm6_POps.cstP, p1Sm6_POps.v1, p1Sm6_POps.v4, p1Sm6_POps.v5]
    dsimp only [y₄]; linear_combination -hd1
  have hbd_d0 : (p1Sm6_opBData O y₄ t₁ t₂).2.2 = d₀ ^ 2 := by
    dsimp only [p1Sm6_opBData, O, p1Sm6_ratOps, p1Sm6_POps.scP, p1Sm6_POps.scN, p1Sm6_POps.add,
      p1Sm6_POps.mul, p1Sm6_POps.sub, p1Sm6_POps.pow, p1Sm6_POps.cstP, p1Sm6_POps.v1,
      p1Sm6_POps.v4, p1Sm6_POps.v5]
    dsimp only [y₄]; linear_combination -hd0
  have hEB : ∀ A1 A0 C1 C0 : ℚ,
      p1Sm6_opTwoElim O (p1Sm6_opBData O x₄ s₁ s₂).1 (p1Sm6_opBData O x₄ s₁ s₂).2.1 (p1Sm6_opBData O
        x₄ s₁ s₂).2.2 A1 A0 C1 C0 =
      2 * (A1 * b₁ + A0 * b₀) * (C1 * b₁ + C0 * b₀) := by
    intro A1 A0 C1 C0
    rw [hbd_b1, hbd_bm, hbd_b0]
    dsimp only [p1Sm6_opTwoElim, O, p1Sm6_ratOps, p1Sm6_POps.add, p1Sm6_POps.scP,
      p1Sm6_POps.mul]; ring
  have hED : ∀ A1 A0 C1 C0 : ℚ,
      p1Sm6_opTwoElim O (p1Sm6_opBData O y₄ t₁ t₂).1 (p1Sm6_opBData O y₄ t₁ t₂).2.1 (p1Sm6_opBData O
        y₄ t₁ t₂).2.2 A1 A0 C1 C0 =
      2 * (A1 * d₁ + A0 * d₀) * (C1 * d₁ + C0 * d₀) := by
    intro A1 A0 C1 C0
    rw [hbd_d1, hbd_dm, hbd_d0]
    dsimp only [p1Sm6_opTwoElim, O, p1Sm6_ratOps, p1Sm6_POps.add, p1Sm6_POps.scP,
      p1Sm6_POps.mul]; ring
  have hrR : r.R = R := by
    change ((s₁ - t₁) ^ 2 * s₂ + (s₁ - t₁) * (t₂ - s₂) * s₁) + (t₂ - s₂) ^ 2 = R
    ring
  let N0 : ℚ := p1Sm6_eval4 b₁ b₀ d₁ d₀ (r.n11, r.n12, r.n13, r.n14)
  let N1 : ℚ := p1Sm6_eval4 b₁ b₀ d₁ d₀ (r.n21, r.n22, r.n23, r.n24)
  let N2 : ℚ := p1Sm6_eval4 b₁ b₀ d₁ d₀ (r.n31, r.n32, r.n33, r.n34)
  let al1p : ℚ := s₁ - t₁
  let al0p : ℚ := t₂ - s₂
  let c3b1 : ℚ := al0p
  let c3b0 : ℚ := -al1p
  let cu0b1 : ℚ := al1p * s₂
  let cu0b0 : ℚ := al1p * s₁ + al0p
  let c2b1 : ℚ := cu0b1 - t₁ * c3b1
  let c2b0 : ℚ := cu0b0 - t₁ * c3b0
  let c1b1 : ℚ := t₂ * c3b1 - t₁ * cu0b1
  let c1b0 : ℚ := t₂ * c3b0 - t₁ * cu0b0
  let c3d1 : ℚ := -al0p
  let c3d0 : ℚ := al1p
  let cu0d1 : ℚ := -(al1p * t₂)
  let cu0d0 : ℚ := -(al1p * t₁ + al0p)
  let c2d1 : ℚ := cu0d1 - s₁ * c3d1
  let c2d0 : ℚ := cu0d0 - s₁ * c3d0
  let c1d1 : ℚ := s₂ * c3d1 - s₁ * cu0d1
  let c1d0 : ℚ := s₂ * c3d0 - s₁ * cu0d0
  let C3b : ℚ := c3b1 * b₁ + c3b0 * b₀
  let C2b : ℚ := c2b1 * b₁ + c2b0 * b₀
  let C1b : ℚ := c1b1 * b₁ + c1b0 * b₀
  let C3d : ℚ := c3d1 * d₁ + c3d0 * d₀
  let C2d : ℚ := c2d1 * d₁ + c2d0 * d₀
  let C1d : ℚ := c1d1 * d₁ + c1d0 * d₀
  have htwoM1 : r.twoM1 = 2 * (C3b ^ 2 + C3d ^ 2) := by
    change p1Sm6_opTwoElim O (p1Sm6_opBData O x₄ s₁ s₂).1 (p1Sm6_opBData O x₄ s₁ s₂).2.1
        (p1Sm6_opBData O x₄ s₁ s₂).2.2 c3b1 c3b0 c3b1 c3b0 +
      p1Sm6_opTwoElim O (p1Sm6_opBData O y₄ t₁ t₂).1 (p1Sm6_opBData O y₄ t₁ t₂).2.1 (p1Sm6_opBData O
        y₄ t₁ t₂).2.2 c3d1 c3d0 c3d1 c3d0 = _
    rw [hEB, hED]; dsimp only [C3b, C3d]; ring
  have hN0 : N0 = 2 * C3b * C3d := by
    change p1Sm6_eval4 b₁ b₀ d₁ d₀ (((2 : ℕ) : ℚ) * (c3b1 * c3d1), ((2 : ℕ) : ℚ) * (c3b1 * c3d0),
      ((2 : ℕ) : ℚ) * (c3b0 * c3d1), ((2 : ℕ) : ℚ) * (c3b0 * c3d0)) = _
    simp only [p1Sm6_eval4, C3b, C3d, Nat.cast_ofNat]; ring
  have htwoM2 : r.twoM2 = 10 * R ^ 2 - 4 * (C3b * C2b + C3d * C2d) - (s₁ + t₁) * r.twoM1 := by
    change ((10 : ℕ) : ℚ) * r.R ^ 2 - ((2 : ℕ) : ℚ) * (
      p1Sm6_opTwoElim O (p1Sm6_opBData O x₄ s₁ s₂).1 (p1Sm6_opBData O x₄ s₁ s₂).2.1 (p1Sm6_opBData O
        x₄ s₁ s₂).2.2 c3b1 c3b0 c2b1 c2b0 +
      p1Sm6_opTwoElim O (p1Sm6_opBData O y₄ t₁ t₂).1 (p1Sm6_opBData O y₄ t₁ t₂).2.1 (p1Sm6_opBData O
        y₄ t₁ t₂).2.2 c3d1 c3d0 c2d1 c2d0) -
      (s₁ + t₁) * r.twoM1 = _
    rw [hrR, hEB, hED]; simp only [C3b, C2b, C3d, C2d, Nat.cast_ofNat]; ring
  have hN1 : N1 = -2 * (C3b * C2d + C2b * C3d) - (s₁ + t₁) * N0 := by
    change p1Sm6_eval4 b₁ b₀ d₁ d₀
      (-(((2 : ℕ) : ℚ) * (c3b1 * c2d1 + c2b1 * c3d1)) - (s₁ + t₁) * r.n11,
       -(((2 : ℕ) : ℚ) * (c3b1 * c2d0 + c2b1 * c3d0)) - (s₁ + t₁) * r.n12,
       -(((2 : ℕ) : ℚ) * (c3b0 * c2d1 + c2b0 * c3d1)) - (s₁ + t₁) * r.n13,
       -(((2 : ℕ) : ℚ) * (c3b0 * c2d0 + c2b0 * c3d0)) - (s₁ + t₁) * r.n14) = _
    have hn1e : N0 = p1Sm6_eval4 b₁ b₀ d₁ d₀ (r.n11, r.n12, r.n13, r.n14) := rfl
    rw [hn1e]; simp only [p1Sm6_eval4, C3b, C2b, C3d, C2d, Nat.cast_ofNat]; ring
  have htwoM3 : r.twoM3 = 4 * (C3b * C1b + C3d * C1d) + 2 * (C2b ^ 2 + C2d ^ 2) -
      ((s₁ + t₁) * r.twoM2 + (s₂ + t₂ + s₁ * t₁) * r.twoM1) := by
    change ((2 : ℕ) : ℚ) * (
      p1Sm6_opTwoElim O (p1Sm6_opBData O x₄ s₁ s₂).1 (p1Sm6_opBData O x₄ s₁ s₂).2.1 (p1Sm6_opBData O
        x₄ s₁ s₂).2.2 c3b1 c3b0 c1b1 c1b0 +
      p1Sm6_opTwoElim O (p1Sm6_opBData O y₄ t₁ t₂).1 (p1Sm6_opBData O y₄ t₁ t₂).2.1 (p1Sm6_opBData O
        y₄ t₁ t₂).2.2 c3d1 c3d0 c1d1 c1d0) +
      (p1Sm6_opTwoElim O (p1Sm6_opBData O x₄ s₁ s₂).1 (p1Sm6_opBData O x₄ s₁ s₂).2.1 (p1Sm6_opBData
        O x₄ s₁ s₂).2.2 c2b1 c2b0 c2b1 c2b0 +
       p1Sm6_opTwoElim O (p1Sm6_opBData O y₄ t₁ t₂).1 (p1Sm6_opBData O y₄ t₁ t₂).2.1 (p1Sm6_opBData
         O y₄ t₁ t₂).2.2 c2d1 c2d0 c2d1 c2d0) -
      ((s₁ + t₁) * r.twoM2 + (s₂ + t₂ + s₁ * t₁) * r.twoM1) = _
    rw [hEB, hED, hEB, hED]; simp only [C3b, C2b, C1b, C3d, C2d, C1d, Nat.cast_ofNat]; ring
  have hN2 : N2 = 2 * (C3b * C1d + C1b * C3d) + 2 * C2b * C2d -
      ((s₁ + t₁) * N1 + (s₂ + t₂ + s₁ * t₁) * N0) := by
    change p1Sm6_eval4 b₁ b₀ d₁ d₀
      (((2 : ℕ) : ℚ) * (c3b1 * c1d1 + c1b1 * c3d1) + ((2 : ℕ) : ℚ) * (c2b1 * c2d1) - ((s₁ +
        t₁) * r.n21 + (s₂ + t₂ + s₁ * t₁) * r.n11),
       ((2 : ℕ) : ℚ) * (c3b1 * c1d0 + c1b1 * c3d0) + ((2 : ℕ) : ℚ) * (c2b1 * c2d0) - ((s₁ +
         t₁) * r.n22 + (s₂ + t₂ + s₁ * t₁) * r.n12),
       ((2 : ℕ) : ℚ) * (c3b0 * c1d1 + c1b0 * c3d1) + ((2 : ℕ) : ℚ) * (c2b0 * c2d1) - ((s₁ +
         t₁) * r.n23 + (s₂ + t₂ + s₁ * t₁) * r.n13),
       ((2 : ℕ) : ℚ) * (c3b0 * c1d0 + c1b0 * c3d0) + ((2 : ℕ) : ℚ) * (c2b0 * c2d0) - ((s₁ +
         t₁) * r.n24 + (s₂ + t₂ + s₁ * t₁) * r.n14)) = _
    have hn1e : N0 = p1Sm6_eval4 b₁ b₀ d₁ d₀ (r.n11, r.n12, r.n13, r.n14) := rfl
    have hn2e : N1 = p1Sm6_eval4 b₁ b₀ d₁ d₀ (r.n21, r.n22, r.n23, r.n24) := rfl
    rw [hn1e, hn2e]; simp only [p1Sm6_eval4, C3b, C2b, C1b, C3d, C2d, C1d, Nat.cast_ofNat]; ring
  have hU4_split : ∀ eps : ℚ, (eps = 1 ∨ eps = -1) →
      let U := j45CoprimeU4 s₁ s₂ b₁ b₀ t₁ t₂ d₁ d₀ eps
      U 0 = r.twoM1 / 2 + eps * N0 ∧ U 1 = r.twoM2 / 2 + eps * N1 ∧ U 2 = r.twoM3 / 2 + eps * N2 :=
        by
    intro eps heps
    dsimp only
    let u1 : ℚ := b₁ * al0p - b₀ * al1p
    let u0 : ℚ := b₁ * al1p * s₂ + b₀ * (al1p * s₁ + al0p)
    let v1 : ℚ := -d₁ * al0p + d₀ * al1p
    let v0 : ℚ := -d₁ * al1p * t₂ - d₀ * (al1p * t₁ + al0p)
    let C3 : ℚ := u1 + eps * v1
    let C2 : ℚ := (u0 - t₁ * u1) + eps * (v0 - s₁ * v1)
    let C1 : ℚ := (t₂ * u1 - t₁ * u0) + eps * (s₂ * v1 - s₁ * v0)
    have hC3 : C3 = C3b + eps * C3d := by
      simp only [C3, u1, v1, C3b, C3d, c3b1, c3b0, c3d1, c3d0]; ring
    have hC2 : C2 = C2b + eps * C2d := by
      simp only [C2, u1, u0, v1, v0, C2b, C2d, c2b1, c2b0, cu0b1, cu0b0, c3b1, c3b0,
        c2d1, c2d0, cu0d1, cu0d0, c3d1, c3d0]; ring
    have hC1 : C1 = C1b + eps * C1d := by
      simp only [C1, u1, u0, v1, v0, C1b, C1d, c1b1, c1b0, cu0b1, cu0b0, c3b1, c3b0,
        c1d1, c1d0, cu0d1, cu0d0, c3d1, c3d0]; ring
    obtain ⟨ha0, ha1, ha2⟩ := p1Sm6_u4_alg (s₁ + t₁) (s₂ + t₂ + s₁ *
        t₁) R C3b C2b C1b C3d C2d C1d eps heps
    refine ⟨?_, ?_, ?_⟩
    · change C3 ^ 2 = r.twoM1 / 2 + eps * N0
      rw [hC3, htwoM1, hN0]; exact ha0
    · change 5 * R ^ 2 - 2 * C3 * C2 - (s₁ + t₁) * C3 ^ 2 = r.twoM2 / 2 + eps * N1
      rw [hC3, hC2, htwoM2, htwoM1, hN1, hN0]; exact ha1
    · change let z2 := 5 * R ^ 2 - 2 * C3 * C2 - (s₁ + t₁) * C3 ^ 2
        C2 ^ 2 + 2 * C3 * C1 - (s₁ + t₁) * z2 - (s₂ + t₂ + s₁ * t₁) * C3 ^ 2 =
          r.twoM3 / 2 + eps * N2
      rw [hC3, hC2, hC1, htwoM3, htwoM2, htwoM1, hN2, hN1, hN0]; exact ha2
  obtain ⟨hp0, hp1, hp2⟩ : U4p 0 = r.twoM1 / 2 + 1 * N0 ∧ U4p 1 = r.twoM2 / 2 + 1 * N1 ∧ U4p 2 =
      r.twoM3 / 2 + 1 * N2 :=
    hU4_split 1 (Or.inl rfl)
  obtain ⟨hm0_u, hm1_u, hm2_u⟩ : U4m 0 = r.twoM1 / 2 + (-1) * N0 ∧ U4m 1 =
      r.twoM2 / 2 + (-1) * N1 ∧ U4m 2 = r.twoM3 / 2 + (-1) * N2 :=
    hU4_split (-1) (Or.inr rfl)
  obtain ⟨hs11, hs12, hs13, hs22, hs23, hs33⟩ :=
    p1Sm6_rat_small6_direct x₄ y₄ s₁ s₂ t₁ t₂ b₁ b₀ d₁ d₀ hbd_b1 hbd_bm hbd_b0 hbd_d1 hbd_dm hbd_d0
  rw [hrR] at hs11 hs12 hs13 hs22 hs23 hs33
  have hk11 : rkummerB11_45 X Y = p1Sm6_opB11m O :=
      p1Sm6_rkB11_eq x₄ y₄ s₁ s₂ t₁ t₂ X Y rfl rfl rfl rfl rfl rfl rfl rfl
  have hk12 : rkummerB12_45 X Y = p1Sm6_opB12m O :=
      p1Sm6_rkB12_eq x₄ y₄ s₁ s₂ t₁ t₂ X Y rfl rfl rfl rfl rfl rfl rfl rfl
  have hk13 : rkummerB13_45 X Y = p1Sm6_opB13m O :=
      p1Sm6_rkB13_eq x₄ y₄ s₁ s₂ t₁ t₂ X Y rfl rfl rfl rfl rfl rfl rfl rfl
  have hk22 : rkummerB22_45 X Y = p1Sm6_opB22m O :=
      p1Sm6_rkB22_eq x₄ y₄ s₁ s₂ t₁ t₂ X Y rfl rfl rfl rfl rfl rfl rfl rfl
  have hk23 : rkummerB23_45 X Y = p1Sm6_opB23m O :=
      p1Sm6_rkB23_eq x₄ y₄ s₁ s₂ t₁ t₂ X Y rfl rfl rfl rfl rfl rfl rfl rfl
  have hk33 : rkummerB33_45 X Y = p1Sm6_opB33m O :=
      p1Sm6_rkB33_eq x₄ y₄ s₁ s₂ t₁ t₂ X Y rfl rfl rfl rfl rfl rfl rfl rfl
  have _ := hR
  fin_cases i <;> fin_cases j <;> dsimp only [Fin.castSucc, Fin.castAdd, Fin.castLE]
  · change U4p 0 * U4m 0 + U4p 0 * U4m 0 = 50 * R ^ 2 * rkummerB11_45 X Y
    rw [hk11, hp0, hm0_u]; exact p1Sm6_final_diag_j R r.twoM1 N0 (p1Sm6_opB11m O) hs11
  · change U4p 0 * U4m 1 + U4p 1 * U4m 0 = 50 * R ^ 2 * rkummerB12_45 X Y
    rw [hk12, hp0, hp1, hm0_u,
        hm1_u]; exact p1Sm6_final_off_j R r.twoM1 r.twoM2 N0 N1 (p1Sm6_opB12m O) hs12
  · change U4p 0 * U4m 2 + U4p 2 * U4m 0 = 50 * R ^ 2 * rkummerB13_45 X Y
    rw [hk13, hp0, hp2, hm0_u,
        hm2_u]; exact p1Sm6_final_off_j R r.twoM1 r.twoM3 N0 N2 (p1Sm6_opB13m O) hs13
  · change U4p 1 * U4m 0 + U4p 0 * U4m 1 = 50 * R ^ 2 * rkummerB12_45 X Y
    rw [hk12, hp0, hp1, hm0_u,
        hm1_u]; exact p1Sm6_final_off_sym_j R r.twoM1 r.twoM2 N0 N1 (p1Sm6_opB12m O) hs12
  · change U4p 1 * U4m 1 + U4p 1 * U4m 1 = 50 * R ^ 2 * rkummerB22_45 X Y
    rw [hk22, hp1, hm1_u]; exact p1Sm6_final_diag_j R r.twoM2 N1 (p1Sm6_opB22m O) hs22
  · change U4p 1 * U4m 2 + U4p 2 * U4m 1 = 50 * R ^ 2 * rkummerB23_45 X Y
    rw [hk23, hp1, hp2, hm1_u,
        hm2_u]; exact p1Sm6_final_off_j R r.twoM2 r.twoM3 N1 N2 (p1Sm6_opB23m O) hs23
  · change U4p 2 * U4m 0 + U4p 0 * U4m 2 = 50 * R ^ 2 * rkummerB13_45 X Y
    rw [hk13, hp0, hp2, hm0_u,
        hm2_u]; exact p1Sm6_final_off_sym_j R r.twoM1 r.twoM3 N0 N2 (p1Sm6_opB13m O) hs13
  · change U4p 2 * U4m 1 + U4p 1 * U4m 2 = 50 * R ^ 2 * rkummerB23_45 X Y
    rw [hk23, hp1, hp2, hm1_u,
        hm2_u]; exact p1Sm6_final_off_sym_j R r.twoM2 r.twoM3 N1 N2 (p1Sm6_opB23m O) hs23
  · change U4p 2 * U4m 2 + U4p 2 * U4m 2 = 50 * R ^ 2 * rkummerB33_45 X Y
    rw [hk33, hp2, hm2_u]; exact p1Sm6_final_diag_j R r.twoM3 N2 (p1Sm6_opB33m O) hs33

end SingmastersConjecture
