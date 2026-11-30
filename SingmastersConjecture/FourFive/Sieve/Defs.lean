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
# Shared Mordell–Weil Sieve Definitions (Pillar 6)

Defines the good-prime predicate, `ZMod p` basis, pure-`ℕ` Cantor/Harley arithmetic,
BST/walk/M1-tree verifiers, prime-batch specifications, and lattice parameters shared by all
Pillar 6 (`refined_mw_sieve_exclusion`) leaves.
-/

@[expose] public section

namespace SingmastersConjecture

def Sieve45GoodPrime (p : ℕ) : Prop :=
  p.Prime ∧ p ≠ 2 ∧ p ≠ 5 ∧ p ≠ 29 ∧ p ≠ 1009

noncomputable def sieve45BasisModP (p : ℕ) [Fact p.Prime] [Fact ((5 : ZMod p) ≠ 0)]
    (h2 : (2 : ZMod p) ≠ 0) : Fin 4 → J45 (ZMod p) :=
  ![j45Point (-2 : ZMod p) 5
      (by simp only [curvePoly45, polyF45, Polynomial.eval_mul, Polynomial.eval_add,
            Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
              Polynomial.eval_ofNat]; ring)
      (Or.inl (mul_ne_zero h2 Fact.out)),
    j45Point (-1 : ZMod p) 5
      (by simp only [curvePoly45, polyF45, Polynomial.eval_mul, Polynomial.eval_add,
            Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
              Polynomial.eval_ofNat]; ring)
      (Or.inl (mul_ne_zero h2 Fact.out)),
    j45Point (0 : ZMod p) 5
      (by simp only [curvePoly45, polyF45, Polynomial.eval_mul, Polynomial.eval_add,
            Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
              Polynomial.eval_ofNat]; ring)
      (Or.inl (mul_ne_zero h2 Fact.out)),
    j45Point (1 : ZMod p) 5
      (by simp only [curvePoly45, polyF45, Polynomial.eval_mul, Polynomial.eval_add,
            Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
              Polynomial.eval_ofNat]; ring)
      (Or.inl (mul_ne_zero h2 Fact.out))]

def sieve45FNat {α : Type} (n : Nat) (k : Nat → α) : α :=
  match n with
  | 0 => k 0
  | m + 1 => k (m + 1)

def sieve45PowModAux (p : Nat) : Nat → Nat → Nat → Nat → Nat
  | 0, _, _, acc => acc
  | fuel + 1, b, e, acc =>
    match Nat.beq e 0 with
    | true => acc
    | false =>
      sieve45FNat ((b * b) % p) fun b2 =>
      match Nat.beq (e % 2) 1 with
      | true =>
        sieve45FNat ((acc * b) % p) fun acc' =>
        sieve45PowModAux p fuel b2 (e / 2) acc'
      | false =>
        sieve45PowModAux p fuel b2 (e / 2) acc

def sieve45PowMod (p b e : Nat) : Nat :=
  sieve45FNat (b % p) fun bm => sieve45PowModAux p (Nat.log2 e + 1) bm e (1 % p)

def sieve45EgcdAux : Nat → Nat → Nat → Nat → Nat → Nat → Nat
  | 0, _, _, _, _, _ => 0
  | fuel + 1, p, a, b, sa, sb =>
    match b with
    | 0 => match Nat.beq a 1 with | true => sa | false => 0
    | _ =>
      sieve45FNat (a / b) fun q =>
      sieve45FNat (a % b) fun r =>
      sieve45FNat ((q * sb) % p) fun qsb =>
      sieve45FNat ((sa + p - qsb) % p) fun snext =>
        sieve45EgcdAux fuel p b r sb snext

def sieve45Inv (p a : Nat) : Nat :=
  sieve45FNat (a % p) fun am =>
    match Nat.beq am 0 with
    | true => 0
    | false => sieve45EgcdAux 36 p p am 0 1

abbrev Sieve45Div2 := Nat × Nat × Nat × Nat

abbrev Sieve45Div := Option (Option (Sum (Nat × Nat) Sieve45Div2))

abbrev s45Zero : Sieve45Div := some none

abbrev s45Deg1 (u0 v0 : Nat) : Sieve45Div := some (some (Sum.inl (u0, v0)))

abbrev s45Deg2 (u1 u0 v1 v0 : Nat) : Sieve45Div := some (some (Sum.inr (u1, u0, v1, v0)))

abbrev s45Invalid : Sieve45Div := none

abbrev s45Div2ToDiv (d : Sieve45Div2) : Sieve45Div := some (some (Sum.inr d))

def sieve45FDiv2 {α : Type} (d : Sieve45Div2) (k : Sieve45Div2 → α) : α :=
  match d with
  | (u1, u0, v1, v0) =>
    sieve45FNat u1 fun u1' =>
    sieve45FNat u0 fun u0' =>
    sieve45FNat v1 fun v1' =>
    sieve45FNat v0 fun v0' =>
      k (u1', u0', v1', v0')

def sieve45Div2Eq (a b : Sieve45Div2) : Bool :=
  match Nat.beq a.1 b.1 with
  | false => false
  | true => match Nat.beq a.2.1 b.2.1 with
    | false => false
    | true => match Nat.beq a.2.2.1 b.2.2.1 with
      | false => false
      | true => Nat.beq a.2.2.2 b.2.2.2

def sieve45HarleyPart2 (p u11 u10 u21 u20 v21 v20 r s1p s0p winv : Nat) : Sieve45Div2 :=
  sieve45FNat (((winv * r % p) * r) % p) fun s1inv =>
  sieve45FNat (((winv * s1p % p) * s1p) % p) fun s1 =>
  sieve45FNat (((winv * s1p % p) * s0p) % p) fun s0 =>
  sieve45FNat ((s0 + s1 * u21) % p) fun B2 =>
  sieve45FNat ((s0 * u21 + s1 * u20 + v21) % p) fun B1 =>
  sieve45FNat ((s0 * u20 + v20) % p) fun B0 =>
  sieve45FNat ((u11 + u21) % p) fun c3 =>
  sieve45FNat ((u10 + u20 + u11 * u21) % p) fun c2 =>
  sieve45FNat ((s1inv * s1inv) % p) fun s1inv2 =>
  sieve45FNat (((2 * s1 * B2 + 2 * p - 5) * s1inv2 + p - c3) % p) fun u1n =>
  sieve45FNat (((B2 * B2 + 2 * s1 * B1) * s1inv2 + 2 * p - (c3 * u1n) % p - c2) % p) fun u0n =>
  sieve45FNat ((B2 + p - (s1 * u1n) % p) % p) fun q0 =>
  sieve45FNat ((s1 * u0n + q0 * u1n + p - B1) % p) fun v1n =>
  sieve45FNat ((q0 * u0n + p - B0) % p) fun v0n =>
  (u1n, u0n, v1n, v0n)

def sieve45HarleyWit (p : Nat) (d1 d2 : Sieve45Div2) (winv : Nat) : Sieve45Div2 :=
  match Nat.beq d1.1 p with
  | true => (p, 0, 0, 0)
  | false =>
    let u11 := d1.1; let u10 := d1.2.1; let v11 := d1.2.2.1; let v10 := d1.2.2.2
    let u21 := d2.1; let u20 := d2.2.1; let v21 := d2.2.2.1; let v20 := d2.2.2.2
    sieve45FNat ((u11 + p - u21) % p) fun z1 =>
    sieve45FNat ((u20 + p - u10) % p) fun z2 =>
    sieve45FNat ((u11 * z1 + z2) % p) fun z3 =>
    sieve45FNat ((z2 * z3 + (z1 * z1 % p) * u10) % p) fun r =>
    sieve45FNat ((v11 + p - v21) % p) fun w1 =>
    sieve45FNat ((v10 + p - v20) % p) fun w0 =>
    sieve45FNat ((w1 * z1) % p) fun t =>
    sieve45FNat ((w1 * z3 + w0 * z1 + p - (t * u11) % p) % p) fun s1p =>
    sieve45FNat ((w0 * z3 + p - (t * u10) % p) % p) fun s0p =>
    match Nat.beq (((r * s1p % p) * winv) % p) 1 with
    | true => sieve45HarleyPart2 p u11 u10 u21 u20 v21 v20 r s1p s0p winv
    | false => (p, 0, 0, 0)

def sieve45HarleyDblWit (p : Nat) (d : Sieve45Div2) (winv : Nat) : Sieve45Div2 :=
  match Nat.beq d.1 p with
  | true => (p, 0, 0, 0)
  | false =>
    let u1 := d.1; let u0 := d.2.1; let v1 := d.2.2.1; let v0 := d.2.2.2
    sieve45FNat ((u1 * u1) % p) fun u1_2 =>
    sieve45FNat ((15 * u1_2 + p - (10 * u0) % p + p - 25 % p) % p) fun k1 =>
    sieve45FNat ((20 * u1 * u0 + 25 * u1 + 2 * p - (v1 * v1) % p -
      (5 * u1_2 % p * u1) % p) % p) fun k0 =>
    sieve45FNat ((2 * (v0 + p - (u1 * v1) % p)) % p) fun z0 =>
    sieve45FNat ((p - (2 * v1) % p) % p) fun z1 =>
    sieve45FNat ((4 * (v0 * v0 + u0 * (v1 * v1 % p) + p - (u1 * v0 % p * v1) % p)) % p) fun r =>
    sieve45FNat ((k1 * z1) % p) fun t =>
    sieve45FNat ((k1 * z0 + k0 * z1 + p - (t * u1) % p) % p) fun s1p =>
    sieve45FNat ((k0 * z0 + p - (t * u0) % p) % p) fun s0p =>
    match Nat.beq (((r * s1p % p) * winv) % p) 1 with
    | true => sieve45HarleyPart2 p u1 u0 u1 u0 v1 v0 r s1p s0p winv
    | false => (p, 0, 0, 0)

abbrev Sieve45BlkTree := List (Nat × Nat)

def sieve45Step2 (p : Nat) (step : Sieve45Div2) (b : Nat) (d : Sieve45Div2) : Sieve45Div2 :=
  sieve45FNat (b % 0x10000) fun w0 =>
  sieve45FNat (b / 0x10000) fun w1 =>
  sieve45FDiv2 (sieve45HarleyWit p d step w0) fun d1 =>
  sieve45HarleyWit p d1 step w1

def sieve45Step4 (p : Nat) (step : Sieve45Div2) (b : Nat) (d : Sieve45Div2) : Sieve45Div2 :=
  sieve45FNat (b % 0x100000000) fun lo =>
  sieve45FNat (b / 0x100000000) fun hi =>
  sieve45FDiv2 (sieve45Step2 p step lo d) fun d1 =>
  sieve45Step2 p step hi d1

def sieve45Step8 (p : Nat) (step : Sieve45Div2) (b : Nat) (d : Sieve45Div2) : Sieve45Div2 :=
  sieve45FNat (b % 0x10000000000000000) fun lo =>
  sieve45FNat (b / 0x10000000000000000) fun hi =>
  sieve45FDiv2 (sieve45Step4 p step lo d) fun d1 =>
  sieve45Step4 p step hi d1

def sieve45Step16 (p : Nat) (step : Sieve45Div2) (b : Nat) (d : Sieve45Div2) : Sieve45Div2 :=
  sieve45FNat (b % 0x100000000000000000000000000000000) fun lo =>
  sieve45FNat (b / 0x100000000000000000000000000000000) fun hi =>
  sieve45FDiv2 (sieve45Step8 p step lo d) fun d1 =>
  sieve45Step8 p step hi d1

def sieve45EvalBlkTree (p : Nat) (step : Sieve45Div2) : Sieve45BlkTree → Sieve45Div2 → Sieve45Div2
  | [], d => d
  | (tag, b) :: rest, d =>
    let d1 := match tag with
      | 0 => sieve45Step16 p step b d
      | 1 => sieve45Step8 p step b d
      | 2 => sieve45Step4 p step b d
      | 3 => sieve45Step2 p step b d
      | _ => sieve45HarleyWit p d step b
    sieve45FDiv2 d1 fun d1' => sieve45EvalBlkTree p step rest d1'

def sieve45BlkTreeLen : Sieve45BlkTree → Nat
  | [] => 0
  | (tag, _) :: rest =>
    (match tag with | 0 => 16 | 1 => 8 | 2 => 4 | 3 => 2 | _ => 1) + sieve45BlkTreeLen rest

def sieve45DivEq : Sieve45Div → Sieve45Div → Bool
  | some none, some none => true
  | some (some (Sum.inl (a, b))), some (some (Sum.inl (c, d))) =>
    match Nat.beq a c with | true => Nat.beq b d | false => false
  | some (some (Sum.inr a)), some (some (Sum.inr b)) =>
    sieve45Div2Eq a b
  | none, none => true
  | _, _ => false

def sieve45DivNeg (p : Nat) : Sieve45Div → Sieve45Div
  | some none => s45Zero
  | some (some (Sum.inl (u0, v0))) => s45Deg1 u0 ((p - v0 % p) % p)
  | some (some (Sum.inr (u1, u0, v1, v0))) => s45Deg2 u1 u0 ((p - v1 % p) % p) ((p - v0 % p) % p)
  | none => s45Invalid

def sieve45DivCanonical (p : Nat) : Sieve45Div → Bool
  | some none => true
  | some (some (Sum.inl (u0, v0))) => Nat.blt u0 p && Nat.blt v0 p
  | some (some (Sum.inr (u1, u0, v1,
    v0))) => Nat.blt u1 p && Nat.blt u0 p && Nat.blt v1 p && Nat.blt v0 p
  | none => false

def sieve45DivPack (p : Nat) : Sieve45Div → Nat
  | some none => 0
  | some (some (Sum.inl (u0, v0))) => 1 + u0 + p * v0
  | some (some (Sum.inr (u1, u0, v1, v0))) => 1 + p * p + u1 + p * (u0 + p * (v1 + p * v0))
  | none => 0

def sieve45BasisDiv (p : Nat) (i : Fin 4) : Sieve45Div :=
  match i with
  | ⟨0, _⟩ => s45Deg1 ((p - 2 % p) % p) (5 % p)
  | ⟨1, _⟩ => s45Deg1 ((p - 1 % p) % p) (5 % p)
  | ⟨2, _⟩ => s45Deg1 0 (5 % p)
  | ⟨3, _⟩ => s45Deg1 (1 % p) (5 % p)


def sieve45PTrim : List Nat → List Nat
  | [] => []
  | c :: cs =>
    match sieve45PTrim cs with
    | [] => match Nat.beq c 0 with | true => [] | false => [c]
    | cs' => c :: cs'

def sieve45PMod (p : Nat) (a : List Nat) : List Nat :=
  sieve45PTrim (a.map (· % p))

def sieve45PAdd (p : Nat) : List Nat → List Nat → List Nat
  | [], b => sieve45PMod p b
  | a, [] => sieve45PMod p a
  | x :: xs, y :: ys => sieve45PTrim (((x + y) % p) :: sieve45PAdd p xs ys)

def sieve45PScale (p s : Nat) (a : List Nat) : List Nat :=
  sieve45PTrim (a.map (fun c => (s * c) % p))

def sieve45PNeg (p : Nat) (a : List Nat) : List Nat :=
  sieve45PTrim (a.map (fun c => (p - c % p) % p))

def sieve45PSub (p : Nat) (a b : List Nat) : List Nat :=
  sieve45PAdd p a (sieve45PNeg p b)

def sieve45PMul (p : Nat) : List Nat → List Nat → List Nat
  | [], _ => []
  | x :: xs, b => sieve45PAdd p (sieve45PScale p x b) (0 :: sieve45PMul p xs b)

def sieve45PEq (p : Nat) (a b : List Nat) : Bool :=
  match sieve45PSub p a b with
  | [] => true
  | _ => false

def sieve45PLead : List Nat → Nat
  | [] => 0
  | [c] => c
  | _ :: cs => sieve45PLead cs

def sieve45PDivModAux (p : Nat) (b : List Nat) (invLb : Nat) : Nat → List Nat → List Nat →
  List Nat × List Nat
  | 0, q, r => (sieve45PTrim q, sieve45PTrim r)
  | fuel + 1, q, r =>
    let r' := sieve45PTrim r
    if r'.length < b.length then (sieve45PTrim q, r')
    else
      let k := r'.length - b.length
      let c := (sieve45PLead r' * invLb) % p
      let term := List.replicate k 0 ++ [c]
      let q' := sieve45PAdd p q term
      let r'' := sieve45PSub p r' (sieve45PMul p term b)
      sieve45PDivModAux p b invLb fuel q' r''

def sieve45PDivMod (p : Nat) (a b : List Nat) : List Nat × List Nat :=
  let b' := sieve45PMod p b
  match b' with
  | [] => ([], sieve45PMod p a)
  | _ => sieve45PDivModAux p b' (sieve45Inv p (sieve45PLead b')) 12 [] (sieve45PMod p a)

def sieve45PXgcdAux (p : Nat) : Nat → List Nat → List Nat → List Nat → List Nat → List Nat →
  List Nat →
    List Nat × List Nat × List Nat
  | 0, r0, _, s0, _, t0, _ => (r0, s0, t0)
  | fuel + 1, r0, r1, s0, s1, t0, t1 =>
    match sieve45PTrim r1 with
    | [] => (r0, s0, t0)
    | r1' =>
      let (q, r2) := sieve45PDivMod p r0 r1'
      sieve45PXgcdAux p fuel r1' r2 s1 (sieve45PSub p s0 (sieve45PMul p q s1))
        t1 (sieve45PSub p t0 (sieve45PMul p q t1))

def sieve45PXgcd (p : Nat) (a b : List Nat) : List Nat × List Nat × List Nat :=
  sieve45PXgcdAux p 12 (sieve45PMod p a) (sieve45PMod p b) [1] [] [] [1]

def sieve45FPoly (p : Nat) : List Nat :=
  [25 % p, 20 % p, 0, (p - 25 % p) % p, 0, 5 % p]

def sieve45DivToPoly (p : Nat) : Sieve45Div → List Nat × List Nat
  | some none => ([1], [])
  | some (some (Sum.inl (u0, v0))) => ([(p - u0 % p) % p, 1], sieve45PTrim [v0 % p])
  | some (some (Sum.inr (u1, u0, v1, v0))) => ([u0 % p, u1 % p, 1], sieve45PTrim [v0 % p, v1 % p])
  | none => ([], [])

def sieve45PolyToDiv (p : Nat) (a b : List Nat) : Sieve45Div :=
  let a' := sieve45PMod p a
  let b' := sieve45PMod p b
  match a' with
  | [1] => match b' with | [] => s45Zero | _ => s45Invalid
  | [a0, 1] =>
    match b' with
    | [] => s45Deg1 ((p - a0) % p) 0
    | [v0] => s45Deg1 ((p - a0) % p) v0
    | _ => s45Invalid
  | [a0, a1, 1] =>
    match b' with
    | [] => s45Deg2 a1 a0 0 0
    | [v0] => s45Deg2 a1 a0 0 v0
    | [v0, v1] => s45Deg2 a1 a0 v1 v0
    | _ => s45Invalid
  | _ => s45Invalid

def sieve45PolyAdd (p : Nat) (d1 d2 : Sieve45Div) : Sieve45Div :=
  let (a1, b1) := sieve45DivToPoly p d1
  let (a2, b2) := sieve45DivToPoly p d2
  let F := sieve45FPoly p
  let (d0, e1, e2) := sieve45PXgcd p a1 a2
  let b12 := sieve45PAdd p b1 b2
  let (d, c1, c2) := sieve45PXgcd p d0 b12
  let d' := sieve45PMod p d
  match d' with
  | [] => s45Invalid
  | _ =>
    let s1 := sieve45PMul p c1 e1
    let s2 := sieve45PMul p c1 e2
    let s3 := c2
    let (a1p, _) := sieve45PDivMod p a1 d'
    let (a2p, _) := sieve45PDivMod p a2 d'
    let (b12p, _) := sieve45PDivMod p b12 d'
    let a0 := sieve45PMul p a1p a2p
    let num := sieve45PAdd p
      (sieve45PAdd p (sieve45PMul p (sieve45PMul p s1 a1) b2)
        (sieve45PMul p (sieve45PMul p s2 a2) b1))
      (sieve45PMul p s3 (sieve45PAdd p (sieve45PMul p b1 b2) F))
    let (braw, _) := sieve45PDivMod p num d'
    let (qb, b0) := sieve45PDivMod p braw a0
    let lc0 := sieve45PLead a0
    let inv0 := sieve45Inv p lc0
    let okComp :=
      sieve45PEq p (sieve45PAdd p (sieve45PAdd p (sieve45PMul p s1 a1) (sieve45PMul p s2 a2))
        (sieve45PMul p s3 b12)) d' &&
      sieve45PEq p (sieve45PMul p d' a1p) a1 &&
      sieve45PEq p (sieve45PMul p d' a2p) a2 &&
      sieve45PEq p (sieve45PMul p d' b12p) b12 &&
      sieve45PEq p (sieve45PMul p d' braw) num &&
      sieve45PEq p (sieve45PAdd p (sieve45PMul p qb a0) b0) braw &&
      Nat.beq ((lc0 * inv0) % p) 1
    match okComp with
    | false => s45Invalid
    | true =>
      let am := sieve45PScale p inv0 a0
      if am.length ≤ 3 then sieve45PolyToDiv p am b0
      else
        let rhs := sieve45PSub p F (sieve45PMul p b0 b0)
        let (araw, _) := sieve45PDivMod p rhs am
        let lcr := sieve45PLead araw
        let invr := sieve45Inv p lcr
        let ap := sieve45PScale p invr araw
        let (qb2, bp) := sieve45PDivMod p (sieve45PNeg p b0) ap
        let okRed :=
          Nat.beq ((lcr * invr) % p) 1 &&
          sieve45PEq p (sieve45PMul p am araw) rhs &&
          sieve45PEq p (sieve45PAdd p (sieve45PMul p qb2 ap) bp) (sieve45PNeg p b0)
        match okRed with
        | true => sieve45PolyToDiv p ap bp
        | false => s45Invalid

def sieve45Add (p : Nat) (d1 d2 : Sieve45Div) : Sieve45Div :=
  match d1, d2 with
  | none, _ => s45Invalid
  | _, none => s45Invalid
  | some none, d => d
  | d, some none => d
  | some (some (Sum.inr a)), some (some (Sum.inr b)) =>
    let u11 := a.1; let u10 := a.2.1; let v11 := a.2.2.1; let v10 := a.2.2.2
    let u21 := b.1; let u20 := b.2.1; let v21 := b.2.2.1; let v20 := b.2.2.2
    match sieve45Div2Eq a b with
    | true =>
      sieve45FNat ((u11 * u11) % p) fun u1_2 =>
      sieve45FNat ((15 * u1_2 + p - (10 * u10) % p + p - 25 % p) % p) fun k1 =>
      sieve45FNat ((20 * u11 * u10 + 25 * u11 + 2 * p - (v11 * v11) % p -
        (5 * u1_2 % p * u11) % p) % p) fun k0 =>
      sieve45FNat ((2 * (v10 + p - (u11 * v11) % p)) % p) fun z0 =>
      sieve45FNat ((p - (2 * v11) % p) % p) fun z1 =>
      sieve45FNat ((4 * (v10 * v10 + u10 * (v11 * v11 % p) + p - (u11 * v10 % p *
        v11) % p)) % p) fun r =>
      sieve45FNat ((k1 * z1) % p) fun t =>
      sieve45FNat ((k1 * z0 + k0 * z1 + p - (t * u11) % p) % p) fun s1p =>
      sieve45FNat (sieve45Inv p ((r * s1p) % p)) fun winv =>
      let res := sieve45HarleyDblWit p a winv
      match Nat.beq res.1 p with
      | true => sieve45PolyAdd p d1 d2
      | false => s45Div2ToDiv res
    | false =>
      sieve45FNat ((u11 + p - u21) % p) fun z1 =>
      sieve45FNat ((u20 + p - u10) % p) fun z2 =>
      sieve45FNat ((u11 * z1 + z2) % p) fun z3 =>
      sieve45FNat ((z2 * z3 + (z1 * z1 % p) * u10) % p) fun r =>
      sieve45FNat ((v11 + p - v21) % p) fun w1 =>
      sieve45FNat ((v10 + p - v20) % p) fun w0 =>
      sieve45FNat ((w1 * z1) % p) fun t =>
      sieve45FNat ((w1 * z3 + w0 * z1 + p - (t * u11) % p) % p) fun s1p =>
      sieve45FNat (sieve45Inv p ((r * s1p) % p)) fun winv =>
      let res := sieve45HarleyWit p a b winv
      match Nat.beq res.1 p with
      | true => sieve45PolyAdd p d1 d2
      | false => s45Div2ToDiv res
  | _, _ => sieve45PolyAdd p d1 d2

def sieve45NsmulAux (p : Nat) : Nat → Nat → Sieve45Div → Sieve45Div → Sieve45Div
  | 0, _, _, acc => acc
  | fuel + 1, n, base, acc =>
    match Nat.beq n 0 with
    | true => acc
    | false =>
      let acc' := match Nat.beq (n % 2) 1 with
        | true => sieve45Add p acc base
        | false => acc
      match Nat.beq (n / 2) 0 with
      | true => acc'
      | false => sieve45NsmulAux p fuel (n / 2) (sieve45Add p base base) acc'

def sieve45Nsmul (p n : Nat) (d : Sieve45Div) : Sieve45Div :=
  sieve45NsmulAux p 128 n d s45Zero

def sieve45Zsmul (p : Nat) (k : ℤ) (d : Sieve45Div) : Sieve45Div :=
  if 0 ≤ k then sieve45Nsmul p k.natAbs d
  else sieve45DivNeg p (sieve45Nsmul p k.natAbs d)

def sieve45EvalF (p x : Nat) : Nat :=
  sieve45FNat ((x * x) % p) fun x2 =>
  sieve45FNat ((x2 * x) % p) fun x3 =>
  (5 * (x2 * x3 + 4 * x + 5 + p - (5 * x3) % p)) % p

def sieve45IsSq (p a : Nat) : Bool :=
  sieve45FNat (a % p) fun am =>
    match Nat.beq am 0 with
    | true => true
    | false => Nat.beq (sieve45PowMod p am ((p - 1) / 2)) 1

abbrev Sieve45NatBST := BinaryTree Nat

def sieve45BSTMem : Sieve45NatBST → Nat → Bool
  | .nil, _ => false
  | .node v l r, x =>
    match Nat.beq x v with
    | true => true
    | false => match Nat.blt x v with
      | true => sieve45BSTMem l x
      | false => sieve45BSTMem r x

abbrev Sieve45YTree := List (Bool × Nat)

def sieve45YTreeLen : Sieve45YTree → Nat
  | [] => 0
  | (true, _) :: rest => 16 + sieve45YTreeLen rest
  | (false, _) :: rest => 1 + sieve45YTreeLen rest

def sieve45BoolEq : Bool → Bool → Bool
  | true, true => true
  | false, false => true
  | _, _ => false

def sieve45CheckM1One (p r inv5 : Nat) (wantIn : Bool) (bst : Sieve45NatBST) (x y : Nat) : Bool :=
  match Nat.blt x p with
  | false => true
  | true =>
    sieve45FNat (sieve45EvalF p x) fun rhs =>
    match Nat.beq rhs 0 with
    | true =>
      match sieve45IsSq p (5 % p) with
      | false => true
      | true =>
        let d := sieve45Nsmul p r (s45Deg1 x 0)
        match sieve45DivCanonical p d with
        | false => false
        | true => sieve45BoolEq (sieve45BSTMem bst (sieve45DivPack p d)) wantIn
    | false =>
      match Nat.beq y 0 with
      | true => !(sieve45IsSq p rhs)
      | false =>
        match Nat.blt y p && Nat.beq ((y * y) % p) rhs with
        | false => false
        | true =>
          let okPos := sieve45IsSq p ((4 * inv5 % p * y + 5) % p)
          let okNeg := sieve45IsSq p ((4 * inv5 % p * (p - y) + 5) % p)
          match okPos || okNeg with
          | false => true
          | true =>
            let d := sieve45Nsmul p r (s45Deg1 x y)
            match sieve45DivCanonical p d with
            | false => false
            | true =>
              let c1 :=
                  if okPos then sieve45BoolEq (sieve45BSTMem bst (sieve45DivPack p d)) wantIn else
                  true
              let c2 :=
                  if okNeg then sieve45BoolEq (sieve45BSTMem bst (sieve45DivPack p (sieve45DivNeg p
                  d))) wantIn else true
              c1 && c2

def sieve45CheckM1_2 (p r inv5 : Nat) (wantIn : Bool) (bst : Sieve45NatBST) (x b : Nat) : Bool :=
  sieve45CheckM1One p r inv5 wantIn bst x (b % 0x10000) &&
  sieve45CheckM1One p r inv5 wantIn bst (x + 1) (b / 0x10000)

def sieve45CheckM1_4 (p r inv5 : Nat) (wantIn : Bool) (bst : Sieve45NatBST) (x b : Nat) : Bool :=
  sieve45CheckM1_2 p r inv5 wantIn bst x (b % 0x100000000) &&
  sieve45CheckM1_2 p r inv5 wantIn bst (x + 2) (b / 0x100000000)

def sieve45CheckM1_8 (p r inv5 : Nat) (wantIn : Bool) (bst : Sieve45NatBST) (x b : Nat) : Bool :=
  sieve45CheckM1_4 p r inv5 wantIn bst x (b % 0x10000000000000000) &&
  sieve45CheckM1_4 p r inv5 wantIn bst (x + 4) (b / 0x10000000000000000)

def sieve45CheckM1_16 (p r inv5 : Nat) (wantIn : Bool) (bst : Sieve45NatBST) (x b : Nat) : Bool :=
  sieve45CheckM1_8 p r inv5 wantIn bst x (b % 0x100000000000000000000000000000000) &&
  sieve45CheckM1_8 p r inv5 wantIn bst (x + 8) (b / 0x100000000000000000000000000000000)

def sieve45CheckM1Tree (p r inv5 : Nat) (wantIn : Bool) (bst : Sieve45NatBST) : Nat →
  Sieve45YTree → Bool
  | _, [] => true
  | x, (true, b) :: rest =>
    sieve45CheckM1_16 p r inv5 wantIn bst x b &&
    sieve45CheckM1Tree p r inv5 wantIn bst (x + 16) rest
  | x, (false, y) :: rest =>
    sieve45CheckM1One p r inv5 wantIn bst x y &&
    sieve45CheckM1Tree p r inv5 wantIn bst (x + 1) rest

def Sieve45ArithModel (p : ℕ) [Fact p.Prime] [Fact ((5 : ZMod p) ≠ 0)]
    (h2 : (2 : ZMod p) ≠ 0) (valid : Sieve45Div → Prop) (toJ : Sieve45Div → J45 (ZMod p)) : Prop :=
  valid s45Zero ∧
  toJ s45Zero = 0 ∧
  (∀ (x y : ZMod p), y ^ 2 = (curvePoly45 (ZMod p)).eval x → valid (s45Deg1 x.val y.val)) ∧
  (∀ (x y : ZMod p) (hy : y ^ 2 = (curvePoly45 (ZMod p)).eval x)
    (hs : 2 * y ≠ 0 ∨ (curvePoly45 (ZMod p)).derivative.eval x ≠ 0),
    toJ (s45Deg1 x.val y.val) = j45Point x y hy hs) ∧
  (∀ i : Fin 4, valid (sieve45BasisDiv p i) ∧ toJ (sieve45BasisDiv p i) = sieve45BasisModP p h2 i) ∧
  (∀ d1 d2, valid d1 → valid d2 → toJ d1 = toJ d2 → d1 = d2) ∧
  (∀ d, valid d → sieve45DivCanonical p d = true) ∧
  (∀ d, valid d → valid (sieve45DivNeg p d) ∧ toJ (sieve45DivNeg p d) = -(toJ d)) ∧
  (∀ d1 d2, valid d1 → valid d2 → sieve45Add p d1 d2 ≠ s45Invalid →
    valid (sieve45Add p d1 d2) ∧ toJ (sieve45Add p d1 d2) = toJ d1 + toJ d2) ∧
  (∀ d1 d2 winv, valid (s45Div2ToDiv d1) → valid (s45Div2ToDiv d2) →
    (sieve45HarleyWit p d1 d2 winv).1 ≠ p →
    valid (s45Div2ToDiv (sieve45HarleyWit p d1 d2 winv)) ∧
    toJ (s45Div2ToDiv (sieve45HarleyWit p d1 d2 winv)) = toJ (s45Div2ToDiv d1) +
      toJ (s45Div2ToDiv d2)) ∧
  (∀ (a : ℕ), sieve45IsSq p a = false → ∀ W : ZMod p, W ^ 2 ≠ (a : ZMod p)) ∧
  (∀ x : ℕ, ((sieve45EvalF p x : ℕ) : ZMod p) = (curvePoly45 (ZMod p)).eval (x : ZMod p))

def Sieve45ArithSound (p : ℕ) [Fact p.Prime] [Fact ((5 : ZMod p) ≠ 0)]
    (h2 : (2 : ZMod p) ≠ 0) : Prop :=
  ∃ (valid : Sieve45Div → Prop) (toJ : Sieve45Div → J45 (ZMod p)),
    Sieve45ArithModel p h2 valid toJ

def sieve45NotVp (p inv5 : Nat) : Sieve45Div → Bool
  | some none => true
  | some (some (Sum.inl (_, v0))) => !(sieve45IsSq p ((4 * inv5 % p * v0 + 5) % p))
  | some (some (Sum.inr _)) => true
  | none => false

abbrev Sieve45WalkSeg := Sum (Sieve45BlkTree × Sieve45Div2) (Bool × Sieve45Div)

def sieve45WalkSegLen : Sieve45WalkSeg → Nat
  | Sum.inl (tree, _) => sieve45BlkTreeLen tree
  | Sum.inr _ => 1

def sieve45WalkLen : List Sieve45WalkSeg → Nat
  | [] => 0
  | s :: rest => sieve45WalkSegLen s + sieve45WalkLen rest

def sieve45VerifyWalk (p inv5 q : Nat) (allowed : List Nat) (g : Sieve45Div) (g2 : Sieve45Div2) :
    Nat → Sieve45Div → List Sieve45WalkSeg → Bool
  | _, _, [] => true
  | t, cur, seg :: rest =>
    match seg with
    | Sum.inl (tree, endD) =>
      match cur with
      | some (some (Sum.inr cur2)) =>
        match Nat.blt endD.1 p && sieve45Div2Eq (sieve45EvalBlkTree p g2 tree cur2) endD with
        | true => sieve45VerifyWalk p inv5 q allowed g g2 (t +
          sieve45BlkTreeLen tree) (s45Div2ToDiv endD) rest
        | false => false
      | _ => false
    | Sum.inr (false, res) =>
      match sieve45DivCanonical p res && sieve45DivEq (sieve45Add p cur g) res && sieve45NotVp p
        inv5 res with
      | true => sieve45VerifyWalk p inv5 q allowed g g2 (t + 1) res rest
      | false => false
    | Sum.inr (true, res) =>
      match allowed.any (Nat.beq ((t +
        1) % q)) && sieve45DivCanonical p res && sieve45DivEq (sieve45Add p cur g) res with
      | true => sieve45VerifyWalk p inv5 q allowed g g2 (t + 1) res rest
      | false => false

def Sieve45ValidAtGoodPrimes (m : Fin 4 → ℤ) : Prop :=
  ∀ (p : ℕ), Sieve45GoodPrime p →
    ∀ [Fact p.Prime] [Fact ((5 : ZMod p) ≠ 0)] (h2 : (2 : ZMod p) ≠ 0),
      ∃ (x y W : ZMod p) (hy : y ^ 2 = (curvePoly45 (ZMod p)).eval x)
        (hs : 2 * y ≠ 0 ∨ (curvePoly45 (ZMod p)).derivative.eval x ≠ 0),
        j45Point x y hy hs =
          m 0 • sieve45BasisModP p h2 0 + m 1 • sieve45BasisModP p h2 1 +
          m 2 • sieve45BasisModP p h2 2 + m 3 • sieve45BasisModP p h2 3 ∧
        W ^ 2 = 4 * (5 : ZMod p)⁻¹ * y + 5

def Sieve45AllArithSound : Prop :=
  ∀ (p : ℕ), Sieve45GoodPrime p →
    ∀ [Fact p.Prime] [Fact ((5 : ZMod p) ≠ 0)] (h2 : (2 : ZMod p) ≠ 0),
      Sieve45ArithSound p h2

def sieve45Stage1Impostors : Finset (Fin 4 → ℤ) :=
  {![7561, 7560, 10080, 0],
   ![6301, 6300, 2, 6302],
   ![6300, 6300, 1, 6300],
   ![6300, 6300, 0, 6301],
   ![6299, 6301, 1, 6299]}

def sieve45BBase : ℤ := 392586525373068316813723200

def sieve45Congs : List (ℕ × ℕ × ℕ × ℕ) :=
  [ (37, 14, 11, 32),
    (61, 56, 24, 4),
    (71, 18, 34, 50),
    (79, 64, 52, 77),
    (83, 13, 78, 55),
    (89, 22, 60, 82),
    (97, 60, 58, 85),
    (107, 106, 49, 61),
    (109, 48, 11, 102),
    (113, 54, 25, 104),
    (131, 17, 67, 104),
    (139, 96, 19, 81),
    (149, 113, 97, 90),
    (163, 56, 82, 40),
    (181, 19, 136, 45),
    (193, 21, 27, 173),
    (199, 28, 97, 136),
    (3, 2, 1, 2),
    (223, 186, 179, 222),
    (233, 232, 117, 73),
    (257, 13, 42, 24),
    (263, 121, 115, 250),
    (281, 246, 160, 75),
    (307, 215, 4, 227),
    (311, 295, 182, 233),
    (313, 226, 266, 202),
    (353, 308, 319, 305),
    (11, 2, 1, 10),
    (383, 220, 200, 15),
    (397, 269, 12, 15),
    (419, 205, 122, 184),
    (433, 279, 104, 287),
    (449, 196, 403, 46),
    (479, 116, 300, 278),
    (491, 207, 400, 269),
    (499, 460, 443, 419),
    (503, 446, 60, 444),
    (541, 140, 273, 44),
    (547, 233, 314, 108),
    (557, 53, 463, 379),
    (563, 534, 485, 321),
    (601, 563, 427, 468),
    (17, 1, 15, 3),
    (739, 283, 186, 674),
    (787, 391, 760, 604),
    (853, 104, 102, 189),
    (857, 111, 806, 296),
    (863, 153, 788, 586),
    (907, 475, 771, 43),
    (937, 684, 185, 468),
    (971, 874, 522, 521),
    (1069, 841, 86, 187),
    (1091, 563, 331, 698),
    (1093, 315, 149, 567),
    (1097, 1028, 903, 428),
    (1193, 322, 228, 771),
    (1201, 1028, 86, 659),
    (1213, 178, 1017, 475) ]

def sieve45Lattice : AddSubgroup (Fin 4 → ℤ) where
  carrier := {w | ∃ u : Fin 4 → ℤ, w = sieve45BBase • u ∧
    ∀ t ∈ sieve45Congs,
      (t.1 : ℤ) ∣ (u 0 + (t.2.1 : ℤ) * u 1 + (t.2.2.1 : ℤ) * u 2 + (t.2.2.2 : ℤ) * u 3)}
  zero_mem' := ⟨0, by simp, fun t _ => by simp⟩
  add_mem' := by
    rintro w1 w2 ⟨u1, rfl, h1⟩ ⟨u2, rfl, h2⟩
    refine ⟨u1 + u2, by rw [smul_add], fun t ht => ?_⟩
    have hlin : (u1 + u2) 0 + (t.2.1 : ℤ) * (u1 + u2) 1 + (t.2.2.1 : ℤ) * (u1 + u2) 2 +
        (t.2.2.2 : ℤ) * (u1 + u2) 3 =
        (u1 0 + (t.2.1 : ℤ) * u1 1 + (t.2.2.1 : ℤ) * u1 2 + (t.2.2.2 : ℤ) * u1 3) +
        (u2 0 + (t.2.1 : ℤ) * u2 1 + (t.2.2.1 : ℤ) * u2 2 + (t.2.2.2 : ℤ) * u2 3) := by
      simp only [Pi.add_apply]; ring
    rw [hlin]
    exact dvd_add (h1 t ht) (h2 t ht)
  neg_mem' := by
    rintro w ⟨u, rfl, h⟩
    refine ⟨-u, by rw [smul_neg], fun t ht => ?_⟩
    have hlin : (-u) 0 + (t.2.1 : ℤ) * (-u) 1 + (t.2.2.1 : ℤ) * (-u) 2 + (t.2.2.2 : ℤ) * (-u) 3 =
        -(u 0 + (t.2.1 : ℤ) * u 1 + (t.2.2.1 : ℤ) * u 2 + (t.2.2.2 : ℤ) * u 3) := by
      simp only [Pi.neg_apply]; ring
    rw [hlin]
    exact dvd_neg.mpr (h t ht)

def sieve45LinComb (p : Nat) (v0 v1 v2 v3 : ℤ) : Sieve45Div :=
  sieve45Add p
    (sieve45Add p (sieve45Zsmul p v0 (sieve45BasisDiv p 0)) (sieve45Zsmul p v1 (sieve45BasisDiv p
      1)))
    (sieve45Add p (sieve45Zsmul p v2 (sieve45BasisDiv p 2)) (sieve45Zsmul p v3 (sieve45BasisDiv p
      3)))

def sieve45M2BasisEq (p B ci : Nat) (i : Fin 4) (g2 : Sieve45Div2) : Bool :=
  let rhs := sieve45Nsmul p ci (s45Div2ToDiv g2)
  sieve45DivCanonical p rhs && sieve45DivEq (sieve45Nsmul p B (sieve45BasisDiv p i)) rhs

def sieve45M2SetupCheck (p B q_tot c0 c1 c2 c3 : Nat) (i_gen : Fin 4) (g2 : Sieve45Div2) : Bool :=
  sieve45DivCanonical p (s45Div2ToDiv g2) &&
  sieve45DivEq (sieve45Nsmul p B (sieve45BasisDiv p i_gen)) (s45Div2ToDiv g2) &&
  sieve45DivEq (sieve45Nsmul p q_tot (s45Div2ToDiv g2)) s45Zero &&
  sieve45M2BasisEq p B c0 0 g2 &&
  sieve45M2BasisEq p B c1 1 g2 &&
  sieve45M2BasisEq p B c2 2 g2 &&
  sieve45M2BasisEq p B c3 3 g2

def sieve45M2VecCheck (p inv5 q : Nat) (allowed : List Nat) (g2 : Sieve45Div2)
    (v0 v1 v2 v3 : ℤ) (startD : Sieve45Div) (segs : List Sieve45WalkSeg) : Bool :=
  sieve45DivCanonical p startD &&
  sieve45DivEq (sieve45LinComb p v0 v1 v2 v3) startD &&
  (allowed.any (Nat.beq 0) || sieve45NotVp p inv5 startD) &&
  sieve45VerifyWalk p inv5 q allowed (s45Div2ToDiv g2) g2 0 startD segs

def Sieve45CombSound : Prop :=
  (∀ a b, sieve45DivEq a b = true → a = b) ∧
  (∀ p d, sieve45DivCanonical p d = true → d ≠ s45Invalid) ∧
  (∀ (p : ℕ) [Fact p.Prime] [Fact ((5 : ZMod p) ≠ 0)] (h2 : (2 : ZMod p) ≠ 0)
    (valid : Sieve45Div → Prop) (toJ : Sieve45Div → J45 (ZMod p)),
    Sieve45ArithModel p h2 valid toJ →
    ∀ (n : ℕ), n < 2 ^ 128 → ∀ d, valid d → sieve45Nsmul p n d ≠ s45Invalid →
    valid (sieve45Nsmul p n d) ∧ toJ (sieve45Nsmul p n d) = (n : ℕ) • toJ d) ∧
  (∀ (p : ℕ) [Fact p.Prime] [Fact ((5 : ZMod p) ≠ 0)] (h2 : (2 : ZMod p) ≠ 0)
    (valid : Sieve45Div → Prop) (toJ : Sieve45Div → J45 (ZMod p)),
    Sieve45ArithModel p h2 valid toJ →
    ∀ (k : ℤ), k.natAbs < 2 ^ 128 → ∀ d, valid d → sieve45Zsmul p k d ≠ s45Invalid →
    valid (sieve45Zsmul p k d) ∧ toJ (sieve45Zsmul p k d) = k • toJ d) ∧
  (∀ (p : ℕ) [Fact p.Prime] [Fact ((5 : ZMod p) ≠ 0)] (h2 : (2 : ZMod p) ≠ 0)
    (valid : Sieve45Div → Prop) (toJ : Sieve45Div → J45 (ZMod p)),
    Sieve45ArithModel p h2 valid toJ →
    ∀ (v0 v1 v2 v3 : ℤ),
    v0.natAbs < 2 ^ 128 → v1.natAbs < 2 ^ 128 → v2.natAbs < 2 ^ 128 → v3.natAbs < 2 ^ 128 →
    sieve45LinComb p v0 v1 v2 v3 ≠ s45Invalid →
    valid (sieve45LinComb p v0 v1 v2 v3) ∧
    toJ (sieve45LinComb p v0 v1 v2 v3) =
      v0 • sieve45BasisModP p h2 0 + v1 • sieve45BasisModP p h2 1 +
      v2 • sieve45BasisModP p h2 2 + v3 • sieve45BasisModP p h2 3) ∧
  (∀ (p B q_tot c0 c1 c2 c3 : ℕ) (i_gen : Fin 4) (g2 : Sieve45Div2)
    [Fact p.Prime] [Fact ((5 : ZMod p) ≠ 0)] (h2 : (2 : ZMod p) ≠ 0)
    (valid : Sieve45Div → Prop) (toJ : Sieve45Div → J45 (ZMod p)),
    Sieve45ArithModel p h2 valid toJ →
    B < 2 ^ 128 → q_tot < 2 ^ 128 → c0 < 2 ^ 128 → c1 < 2 ^ 128 → c2 < 2 ^ 128 → c3 < 2 ^ 128 →
    sieve45M2SetupCheck p B q_tot c0 c1 c2 c3 i_gen g2 = true →
    valid (s45Div2ToDiv g2) ∧
    (q_tot : ℤ) • toJ (s45Div2ToDiv g2) = 0 ∧
    (B : ℤ) • sieve45BasisModP p h2 0 = (c0 : ℤ) • toJ (s45Div2ToDiv g2) ∧
    (B : ℤ) • sieve45BasisModP p h2 1 = (c1 : ℤ) • toJ (s45Div2ToDiv g2) ∧
    (B : ℤ) • sieve45BasisModP p h2 2 = (c2 : ℤ) • toJ (s45Div2ToDiv g2) ∧
    (B : ℤ) • sieve45BasisModP p h2 3 = (c3 : ℤ) • toJ (s45Div2ToDiv g2)) ∧
  (∀ (p inv5 B q q_tot c0 c1 c2 c3 : ℕ) (g2 : Sieve45Div2)
    [Fact p.Prime] [Fact ((5 : ZMod p) ≠ 0)] (h2 : (2 : ZMod p) ≠ 0)
    (valid : Sieve45Div → Prop) (toJ : Sieve45Div → J45 (ZMod p)),
    Sieve45ArithModel p h2 valid toJ →
    (5 * inv5) % p = 1 → 0 < q → 0 < q_tot → q ∣ q_tot →
    valid (s45Div2ToDiv g2) → (q_tot : ℤ) • toJ (s45Div2ToDiv g2) = 0 →
    (B : ℤ) • sieve45BasisModP p h2 0 = (c0 : ℤ) • toJ (s45Div2ToDiv g2) →
    (B : ℤ) • sieve45BasisModP p h2 1 = (c1 : ℤ) • toJ (s45Div2ToDiv g2) →
    (B : ℤ) • sieve45BasisModP p h2 2 = (c2 : ℤ) • toJ (s45Div2ToDiv g2) →
    (B : ℤ) • sieve45BasisModP p h2 3 = (c3 : ℤ) • toJ (s45Div2ToDiv g2) →
    ∀ (m v u : Fin 4 → ℤ), m - v = (B : ℤ) • u →
    (v 0).natAbs < 2 ^ 128 → (v 1).natAbs < 2 ^ 128 →
    (v 2).natAbs < 2 ^ 128 → (v 3).natAbs < 2 ^ 128 →
    (∃ (x y W : ZMod p) (hy : y ^ 2 = (curvePoly45 (ZMod p)).eval x)
      (hs : 2 * y ≠ 0 ∨ (curvePoly45 (ZMod p)).derivative.eval x ≠ 0),
      j45Point x y hy hs =
        m 0 • sieve45BasisModP p h2 0 + m 1 • sieve45BasisModP p h2 1 +
        m 2 • sieve45BasisModP p h2 2 + m 3 • sieve45BasisModP p h2 3 ∧
      W ^ 2 = 4 * (5 : ZMod p)⁻¹ * y + 5) →
    ∀ (allowed : List Nat) (startD : Sieve45Div) (segs : List Sieve45WalkSeg),
    sieve45WalkLen segs = q_tot - 1 →
    sieve45M2VecCheck p inv5 q allowed g2 (v 0) (v 1) (v 2) (v 3) startD segs = true →
    allowed.any (Nat.beq (((c0 : ℤ) * u 0 + (c1 : ℤ) * u 1 + (c2 : ℤ) * u 2 +
      (c3 : ℤ) * u 3) % (q : ℤ)).toNat) = true) ∧
  (∀ (p inv5 B q q_tot c0 c1 c2 c3 : ℕ) (g2 : Sieve45Div2)
    [Fact p.Prime] [Fact ((5 : ZMod p) ≠ 0)] (h2 : (2 : ZMod p) ≠ 0)
    (valid : Sieve45Div → Prop) (toJ : Sieve45Div → J45 (ZMod p)),
    Sieve45ArithModel p h2 valid toJ →
    (5 * inv5) % p = 1 → 0 < q → 0 < q_tot → q ∣ q_tot →
    valid (s45Div2ToDiv g2) → (q_tot : ℤ) • toJ (s45Div2ToDiv g2) = 0 →
    (B : ℤ) • sieve45BasisModP p h2 0 = (c0 : ℤ) • toJ (s45Div2ToDiv g2) →
    (B : ℤ) • sieve45BasisModP p h2 1 = (c1 : ℤ) • toJ (s45Div2ToDiv g2) →
    (B : ℤ) • sieve45BasisModP p h2 2 = (c2 : ℤ) • toJ (s45Div2ToDiv g2) →
    (B : ℤ) • sieve45BasisModP p h2 3 = (c3 : ℤ) • toJ (s45Div2ToDiv g2) →
    ∀ (m v u : Fin 4 → ℤ), m - v = (B : ℤ) • u →
    (v 0).natAbs < 2 ^ 128 → (v 1).natAbs < 2 ^ 128 →
    (v 2).natAbs < 2 ^ 128 → (v 3).natAbs < 2 ^ 128 →
    (∃ (x y W : ZMod p) (hy : y ^ 2 = (curvePoly45 (ZMod p)).eval x)
      (hs : 2 * y ≠ 0 ∨ (curvePoly45 (ZMod p)).derivative.eval x ≠ 0),
      j45Point x y hy hs =
        m 0 • sieve45BasisModP p h2 0 + m 1 • sieve45BasisModP p h2 1 +
        m 2 • sieve45BasisModP p h2 2 + m 3 • sieve45BasisModP p h2 3 ∧
      W ^ 2 = 4 * (5 : ZMod p)⁻¹ * y + 5) →
    ∀ (startD : Sieve45Div) (segs : List Sieve45WalkSeg),
    sieve45WalkLen segs = q_tot - 1 →
    sieve45M2VecCheck p inv5 q [0] g2 (v 0) (v 1) (v 2) (v 3) startD segs = true →
    (q : ℤ) ∣ ((c0 : ℤ) * u 0 + (c1 : ℤ) * u 1 + (c2 : ℤ) * u 2 + (c3 : ℤ) * u 3)) ∧
  (∀ p d1 d2, sieve45DivCanonical p d1 = true → sieve45DivCanonical p d2 = true →
    sieve45DivPack p d1 = sieve45DivPack p d2 → d1 = d2) ∧
  (∀ (p r inv5 : ℕ) [Fact p.Prime] [Fact ((5 : ZMod p) ≠ 0)]
    (h2 : (2 : ZMod p) ≠ 0)
    (valid : Sieve45Div → Prop) (toJ : Sieve45Div → J45 (ZMod p)),
    Sieve45ArithModel p h2 valid toJ →
    r < 2 ^ 128 → (5 * inv5) % p = 1 →
    ∀ (wantIn : Bool) (bst : Sieve45NatBST) (x0 : ℕ) (ytree : Sieve45YTree),
    sieve45CheckM1Tree p r inv5 wantIn bst x0 ytree = true →
    ∀ (x y W : ZMod p) (hy : y ^ 2 = (curvePoly45 (ZMod p)).eval x)
      (hs : 2 * y ≠ 0 ∨ (curvePoly45 (ZMod p)).derivative.eval x ≠ 0),
      x0 ≤ x.val → x.val < x0 + sieve45YTreeLen ytree →
      W ^ 2 = 4 * (5 : ZMod p)⁻¹ * y + 5 →
      ∃ d : Sieve45Div, valid d ∧ toJ d = (r : ℕ) • j45Point x y hy hs ∧
        sieve45BSTMem bst (sieve45DivPack p d) = wantIn)

end SingmastersConjecture
