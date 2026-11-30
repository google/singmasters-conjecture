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
public import SingmastersConjecture.FourFive.Jacobian.LocDefs

@[expose] public section

namespace SingmastersConjecture

def j45FourPrimeForceNat {α : Type} (n : ℕ) (k : ℕ → α) : α :=
  match n with
  | 0 => k 0
  | m + 1 => k (m + 1)

def j45FourPrimeForceList {α : Type} : List ℕ → (List ℕ → α) → α
  | [], k => k []
  | c :: cs, k => j45FourPrimeForceNat c fun c' => j45FourPrimeForceList cs fun cs' => k (c' :: cs')

def j45FourPrimePowBin (q a : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1 % q
  | fuel + 1, e =>
    if e = 0 then 1 % q
    else
      j45FourPrimeForceNat (j45FourPrimePowBin q a fuel (e / 2)) fun h =>
      j45FourPrimeForceNat ((h * h) % q) fun h2 =>
      if e % 2 = 1 then (a * h2) % q else h2

def j45FourPrimePowModNat (q : ℕ) (a : ℕ) : ℕ → ℕ
  | 0 => 1 % q
  | n + 1 => j45FourPrimeForceNat (j45FourPrimePowModNat q a n) (fun r => (a * r) % q)

def j45FourPrimeEvalF45Nat (q u : ℕ) : ℕ :=
  j45FourPrimeForceNat ((u * u) % q) fun u2 =>
  j45FourPrimeForceNat ((u2 * u) % q) fun u3 =>
  j45FourPrimeForceNat ((u3 * u2) % q) fun u5 =>
  let m5 := q - (5 % q)
  (5 * (u5 + m5 * u3 + 4 * u + 5)) % q

def j45FourPrimeQuadMulNat (q d : ℕ) (x y : ℕ × ℕ) : ℕ × ℕ :=
  ((x.1 * y.1 + d * x.2 * y.2) % q, (x.1 * y.2 + x.2 * y.1) % q)

def j45FourPrimeEvalF45QuadNat (q d u v : ℕ) : ℕ × ℕ :=
  j45FourPrimeForceNat (u % q) fun x1 =>
  j45FourPrimeForceNat (v % q) fun x2 =>
  let p2 := j45FourPrimeQuadMulNat q d (x1, x2) (x1, x2)
  j45FourPrimeForceNat p2.1 fun x21 =>
  j45FourPrimeForceNat p2.2 fun x22 =>
  let p3 := j45FourPrimeQuadMulNat q d (x21, x22) (x1, x2)
  j45FourPrimeForceNat p3.1 fun x31 =>
  j45FourPrimeForceNat p3.2 fun x32 =>
  let p5 := j45FourPrimeQuadMulNat q d (x31, x32) (x21, x22)
  j45FourPrimeForceNat p5.1 fun x51 =>
  j45FourPrimeForceNat p5.2 fun x52 =>
  let m5 := q - (5 % q)
  ((5 * (x51 + m5 * x31 + 4 * u + 5)) % q, (5 * (x52 + m5 * x32 + 4 * v)) % q)

def j45FourPrimeMumfordN1Nat (q u : ℕ) : ℕ :=
  j45FourPrimeForceNat (j45FourPrimeEvalF45Nat q u) fun fu =>
  if fu = 0 then 1
  else if j45FourPrimePowModNat q fu (q / 2) = 1 % q then 2
  else 0

def j45FourPrimeMumfordN1NzNat (q u : ℕ) : ℕ :=
  j45FourPrimeForceNat (j45FourPrimeEvalF45Nat q u) fun fu =>
  if fu ≠ 0 ∧ j45FourPrimePowModNat q fu (q / 2) = 1 % q then 2 else 0

def j45FourPrimeMumfordN2Nat (q d u v : ℕ) : ℕ :=
  let α := j45FourPrimeEvalF45QuadNat q d u v
  j45FourPrimeForceNat α.1 fun a1 =>
  j45FourPrimeForceNat α.2 fun a2 =>
  if a1 = 0 ∧ a2 = 0 then 1
  else
    j45FourPrimeForceNat ((a1 * a1 + (q - (d % q)) * (a2 * a2 % q)) % q) fun nrm =>
    if j45FourPrimePowModNat q nrm (q / 2) = 1 % q then 2
    else 0

def j45FourPrimeDiscCardSumNat (q d : ℕ) : ℕ :=
  let n1s := (List.range q).map (j45FourPrimeMumfordN1Nat q)
  j45FourPrimeForceNat n1s.sum fun s1 =>
  j45FourPrimeForceNat (n1s.map (fun x => x * x)).sum fun s1sq =>
  let s1nz := ((List.range q).map (j45FourPrimeMumfordN1NzNat q)).sum
  let sp := (s1 * s1 - s1sq) / 2
  let s2 := ((List.range q).map (fun i =>
    ((List.range' 1 (q / 2)).map (fun v => j45FourPrimeMumfordN2Nat q d i v)).sum)).sum
  1 + s1 + s1nz + sp + s2

def j45FourPrimeLNorm (q : ℕ) : List ℕ → List ℕ
  | [] => []
  | c :: cs =>
    j45FourPrimeForceList (j45FourPrimeLNorm q cs) fun cs' =>
    j45FourPrimeForceNat (c % q) fun c' =>
    if cs' = [] ∧ c' = 0 then [] else c' :: cs'

def j45FourPrimeLAddAux (q : ℕ) : List ℕ → List ℕ → List ℕ
  | [], b => b
  | a, [] => a
  | a :: as, b :: bs => j45FourPrimeForceNat ((a + b) % q) fun c => c :: j45FourPrimeLAddAux q as bs

def j45FourPrimeLAdd (q : ℕ) (a b : List ℕ) : List ℕ :=
  j45FourPrimeLNorm q (j45FourPrimeLAddAux q a b)

def j45FourPrimeLNeg (q : ℕ) (a : List ℕ) : List ℕ :=
  j45FourPrimeLNorm q (a.map fun c => (q - c % q) % q)

def j45FourPrimeLSub (q : ℕ) (a b : List ℕ) : List ℕ :=
  j45FourPrimeLAdd q a (j45FourPrimeLNeg q b)

def j45FourPrimeLScale (q : ℕ) (c : ℕ) (a : List ℕ) : List ℕ :=
  j45FourPrimeForceNat (c % q) fun c' =>
  j45FourPrimeLNorm q (a.map fun x => (c' * x) % q)

def j45FourPrimeLShift (q : ℕ) : ℕ → List ℕ → List ℕ
  | 0, a => j45FourPrimeLNorm q a
  | n + 1, a => j45FourPrimeLNorm q (0 :: j45FourPrimeLShift q n a)

def j45FourPrimeLMulAux (q : ℕ) : List ℕ → List ℕ → List ℕ
  | [], _ => []
  | c :: cs, b =>
    j45FourPrimeLAddAux q (b.map fun x => (c * x) % q) (0 :: j45FourPrimeLMulAux q cs b)

def j45FourPrimeLMul (q : ℕ) (a b : List ℕ) : List ℕ :=
  j45FourPrimeLNorm q (j45FourPrimeLMulAux q a b)

def j45FourPrimeLLead (q : ℕ) : List ℕ → ℕ
  | [] => 0
  | [c] => c % q
  | _ :: cs => j45FourPrimeLLead q cs

def j45FourPrimeLInv (q a : ℕ) : ℕ :=
  j45FourPrimeForceNat (a % q) fun a' =>
  j45FourPrimePowBin q a' 5 (q - 2)

def j45FourPrimeLMonic (q : ℕ) (a : List ℕ) : List ℕ :=
  j45FourPrimeForceList (j45FourPrimeLNorm q a) fun a' =>
  j45FourPrimeForceNat (j45FourPrimeLInv q (j45FourPrimeLLead q a')) fun inv =>
  j45FourPrimeLScale q inv a'

def j45FourPrimeLDivModAux (q : ℕ) : ℕ → List ℕ → List ℕ → List ℕ × List ℕ
  | 0, a, _ => ([], a)
  | fuel + 1, a, b =>
    if b = [] ∨ a.length < b.length then
      ([], a)
    else
      j45FourPrimeForceNat ((j45FourPrimeLLead q a *
        j45FourPrimeLInv q (j45FourPrimeLLead q b)) % q) fun c =>
      let shift := a.length - b.length
      j45FourPrimeForceList (j45FourPrimeLShift q shift [c]) fun term =>
      j45FourPrimeForceList (j45FourPrimeLSub q a (j45FourPrimeLMul q term b)) fun aNext =>
      match j45FourPrimeLDivModAux q fuel aNext b with
      | (q1, r1) =>
        j45FourPrimeForceList q1 fun q1 =>
        j45FourPrimeForceList r1 fun r1 =>
        (j45FourPrimeLAdd q term q1, r1)

def j45FourPrimeLDivMod (q : ℕ) (a b : List ℕ) : List ℕ × List ℕ :=
  j45FourPrimeForceList (j45FourPrimeLNorm q a) fun a' =>
  j45FourPrimeForceList (j45FourPrimeLNorm q b) fun b' =>
  j45FourPrimeLDivModAux q (a'.length + 1) a' b'

def j45FourPrimeLXgcdAux (q : ℕ) :
    ℕ → List ℕ → List ℕ → List ℕ → List ℕ → List ℕ → List ℕ →
    List ℕ × List ℕ × List ℕ
  | 0, r0, _, s0, _, t0, _ =>
    j45FourPrimeForceNat (j45FourPrimeLInv q (j45FourPrimeLLead q r0)) fun inv =>
    (j45FourPrimeLScale q inv r0, j45FourPrimeLScale q inv s0, j45FourPrimeLScale q inv t0)
  | fuel + 1, r0, r1, s0, s1, t0, t1 =>
    if r1 = [] then
      j45FourPrimeForceNat (j45FourPrimeLInv q (j45FourPrimeLLead q r0)) fun inv =>
      (j45FourPrimeLScale q inv r0, j45FourPrimeLScale q inv s0, j45FourPrimeLScale q inv t0)
    else
      match j45FourPrimeLDivMod q r0 r1 with
      | (qq, rr) =>
        j45FourPrimeForceList qq fun qq =>
        j45FourPrimeForceList rr fun rr =>
        j45FourPrimeForceList (j45FourPrimeLSub q s0 (j45FourPrimeLMul q qq s1)) fun s2 =>
        j45FourPrimeForceList (j45FourPrimeLSub q t0 (j45FourPrimeLMul q qq t1)) fun t2 =>
        j45FourPrimeLXgcdAux q fuel r1 rr s1 s2 t1 t2

def j45FourPrimeLXgcd (q : ℕ) (a b : List ℕ) : List ℕ × List ℕ × List ℕ :=
  j45FourPrimeForceList (j45FourPrimeLNorm q a) fun a' =>
  j45FourPrimeForceList (j45FourPrimeLNorm q b) fun b' =>
  j45FourPrimeLXgcdAux q (b'.length + 1) a' b' [1] [] [] [1]

def j45FourPrimeLCurveF (q : ℕ) : List ℕ :=
  j45FourPrimeLNorm q [25 % q, 20 % q, 0, (q - 25 % q) % q, 0, 5 % q]

def j45FourPrimeLCantorAdd (q : ℕ) (p₁ p₂ : List ℕ × List ℕ) : List ℕ × List ℕ :=
  j45FourPrimeForceList (j45FourPrimeLNorm q p₁.1) fun a₁ =>
  j45FourPrimeForceList (j45FourPrimeLNorm q p₁.2) fun b₁ =>
  j45FourPrimeForceList (j45FourPrimeLNorm q p₂.1) fun a₂ =>
  j45FourPrimeForceList (j45FourPrimeLNorm q p₂.2) fun b₂ =>
  match j45FourPrimeLXgcd q a₁ a₂ with
  | (d₁, e₁, e₂) =>
  j45FourPrimeForceList d₁ fun d₁ =>
  j45FourPrimeForceList e₁ fun e₁ =>
  j45FourPrimeForceList e₂ fun e₂ =>
  match j45FourPrimeLXgcd q d₁ (j45FourPrimeLAdd q b₁ b₂) with
  | (d, c₁, c₂) =>
  j45FourPrimeForceList d fun d =>
  j45FourPrimeForceList c₁ fun c₁ =>
  j45FourPrimeForceList c₂ fun c₂ =>
  j45FourPrimeForceList (j45FourPrimeLMul q c₁ e₁) fun s₁ =>
  j45FourPrimeForceList (j45FourPrimeLMul q c₁ e₂) fun s₂ =>
  let s₃ := c₂
  j45FourPrimeForceList (j45FourPrimeLMonic q (j45FourPrimeLDivMod q (j45FourPrimeLMul q a₁ a₂)
    (j45FourPrimeLMul q d d)).1) fun a₃ =>
  j45FourPrimeForceList (j45FourPrimeLCurveF q) fun f =>
  j45FourPrimeForceList
    (j45FourPrimeLAdd q
      (j45FourPrimeLAdd q
        (j45FourPrimeLMul q (j45FourPrimeLMul q s₁ a₁) b₂)
        (j45FourPrimeLMul q (j45FourPrimeLMul q s₂ a₂) b₁))
      (j45FourPrimeLMul q s₃ (j45FourPrimeLAdd q (j45FourPrimeLMul q b₁ b₂) f))) fun bNum =>
  j45FourPrimeForceList (j45FourPrimeLDivMod q (j45FourPrimeLDivMod q bNum d).1 a₃).2 fun b₃ =>
  if a₃.length ≤ 3 then
    (a₃, b₃)
  else
    j45FourPrimeForceList (j45FourPrimeLMonic q (j45FourPrimeLDivMod q (j45FourPrimeLSub q f
      (j45FourPrimeLMul q b₃ b₃)) a₃).1) fun a' =>
    j45FourPrimeForceList (j45FourPrimeLDivMod q (j45FourPrimeLNeg q b₃) a').2 fun b' =>
    (a', b')

def j45FourPrimeLBasis (q : ℕ) : Fin 4 → List ℕ × List ℕ :=
  ![([2 % q, 1 % q], [5 % q]), ([1 % q, 1 % q], [5 % q]),
    ([0, 1 % q], [5 % q]), ([(q - 1 % q) % q, 1 % q], [5 % q])]

def j45FourPrimeLCantorChainStep (q : ℕ) (base : List ℕ × List ℕ)
    (st : Bool × ℕ × (List ℕ × List ℕ))
    (step : Bool × (List ℕ × List ℕ)) :
    Bool × ℕ × (List ℕ × List ℕ) :=
  if step.1 then
    (st.1 && decide (j45FourPrimeLCantorAdd q st.2.2 base = step.2), st.2.1 + 1, step.2)
  else
    (st.1 && decide (j45FourPrimeLCantorAdd q st.2.2 st.2.2 = step.2), 2 * st.2.1, step.2)

def j45FourPrimeLCantorChainValid (q : ℕ) (base : List ℕ × List ℕ)
    (steps : List (Bool × (List ℕ × List ℕ))) :
    Bool × ℕ × (List ℕ × List ℕ) :=
  steps.foldl (j45FourPrimeLCantorChainStep q base) (true, 1, base)

def j45FourPrimeLTarget (g g2 : List ℕ × List ℕ) (r : ℕ) : List ℕ × List ℕ :=
  if r = 0 then ([1], []) else if r = 1 then g else g2

set_option maxHeartbeats 2000000 in
-- Ported proof from LEMMA proof graph.
theorem j45_four_prime_finite_certificates :
    (¬ IsSquare (2 : ZMod 3) ∧ discCardSum45 3 2 = 27) ∧
    (¬ IsSquare (2 : ZMod 13) ∧ discCardSum45 13 2 = 276) ∧
    (¬ IsSquare (3 : ZMod 17) ∧ discCardSum45 17 3 = 342) ∧
    (¬ IsSquare (5 : ZMod 23) ∧ discCardSum45 23 5 = 720) ∧
    (lPoly45CantorAdd 3 ([0, 2, 1], [2]) ([0, 2, 1], [2]) = ([0, 2, 1], [1]) ∧
     lPoly45CantorAdd 3 ([0, 2, 1], [1]) ([0, 2, 1], [2]) = ([1], []) ∧
     ∀ i : Fin 4, ∃ steps,
       lPoly45CantorChainValid 3 (lPoly45Basis 3 i) steps =
         (true, 9, lPoly45Target ([0, 2, 1], [2]) ([0, 2, 1], [1]) (![1, 1, 2, 1] i))) ∧
    (lPoly45CantorAdd 13 ([2, 10, 1], [8]) ([2, 10, 1], [8]) = ([2, 10, 1], [5]) ∧
     lPoly45CantorAdd 13 ([2, 10, 1], [5]) ([2, 10, 1], [8]) = ([1], []) ∧
     ∀ i : Fin 4, ∃ steps,
       lPoly45CantorChainValid 13 (lPoly45Basis 13 i) steps =
         (true, 92, lPoly45Target ([2, 10, 1], [8]) ([2, 10, 1], [5]) (![1, 2, 2, 2] i))) ∧
    (lPoly45CantorAdd 17 ([13, 14, 1], [10, 15]) ([13, 14, 1], [10, 15]) = ([13, 14, 1], [7, 2]) ∧
     lPoly45CantorAdd 17 ([13, 14, 1], [7, 2]) ([13, 14, 1], [10, 15]) = ([1], []) ∧
     ∀ i : Fin 4, ∃ steps,
       lPoly45CantorChainValid 17 (lPoly45Basis 17 i) steps =
         (true, 114, lPoly45Target ([13, 14, 1], [10, 15]) ([13, 14, 1], [7, 2]) (![0, 1, 2,
           2] i))) ∧
    (lPoly45CantorAdd 23 ([0, 0, 1], [18, 21]) ([0, 0, 1], [18, 21]) = ([0, 0, 1], [5, 2]) ∧
     lPoly45CantorAdd 23 ([0, 0, 1], [5, 2]) ([0, 0, 1], [18, 21]) = ([1], []) ∧
     ∀ i : Fin 4, ∃ steps,
       lPoly45CantorChainValid 23 (lPoly45Basis 23 i) steps =
         (true, 240, lPoly45Target ([0, 0, 1], [18, 21]) ([0, 0, 1], [5, 2]) (![1, 1, 0, 2] i))) ∧
    (∀ v : Fin 4 → ZMod 3,
      v 0 + v 1 + 2 * v 2 + v 3 = 0 →
      v 0 + 2 * v 1 + 2 * v 2 + 2 * v 3 = 0 →
      v 1 + 2 * v 2 + 2 * v 3 = 0 →
      v 0 + v 1 + 2 * v 3 = 0 →
      ∀ i : Fin 4, v i = 0) := by
  have hforce : ∀ {α : Type} (n : ℕ) (k : ℕ → α), j45FourPrimeForceNat n k = k n := by
    intro α n k; cases n <;> rfl
  have hpow_lt : ∀ (m a n : ℕ), j45FourPrimePowModNat (m + 1) a n < m + 1 := by
    intro m a n
    induction n with
    | zero => exact Nat.mod_lt _ (Nat.succ_pos m)
    | succ n _ =>
      simp only [j45FourPrimePowModNat, hforce]
      exact Nat.mod_lt _ (Nat.succ_pos m)
  have hpow_cast : ∀ (q a n : ℕ), ((j45FourPrimePowModNat q a n : ℕ) : ZMod q) =
      (a : ZMod q) ^ n := by
    intro q a n
    induction n with
    | zero => simp [j45FourPrimePowModNat]
    | succ n ih =>
      simp [j45FourPrimePowModNat, hforce, ZMod.natCast_mod, pow_succ', ih]
  have hlt_eq_zero : ∀ (m a : ℕ), a < m + 1 → (((a : ℕ) : ZMod (m + 1)) = 0 ↔ a = 0) := by
    intro m a ha
    constructor
    · intro h
      have hv := congrArg ZMod.val h
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt ha, ZMod.val_zero] at hv
      exact hv
    · intro h; subst h; simp
  have hlt_eq_one : ∀ (m a : ℕ), a < m + 1 → (((a : ℕ) : ZMod (m + 1)) = 1 ↔ a = 1 % (m + 1)) := by
    intro m a ha
    constructor
    · intro h
      have h' : ((a : ℕ) : ZMod (m + 1)) = ((1 : ℕ) : ZMod (m + 1)) := by simpa using h
      have hv := congrArg ZMod.val h'
      rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt ha] at hv
      exact hv
    · intro h
      rw [h, ZMod.natCast_mod, Nat.cast_one]
  have hsub_cast : ∀ (m c : ℕ), ((m + 1 - c % (m + 1) : ℕ) : ZMod (m + 1)) = -(c : ZMod (m + 1)) :=
      by
    intro m c
    have hle : c % (m + 1) ≤ m + 1 := le_of_lt (Nat.mod_lt c (Nat.succ_pos m))
    rw [Nat.cast_sub hle, ZMod.natCast_self, ZMod.natCast_mod, zero_sub]
  have hevalF_cast : ∀ (m u : ℕ),
      ((j45FourPrimeEvalF45Nat (m + 1) u : ℕ) : ZMod (m + 1)) = evalF45Mod (m + 1) (u : ZMod (m +
        1)) := by
    intro m u
    dsimp only [j45FourPrimeEvalF45Nat, evalF45Mod]
    simp only [hforce]
    simp only [ZMod.natCast_mod, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, hsub_cast]
    ring
  have hquad_cast : ∀ (m d : ℕ) (x y : ℕ × ℕ),
      (((j45FourPrimeQuadMulNat (m + 1) d x y).1 : ℕ) : ZMod (m + 1)) =
        (quadMul45 (d : ZMod (m + 1)) ((x.1 : ZMod (m + 1)), (x.2 : ZMod (m + 1)))
          ((y.1 : ZMod (m + 1)), (y.2 : ZMod (m + 1)))).1 ∧
      (((j45FourPrimeQuadMulNat (m + 1) d x y).2 : ℕ) : ZMod (m + 1)) =
        (quadMul45 (d : ZMod (m + 1)) ((x.1 : ZMod (m + 1)), (x.2 : ZMod (m + 1)))
          ((y.1 : ZMod (m + 1)), (y.2 : ZMod (m + 1)))).2 := by
    intro m d x y
    constructor <;> dsimp only [j45FourPrimeQuadMulNat, quadMul45] <;>
      rw [ZMod.natCast_mod] <;> push_cast <;> ring
  have hevalQ_cast : ∀ (m d u v : ℕ),
      (((j45FourPrimeEvalF45QuadNat (m + 1) d u v).1 : ℕ) : ZMod (m + 1)) =
        (evalF45QuadMod (m + 1) (d : ZMod (m + 1)) (u : ZMod (m + 1)) (v : ZMod (m + 1))).1 ∧
      (((j45FourPrimeEvalF45QuadNat (m + 1) d u v).2 : ℕ) : ZMod (m + 1)) =
        (evalF45QuadMod (m + 1) (d : ZMod (m + 1)) (u : ZMod (m + 1)) (v : ZMod (m + 1))).2 := by
    intro m d u v
    dsimp only [j45FourPrimeEvalF45QuadNat, evalF45QuadMod]
    simp only [hforce]
    set q := m + 1
    set x := (u % q, v % q)
    set x2 := j45FourPrimeQuadMulNat q d x x
    set x3 := j45FourPrimeQuadMulNat q d x2 x
    set x5 := j45FourPrimeQuadMulNat q d x3 x2
    set xz : ZMod q × ZMod q := ((u : ZMod q), (v : ZMod q))
    set x2z := quadMul45 (d : ZMod q) xz xz
    set x3z := quadMul45 (d : ZMod q) x2z xz
    set x5z := quadMul45 (d : ZMod q) x3z x2z
    have hx1 : ((x.1 : ℕ) : ZMod q) = xz.1 := by simp [x, xz, ZMod.natCast_mod]
    have hx2 : ((x.2 : ℕ) : ZMod q) = xz.2 := by simp [x, xz, ZMod.natCast_mod]
    have hx2_c : ((x2.1 : ℕ) : ZMod q) = x2z.1 ∧ ((x2.2 : ℕ) : ZMod q) = x2z.2 := by
      have h := hquad_cast m d x x
      simpa only [x2, x2z, hx1, hx2] using h
    have hx3_c : ((x3.1 : ℕ) : ZMod q) = x3z.1 ∧ ((x3.2 : ℕ) : ZMod q) = x3z.2 := by
      have h := hquad_cast m d x2 x
      simpa only [x3, x3z, hx2_c.1, hx2_c.2, hx1, hx2] using h
    have hx5_c : ((x5.1 : ℕ) : ZMod q) = x5z.1 ∧ ((x5.2 : ℕ) : ZMod q) = x5z.2 := by
      have h := hquad_cast m d x3 x2
      simpa only [x5, x5z, hx3_c.1, hx3_c.2, hx2_c.1, hx2_c.2] using h
    constructor
    · rw [ZMod.natCast_mod]; push_cast
      rw [hx5_c.1, hx3_c.1, hsub_cast m 5]; ring
    · rw [ZMod.natCast_mod]; push_cast
      rw [hx5_c.2, hx3_c.2, hsub_cast m 5]; ring
  have hN1_eq : ∀ (m u : ℕ), mumfordN1_45 (m + 1) (u : ZMod (m + 1)) =
      j45FourPrimeMumfordN1Nat (m + 1) u := by
    intro m u
    dsimp only [mumfordN1_45, j45FourPrimeMumfordN1Nat]
    simp only [hforce]
    have hf_lt : j45FourPrimeEvalF45Nat (m + 1) u < m + 1 := by
      dsimp only [j45FourPrimeEvalF45Nat]; simp only [hforce]; exact Nat.mod_lt _ (Nat.succ_pos m)
    have hp_lt : j45FourPrimePowModNat (m + 1) (j45FourPrimeEvalF45Nat (m + 1) u) ((m + 1) / 2) <
        m + 1 := hpow_lt m _ _
    rw [← hevalF_cast m u, ← hpow_cast (m + 1) (j45FourPrimeEvalF45Nat (m + 1) u) ((m + 1) / 2)]
    simp only [hlt_eq_zero m _ hf_lt, hlt_eq_one m _ hp_lt]
  have hN1Nz_eq : ∀ (m u : ℕ), mumfordN1Nz_45 (m + 1) (u : ZMod (m + 1)) =
      j45FourPrimeMumfordN1NzNat (m + 1) u := by
    intro m u
    dsimp only [mumfordN1Nz_45, j45FourPrimeMumfordN1NzNat]
    simp only [hforce]
    have hf_lt : j45FourPrimeEvalF45Nat (m + 1) u < m + 1 := by
      dsimp only [j45FourPrimeEvalF45Nat]; simp only [hforce]; exact Nat.mod_lt _ (Nat.succ_pos m)
    have hp_lt : j45FourPrimePowModNat (m + 1) (j45FourPrimeEvalF45Nat (m + 1) u) ((m + 1) / 2) <
        m + 1 := hpow_lt m _ _
    rw [← hevalF_cast m u, ← hpow_cast (m + 1) (j45FourPrimeEvalF45Nat (m + 1) u) ((m + 1) / 2)]
    simp only [ne_eq, hlt_eq_zero m _ hf_lt, hlt_eq_one m _ hp_lt]
  have hN2_eq : ∀ (m d u v : ℕ),
      mumfordN2_45 (m + 1) (d : ZMod (m + 1)) (u : ZMod (m + 1)) (v : ZMod (m + 1)) =
        j45FourPrimeMumfordN2Nat (m + 1) d u v := by
    intro m d u v
    dsimp only [mumfordN2_45, j45FourPrimeMumfordN2Nat]
    simp only [hforce]
    have hq_c := hevalQ_cast m d u v
    set αn := j45FourPrimeEvalF45QuadNat (m + 1) d u v
    have hα1_lt : αn.1 < m + 1 := by
      dsimp only [αn,
        j45FourPrimeEvalF45QuadNat]; simp only [hforce]; exact Nat.mod_lt _ (Nat.succ_pos m)
    have hα2_lt : αn.2 < m + 1 := by
      dsimp only [αn,
        j45FourPrimeEvalF45QuadNat]; simp only [hforce]; exact Nat.mod_lt _ (Nat.succ_pos m)
    have hnrm_cast : (((αn.1 * αn.1 + (m + 1 - d % (m + 1)) * (αn.2 * αn.2 % (m + 1))) % (m +
        1) : ℕ) : ZMod (m + 1)) =
        (αn.1 : ZMod (m + 1)) ^ 2 - (d : ZMod (m + 1)) * (αn.2 : ZMod (m + 1)) ^ 2 := by
      rw [ZMod.natCast_mod]; push_cast
      rw [hsub_cast m d, ZMod.natCast_mod]; push_cast; ring
    have hp_lt : j45FourPrimePowModNat (m + 1)
        ((αn.1 * αn.1 + (m + 1 - d % (m + 1)) * (αn.2 * αn.2 % (m + 1))) % (m + 1))
        ((m + 1) / 2) < m + 1 := hpow_lt m _ _
    rw [← hq_c.1, ← hq_c.2, ← hnrm_cast, ← hpow_cast (m + 1) _ ((m + 1) / 2)]
    simp only [hlt_eq_zero m _ hα1_lt, hlt_eq_zero m _ hα2_lt, hlt_eq_one m _ hp_lt]
  have hrange_sum : ∀ (n : ℕ) (g : ℕ → ℕ),
      (∑ i ∈ Finset.range n, g i) = ((List.range n).map g).sum := by
    intro n g
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, List.range_succ, List.map_append, List.sum_append,
        List.map_singleton, List.sum_singleton, ih]
  have hIcc_sum : ∀ (k : ℕ) (g : ℕ → ℕ),
      (∑ v ∈ Finset.Icc 1 k, g v) = ((List.range' 1 k).map g).sum := by
    intro k g
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1), List.range'_concat,
        List.map_append, List.sum_append, List.map_singleton, List.sum_singleton, ih,
        one_mul, add_comm 1 k]
  have hzmod_sum : ∀ (m : ℕ) (f : ZMod (m + 1) → ℕ),
      (∑ u : ZMod (m + 1), f u) = ((List.range (m + 1)).map (fun (i : ℕ) => f (i : ZMod (m +
        1)))).sum := by
    intro m f
    have h1 : (∑ u : ZMod (m + 1), f u) = ∑ u : Fin (m + 1), f (u.val : ZMod (m + 1)) := by
      refine Finset.sum_congr rfl fun u _ => ?_
      exact congrArg f (ZMod.natCast_zmod_val u).symm
    rw [h1, Fin.sum_univ_eq_sum_range (fun i => f (i : ZMod (m + 1))) (m + 1), hrange_sum]
  have hpair_sum : ∀ (n : ℕ) (g : Fin n → ℕ),
      (∑ u₁ : Fin n, ∑ u₂ : Fin n, if u₁ < u₂ then g u₁ * g u₂ else 0) =
        ((∑ u : Fin n, g u) * (∑ u : Fin n, g u) - ∑ u : Fin n, g u * g u) / 2 := by
    intro n g
    set S := ∑ u₁ : Fin n, ∑ u₂ : Fin n, if u₁ < u₂ then g u₁ * g u₂ else 0
    set D := ∑ u : Fin n, g u * g u
    set T := ∑ u : Fin n, g u
    have hgt : (∑ u₁ : Fin n, ∑ u₂ : Fin n, if u₂ < u₁ then g u₁ * g u₂ else 0) = S := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u₁ _ => Finset.sum_congr rfl fun u₂ _ => ?_
      by_cases h : u₁ < u₂ <;> simp [h, mul_comm]
    have heq : (∑ u₁ : Fin n, ∑ u₂ : Fin n, if u₁ = u₂ then g u₁ * g u₂ else 0) = D := by
      refine Finset.sum_congr rfl fun u₁ _ => by simp
    have htot : T * T = S + D + S := by
      calc T * T = ∑ u₁ : Fin n, ∑ u₂ : Fin n, g u₁ * g u₂ := by
            simp only [T, Finset.sum_mul, Finset.mul_sum]; exact Finset.sum_comm
        _ = ∑ u₁ : Fin n, ∑ u₂ : Fin n,
              ((if u₁ < u₂ then g u₁ * g u₂ else 0) +
               (if u₁ = u₂ then g u₁ * g u₂ else 0) +
               (if u₂ < u₁ then g u₁ * g u₂ else 0)) := by
            refine Finset.sum_congr rfl fun u₁ _ => Finset.sum_congr rfl fun u₂ _ => ?_
            rcases lt_trichotomy u₁ u₂ with hlt | rfl | hgt'
            · simp [hlt, ne_of_lt hlt, not_lt.mpr (le_of_lt hlt)]
            · simp
            · simp [hgt', ne_of_gt hgt', not_lt.mpr (le_of_lt hgt')]
        _ = S + D + S := by
            simp only [Finset.sum_add_distrib, hgt, heq]; rfl
    omega
  have hdisc_bridge_succ : ∀ (m d : ℕ),
      discCardSum45 (m + 1) (d : ZMod (m + 1)) = j45FourPrimeDiscCardSumNat (m + 1) d := by
    intro m d
    dsimp only [discCardSum45, j45FourPrimeDiscCardSumNat]
    simp only [hforce]
    have hs1 : (∑ u : ZMod (m + 1), mumfordN1_45 (m + 1) u) =
        ((List.range (m + 1)).map (j45FourPrimeMumfordN1Nat (m + 1))).sum := by
      rw [hzmod_sum]
      exact congrArg List.sum (List.map_congr_left fun i _ => hN1_eq m i)
    have hs1nz : (∑ u : ZMod (m + 1), mumfordN1Nz_45 (m + 1) u) =
        ((List.range (m + 1)).map (j45FourPrimeMumfordN1NzNat (m + 1))).sum := by
      rw [hzmod_sum]
      exact congrArg List.sum (List.map_congr_left fun i _ => hN1Nz_eq m i)
    have hsp : (∑ u₁ : Fin (m + 1), ∑ u₂ : Fin (m + 1),
          if u₁ < u₂ then mumfordN1_45 (m + 1) (u₁.val : ZMod (m + 1)) *
            mumfordN1_45 (m + 1) (u₂.val : ZMod (m + 1)) else 0) =
        (((List.range (m + 1)).map (j45FourPrimeMumfordN1Nat (m + 1))).sum *
          ((List.range (m + 1)).map (j45FourPrimeMumfordN1Nat (m + 1))).sum -
          (((List.range (m + 1)).map (j45FourPrimeMumfordN1Nat (m +
            1))).map (fun x => x * x)).sum) / 2 := by
      rw [hpair_sum (m + 1) (fun u => mumfordN1_45 (m + 1) (u.val : ZMod (m + 1)))]
      have hfin1 : (∑ u : Fin (m + 1), mumfordN1_45 (m + 1) (u.val : ZMod (m + 1))) =
          ((List.range (m + 1)).map (j45FourPrimeMumfordN1Nat (m + 1))).sum := by
        rw [Fin.sum_univ_eq_sum_range (fun i => mumfordN1_45 (m + 1) (i : ZMod (m + 1))) (m + 1),
          hrange_sum]
        exact congrArg List.sum (List.map_congr_left fun i _ => hN1_eq m i)
      have hfin2 : (∑ u : Fin (m + 1),
            mumfordN1_45 (m + 1) (u.val : ZMod (m + 1)) *
            mumfordN1_45 (m + 1) (u.val : ZMod (m + 1))) =
          (((List.range (m + 1)).map (j45FourPrimeMumfordN1Nat (m +
            1))).map (fun x => x * x)).sum := by
        rw [Fin.sum_univ_eq_sum_range
            (fun i => mumfordN1_45 (m + 1) (i : ZMod (m + 1)) *
              mumfordN1_45 (m + 1) (i : ZMod (m + 1))) (m + 1),
          hrange_sum, List.map_map]
        exact congrArg List.sum (List.map_congr_left fun i _ => by simp [hN1_eq m i])
      rw [hfin1, hfin2]
    have hs2 : (∑ u : ZMod (m + 1), ∑ v ∈ Finset.Icc 1 ((m + 1) / 2),
          mumfordN2_45 (m + 1) (d : ZMod (m + 1)) u (v : ZMod (m + 1))) =
        ((List.range (m + 1)).map (fun i =>
          ((List.range' 1 ((m + 1) / 2)).map (fun v => j45FourPrimeMumfordN2Nat (m +
            1) d i v)).sum)).sum := by
      rw [hzmod_sum]
      refine congrArg List.sum (List.map_congr_left fun i _ => ?_)
      rw [hIcc_sum]
      exact congrArg List.sum (List.map_congr_left fun v _ => hN2_eq m d i v)
    rw [hs1, hs1nz, hsp, hs2]
  have hdisc_bridge : ∀ (q : ℕ) [NeZero q] (d : ℕ),
      discCardSum45 q (d : ZMod q) = j45FourPrimeDiscCardSumNat q d := by
    intro q hq d
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hq.out
    convert hdisc_bridge_succ m d
  have hcard3 : discCardSum45 3 2 = 27 := by
    have h := hdisc_bridge 3 2
    have hd : j45FourPrimeDiscCardSumNat 3 2 = 27 := by decide
    simpa only [Nat.cast_ofNat] using h.trans hd
  have hcard13 : discCardSum45 13 2 = 276 := by
    have h := hdisc_bridge 13 2
    have hd : j45FourPrimeDiscCardSumNat 13 2 = 276 := by decide
    simpa only [Nat.cast_ofNat] using h.trans hd
  have hcard17 : discCardSum45 17 3 = 342 := by
    have h := hdisc_bridge 17 3
    have hd : j45FourPrimeDiscCardSumNat 17 3 = 342 := by decide
    simpa only [Nat.cast_ofNat] using h.trans hd
  have hcard23 : discCardSum45 23 5 = 720 := by
    have h := hdisc_bridge 23 5
    have hd : j45FourPrimeDiscCardSumNat 23 5 = 720 := by decide
    simpa only [Nat.cast_ofNat] using h.trans hd
  have hns3 : ¬ IsSquare (2 : ZMod 3) := by rintro ⟨x, hx⟩; revert x hx; decide
  have hns13 : ¬ IsSquare (2 : ZMod 13) := by rintro ⟨x, hx⟩; revert x hx; decide
  have hns17 : ¬ IsSquare (3 : ZMod 17) := by rintro ⟨x, hx⟩; revert x hx; decide
  have hns23 : ¬ IsSquare (5 : ZMod 23) := by rintro ⟨x, hx⟩; revert x hx; decide
  have hflist : ∀ {α : Type} (l : List ℕ) (k : List ℕ → α), j45FourPrimeForceList l k = k l := by
    intro α l
    induction l with
    | nil => intro k; rfl
    | cons c cs ih => intro k; simp only [j45FourPrimeForceList, hforce, ih]
  have hpowBin_cast : ∀ (q a fuel e : ℕ), e < 2 ^ fuel →
      ((j45FourPrimePowBin q a fuel e : ℕ) : ZMod q) = (a : ZMod q) ^ e := by
    intro q a fuel
    induction fuel with
    | zero =>
      intro e he
      have he0 : e = 0 := by omega
      subst he0
      simp [j45FourPrimePowBin]
    | succ fuel ih =>
      intro e he
      by_cases he0 : e = 0
      · subst he0; simp [j45FourPrimePowBin]
      · simp only [j45FourPrimePowBin, he0, ↓reduceIte, hforce]
        have hhalf : e / 2 < 2 ^ fuel := by
          have : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by ring
          omega
        by_cases hodd : e % 2 = 1
        · simp only [hodd, ↓reduceIte, ZMod.natCast_mod, Nat.cast_mul, ih (e / 2) hhalf]
          rw [← pow_add, ← pow_succ']
          congr 1; omega
        · simp only [hodd, ↓reduceIte, ZMod.natCast_mod, Nat.cast_mul, ih (e / 2) hhalf]
          rw [← pow_add]
          congr 1; omega
  have hinv_cast : ∀ (m : ℕ), Nat.Prime (m + 1) → 2 ≤ m → m + 1 < 32 → ∀ (a : ℕ),
      ((j45FourPrimeLInv (m + 1) a : ℕ) : ZMod (m + 1)) = ((a : ZMod (m + 1)))⁻¹ := by
    intro m hp hm2 hm32 a
    have : Fact (Nat.Prime (m + 1)) := ⟨hp⟩
    dsimp only [j45FourPrimeLInv]
    rw [hforce, hpowBin_cast (m + 1) (a % (m + 1)) 5 (m + 1 - 2) (by omega), ZMod.natCast_mod]
    by_cases ha : (a : ZMod (m + 1)) = 0
    · rw [ha, zero_pow (by omega), inv_zero]
    · have hferm : (a : ZMod (m + 1)) ^ m = 1 := by
        simpa using ZMod.pow_card_sub_one_eq_one ha
      have hmul : (a : ZMod (m + 1)) ^ (m + 1 - 2) * (a : ZMod (m + 1)) = 1 := by
        rw [← pow_succ, show m + 1 - 2 + 1 = m by omega, hferm]
      exact (eq_inv_of_mul_eq_one_left hmul)
  let toZ (q : ℕ) (l : List ℕ) : List (ZMod q) := List.map (fun (c : ℕ) => (c : ZMod q)) l
  let toZP (q : ℕ) (p : List ℕ × List ℕ) : List (ZMod q) × List (ZMod q) :=
    (toZ q p.1, toZ q p.2)
  let toZSteps (q : ℕ) (s : List (Bool × (List ℕ × List ℕ))) :
      List (Bool × (List (ZMod q) × List (ZMod q))) :=
    s.map (fun x => (x.1, toZP q x.2))
  have hnorm_cast : ∀ (m : ℕ) (l : List ℕ),
      toZ (m + 1) (j45FourPrimeLNorm (m + 1) l) = lPoly45Norm (toZ (m + 1) l) := by
    intro m l
    induction l with
    | nil => rfl
    | cons c cs ih =>
      simp only [j45FourPrimeLNorm, lPoly45Norm, hflist, hforce, toZ, List.map_cons]
      rw [← ih]
      have hnil : j45FourPrimeLNorm (m + 1) cs = [] ↔ toZ (m + 1) (j45FourPrimeLNorm (m + 1) cs) =
          [] := by
        simp [toZ]
      have hc0 : c % (m + 1) = 0 ↔ (c : ZMod (m + 1)) = 0 := by
        rw [← ZMod.natCast_mod c (m + 1), hlt_eq_zero m _ (Nat.mod_lt c (Nat.succ_pos m))]
      by_cases h : j45FourPrimeLNorm (m + 1) cs = [] ∧ c % (m + 1) = 0
      · have h' : toZ (m + 1) (j45FourPrimeLNorm (m + 1) cs) = [] ∧ (c : ZMod (m + 1)) = 0 :=
          ⟨hnil.mp h.1, hc0.mp h.2⟩
        simp [h, h', toZ]
      · have h' : ¬ (toZ (m + 1) (j45FourPrimeLNorm (m + 1) cs) = [] ∧
            (c : ZMod (m + 1)) = 0) :=
          fun ⟨h1, h2⟩ => h ⟨hnil.mpr h1, hc0.mpr h2⟩
        rw [if_neg h, if_neg h']
        simp [toZ, ZMod.natCast_mod]
  have haddAux_cast : ∀ (m : ℕ) (a b : List ℕ),
      toZ (m + 1) (j45FourPrimeLAddAux (m + 1) a b) =
        lPoly45AddAux (toZ (m + 1) a) (toZ (m + 1) b) := by
    intro m a
    induction a with
    | nil => intro b; rfl
    | cons x xs ih =>
      intro b
      cases b with
      | nil => rfl
      | cons y ys =>
        simp only [j45FourPrimeLAddAux, lPoly45AddAux, hforce, toZ, List.map_cons,
          ZMod.natCast_mod, Nat.cast_add]
        exact congrArg _ (ih ys)
  have hadd_cast : ∀ (m : ℕ) (a b : List ℕ),
      toZ (m + 1) (j45FourPrimeLAdd (m + 1) a b) = lPoly45Add (toZ (m + 1) a) (toZ (m + 1) b) := by
    intro m a b
    simp only [j45FourPrimeLAdd, lPoly45Add, hnorm_cast, haddAux_cast]
  have hneg_cast : ∀ (m : ℕ) (a : List ℕ),
      toZ (m + 1) (j45FourPrimeLNeg (m + 1) a) = lPoly45Neg (toZ (m + 1) a) := by
    intro m a
    simp only [j45FourPrimeLNeg, lPoly45Neg, hnorm_cast]
    congr 1
    simp only [toZ, List.map_map]
    refine List.map_congr_left fun c _ => ?_
    simp only [Function.comp_apply, ZMod.natCast_mod, hsub_cast]
  have hsub_lcast : ∀ (m : ℕ) (a b : List ℕ),
      toZ (m + 1) (j45FourPrimeLSub (m + 1) a b) = lPoly45Sub (toZ (m + 1) a) (toZ (m + 1) b) := by
    intro m a b
    simp only [j45FourPrimeLSub, lPoly45Sub, hadd_cast, hneg_cast]
  have hscale_cast : ∀ (m c : ℕ) (a : List ℕ),
      toZ (m + 1) (j45FourPrimeLScale (m + 1) c a) =
        lPoly45Scale (c : ZMod (m + 1)) (toZ (m + 1) a) := by
    intro m c a
    simp only [j45FourPrimeLScale, lPoly45Scale, hforce, hnorm_cast]
    congr 1
    simp only [toZ, List.map_map]
    refine List.map_congr_left fun x _ => ?_
    simp only [Function.comp_apply, ZMod.natCast_mod, Nat.cast_mul]
  have hshift_cast : ∀ (m n : ℕ) (a : List ℕ),
      toZ (m + 1) (j45FourPrimeLShift (m + 1) n a) = lPoly45Shift n (toZ (m + 1) a) := by
    intro m n
    induction n with
    | zero => intro a; exact hnorm_cast m a
    | succ n ih =>
      intro a
      simp only [j45FourPrimeLShift, lPoly45Shift, hnorm_cast]
      congr 1
      simp only [toZ, List.map_cons, Nat.cast_zero]
      exact congrArg _ (ih a)
  have hmulAux_cast : ∀ (m : ℕ) (a b : List ℕ),
      toZ (m + 1) (j45FourPrimeLMulAux (m + 1) a b) =
        lPoly45MulAux (toZ (m + 1) a) (toZ (m + 1) b) := by
    intro m a
    induction a with
    | nil => intro b; rfl
    | cons c cs ih =>
      intro b
      simp only [j45FourPrimeLMulAux, haddAux_cast]
      congr 1
      · simp only [toZ, List.map_map]
        refine List.map_congr_left fun x _ => ?_
        simp only [Function.comp_apply, ZMod.natCast_mod, Nat.cast_mul]
      · simp only [toZ, List.map_cons, Nat.cast_zero]
        exact congrArg _ (ih b)
  have hmul_cast : ∀ (m : ℕ) (a b : List ℕ),
      toZ (m + 1) (j45FourPrimeLMul (m + 1) a b) = lPoly45Mul (toZ (m + 1) a) (toZ (m + 1) b) := by
    intro m a b
    simp only [j45FourPrimeLMul, lPoly45Mul, hnorm_cast, hmulAux_cast]
  have hlead_cast : ∀ (m : ℕ) (a : List ℕ),
      ((j45FourPrimeLLead (m + 1) a : ℕ) : ZMod (m + 1)) = lPoly45Lead (toZ (m + 1) a) := by
    intro m a
    induction a with
    | nil => simp [j45FourPrimeLLead, lPoly45Lead, toZ]
    | cons c cs ih =>
      cases cs with
      | nil => simp [j45FourPrimeLLead, lPoly45Lead, toZ, ZMod.natCast_mod]
      | cons d ds => simpa [j45FourPrimeLLead, lPoly45Lead, toZ] using ih
  have hcantor_bridge : ∀ (m : ℕ), Nat.Prime (m + 1) → 2 ≤ m → m + 1 < 32 →
      ∀ (p₁ p₂ : List ℕ × List ℕ),
        toZP (m + 1) (j45FourPrimeLCantorAdd (m + 1) p₁ p₂) =
          lPoly45CantorAdd (m + 1) (toZP (m + 1) p₁) (toZP (m + 1) p₂) := by
    intro m hp hm2 hm32
    have hmonic_cast : ∀ (a : List ℕ),
        toZ (m + 1) (j45FourPrimeLMonic (m + 1) a) = lPoly45Monic (toZ (m + 1) a) := by
      intro a
      simp only [j45FourPrimeLMonic, lPoly45Monic, hflist, hforce, hscale_cast,
        hinv_cast m hp hm2 hm32, hlead_cast, hnorm_cast]
    have hdivModAux_cast : ∀ (fuel : ℕ) (a b : List ℕ),
        toZP (m + 1) (j45FourPrimeLDivModAux (m + 1) fuel a b) =
          lPoly45DivModAux fuel (toZ (m + 1) a) (toZ (m + 1) b) := by
      intro fuel
      induction fuel with
      | zero => intro a b; rfl
      | succ fuel ih =>
        intro a b
        simp only [j45FourPrimeLDivModAux, lPoly45DivModAux, hforce, hflist]
        have hcond : (b = [] ∨ a.length < b.length) ↔
            (toZ (m + 1) b = [] ∨ (toZ (m + 1) a).length < (toZ (m + 1) b).length) := by
          simp [toZ]
        by_cases hc : b = [] ∨ a.length < b.length
        · have hc' := hcond.mp hc
          simp [hc, toZP, toZ]
        · have hc' : ¬ (toZ (m + 1) b = [] ∨ (toZ (m + 1) a).length < (toZ (m + 1) b).length) :=
            fun h => hc (hcond.mpr h)
          simp only [hc, hc', ↓reduceIte]
          have hlen : a.length - b.length = (toZ (m + 1) a).length - (toZ (m + 1) b).length := by
            simp [toZ]
          have hc_eq : toZ (m + 1) [(j45FourPrimeLLead (m + 1) a *
                j45FourPrimeLInv (m + 1) (j45FourPrimeLLead (m + 1) b)) % (m + 1)] =
              [lPoly45Lead (toZ (m + 1) a) * (lPoly45Lead (toZ (m + 1) b))⁻¹] := by
            simp only [toZ, List.map_cons, List.map_nil, ZMod.natCast_mod, Nat.cast_mul,
              hlead_cast, hinv_cast m hp hm2 hm32]
          have hterm_eq : toZ (m + 1) (j45FourPrimeLShift (m + 1) (a.length - b.length)
                [(j45FourPrimeLLead (m + 1) a *
                  j45FourPrimeLInv (m + 1) (j45FourPrimeLLead (m + 1) b)) % (m + 1)]) =
              lPoly45Shift ((toZ (m + 1) a).length - (toZ (m + 1) b).length)
                [lPoly45Lead (toZ (m + 1) a) * (lPoly45Lead (toZ (m + 1) b))⁻¹] := by
            rw [hshift_cast, hlen, hc_eq]
          have haNext_eq : toZ (m + 1) (j45FourPrimeLSub (m + 1) a (j45FourPrimeLMul (m + 1)
                (j45FourPrimeLShift (m + 1) (a.length - b.length)
                  [(j45FourPrimeLLead (m + 1) a *
                    j45FourPrimeLInv (m + 1) (j45FourPrimeLLead (m + 1) b)) % (m + 1)]) b)) =
              lPoly45Sub (toZ (m + 1) a) (lPoly45Mul
                (lPoly45Shift ((toZ (m + 1) a).length - (toZ (m + 1) b).length)
                  [lPoly45Lead (toZ (m + 1) a) * (lPoly45Lead (toZ (m + 1) b))⁻¹]) (toZ (m +
                    1) b)) := by
            rw [hsub_lcast, hmul_cast, hterm_eq]
          have hrec := ih (j45FourPrimeLSub (m + 1) a (j45FourPrimeLMul (m + 1)
            (j45FourPrimeLShift (m + 1) (a.length - b.length)
              [(j45FourPrimeLLead (m + 1) a *
                j45FourPrimeLInv (m + 1) (j45FourPrimeLLead (m + 1) b)) % (m + 1)]) b)) b
          rw [haNext_eq] at hrec
          rcases hm : j45FourPrimeLDivModAux (m + 1) fuel
            (j45FourPrimeLSub (m + 1) a (j45FourPrimeLMul (m + 1)
              (j45FourPrimeLShift (m + 1) (a.length - b.length)
                [(j45FourPrimeLLead (m + 1) a *
                  j45FourPrimeLInv (m + 1) (j45FourPrimeLLead (m + 1) b)) % (m +
                    1)]) b)) b with ⟨q1, r1⟩
          rw [hm] at hrec
          dsimp only at hrec ⊢
          have hrec1 : toZ (m + 1) q1 = (lPoly45DivModAux fuel _ (toZ (m + 1) b)).1 :=
              congrArg Prod.fst hrec
          have hrec2 : toZ (m + 1) r1 = (lPoly45DivModAux fuel _ (toZ (m + 1) b)).2 :=
              congrArg Prod.snd hrec
          exact Prod.ext (by dsimp only [toZP]; rw [hadd_cast, hterm_eq, hrec1]) hrec2
    have hdivMod_cast : ∀ (a b : List ℕ),
        toZP (m + 1) (j45FourPrimeLDivMod (m + 1) a b) =
          lPoly45DivMod (toZ (m + 1) a) (toZ (m + 1) b) := by
      intro a b
      simp only [j45FourPrimeLDivMod, lPoly45DivMod, hflist]
      have hlen : (j45FourPrimeLNorm (m + 1) a).length + 1 =
          (lPoly45Norm (toZ (m + 1) a)).length + 1 := by
        rw [← hnorm_cast]; simp [toZ]
      rw [hlen, hdivModAux_cast, hnorm_cast, hnorm_cast]
    have hxgcdAux_cast : ∀ (fuel : ℕ) (r0 r1 s0 s1 t0 t1 : List ℕ),
        let res := j45FourPrimeLXgcdAux (m + 1) fuel r0 r1 s0 s1 t0 t1
        (toZ (m + 1) res.1, toZ (m + 1) res.2.1, toZ (m + 1) res.2.2) =
          lPoly45XgcdAux fuel (toZ (m + 1) r0) (toZ (m + 1) r1)
            (toZ (m + 1) s0) (toZ (m + 1) s1) (toZ (m + 1) t0) (toZ (m + 1) t1) := by
      intro fuel
      induction fuel with
      | zero =>
        intro r0 r1 s0 s1 t0 t1
        simp only [j45FourPrimeLXgcdAux, lPoly45XgcdAux, hforce, hscale_cast,
          hinv_cast m hp hm2 hm32, hlead_cast]
      | succ fuel ih =>
        intro r0 r1 s0 s1 t0 t1
        simp only [j45FourPrimeLXgcdAux, lPoly45XgcdAux, hforce, hflist]
        have hnil : r1 = [] ↔ toZ (m + 1) r1 = [] := by simp [toZ]
        by_cases h1 : r1 = []
        · simp only [h1, toZ, List.map_nil, ↓reduceIte, hscale_cast, hinv_cast m hp hm2 hm32,
            hlead_cast]
        · have h1' : toZ (m + 1) r1 ≠ [] := fun h => h1 (hnil.mpr h)
          simp only [h1, h1', ↓reduceIte]
          have hqr := hdivMod_cast r0 r1
          rcases hqrm : j45FourPrimeLDivMod (m + 1) r0 r1 with ⟨qq, rr⟩
          rw [hqrm] at hqr
          dsimp only at hqr ⊢
          have hqr1 : toZ (m + 1) qq = (lPoly45DivMod (toZ (m + 1) r0) (toZ (m + 1) r1)).1 :=
              congrArg Prod.fst hqr
          have hqr2 : toZ (m + 1) rr = (lPoly45DivMod (toZ (m + 1) r0) (toZ (m + 1) r1)).2 :=
              congrArg Prod.snd hqr
          have hrec := ih r1 rr
            s1 (j45FourPrimeLSub (m + 1) s0 (j45FourPrimeLMul (m + 1) qq s1))
            t1 (j45FourPrimeLSub (m + 1) t0 (j45FourPrimeLMul (m + 1) qq t1))
          simpa only [hqr1, hqr2, hsub_lcast, hmul_cast] using hrec
    have hxgcd_cast : ∀ (a b : List ℕ),
        let res := j45FourPrimeLXgcd (m + 1) a b
        (toZ (m + 1) res.1, toZ (m + 1) res.2.1, toZ (m + 1) res.2.2) =
          lPoly45Xgcd (toZ (m + 1) a) (toZ (m + 1) b) := by
      intro a b
      simp only [j45FourPrimeLXgcd, lPoly45Xgcd, hflist]
      have hlen : (j45FourPrimeLNorm (m + 1) b).length + 1 =
          (lPoly45Norm (toZ (m + 1) b)).length + 1 := by
        rw [← hnorm_cast]; simp [toZ]
      rw [hlen]
      have h := hxgcdAux_cast ((lPoly45Norm (toZ (m + 1) b)).length + 1)
        (j45FourPrimeLNorm (m + 1) a) (j45FourPrimeLNorm (m + 1) b) [1] [] [] [1]
      simpa only [hnorm_cast, toZ, List.map_cons, List.map_nil, Nat.cast_one] using h
    have hcurveF_cast : toZ (m + 1) (j45FourPrimeLCurveF (m + 1)) = lPoly45CurveF (m + 1) := by
      simp only [j45FourPrimeLCurveF, lPoly45CurveF, hnorm_cast]
      congr 1
      simp only [toZ, List.map_cons, List.map_nil, ZMod.natCast_mod, hsub_cast, Nat.cast_zero,
        Nat.cast_ofNat]
    have hstep_if : ∀ (a₃N b₃N fN : List ℕ) (a₃Z b₃Z fZ : List (ZMod (m + 1))),
        toZ (m + 1) a₃N = a₃Z → toZ (m + 1) b₃N = b₃Z → toZ (m + 1) fN = fZ →
        toZP (m + 1)
          (if a₃N.length ≤ 3 then (a₃N, b₃N)
           else
             j45FourPrimeForceList
               (j45FourPrimeLMonic (m + 1)
                 (j45FourPrimeLDivMod (m + 1)
                   (j45FourPrimeLSub (m + 1) fN (j45FourPrimeLMul (m + 1) b₃N b₃N)) a₃N).1)
               fun a' =>
             j45FourPrimeForceList
               (j45FourPrimeLDivMod (m + 1) (j45FourPrimeLNeg (m + 1) b₃N) a').2 fun b' =>
             (a', b')) =
          (if a₃Z.length ≤ 3 then (a₃Z, b₃Z)
           else
             let a' := lPoly45Monic (lPoly45DivMod (lPoly45Sub fZ (lPoly45Mul b₃Z b₃Z)) a₃Z).1
             let b' := (lPoly45DivMod (lPoly45Neg b₃Z) a').2
             (a', b')) := by
      intro a₃N b₃N fN a₃Z b₃Z fZ ha₃ hb₃ hf
      have hlen3 : a₃N.length ≤ 3 ↔ a₃Z.length ≤ 3 := by
        rw [← ha₃]; simp [toZ]
      by_cases hle : a₃N.length ≤ 3
      · have hle' := hlen3.mp hle
        simp only [hle, hle', ↓reduceIte, toZP]
        exact Prod.ext ha₃ hb₃
      · have hle' : ¬ a₃Z.length ≤ 3 := fun h => hle (hlen3.mpr h)
        simp only [hle, hle', ↓reduceIte, hflist]
        have hstep_ab : ∀ (a'N : List ℕ) (a'Z : List (ZMod (m + 1))),
            toZ (m + 1) a'N = a'Z →
            toZP (m + 1) (a'N, (j45FourPrimeLDivMod (m + 1) (j45FourPrimeLNeg (m + 1) b₃N) a'N).2) =
              (a'Z, (lPoly45DivMod (lPoly45Neg b₃Z) a'Z).2) := by
          intro a'N a'Z ha'
          refine Prod.ext ha' ?_
          have hdm := congrArg Prod.snd (hdivMod_cast (j45FourPrimeLNeg (m + 1) b₃N) a'N)
          dsimp only [toZP] at hdm
          dsimp only [toZP]; rw [hdm, hneg_cast, hb₃, ha']
        apply hstep_ab
        have hdm := congrArg Prod.fst (hdivMod_cast (j45FourPrimeLSub (m +
            1) fN (j45FourPrimeLMul (m + 1) b₃N b₃N)) a₃N)
        dsimp only [toZP] at hdm
        rw [hmonic_cast, hdm, hsub_lcast, hf, hmul_cast, hb₃, ha₃]
    have hstep_b : ∀ (a₁N b₁N a₂N b₂N dN s₁N s₂N s₃N : List ℕ)
        (a₁Z b₁Z a₂Z b₂Z dZ s₁Z s₂Z s₃Z : List (ZMod (m + 1))),
        toZ (m + 1) a₁N = a₁Z → toZ (m + 1) b₁N = b₁Z →
        toZ (m + 1) a₂N = a₂Z → toZ (m + 1) b₂N = b₂Z →
        toZ (m + 1) dN = dZ → toZ (m + 1) s₁N = s₁Z →
        toZ (m + 1) s₂N = s₂Z → toZ (m + 1) s₃N = s₃Z →
        toZP (m + 1)
          (j45FourPrimeForceList
            (j45FourPrimeLMonic (m + 1)
              (j45FourPrimeLDivMod (m + 1) (j45FourPrimeLMul (m +
                1) a₁N a₂N) (j45FourPrimeLMul (m + 1) dN dN)).1)
            fun a₃ =>
          j45FourPrimeForceList (j45FourPrimeLCurveF (m + 1)) fun f =>
          j45FourPrimeForceList
            (j45FourPrimeLAdd (m + 1)
              (j45FourPrimeLAdd (m + 1)
                (j45FourPrimeLMul (m + 1) (j45FourPrimeLMul (m + 1) s₁N a₁N) b₂N)
                (j45FourPrimeLMul (m + 1) (j45FourPrimeLMul (m + 1) s₂N a₂N) b₁N))
              (j45FourPrimeLMul (m + 1) s₃N (j45FourPrimeLAdd (m + 1) (j45FourPrimeLMul (m +
                1) b₁N b₂N) f)))
            fun bNum =>
          j45FourPrimeForceList (j45FourPrimeLDivMod (m + 1) (j45FourPrimeLDivMod (m +
            1) bNum dN).1 a₃).2 fun b₃ =>
          if a₃.length ≤ 3 then (a₃, b₃)
          else
            j45FourPrimeForceList
              (j45FourPrimeLMonic (m + 1)
                (j45FourPrimeLDivMod (m + 1)
                  (j45FourPrimeLSub (m + 1) f (j45FourPrimeLMul (m + 1) b₃ b₃)) a₃).1)
              fun a' =>
            j45FourPrimeForceList
              (j45FourPrimeLDivMod (m + 1) (j45FourPrimeLNeg (m + 1) b₃) a').2 fun b' =>
            (a', b')) =
          (let a₃ := lPoly45Monic (lPoly45DivMod (lPoly45Mul a₁Z a₂Z) (lPoly45Mul dZ dZ)).1
           let bNum :=
             lPoly45Add
               (lPoly45Add
                 (lPoly45Mul (lPoly45Mul s₁Z a₁Z) b₂Z)
                 (lPoly45Mul (lPoly45Mul s₂Z a₂Z) b₁Z))
               (lPoly45Mul s₃Z (lPoly45Add (lPoly45Mul b₁Z b₂Z) (lPoly45CurveF (m + 1))))
           let b₃ := (lPoly45DivMod (lPoly45DivMod bNum dZ).1 a₃).2
           if a₃.length ≤ 3 then (a₃, b₃)
           else
             let a' := lPoly45Monic (lPoly45DivMod (lPoly45Sub (lPoly45CurveF (m +
                 1)) (lPoly45Mul b₃ b₃)) a₃).1
             let b' := (lPoly45DivMod (lPoly45Neg b₃) a').2
             (a', b')) := by
      intro a₁N b₁N a₂N b₂N dN s₁N s₂N s₃N a₁Z b₁Z a₂Z b₂Z dZ s₁Z s₂Z s₃Z ha₁ hb₁ ha₂ hb₂ hd hs₁ hs₂
        hs₃
      rw [hflist, hflist, hflist, hflist]
      let a₃N := j45FourPrimeLMonic (m + 1) (j45FourPrimeLDivMod (m + 1) (j45FourPrimeLMul (m +
          1) a₁N a₂N) (j45FourPrimeLMul (m + 1) dN dN)).1
      let a₃Z := lPoly45Monic (lPoly45DivMod (lPoly45Mul a₁Z a₂Z) (lPoly45Mul dZ dZ)).1
      let bNumN := j45FourPrimeLAdd (m + 1)
        (j45FourPrimeLAdd (m + 1)
          (j45FourPrimeLMul (m + 1) (j45FourPrimeLMul (m + 1) s₁N a₁N) b₂N)
          (j45FourPrimeLMul (m + 1) (j45FourPrimeLMul (m + 1) s₂N a₂N) b₁N))
        (j45FourPrimeLMul (m + 1) s₃N (j45FourPrimeLAdd (m + 1) (j45FourPrimeLMul (m +
          1) b₁N b₂N) (j45FourPrimeLCurveF (m + 1))))
      let bNumZ := lPoly45Add
        (lPoly45Add
          (lPoly45Mul (lPoly45Mul s₁Z a₁Z) b₂Z)
          (lPoly45Mul (lPoly45Mul s₂Z a₂Z) b₁Z))
        (lPoly45Mul s₃Z (lPoly45Add (lPoly45Mul b₁Z b₂Z) (lPoly45CurveF (m + 1))))
      have ha₃ : toZ (m + 1) a₃N = a₃Z := by
        have hdm := congrArg Prod.fst (hdivMod_cast (j45FourPrimeLMul (m +
            1) a₁N a₂N) (j45FourPrimeLMul (m + 1) dN dN))
        dsimp only [toZP] at hdm
        dsimp only [a₃N, a₃Z]
        rw [hmonic_cast, hdm, hmul_cast, hmul_cast, ha₁, ha₂, hd]
      have hbNum : toZ (m + 1) bNumN = bNumZ := by
        dsimp only [bNumN, bNumZ]
        rw [hadd_cast, hadd_cast, hmul_cast, hmul_cast, hmul_cast, hmul_cast, hmul_cast, hadd_cast,
            hmul_cast,
          hs₁, hs₂, ha₁, ha₂, hb₁, hb₂, hs₃, hcurveF_cast]
      have hb₃ : toZ (m + 1) (j45FourPrimeLDivMod (m + 1) (j45FourPrimeLDivMod (m +
          1) bNumN dN).1 a₃N).2 =
          (lPoly45DivMod (lPoly45DivMod bNumZ dZ).1 a₃Z).2 := by
        have hdm1 := congrArg Prod.fst (hdivMod_cast bNumN dN)
        have hdm2 := congrArg Prod.snd (hdivMod_cast (j45FourPrimeLDivMod (m + 1) bNumN dN).1 a₃N)
        dsimp only [toZP] at hdm1 hdm2
        rw [hdm2, hdm1, hbNum, hd, ha₃]
      exact hstep_if a₃N _ _ a₃Z _ _ ha₃ hb₃ hcurveF_cast
    intro p₁ p₂
    unfold j45FourPrimeLCantorAdd lPoly45CantorAdd
    rw [hflist, hflist, hflist, hflist]
    generalize ha₁N_def : j45FourPrimeLNorm (m + 1) p₁.1 = a₁N
    generalize hb₁N_def : j45FourPrimeLNorm (m + 1) p₁.2 = b₁N
    generalize ha₂N_def : j45FourPrimeLNorm (m + 1) p₂.1 = a₂N
    generalize hb₂N_def : j45FourPrimeLNorm (m + 1) p₂.2 = b₂N
    have ha₁ : toZ (m + 1) a₁N = lPoly45Norm (toZP (m + 1) p₁).1 := by
      rw [← ha₁N_def]; exact hnorm_cast m p₁.1
    have hb₁ : toZ (m + 1) b₁N = lPoly45Norm (toZP (m + 1) p₁).2 := by
      rw [← hb₁N_def]; exact hnorm_cast m p₁.2
    have ha₂ : toZ (m + 1) a₂N = lPoly45Norm (toZP (m + 1) p₂).1 := by
      rw [← ha₂N_def]; exact hnorm_cast m p₂.1
    have hb₂ : toZ (m + 1) b₂N = lPoly45Norm (toZP (m + 1) p₂).2 := by
      rw [← hb₂N_def]; exact hnorm_cast m p₂.2
    generalize ha₁Z_def : lPoly45Norm (toZP (m + 1) p₁).1 = a₁Z at ha₁ ⊢
    generalize hb₁Z_def : lPoly45Norm (toZP (m + 1) p₁).2 = b₁Z at hb₁ ⊢
    generalize ha₂Z_def : lPoly45Norm (toZP (m + 1) p₂).1 = a₂Z at ha₂ ⊢
    generalize hb₂Z_def : lPoly45Norm (toZP (m + 1) p₂).2 = b₂Z at hb₂ ⊢
    have hg1 := hxgcd_cast a₁N a₂N
    rw [ha₁, ha₂] at hg1
    rcases hg1N : j45FourPrimeLXgcd (m + 1) a₁N a₂N with ⟨d₁N, e₁N, e₂N⟩
    rw [hg1N] at hg1
    dsimp only at hg1 ⊢
    rw [hflist, hflist, hflist]
    have hd₁ : toZ (m + 1) d₁N = (lPoly45Xgcd a₁Z a₂Z).1 := congrArg Prod.fst hg1
    have he₁ : toZ (m + 1) e₁N = (lPoly45Xgcd a₁Z a₂Z).2.1 := congrArg (fun x => x.2.1) hg1
    have he₂ : toZ (m + 1) e₂N = (lPoly45Xgcd a₁Z a₂Z).2.2 := congrArg (fun x => x.2.2) hg1
    generalize hg1Z_def : lPoly45Xgcd a₁Z a₂Z = g1Z at hd₁ he₁ he₂ ⊢
    have hg2 := hxgcd_cast d₁N (j45FourPrimeLAdd (m + 1) b₁N b₂N)
    rw [hd₁, hadd_cast, hb₁, hb₂] at hg2
    rcases hg2N : j45FourPrimeLXgcd (m + 1) d₁N (j45FourPrimeLAdd (m + 1) b₁N b₂N) with ⟨dN, c₁N,
        c₂N⟩
    rw [hg2N] at hg2
    dsimp only at hg2 ⊢
    rw [hflist, hflist, hflist, hflist, hflist]
    have hd : toZ (m + 1) dN = (lPoly45Xgcd g1Z.1 (lPoly45Add b₁Z b₂Z)).1 := congrArg Prod.fst hg2
    have hc₁ : toZ (m + 1) c₁N = (lPoly45Xgcd g1Z.1 (lPoly45Add b₁Z b₂Z)).2.1 :=
        congrArg (fun x => x.2.1) hg2
    have hc₂ : toZ (m + 1) c₂N = (lPoly45Xgcd g1Z.1 (lPoly45Add b₁Z b₂Z)).2.2 :=
        congrArg (fun x => x.2.2) hg2
    generalize hg2Z_def : lPoly45Xgcd g1Z.1 (lPoly45Add b₁Z b₂Z) = g2Z at hd hc₁ hc₂ ⊢
    have hs₁ : toZ (m + 1) (j45FourPrimeLMul (m + 1) c₁N e₁N) = lPoly45Mul g2Z.2.1 g1Z.2.1 := by
      rw [hmul_cast, hc₁, he₁]
    have hs₂ : toZ (m + 1) (j45FourPrimeLMul (m + 1) c₁N e₂N) = lPoly45Mul g2Z.2.1 g1Z.2.2 := by
      rw [hmul_cast, hc₁, he₂]
    exact hstep_b a₁N b₁N a₂N b₂N dN _ _ c₂N a₁Z b₁Z a₂Z b₂Z g2Z.1 _ _ g2Z.2.2
      ha₁ hb₁ ha₂ hb₂ hd hs₁ hs₂ hc₂
  have hchain_bridge : ∀ (m : ℕ), Nat.Prime (m + 1) → 2 ≤ m → m + 1 < 32 →
      ∀ (base : List ℕ × List ℕ) (steps : List (Bool × (List ℕ × List ℕ)))
        (cnt : ℕ) (tgt : List ℕ × List ℕ),
        j45FourPrimeLCantorChainValid (m + 1) base steps = (true, cnt, tgt) →
        lPoly45CantorChainValid (m + 1) (toZP (m + 1) base) (toZSteps (m + 1) steps) =
          (true, cnt, toZP (m + 1) tgt) := by
    intro m hp hm2 hm32 base steps
    have hfold_false : ∀ (ss : List (Bool × (List ℕ × List ℕ))) (n : ℕ) (cur : List ℕ × List ℕ),
        (ss.foldl (j45FourPrimeLCantorChainStep (m + 1) base) (false, n, cur)).1 = false := by
      intro ss
      induction ss with
      | nil => intro n cur; rfl
      | cons s ss ih =>
        intro n cur
        cases s with
        | mk flg nxt =>
          cases flg <;> simpa [j45FourPrimeLCantorChainStep] using ih _ _
    have hfold : ∀ (ss : List (Bool × (List ℕ × List ℕ)))
        (st : Bool × ℕ × (List ℕ × List ℕ)) (cnt : ℕ) (tgt : List ℕ × List ℕ),
        st.1 = true →
        ss.foldl (j45FourPrimeLCantorChainStep (m + 1) base) st = (true, cnt, tgt) →
        (toZSteps (m + 1) ss).foldl (lPoly45CantorChainStep (m + 1) (toZP (m + 1) base))
          (true, st.2.1, toZP (m + 1) st.2.2) = (true, cnt, toZP (m + 1) tgt) := by
      intro ss
      induction ss with
      | nil =>
        intro st cnt tgt hst hres
        rcases st with ⟨b, n, cur⟩
        simp only [List.foldl_nil, Prod.mk.injEq] at hres
        simp only [toZSteps, List.map_nil, List.foldl_nil, hres.2.1, hres.2.2]
      | cons s ss ih =>
        intro st cnt tgt hst hres
        rcases st with ⟨b, n, cur⟩
        dsimp only at hst
        subst hst
        rcases s with ⟨flg, nxt⟩
        simp only [List.foldl_cons, j45FourPrimeLCantorChainStep] at hres
        simp only [toZSteps, List.map_cons, List.foldl_cons, lPoly45CantorChainStep]
        cases flg
        · simp only [Bool.false_eq_true, ↓reduceIte, Bool.true_and] at hres ⊢
          by_cases heq : j45FourPrimeLCantorAdd (m + 1) cur cur = nxt
          · have hdec : decide (j45FourPrimeLCantorAdd (m + 1) cur cur = nxt) = true :=
              decide_eq_true heq
            have heqZ : lPoly45CantorAdd (m + 1) (toZP (m + 1) cur) (toZP (m + 1) cur) =
                toZP (m + 1) nxt := by
              rw [← hcantor_bridge m hp hm2 hm32, heq]
            have hdecZ : decide (lPoly45CantorAdd (m + 1) (toZP (m + 1) cur) (toZP (m + 1) cur) =
                toZP (m + 1) nxt) = true :=
              decide_eq_true heqZ
            rw [hdec] at hres
            rw [hdecZ]
            exact ih (true, 2 * n, nxt) cnt tgt rfl hres
          · have hdec : decide (j45FourPrimeLCantorAdd (m + 1) cur cur = nxt) = false :=
              decide_eq_false heq
            rw [hdec] at hres
            have hf := congrArg Prod.fst hres
            rw [hfold_false ss (2 * n) nxt] at hf
            exact False.elim (Bool.false_ne_true hf)
        · simp only [↓reduceIte, Bool.true_and] at hres ⊢
          by_cases heq : j45FourPrimeLCantorAdd (m + 1) cur base = nxt
          · have hdec : decide (j45FourPrimeLCantorAdd (m + 1) cur base = nxt) = true :=
              decide_eq_true heq
            have heqZ : lPoly45CantorAdd (m + 1) (toZP (m + 1) cur) (toZP (m + 1) base) =
                toZP (m + 1) nxt := by
              rw [← hcantor_bridge m hp hm2 hm32, heq]
            have hdecZ : decide (lPoly45CantorAdd (m + 1) (toZP (m + 1) cur) (toZP (m + 1) base) =
                toZP (m + 1) nxt) = true :=
              decide_eq_true heqZ
            rw [hdec] at hres
            rw [hdecZ]
            exact ih (true, n + 1, nxt) cnt tgt rfl hres
          · have hdec : decide (j45FourPrimeLCantorAdd (m + 1) cur base = nxt) = false :=
              decide_eq_false heq
            rw [hdec] at hres
            have hf := congrArg Prod.fst hres
            rw [hfold_false ss (n + 1) nxt] at hf
            exact False.elim (Bool.false_ne_true hf)
    intro cnt tgt hres
    exact hfold steps (true, 1, base) cnt tgt rfl hres
  have hbasis_cast : ∀ (m : ℕ) (i : Fin 4),
      toZP (m + 1) (j45FourPrimeLBasis (m + 1) i) = lPoly45Basis (m + 1) i := by
    intro m i
    fin_cases i <;>
      simp [toZP, toZ, j45FourPrimeLBasis, lPoly45Basis, ZMod.natCast_mod, hsub_cast]
  have htarget_cast : ∀ (q : ℕ) (g g2 : List ℕ × List ℕ) (r : ℕ),
      toZP q (j45FourPrimeLTarget g g2 r) = lPoly45Target (toZP q g) (toZP q g2) r := by
    intro q g g2 r
    dsimp only [j45FourPrimeLTarget, lPoly45Target]
    split_ifs <;> simp [toZP, toZ]
  have hp3 : Nat.Prime 3 := by decide
  have hp13 : Nat.Prime 13 := by decide
  have hp17 : Nat.Prime 17 := by decide
  have hp23 : Nat.Prime 23 := by decide
  have hg3_1 : toZP 3 ([0, 2, 1], [2]) = ([0, 2, 1], [2]) := by simp [toZP, toZ]
  have hg3_2 : toZP 3 ([0, 2, 1], [1]) = ([0, 2, 1], [1]) := by simp [toZP, toZ]
  have h1_3 : toZP 3 ([1], []) = ([1], []) := by simp [toZP, toZ]
  have hg13_1 : toZP 13 ([2, 10, 1], [8]) = ([2, 10, 1], [8]) := by simp [toZP, toZ]
  have hg13_2 : toZP 13 ([2, 10, 1], [5]) = ([2, 10, 1], [5]) := by simp [toZP, toZ]
  have h1_13 : toZP 13 ([1], []) = ([1], []) := by simp [toZP, toZ]
  have hg17_1 : toZP 17 ([13, 14, 1], [10, 15]) = ([13, 14, 1], [10, 15]) := by simp [toZP, toZ]
  have hg17_2 : toZP 17 ([13, 14, 1], [7, 2]) = ([13, 14, 1], [7, 2]) := by simp [toZP, toZ]
  have h1_17 : toZP 17 ([1], []) = ([1], []) := by simp [toZP, toZ]
  have hg23_1 : toZP 23 ([0, 0, 1], [18, 21]) = ([0, 0, 1], [18, 21]) := by simp [toZP, toZ]
  have hg23_2 : toZP 23 ([0, 0, 1], [5, 2]) = ([0, 0, 1], [5, 2]) := by simp [toZP, toZ]
  have h1_23 : toZP 23 ([1], []) = ([1], []) := by simp [toZP, toZ]
  have h2g3 : lPoly45CantorAdd 3 ([0, 2, 1], [2]) ([0, 2, 1], [2]) = ([0, 2, 1], [1]) := by
    have h : j45FourPrimeLCantorAdd 3 ([0, 2, 1], [2]) ([0, 2, 1], [2]) = ([0, 2, 1], [1]) := by
      decide
    have hb := hcantor_bridge 2 hp3 (by decide) (by decide) ([0, 2, 1], [2]) ([0, 2, 1], [2])
    rw [h, hg3_1, hg3_2] at hb; exact hb.symm
  have h3g3 : lPoly45CantorAdd 3 ([0, 2, 1], [1]) ([0, 2, 1], [2]) = ([1], []) := by
    have h : j45FourPrimeLCantorAdd 3 ([0, 2, 1], [1]) ([0, 2, 1], [2]) = ([1], []) := by decide
    have hb := hcantor_bridge 2 hp3 (by decide) (by decide) ([0, 2, 1], [1]) ([0, 2, 1], [2])
    rw [h, hg3_1, hg3_2, h1_3] at hb; exact hb.symm
  have h2g13 : lPoly45CantorAdd 13 ([2, 10, 1], [8]) ([2, 10, 1], [8]) = ([2, 10, 1], [5]) := by
    have h : j45FourPrimeLCantorAdd 13 ([2, 10, 1], [8]) ([2, 10, 1], [8]) = ([2, 10, 1], [5]) :=
        by decide
    have hb := hcantor_bridge 12 hp13 (by decide) (by decide) ([2, 10, 1], [8]) ([2, 10, 1], [8])
    rw [h, hg13_1, hg13_2] at hb; exact hb.symm
  have h3g13 : lPoly45CantorAdd 13 ([2, 10, 1], [5]) ([2, 10, 1], [8]) = ([1], []) := by
    have h : j45FourPrimeLCantorAdd 13 ([2, 10, 1], [5]) ([2, 10, 1], [8]) = ([1], []) := by decide
    have hb := hcantor_bridge 12 hp13 (by decide) (by decide) ([2, 10, 1], [5]) ([2, 10, 1], [8])
    rw [h, hg13_1, hg13_2, h1_13] at hb; exact hb.symm
  have h2g17 : lPoly45CantorAdd 17 ([13, 14, 1], [10, 15]) ([13, 14, 1], [10, 15]) =
      ([13, 14, 1], [7, 2]) := by
    have h : j45FourPrimeLCantorAdd 17 ([13, 14, 1], [10, 15]) ([13, 14, 1], [10, 15]) =
        ([13, 14, 1], [7, 2]) := by decide
    have hb := hcantor_bridge 16 hp17 (by decide) (by decide) ([13, 14, 1], [10, 15]) ([13, 14, 1],
        [10, 15])
    rw [h, hg17_1, hg17_2] at hb; exact hb.symm
  have h3g17 : lPoly45CantorAdd 17 ([13, 14, 1], [7, 2]) ([13, 14, 1], [10, 15]) =
      ([1], []) := by
    have h : j45FourPrimeLCantorAdd 17 ([13, 14, 1], [7, 2]) ([13, 14, 1], [10, 15]) = ([1], []) :=
        by decide
    have hb := hcantor_bridge 16 hp17 (by decide) (by decide) ([13, 14, 1], [7, 2]) ([13, 14, 1],
        [10, 15])
    rw [h, hg17_1, hg17_2, h1_17] at hb; exact hb.symm
  have h2g23 : lPoly45CantorAdd 23 ([0, 0, 1], [18, 21]) ([0, 0, 1], [18, 21]) =
      ([0, 0, 1], [5, 2]) := by
    have h : j45FourPrimeLCantorAdd 23 ([0, 0, 1], [18, 21]) ([0, 0, 1], [18, 21]) =
        ([0, 0, 1], [5, 2]) := by decide
    have hb := hcantor_bridge 22 hp23 (by decide) (by decide) ([0, 0, 1], [18, 21]) ([0, 0, 1],
        [18, 21])
    rw [h, hg23_1, hg23_2] at hb; exact hb.symm
  have h3g23 : lPoly45CantorAdd 23 ([0, 0, 1], [5, 2]) ([0, 0, 1], [18, 21]) =
      ([1], []) := by
    have h : j45FourPrimeLCantorAdd 23 ([0, 0, 1], [5, 2]) ([0, 0, 1], [18, 21]) = ([1], []) := by
      decide
    have hb := hcantor_bridge 22 hp23 (by decide) (by decide) ([0, 0, 1], [5, 2]) ([0, 0, 1], [18,
        21])
    rw [h, hg23_1, hg23_2, h1_23] at hb; exact hb.symm
  let chains3N : Fin 4 → List (Bool × (List ℕ × List ℕ)) :=
    ![[(false, ([1, 1, 1], [2])), (false, ([2, 0, 1], [1])),
       (false, ([0, 1], [2])), (true, ([0, 2, 1], [2]))],
      [(false, ([1, 2, 1], [2])), (false, ([0, 2, 1], [2, 2])),
       (false, ([0, 1, 1], [1, 2])), (true, ([0, 2, 1], [2]))],
      [(false, ([0, 0, 1], [2, 2])), (false, ([1, 1], [1])),
       (false, ([1, 2, 1], [1])), (true, ([0, 2, 1], [1]))],
      [(false, ([1, 1, 1], [2])), (false, ([2, 0, 1], [1])),
       (false, ([0, 1], [2])), (true, ([0, 2, 1], [2]))]]
  let chains13N : Fin 4 → List (Bool × (List ℕ × List ℕ)) :=
    ![[(false, ([4, 4, 1], [3, 12])), (false, ([11, 1], [8])),
       (true, ([9, 0, 1], [0, 4])), (false, ([7, 5, 1], [4, 1])),
       (true, ([10, 12, 1], [5, 7])), (false, ([0, 1, 1], [5])),
       (true, ([2, 10, 1], [8])), (false, ([2, 10, 1], [5])),
       (false, ([2, 10, 1], [8]))],
      [(false, ([1, 2, 1], [2, 10])), (false, ([7, 5, 1], [9, 12])),
       (true, ([6, 5, 1], [10, 1])), (false, ([6, 11, 1], [2, 4])),
       (true, ([2, 9, 1], [5, 6])), (false, ([3, 4, 1], [9, 1])),
       (true, ([3, 1], [6])), (false, ([9, 6, 1], [4, 8])),
       (false, ([2, 10, 1], [5]))],
      [(false, ([0, 0, 1], [5, 2])), (false, ([6, 1], [11])),
       (true, ([0, 6, 1], [5, 12])), (false, ([3, 9, 1], [7, 11])),
       (true, ([11, 12, 1], [5])), (false, ([7, 12, 1], [0, 9])),
       (true, ([12, 7, 1], [11, 6])), (false, ([9, 6, 1], [4, 8])),
       (false, ([2, 10, 1], [5]))],
      [(false, ([1, 11, 1], [8, 10])), (false, ([2, 8, 1], [0, 11])),
       (true, ([5, 12, 1], [9, 1])), (false, ([2, 12, 1], [8, 5])),
       (true, ([4, 4, 1], [10, 1])), (false, ([11, 1], [5])),
       (true, ([2, 10, 1], [5])), (false, ([2, 10, 1], [8])),
       (false, ([2, 10, 1], [5]))]]
  let chains17N : Fin 4 → List (Bool × (List ℕ × List ℕ)) :=
    ![[(false, ([4, 4, 1], [12, 12])), (true, ([10, 0, 1], [10, 13])),
       (false, ([0, 16, 1], [12, 10])), (true, ([10, 11, 1], [4, 16])),
       (false, ([6, 12, 1], [16, 3])), (false, ([5, 14, 1], [8, 9])),
       (false, ([12, 8, 1], [1, 3])), (true, ([6, 1], [])),
       (false, ([1], []))],
      [(false, ([1, 2, 1], [2, 14])), (true, ([2, 9, 1], [3, 4])),
       (false, ([16, 0, 1], [5])), (true, ([0, 13, 1], [5, 11])),
       (false, ([10, 16, 1], [5, 4])), (false, ([14, 8, 1], [1, 14])),
       (false, ([13, 1], [15])), (true, ([13, 14, 1], [7, 2])),
       (false, ([13, 14, 1], [10, 15]))],
      [(false, ([0, 0, 1], [5, 2])), (true, ([13, 5, 1], [0, 13])),
       (false, ([0, 1, 1], [12])), (true, ([1, 1], [12])),
       (false, ([1, 2, 1], [15, 3])), (false, ([16, 0, 1], [0, 12])),
       (false, ([12, 14, 1], [16, 2])), (true, ([13, 14, 1], [10, 15])),
       (false, ([13, 14, 1], [7, 2]))],
      [(false, ([1, 15, 1], [8, 14])), (true, ([1, 3, 1], [9, 3])),
       (false, ([4, 7, 1], [16, 3])), (true, ([3, 1, 1], [5, 4])),
       (false, ([11, 16, 1], [4, 13])), (false, ([7, 16, 1], [4, 1])),
       (false, ([9, 16, 1], [4, 12])), (true, ([13, 14, 1], [10, 15])),
       (false, ([13, 14, 1], [7, 2]))]]
  let chains23N : Fin 4 → List (Bool × (List ℕ × List ℕ)) :=
    ![[(false, ([4, 4, 1], [6, 12])), (true, ([17, 7, 1], [20, 17])),
       (false, ([5, 16, 1], [4, 11])), (true, ([9, 18, 1], [4, 16])),
       (false, ([5, 18, 1], [19, 3])), (true, ([3, 16, 1], [0, 16])),
       (false, ([5, 16, 1], [19, 12])), (false, ([0, 0, 1], [18, 21])),
       (false, ([0, 0, 1], [5, 2])), (false, ([0, 0, 1], [18, 21]))],
      [(false, ([1, 2, 1], [2, 20])), (true, ([14, 9, 1], [5, 5])),
       (false, ([13, 3, 1], [13, 14])), (true, ([0, 4, 1], [5, 20])),
       (false, ([14, 5, 1], [21, 7])), (true, ([17, 19, 1], [20, 8])),
       (false, ([5, 16, 1], [19, 12])), (false, ([0, 0, 1], [18, 21])),
       (false, ([0, 0, 1], [5, 2])), (false, ([0, 0, 1], [18, 21]))],
      [(false, ([0, 0, 1], [5, 2])), (true, ([22, 18, 1], [])),
       (false, ([1], [])), (true, ([0, 1], [5])),
       (false, ([0, 0, 1], [5, 2])), (true, ([22, 18, 1], [])),
       (false, ([1], [])), (false, ([1], [])),
       (false, ([1], [])), (false, ([1], []))],
      [(false, ([1, 21, 1], [8, 20])), (true, ([18, 4, 1], [17, 1])),
       (false, ([11, 21, 1], [3, 3])), (true, ([0, 7, 1], [5, 3])),
       (false, ([11, 21, 1], [17, 1])), (true, ([0, 12, 1], [18, 13])),
       (false, ([0, 0, 1], [18, 21])), (false, ([0, 0, 1], [5, 2])),
       (false, ([0, 0, 1], [18, 21])), (false, ([0, 0, 1], [5, 2]))]]
  have hch3N : ∀ i : Fin 4,
      j45FourPrimeLCantorChainValid 3 (j45FourPrimeLBasis 3 i) (chains3N i) =
        (true, 9, j45FourPrimeLTarget ([0, 2, 1], [2]) ([0, 2, 1], [1]) (![1, 1, 2, 1] i)) := by
          decide
  have hch13N : ∀ i : Fin 4,
      j45FourPrimeLCantorChainValid 13 (j45FourPrimeLBasis 13 i) (chains13N i) =
        (true, 92, j45FourPrimeLTarget ([2, 10, 1], [8]) ([2, 10, 1], [5]) (![1, 2, 2, 2] i)) := by
          decide
  have hch17N : ∀ i : Fin 4,
      j45FourPrimeLCantorChainValid 17 (j45FourPrimeLBasis 17 i) (chains17N i) =
        (true, 114, j45FourPrimeLTarget ([13, 14, 1], [10, 15]) ([13, 14, 1], [7, 2]) (![0, 1, 2,
          2] i)) := by decide
  have hch23N : ∀ i : Fin 4,
      j45FourPrimeLCantorChainValid 23 (j45FourPrimeLBasis 23 i) (chains23N i) =
        (true, 240, j45FourPrimeLTarget ([0, 0, 1], [18, 21]) ([0, 0, 1], [5, 2]) (![1, 1, 0,
          2] i)) := by decide
  have hch3 : ∀ i : Fin 4, ∃ steps,
      lPoly45CantorChainValid 3 (lPoly45Basis 3 i) steps =
        (true, 9, lPoly45Target ([0, 2, 1], [2]) ([0, 2, 1], [1]) (![1, 1, 2, 1] i)) := by
    intro i
    refine ⟨toZSteps 3 (chains3N i), ?_⟩
    have h :=
        hchain_bridge 2 hp3 (by decide) (by decide) (j45FourPrimeLBasis 3 i) (chains3N i) 9 _ (hch3N
        i)
    rw [hbasis_cast 2 i, htarget_cast 3, hg3_1, hg3_2] at h
    exact h
  have hch13 : ∀ i : Fin 4, ∃ steps,
      lPoly45CantorChainValid 13 (lPoly45Basis 13 i) steps =
        (true, 92, lPoly45Target ([2, 10, 1], [8]) ([2, 10, 1], [5]) (![1, 2, 2, 2] i)) := by
    intro i
    refine ⟨toZSteps 13 (chains13N i), ?_⟩
    have h :=
        hchain_bridge 12 hp13 (by decide) (by decide) (j45FourPrimeLBasis 13 i) (chains13N i) 92 _
        (hch13N i)
    rw [hbasis_cast 12 i, htarget_cast 13, hg13_1, hg13_2] at h
    exact h
  have hch17 : ∀ i : Fin 4, ∃ steps,
      lPoly45CantorChainValid 17 (lPoly45Basis 17 i) steps =
        (true, 114, lPoly45Target ([13, 14, 1], [10, 15]) ([13, 14, 1], [7, 2]) (![0, 1, 2,
          2] i)) := by
    intro i
    refine ⟨toZSteps 17 (chains17N i), ?_⟩
    have h :=
        hchain_bridge 16 hp17 (by decide) (by decide) (j45FourPrimeLBasis 17 i) (chains17N i) 114 _
        (hch17N i)
    rw [hbasis_cast 16 i, htarget_cast 17, hg17_1, hg17_2] at h
    exact h
  have hch23 : ∀ i : Fin 4, ∃ steps,
      lPoly45CantorChainValid 23 (lPoly45Basis 23 i) steps =
        (true, 240, lPoly45Target ([0, 0, 1], [18, 21]) ([0, 0, 1], [5, 2]) (![1, 1, 0, 2] i)) := by
    intro i
    refine ⟨toZSteps 23 (chains23N i), ?_⟩
    have h :=
        hchain_bridge 22 hp23 (by decide) (by decide) (j45FourPrimeLBasis 23 i) (chains23N i) 240 _
        (hch23N i)
    rw [hbasis_cast 22 i, htarget_cast 23, hg23_1, hg23_2] at h
    exact h
  have hlin3 : ∀ v : Fin 4 → ZMod 3,
      v 0 + v 1 + 2 * v 2 + v 3 = 0 →
      v 0 + 2 * v 1 + 2 * v 2 + 2 * v 3 = 0 →
      v 1 + 2 * v 2 + 2 * v 3 = 0 →
      v 0 + v 1 + 2 * v 3 = 0 →
      ∀ i : Fin 4, v i = 0 := by
    intro v h0 h1 h2 h3 i
    have h3z : (3 : ZMod 3) = 0 := by decide
    fin_cases i
    · calc v 0 = (v 0 + v 1 + 2 * v 2 + v 3) + (v 0 + 2 * v 1 + 2 * v 2 + 2 * v 3) +
            (v 1 + 2 * v 2 + 2 * v 3) + 2 * (v 0 + v 1 + 2 * v 3) -
            3 * (v 0 + 2 * v 1 + 2 * v 2 + 3 * v 3) := by ring
        _ = 0 := by rw [h0, h1, h2, h3, h3z]; ring
    · calc v 1 = 2 * (v 0 + v 1 + 2 * v 2 + v 3) + (v 1 + 2 * v 2 + 2 * v 3) +
            (v 0 + v 1 + 2 * v 3) -
            3 * (v 0 + v 1 + 2 * v 2 + 2 * v 3) := by ring
        _ = 0 := by rw [h0, h2, h3, h3z]; ring
    · calc v 2 = 2 * (v 0 + v 1 + 2 * v 2 + v 3) + 2 * (v 0 + 2 * v 1 + 2 * v 2 + 2 * v 3) +
            (v 1 + 2 * v 2 + 2 * v 3) + 2 * (v 0 + v 1 + 2 * v 3) -
            3 * (2 * v 0 + 3 * v 1 + 3 * v 2 + 4 * v 3) := by ring
        _ = 0 := by rw [h0, h1, h2, h3, h3z]; ring
    · calc v 3 = (v 0 + 2 * v 1 + 2 * v 2 + 2 * v 3) + 2 * (v 1 + 2 * v 2 + 2 * v 3) +
            2 * (v 0 + v 1 + 2 * v 3) -
            3 * (v 0 + 2 * v 1 + 2 * v 2 + 3 * v 3) := by ring
        _ = 0 := by rw [h1, h2, h3, h3z]; ring
  exact ⟨⟨hns3, hcard3⟩, ⟨hns13, hcard13⟩, ⟨hns17, hcard17⟩, ⟨hns23, hcard23⟩,
    ⟨h2g3, h3g3, hch3⟩,
    ⟨h2g13, h3g13, hch13⟩,
    ⟨h2g17, h3g17, hch17⟩,
    ⟨h2g23, h3g23, hch23⟩,
    hlin3⟩

end SingmastersConjecture
