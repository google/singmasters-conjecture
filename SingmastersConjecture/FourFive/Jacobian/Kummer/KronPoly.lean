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
public import SingmastersConjecture.FourFive.Jacobian.Kummer.Defs

@[expose] public section

namespace SingmastersConjecture.KronPoly

/-- Signed integer encoded as a pair of naturals `(pos, neg)` representing `pos - neg`. -/
abbrev NN := ℕ × ℕ

def nnNorm : NN → NN
  | (a, b) => if b ≤ a then (a - b, 0) else (0, b - a)

def nnAdd : NN → NN → NN
  | (a, b), (c, d) => nnNorm (a + c, b + d)

def nnNeg : NN → NN
  | (a, b) => (b, a)

def nnSub : NN → NN → NN
  | (a, b), (c, d) => nnNorm (a + d, b + c)

def nnMul : NN → NN → NN
  | (a, 0), (c, 0) => (a * c, 0)
  | (a, 0), (0, d) => (0, a * d)
  | (0, b), (c, 0) => (0, b * c)
  | (0, b), (0, d) => (b * d, 0)
  | (a, b), (c, d) => nnNorm (a * c + b * d, a * d + b * c)

def nnCst : ℤ → NN
  | Int.ofNat n => (n, 0)
  | Int.negSucc n => (0, n + 1)

def nnSc : ℤ → NN → NN
  | Int.ofNat n, (a, b) => (n * a, n * b)
  | Int.negSucc n, (a, b) => ((n + 1) * b, (n + 1) * a)

def nnPow (a : NN) : ℕ → NN
  | 0 => (1, 0)
  | 1 => a
  | n + 2 =>
    let h := nnPow a ((n + 2) / 2)
    let h2 := nnMul h h
    if (n + 2) % 2 = 0 then h2 else nnMul a h2

def nnEq : NN → NN → Bool
  | (a, b), (c, d) => Nat.beq (a + d) (b + c)

def nnInt (a : NN) : ℤ := (a.1 : ℤ) - (a.2 : ℤ)

/-- Sparse 3-level packed 6-variable polynomial literal (`e0+16*e1`, `e2+16*e3`,
    `e4 + 16*e5 + 256*sgn + 512*|c|`). -/
abbrev PQ3 := List (ℕ × List (ℕ × List ℕ))

def degMax : List ℕ → List ℕ → List ℕ
  | [], bs => bs
  | as, [] => as
  | a :: as, b :: bs => max a b :: degMax as bs

def degAdd : List ℕ → List ℕ → List ℕ
  | [], bs => bs
  | as, [] => as
  | a :: as, b :: bs => (a + b) :: degAdd as bs

def degScale (k : ℕ) : List ℕ → List ℕ := List.map (k * ·)

def degLe : List ℕ → List ℕ → Bool
  | [], _ => true
  | a :: as, [] => Nat.beq a 0 && degLe as []
  | a :: as, b :: bs => Nat.ble a b && degLe as bs

def degUnit : ℕ → List ℕ
  | 0 => [1]
  | k + 1 => 0 :: degUnit k

/-- Mixed-radix strides `s_0 = 1`, `s_{k+1} = s_k * (D[k] + 1)`. -/
def stridesAux (cur : ℕ) : List ℕ → List ℕ
  | [] => []
  | d :: ds => cur :: stridesAux (cur * (d + 1)) ds

def kronWeights (bits : ℕ) (D : List ℕ) : List ℕ :=
  (stridesAux 1 D).map fun s => 2 ^ (bits * s)

/-- Kronecker evaluation state: `(value, per-variable degree bound, L1 norm bound)`. -/
abbrev PC := NN × List ℕ × ℕ

def pcZero : PC := ((0, 0), [], 0)
def pcCst (c : ℤ) : PC := (nnCst c, [], c.natAbs)
def pcNeg : PC → PC | (v, d, m) => (nnNeg v, d, m)
def pcAdd : PC → PC → PC | (v1, d1, m1), (v2, d2, m2) => (nnAdd v1 v2, degMax d1 d2, m1 + m2)
def pcSub : PC → PC → PC | (v1, d1, m1), (v2, d2, m2) => (nnSub v1 v2, degMax d1 d2, m1 + m2)
def pcMul : PC → PC → PC | (v1, d1, m1), (v2, d2, m2) => (nnMul v1 v2, degAdd d1 d2, m1 * m2)
def pcSc (c : ℤ) : PC → PC | (v, d, m) => (nnSc c v, d, c.natAbs * m)
def pcPow : PC → ℕ → PC
  | _, 0 => ((1, 0), [], 1)
  | (v, d, m), k => (nnPow v k, degScale k d, m ^ k)

def pcEqB (D : List ℕ) (B : ℕ) : PC → PC → Bool
  | (v1, d1, m1), (v2, d2, m2) =>
    degLe d1 D && degLe d2 D && Nat.blt (m1 + m2) B && nnEq v1 v2

def evalPQ1PC (v4 v5 : PC) : List ℕ → PC
  | [] => pcZero
  | m :: ps =>
    let c : ℤ := if (m / 256) % 2 == 0 then ((m / 512 : ℕ) : ℤ) else -((m / 512 : ℕ) : ℤ)
    let term := pcSc c (pcMul (pcPow v4 (m % 16)) (pcPow v5 ((m / 16) % 16)))
    pcAdd term (evalPQ1PC v4 v5 ps)

def evalPQ2PC (v2 v3 v4 v5 : PC) : List (ℕ × List ℕ) → PC
  | [] => pcZero
  | (k2, c) :: ps =>
    let mon := pcMul (pcPow v2 (k2 % 16)) (pcPow v3 (k2 / 16))
    pcAdd (pcMul mon (evalPQ1PC v4 v5 c)) (evalPQ2PC v2 v3 v4 v5 ps)

def evalPQ3PC (v0 v1 v2 v3 v4 v5 : PC) : PQ3 → PC
  | [] => pcZero
  | (k3, c) :: ps =>
    let mon := pcMul (pcPow v0 (k3 % 16)) (pcPow v1 (k3 / 16))
    pcAdd (pcMul mon (evalPQ2PC v2 v3 v4 v5 c)) (evalPQ3PC v0 v1 v2 v3 v4 v5 ps)

/-- Polynomial DAG expression with `letE` sharing and `pq3` packed literals. -/
inductive PExpr : Type
  | var (k : ℕ)
  | cst (c : ℤ)
  | neg (a : PExpr)
  | add (a b : PExpr)
  | sub (a b : PExpr)
  | mul (a b : PExpr)
  | sc (c : ℤ) (a : PExpr)
  | pow (a : PExpr) (k : ℕ)
  | letE (rhs body : PExpr)
  | pq3 (i0 i1 i2 i3 i4 i5 : ℕ) (p : PQ3)

/-- Straight-line checker program sharing `letC` bindings across multiple equations. -/
inductive PCheck : Type
  | nil
  | letC (rhs : PExpr) (rest : PCheck)
  | eqC (lhs rhs : PExpr) (rest : PCheck)

def evalPC (env : List PC) : PExpr → PC
  | .var k => env.getD k pcZero
  | .cst c => pcCst c
  | .neg a => pcNeg (evalPC env a)
  | .add a b => pcAdd (evalPC env a) (evalPC env b)
  | .sub a b => pcSub (evalPC env a) (evalPC env b)
  | .mul a b => pcMul (evalPC env a) (evalPC env b)
  | .sc c a => pcSc c (evalPC env a)
  | .pow a k => pcPow (evalPC env a) k
  | .letE rhs body => evalPC (evalPC env rhs :: env) body
  | .pq3 i0 i1 i2 i3 i4 i5 p =>
    evalPQ3PC (env.getD i0 pcZero) (env.getD i1 pcZero) (env.getD i2 pcZero)
      (env.getD i3 pcZero) (env.getD i4 pcZero) (env.getD i5 pcZero) p

def checkPCheckAux (D : List ℕ) (B : ℕ) (env : List PC) : PCheck → Bool
  | .nil => true
  | .letC rhs rest => checkPCheckAux D B (evalPC env rhs :: env) rest
  | .eqC lhs rhs rest =>
    pcEqB D B (evalPC env lhs) (evalPC env rhs) && checkPCheckAux D B env rest

def initEnvPC (bits : ℕ) (D : List ℕ) : List PC :=
  (kronWeights bits D).mapIdx fun i w => ((w, 0), degUnit i, 1)

def checkPCheck (bits : ℕ) (D : List ℕ) (prog : PCheck) : Bool :=
  checkPCheckAux D (2 ^ bits) (initEnvPC bits D) prog

/-- Ring evaluation of `PQ3` and `PExpr` in any `CommRing R`. -/
def evalPQ1R {R : Type*} [CommRing R] (v4 v5 : R) : List ℕ → R
  | [] => 0
  | m :: ps =>
    let c : ℤ := if (m / 256) % 2 == 0 then ((m / 512 : ℕ) : ℤ) else -((m / 512 : ℕ) : ℤ)
    (c : R) * (v4 ^ (m % 16) * v5 ^ ((m / 16) % 16)) + evalPQ1R v4 v5 ps

def evalPQ2R {R : Type*} [CommRing R] (v2 v3 v4 v5 : R) : List (ℕ × List ℕ) → R
  | [] => 0
  | (k2, c) :: ps =>
    (v2 ^ (k2 % 16) * v3 ^ (k2 / 16)) * evalPQ1R v4 v5 c + evalPQ2R v2 v3 v4 v5 ps

def evalPQ3R {R : Type*} [CommRing R] (v0 v1 v2 v3 v4 v5 : R) : PQ3 → R
  | [] => 0
  | (k3, c) :: ps =>
    (v0 ^ (k3 % 16) * v1 ^ (k3 / 16)) * evalPQ2R v2 v3 v4 v5 c +
      evalPQ3R v0 v1 v2 v3 v4 v5 ps

def evalR {R : Type*} [CommRing R] (env : List R) : PExpr → R
  | .var k => env.getD k 0
  | .cst c => (c : R)
  | .neg a => -(evalR env a)
  | .add a b => evalR env a + evalR env b
  | .sub a b => evalR env a - evalR env b
  | .mul a b => evalR env a * evalR env b
  | .sc c a => (c : R) * evalR env a
  | .pow a k => (evalR env a) ^ k
  | .letE rhs body => let v := evalR env rhs; evalR (v :: env) body
  | .pq3 i0 i1 i2 i3 i4 i5 p =>
    evalPQ3R (env.getD i0 0) (env.getD i1 0) (env.getD i2 0)
      (env.getD i3 0) (env.getD i4 0) (env.getD i5 0) p

def evalPCheckR {R : Type*} [CommRing R] (env : List R) : PCheck → Prop
  | .nil => True
  | .letC rhs rest => ∀ v : R, v = evalR env rhs → evalPCheckR (v :: env) rest
  | .eqC lhs rhs rest => evalR env lhs = evalR env rhs ∧ evalPCheckR env rest

private theorem nnInt_norm (a : NN) : nnInt (nnNorm a) = nnInt a := by
  rcases a with ⟨a1, a2⟩; dsimp only [nnNorm, nnInt]; split_ifs <;> omega

private theorem nnInt_add (a b : NN) : nnInt (nnAdd a b) = nnInt a + nnInt b := by
  rcases a with ⟨a1, a2⟩; rcases b with ⟨b1, b2⟩
  dsimp only [nnAdd]; rw [nnInt_norm]; dsimp only [nnInt]; omega

private theorem nnInt_neg (a : NN) : nnInt (nnNeg a) = -nnInt a := by
  rcases a with ⟨a1, a2⟩; dsimp only [nnNeg, nnInt]; omega

private theorem nnInt_sub (a b : NN) : nnInt (nnSub a b) = nnInt a - nnInt b := by
  rcases a with ⟨a1, a2⟩; rcases b with ⟨b1, b2⟩
  dsimp only [nnSub]; rw [nnInt_norm]; dsimp only [nnInt]; omega

private theorem nnInt_mul (a b : NN) : nnInt (nnMul a b) = nnInt a * nnInt b := by
  unfold nnMul; split
  all_goals
    try rw [nnInt_norm]
    dsimp only [nnInt]; push_cast; ring

private theorem nnInt_cst (c : ℤ) : nnInt (nnCst c) = c := by
  cases c <;> simp [nnCst, nnInt]; omega

private theorem nnInt_sc (c : ℤ) (a : NN) : nnInt (nnSc c a) = c * nnInt a := by
  rcases a with ⟨a1, a2⟩
  cases c with
  | ofNat n => simp [nnSc, nnInt]; ring
  | negSucc n => simp [nnSc, nnInt, Int.negSucc_eq]; ring

private theorem nnInt_pow (a : NN) : ∀ k : ℕ, nnInt (nnPow a k) = (nnInt a) ^ k := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    match k with
    | 0 => simp [nnPow, nnInt]
    | 1 => simp [nnPow]
    | n + 2 =>
      have hlt : (n + 2) / 2 < n + 2 := by omega
      simp only [nnPow]
      split_ifs with hpar
      · rw [nnInt_mul, ih _ hlt, ← pow_add]; congr 1; omega
      · rw [nnInt_mul, nnInt_mul, ih _ hlt, ← pow_add, ← pow_succ']; congr 1; omega

private theorem nnEq_sound (a b : NN) (h : nnEq a b = true) : nnInt a = nnInt b := by
  rcases a with ⟨a1, a2⟩; rcases b with ⟨b1, b2⟩
  simp only [nnEq, Nat.beq_eq] at h
  dsimp only [nnInt]; omega

private theorem degMax_getD : ∀ (a b : List ℕ) (i : ℕ),
    (degMax a b).getD i 0 = max (a.getD i 0) (b.getD i 0)
  | [], b, i => by simp [degMax]
  | a :: as, [], i => by simp [degMax]
  | a :: as, b :: bs, 0 => by simp [degMax]
  | a :: as, b :: bs, i + 1 => by simpa [degMax] using degMax_getD as bs i

private theorem degAdd_getD : ∀ (a b : List ℕ) (i : ℕ),
    (degAdd a b).getD i 0 = a.getD i 0 + b.getD i 0
  | [], b, i => by simp [degAdd]
  | a :: as, [], i => by simp [degAdd]
  | a :: as, b :: bs, 0 => by simp [degAdd]
  | a :: as, b :: bs, i + 1 => by simpa [degAdd] using degAdd_getD as bs i

private theorem degScale_getD (k : ℕ) : ∀ (a : List ℕ) (i : ℕ),
    (degScale k a).getD i 0 = k * a.getD i 0
  | [], i => by simp [degScale]
  | a :: as, 0 => by simp [degScale]
  | a :: as, i + 1 => by simpa [degScale] using degScale_getD k as i

private theorem degLe_sound : ∀ (a b : List ℕ), degLe a b = true →
    ∀ i : ℕ, a.getD i 0 ≤ b.getD i 0
  | [], _, _, _ => by simp
  | a :: as, [], h, i => by
    simp only [degLe, Bool.and_eq_true, Nat.beq_eq] at h
    cases i with
    | zero => simp [h.1]
    | succ j => simpa using degLe_sound as [] h.2 j
  | a :: as, b :: bs, h, i => by
    simp only [degLe, Bool.and_eq_true, Nat.ble_eq] at h
    cases i with
    | zero => simpa using h.1
    | succ j => simpa using degLe_sound as bs h.2 j

private theorem degUnit_getD : ∀ (k i : ℕ), (degUnit k).getD i 0 = if i = k then 1 else 0
  | 0, 0 => rfl
  | 0, i + 1 => by simp [degUnit]
  | k + 1, 0 => by simp [degUnit]
  | k + 1, i + 1 => by simpa [degUnit] using degUnit_getD k i

private noncomputable def mvNorm1 {n : ℕ} (p : MvPolynomial (Fin n) ℤ) : ℕ :=
  ∑ m ∈ p.support, (p.coeff m).natAbs

private theorem mvNorm1_zero {n : ℕ} : mvNorm1 (0 : MvPolynomial (Fin n) ℤ) = 0 := by
  simp [mvNorm1]

private theorem mvNorm1_monomial {n : ℕ} (m : Fin n →₀ ℕ) (c : ℤ) :
    mvNorm1 (MvPolynomial.monomial m c) ≤ c.natAbs := by
  classical
  by_cases hc : c = 0
  · subst hc; simp [mvNorm1]
  · simp [mvNorm1, MvPolynomial.support_monomial, hc]

private theorem mvNorm1_C {n : ℕ} (c : ℤ) :
    mvNorm1 (MvPolynomial.C c : MvPolynomial (Fin n) ℤ) ≤ c.natAbs := by
  simpa [MvPolynomial.C_apply] using mvNorm1_monomial (0 : Fin n →₀ ℕ) c

private theorem mvNorm1_X {n : ℕ} (i : Fin n) :
    mvNorm1 (MvPolynomial.X i : MvPolynomial (Fin n) ℤ) ≤ 1 := by
  simpa [MvPolynomial.X] using mvNorm1_monomial (Finsupp.single i 1) 1

private theorem mvNorm1_neg {n : ℕ} (p : MvPolynomial (Fin n) ℤ) :
    mvNorm1 (-p) = mvNorm1 p := by
  simp [mvNorm1, MvPolynomial.support_neg]

private theorem mvNorm1_add {n : ℕ} (p q : MvPolynomial (Fin n) ℤ) :
    mvNorm1 (p + q) ≤ mvNorm1 p + mvNorm1 q := by
  classical
  calc mvNorm1 (p + q)
      ≤ ∑ m ∈ p.support ∪ q.support, ((p + q).coeff m).natAbs :=
        Finset.sum_le_sum_of_subset MvPolynomial.support_add
    _ ≤ ∑ m ∈ p.support ∪ q.support, ((p.coeff m).natAbs + (q.coeff m).natAbs) :=
        Finset.sum_le_sum fun m _ => by rw [MvPolynomial.coeff_add]; exact Int.natAbs_add_le _ _
    _ = (∑ m ∈ p.support ∪ q.support, (p.coeff m).natAbs) +
        (∑ m ∈ p.support ∪ q.support, (q.coeff m).natAbs) := Finset.sum_add_distrib
    _ = mvNorm1 p + mvNorm1 q := by
        congr 1
        · exact (Finset.sum_subset Finset.subset_union_left fun m _ hm => by
            simp [MvPolynomial.notMem_support_iff.mp hm]).symm
        · exact (Finset.sum_subset Finset.subset_union_right fun m _ hm => by
            simp [MvPolynomial.notMem_support_iff.mp hm]).symm

private theorem mvNorm1_sub {n : ℕ} (p q : MvPolynomial (Fin n) ℤ) :
    mvNorm1 (p - q) ≤ mvNorm1 p + mvNorm1 q := by
  rw [sub_eq_add_neg]; exact (mvNorm1_add p (-q)).trans (by rw [mvNorm1_neg])

private theorem mvNorm1_sum {n : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → MvPolynomial (Fin n) ℤ) :
    mvNorm1 (∑ x ∈ s, f x) ≤ ∑ x ∈ s, mvNorm1 (f x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [mvNorm1_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (mvNorm1_add _ _).trans (Nat.add_le_add_left ih _)

private theorem mvNorm1_monomial_mul {n : ℕ} (m : Fin n →₀ ℕ) (c : ℤ)
    (q : MvPolynomial (Fin n) ℤ) :
    mvNorm1 (MvPolynomial.monomial m c * q) ≤ c.natAbs * mvNorm1 q := by
  conv_lhs => rw [q.as_sum, Finset.mul_sum]
  calc mvNorm1 (∑ m' ∈ q.support, MvPolynomial.monomial m c * MvPolynomial.monomial m' (q.coeff m'))
      ≤ ∑ m' ∈ q.support, mvNorm1 (MvPolynomial.monomial (m + m') (c * q.coeff m')) := by
        simpa [MvPolynomial.monomial_mul] using mvNorm1_sum q.support _
    _ ≤ ∑ m' ∈ q.support, (c * q.coeff m').natAbs :=
        Finset.sum_le_sum fun m' _ => mvNorm1_monomial _ _
    _ = c.natAbs * mvNorm1 q := by
        simp [mvNorm1, Int.natAbs_mul, Finset.mul_sum]

private theorem mvNorm1_mul {n : ℕ} (p q : MvPolynomial (Fin n) ℤ) :
    mvNorm1 (p * q) ≤ mvNorm1 p * mvNorm1 q := by
  conv_lhs => rw [p.as_sum, Finset.sum_mul]
  calc mvNorm1 (∑ m ∈ p.support, MvPolynomial.monomial m (p.coeff m) * q)
      ≤ ∑ m ∈ p.support, mvNorm1 (MvPolynomial.monomial m (p.coeff m) * q) := mvNorm1_sum _ _
    _ ≤ ∑ m ∈ p.support, (p.coeff m).natAbs * mvNorm1 q :=
        Finset.sum_le_sum fun m _ => mvNorm1_monomial_mul _ _ _
    _ = mvNorm1 p * mvNorm1 q := by simp [mvNorm1, Finset.sum_mul]

private theorem mvNorm1_pow {n : ℕ} (p : MvPolynomial (Fin n) ℤ) :
    ∀ k : ℕ, mvNorm1 (p ^ k) ≤ mvNorm1 p ^ k
  | 0 => by simpa [pow_zero] using mvNorm1_C (n := n) 1
  | k + 1 => by
    rw [pow_succ', pow_succ']
    exact (mvNorm1_mul p (p ^ k)).trans (Nat.mul_le_mul_left _ (mvNorm1_pow p k))

private def mvDegBound {n : ℕ} (d : List ℕ) (p : MvPolynomial (Fin n) ℤ) : Prop :=
  ∀ m ∈ p.support, ∀ i : Fin n, m i ≤ d.getD i.val 0

private theorem mvDegBound_zero {n : ℕ} (d : List ℕ) :
    mvDegBound (n := n) d 0 := by intro m hm; simp at hm

private theorem mvDegBound_C {n : ℕ} (d : List ℕ) (c : ℤ) :
    mvDegBound (n := n) d (MvPolynomial.C c) := by
  intro m hm i
  have hm0 : m = 0 := by
    by_contra hne
    exact MvPolynomial.mem_support_iff.mp hm (by rw [MvPolynomial.coeff_C, if_neg (Ne.symm hne)])
  subst hm0; simp

private theorem mvDegBound_X {n : ℕ} (i : Fin n) :
    mvDegBound (degUnit i.val) (MvPolynomial.X i) := by
  intro m hm j
  rw [MvPolynomial.support_X, Finset.mem_singleton] at hm
  subst hm; rw [degUnit_getD, Finsupp.single_apply]
  split_ifs with h1 h2
  · exact le_rfl
  · exact absurd (congrArg Fin.val h1.symm) h2
  · omega
  · exact le_rfl

private theorem mvDegBound_neg {n : ℕ} {d : List ℕ} {p : MvPolynomial (Fin n) ℤ}
    (h : mvDegBound d p) : mvDegBound d (-p) := by
  intro m hm i; rw [MvPolynomial.support_neg] at hm; exact h m hm i

private theorem mvDegBound_add {n : ℕ} {d1 d2 : List ℕ} {p q : MvPolynomial (Fin n) ℤ}
    (hp : mvDegBound d1 p) (hq : mvDegBound d2 q) : mvDegBound (degMax d1 d2) (p + q) := by
  intro m hm i
  rw [degMax_getD]
  rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with h1 | h2
  · exact (hp m h1 i).trans (le_max_left _ _)
  · exact (hq m h2 i).trans (le_max_right _ _)

private theorem mvDegBound_sub {n : ℕ} {d1 d2 : List ℕ} {p q : MvPolynomial (Fin n) ℤ}
    (hp : mvDegBound d1 p) (hq : mvDegBound d2 q) : mvDegBound (degMax d1 d2) (p - q) := by
  rw [sub_eq_add_neg]; exact mvDegBound_add hp (mvDegBound_neg hq)

private theorem mvDegBound_mul {n : ℕ} {d1 d2 : List ℕ} {p q : MvPolynomial (Fin n) ℤ}
    (hp : mvDegBound d1 p) (hq : mvDegBound d2 q) : mvDegBound (degAdd d1 d2) (p * q) := by
  classical
  intro m hm i
  rw [degAdd_getD]
  rcases Finset.mem_add.mp (MvPolynomial.support_mul p q hm) with ⟨m1, hm1, m2, hm2, rfl⟩
  exact Nat.add_le_add (hp m1 hm1 i) (hq m2 hm2 i)

private theorem mvDegBound_sc {n : ℕ} {d : List ℕ} {p : MvPolynomial (Fin n) ℤ}
    (c : ℤ) (hp : mvDegBound d p) : mvDegBound d ((c : MvPolynomial (Fin n) ℤ) * p) := by
  have hc : (c : MvPolynomial (Fin n) ℤ) = MvPolynomial.C c := by simp
  rw [hc]
  intro m hm i
  have hm' : m ∈ p.support := by
    rw [MvPolynomial.mem_support_iff] at hm ⊢
    rw [MvPolynomial.coeff_C_mul] at hm
    intro h0; exact hm (by simp [h0])
  exact hp m hm' i

private theorem mvDegBound_pow {n : ℕ} {d : List ℕ} {p : MvPolynomial (Fin n) ℤ}
    (hp : mvDegBound d p) : ∀ k : ℕ, mvDegBound (degScale k d) (p ^ k)
  | 0 => by simpa [pow_zero] using mvDegBound_C (degScale 0 d) 1
  | k + 1 => by
    intro m hm i
    have h1 := mvDegBound_mul hp (mvDegBound_pow hp k) m (by rwa [← pow_succ']) i
    rw [degAdd_getD, degScale_getD] at h1
    rw [degScale_getD]
    linarith

private def PCInv {n : ℕ} (w : Fin n → ℤ) (pc : PC) (p : MvPolynomial (Fin n) ℤ) : Prop :=
  nnInt pc.1 = MvPolynomial.eval w p ∧ mvDegBound pc.2.1 p ∧ mvNorm1 p ≤ pc.2.2

private theorem pcInv_zero {n : ℕ} (w : Fin n → ℤ) : PCInv w pcZero 0 :=
  ⟨by simp [pcZero, nnInt], mvDegBound_zero _, by simp [pcZero, mvNorm1_zero]⟩

private theorem pcInv_cst {n : ℕ} (w : Fin n → ℤ) (c : ℤ) :
    PCInv w (pcCst c) (c : MvPolynomial (Fin n) ℤ) := by
  have hc : (c : MvPolynomial (Fin n) ℤ) = MvPolynomial.C c := by simp
  rw [hc]
  exact ⟨by simp [pcCst, nnInt_cst], mvDegBound_C _ _, mvNorm1_C c⟩

private theorem pcInv_neg {n : ℕ} {w : Fin n → ℤ} {a : PC} {p : MvPolynomial (Fin n) ℤ}
    (ha : PCInv w a p) : PCInv w (pcNeg a) (-p) :=
  ⟨by simp [pcNeg, nnInt_neg, ha.1], mvDegBound_neg ha.2.1, by rw [mvNorm1_neg]; exact ha.2.2⟩

private theorem pcInv_add {n : ℕ} {w : Fin n → ℤ} {a b : PC} {p q : MvPolynomial (Fin n) ℤ}
    (ha : PCInv w a p) (hb : PCInv w b q) : PCInv w (pcAdd a b) (p + q) :=
  ⟨by simp [pcAdd, nnInt_add, ha.1, hb.1], mvDegBound_add ha.2.1 hb.2.1,
   (mvNorm1_add p q).trans (Nat.add_le_add ha.2.2 hb.2.2)⟩

private theorem pcInv_sub {n : ℕ} {w : Fin n → ℤ} {a b : PC} {p q : MvPolynomial (Fin n) ℤ}
    (ha : PCInv w a p) (hb : PCInv w b q) : PCInv w (pcSub a b) (p - q) :=
  ⟨by simp [pcSub, nnInt_sub, ha.1, hb.1], mvDegBound_sub ha.2.1 hb.2.1,
   (mvNorm1_sub p q).trans (Nat.add_le_add ha.2.2 hb.2.2)⟩

private theorem pcInv_mul {n : ℕ} {w : Fin n → ℤ} {a b : PC} {p q : MvPolynomial (Fin n) ℤ}
    (ha : PCInv w a p) (hb : PCInv w b q) : PCInv w (pcMul a b) (p * q) :=
  ⟨by simp [pcMul, nnInt_mul, ha.1, hb.1], mvDegBound_mul ha.2.1 hb.2.1,
   (mvNorm1_mul p q).trans (Nat.mul_le_mul ha.2.2 hb.2.2)⟩

private theorem pcInv_sc {n : ℕ} {w : Fin n → ℤ} {a : PC} {p : MvPolynomial (Fin n) ℤ}
    (c : ℤ) (ha : PCInv w a p) : PCInv w (pcSc c a) ((c : MvPolynomial (Fin n) ℤ) * p) := by
  have hc : (c : MvPolynomial (Fin n) ℤ) = MvPolynomial.C c := by simp
  refine ⟨by simp [pcSc, nnInt_sc, ha.1], mvDegBound_sc c ha.2.1, ?_⟩
  rw [hc]
  exact (mvNorm1_mul _ _).trans (Nat.mul_le_mul (mvNorm1_C c) ha.2.2)

private theorem pcInv_pow {n : ℕ} {w : Fin n → ℤ} {a : PC} {p : MvPolynomial (Fin n) ℤ}
    (ha : PCInv w a p) (k : ℕ) : PCInv w (pcPow a k) (p ^ k) := by
  cases k with
  | zero =>
    simpa [pcPow, pcCst, nnCst, pow_zero] using pcInv_cst w 1
  | succ k =>
    exact ⟨by simp [pcPow, nnInt_pow, ha.1], mvDegBound_pow ha.2.1 (k + 1),
      (mvNorm1_pow p (k + 1)).trans (Nat.pow_le_pow_left ha.2.2 _)⟩

private theorem pcInv_getD {n : ℕ} {w : Fin n → ℤ}
    {envPC : List PC} {envMV : List (MvPolynomial (Fin n) ℤ)}
    (henv : List.Forall₂ (PCInv w) envPC envMV) (k : ℕ) :
    PCInv w (envPC.getD k pcZero) (envMV.getD k 0) := by
  induction henv generalizing k with
  | nil => simpa using pcInv_zero w
  | cons h _ ih => cases k with | zero => exact h | succ j => exact ih j

private theorem evalPQ1PC_sound {n : ℕ} {w : Fin n → ℤ} {v4 v5 : PC}
    {p4 p5 : MvPolynomial (Fin n) ℤ} (h4 : PCInv w v4 p4) (h5 : PCInv w v5 p5) :
    ∀ l : List ℕ, PCInv w (evalPQ1PC v4 v5 l) (evalPQ1R p4 p5 l)
  | [] => pcInv_zero w
  | _ :: ps =>
    pcInv_add (pcInv_sc _ (pcInv_mul (pcInv_pow h4 _) (pcInv_pow h5 _)))
      (evalPQ1PC_sound h4 h5 ps)

private theorem evalPQ2PC_sound {n : ℕ} {w : Fin n → ℤ} {v2 v3 v4 v5 : PC}
    {p2 p3 p4 p5 : MvPolynomial (Fin n) ℤ}
    (h2 : PCInv w v2 p2) (h3 : PCInv w v3 p3) (h4 : PCInv w v4 p4) (h5 : PCInv w v5 p5) :
    ∀ l : List (ℕ × List ℕ), PCInv w (evalPQ2PC v2 v3 v4 v5 l) (evalPQ2R p2 p3 p4 p5 l)
  | [] => pcInv_zero w
  | (_, c) :: ps =>
    pcInv_add (pcInv_mul (pcInv_mul (pcInv_pow h2 _) (pcInv_pow h3 _))
      (evalPQ1PC_sound h4 h5 c)) (evalPQ2PC_sound h2 h3 h4 h5 ps)

private theorem evalPQ3PC_sound {n : ℕ} {w : Fin n → ℤ} {v0 v1 v2 v3 v4 v5 : PC}
    {p0 p1 p2 p3 p4 p5 : MvPolynomial (Fin n) ℤ}
    (h0 : PCInv w v0 p0) (h1 : PCInv w v1 p1) (h2 : PCInv w v2 p2)
    (h3 : PCInv w v3 p3) (h4 : PCInv w v4 p4) (h5 : PCInv w v5 p5) :
    ∀ l : PQ3, PCInv w (evalPQ3PC v0 v1 v2 v3 v4 v5 l) (evalPQ3R p0 p1 p2 p3 p4 p5 l)
  | [] => pcInv_zero w
  | (_, c) :: ps =>
    pcInv_add (pcInv_mul (pcInv_mul (pcInv_pow h0 _) (pcInv_pow h1 _))
      (evalPQ2PC_sound h2 h3 h4 h5 c)) (evalPQ3PC_sound h0 h1 h2 h3 h4 h5 ps)

private theorem evalPC_sound {n : ℕ} {w : Fin n → ℤ} :
    ∀ (e : PExpr) {envPC : List PC} {envMV : List (MvPolynomial (Fin n) ℤ)},
    List.Forall₂ (PCInv w) envPC envMV →
    PCInv w (evalPC envPC e) (evalR envMV e)
  | .var k, _, _, h => pcInv_getD h k
  | .cst c, _, _, _ => pcInv_cst w c
  | .neg a, _, _, h => pcInv_neg (evalPC_sound a h)
  | .add a b, _, _, h => pcInv_add (evalPC_sound a h) (evalPC_sound b h)
  | .sub a b, _, _, h => pcInv_sub (evalPC_sound a h) (evalPC_sound b h)
  | .mul a b, _, _, h => pcInv_mul (evalPC_sound a h) (evalPC_sound b h)
  | .sc c a, _, _, h => pcInv_sc c (evalPC_sound a h)
  | .pow a k, _, _, h => pcInv_pow (evalPC_sound a h) k
  | .letE rhs body, _, _, h => evalPC_sound body (List.Forall₂.cons (evalPC_sound rhs h) h)
  | .pq3 i0 i1 i2 i3 i4 i5 p, _, _, h =>
    evalPQ3PC_sound (pcInv_getD h i0) (pcInv_getD h i1) (pcInv_getD h i2)
      (pcInv_getD h i3) (pcInv_getD h i4) (pcInv_getD h i5) p

private theorem evalR_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) :
    ∀ (e : PExpr) (env : List R), f (evalR env e) = evalR (env.map f) e := by
  have h1 : ∀ (v4 v5 : R) (l : List ℕ),
      f (evalPQ1R v4 v5 l) = evalPQ1R (f v4) (f v5) l := by
    intro v4 v5 l; induction l with
    | nil => simp [evalPQ1R]
    | cons m ps ih => simp only [evalPQ1R, map_add, ih]; split_ifs <;> simp
  have h2 : ∀ (v2 v3 v4 v5 : R) (l : List (ℕ × List ℕ)),
      f (evalPQ2R v2 v3 v4 v5 l) = evalPQ2R (f v2) (f v3) (f v4) (f v5) l := by
    intro v2 v3 v4 v5 l; induction l with
    | nil => simp [evalPQ2R]
    | cons p ps ih => simp [evalPQ2R, map_add, map_mul, map_pow, h1, ih]
  have h3 : ∀ (v0 v1 v2 v3 v4 v5 : R) (l : PQ3),
      f (evalPQ3R v0 v1 v2 v3 v4 v5 l) = evalPQ3R (f v0) (f v1) (f v2) (f v3) (f v4) (f v5) l := by
    intro v0 v1 v2 v3 v4 v5 l; induction l with
    | nil => simp [evalPQ3R]
    | cons p ps ih => simp [evalPQ3R, map_add, map_mul, map_pow, h2, ih]
  have hget : ∀ (env : List R) (k : ℕ), f (env.getD k 0) = (env.map f).getD k 0 := by
    intro env k; induction env generalizing k with
    | nil => simp
    | cons a as ih => cases k with | zero => rfl | succ j => exact ih j
  intro e; induction e with
  | var k => intro env; exact hget env k
  | cst c => intro _; simp [evalR]
  | neg a ih => intro env; simp [evalR, ih]
  | add a b iha ihb => intro env; simp [evalR, iha, ihb]
  | sub a b iha ihb => intro env; simp [evalR, iha, ihb]
  | mul a b iha ihb => intro env; simp [evalR, iha, ihb]
  | sc c a ih => intro env; simp [evalR, ih]
  | pow a k ih => intro env; simp [evalR, ih]
  | letE rhs body ihr ihb => intro env; simp only [evalR, ihb, List.map_cons, ihr]
  | pq3 i0 i1 i2 i3 i4 i5 p => intro env; simp only [evalR, h3, hget]

private theorem evalPCheckR_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) :
    ∀ (prog : PCheck) (env : List R),
    evalPCheckR env prog → evalPCheckR (env.map f) prog
  | .nil, _, _ => trivial
  | .letC rhs rest, env, h => by
    intro w hw
    rw [hw, ← evalR_map f rhs env]
    exact evalPCheckR_map f rest (evalR env rhs :: env) (h _ rfl)
  | .eqC lhs rhs rest, env, ⟨heq, hrest⟩ => by
    refine ⟨?_, evalPCheckR_map f rest env hrest⟩
    rw [← evalR_map f lhs env, ← evalR_map f rhs env, heq]

/-- Mixed-radix encoding `∑ i, m i * s_i` and its injectivity. -/
private def mixedRadixAux (cur : ℕ) : List ℕ → (ℕ → ℕ) → ℕ
  | [], _ => 0
  | d :: ds, m => m 0 * cur + mixedRadixAux (cur * (d + 1)) ds (fun i => m (i + 1))

private theorem dvd_mixedRadixAux : ∀ (cur : ℕ) (D : List ℕ) (m : ℕ → ℕ),
    cur ∣ mixedRadixAux cur D m
  | _, [], _ => dvd_zero _
  | cur, d :: ds, m =>
    dvd_add (dvd_mul_left cur (m 0))
      (dvd_trans (dvd_mul_right cur (d + 1)) (dvd_mixedRadixAux (cur * (d + 1)) ds _))

private theorem mixedRadixAux_inj : ∀ (D : List ℕ) (cur : ℕ), 0 < cur →
    ∀ (m₁ m₂ : ℕ → ℕ),
    (∀ i < D.length, m₁ i ≤ D.getD i 0) → (∀ i < D.length, m₂ i ≤ D.getD i 0) →
    mixedRadixAux cur D m₁ = mixedRadixAux cur D m₂ →
    ∀ i < D.length, m₁ i = m₂ i
  | [], _, _, _, _, _, _, _, i, hi => by simp at hi
  | d :: ds, cur, hcur, m₁, m₂, h1, h2, heq, i, hi => by
    have hlt1 : m₁ 0 * cur < cur * (d + 1) := by
      have := h1 0 (by simp); simp only [List.getD_cons_zero] at this; nlinarith
    have hlt2 : m₂ 0 * cur < cur * (d + 1) := by
      have := h2 0 (by simp); simp only [List.getD_cons_zero] at this; nlinarith
    have hdvd1 := dvd_mixedRadixAux (cur * (d + 1)) ds (fun j => m₁ (j + 1))
    have hdvd2 := dvd_mixedRadixAux (cur * (d + 1)) ds (fun j => m₂ (j + 1))
    have hmod : m₁ 0 * cur = m₂ 0 * cur := by
      have hm := congrArg (· % (cur * (d + 1))) heq
      dsimp only [mixedRadixAux] at hm
      rcases hdvd1 with ⟨k1, hk1⟩; rcases hdvd2 with ⟨k2, hk2⟩
      rw [hk1, hk2, Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
          Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at hm
      exact hm
    have h0 : m₁ 0 = m₂ 0 := Nat.eq_of_mul_eq_mul_right hcur hmod
    have htail : mixedRadixAux (cur * (d + 1)) ds (fun j => m₁ (j + 1)) =
        mixedRadixAux (cur * (d + 1)) ds (fun j => m₂ (j + 1)) := by
      dsimp only [mixedRadixAux] at heq; omega
    cases i with
    | zero => exact h0
    | succ j =>
      exact mixedRadixAux_inj ds (cur * (d + 1)) (Nat.mul_pos hcur (Nat.succ_pos d))
        (fun k => m₁ (k + 1)) (fun k => m₂ (k + 1))
        (fun k hk => by simpa using h1 (k + 1) (by simpa using hk))
        (fun k hk => by simpa using h2 (k + 1) (by simpa using hk))
        htail j (by simpa using hi)

private theorem sum_fin_eq_mixedRadixAux : ∀ (D : List ℕ) (cur : ℕ) (m : ℕ → ℕ),
    ∑ i : Fin D.length, m i.val * (stridesAux cur D).getD i.val 0 = mixedRadixAux cur D m
  | [], _, _ => by simp [mixedRadixAux]
  | d :: ds, cur, m => by
    change ∑ i : Fin (ds.length + 1), m i.val * (stridesAux cur (d :: ds)).getD i.val 0 = _
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, Fin.val_succ, stridesAux, List.getD_cons_zero, List.getD_cons_succ,
      mixedRadixAux]
    congr 1
    exact sum_fin_eq_mixedRadixAux ds (cur * (d + 1)) (fun k => m (k + 1))

private theorem kron_eq_zero {n : ℕ} (bits : ℕ) (hbits : 1 ≤ bits) (D : List ℕ)
    (hD : D.length = n) (p : MvPolynomial (Fin n) ℤ)
    (hdeg : mvDegBound D p) (hnorm : mvNorm1 p < 2 ^ bits)
    (heval : MvPolynomial.eval
      (fun i : Fin n => ((2 ^ (bits * (stridesAux 1 D).getD i.val 0) : ℕ) : ℤ)) p = 0) :
    p = 0 := by
  classical
  by_contra hp
  have hne : p.support.Nonempty := MvPolynomial.support_nonempty.mpr hp
  let s : Fin n → ℕ := fun i => (stridesAux 1 D).getD i.val 0
  let E : (Fin n →₀ ℕ) → ℕ := fun m => ∑ i : Fin n, m i * s i
  let B : ℕ := 2 ^ bits
  have hB2 : 2 ≤ B := by
    have : 2 ^ 1 ≤ 2 ^ bits := Nat.pow_le_pow_right (by omega) hbits
    omega
  obtain ⟨m₀, hm₀, hmax⟩ := Finset.exists_max_image p.support E hne
  have hE_inj : ∀ m₁ ∈ p.support, ∀ m₂ ∈ p.support, E m₁ = E m₂ → m₁ = m₂ := by
    intro m₁ h1 m₂ h2 heq
    subst hD
    have hmr : mixedRadixAux 1 D (fun k => if h : k < D.length then m₁ ⟨k, h⟩ else 0) =
        mixedRadixAux 1 D (fun k => if h : k < D.length then m₂ ⟨k, h⟩ else 0) := by
      rw [← sum_fin_eq_mixedRadixAux, ← sum_fin_eq_mixedRadixAux]
      simpa [E, s] using heq
    have hall := mixedRadixAux_inj D 1 one_pos _ _
      (fun k hk => by simpa [hk] using hdeg m₁ h1 ⟨k, hk⟩)
      (fun k hk => by simpa [hk] using hdeg m₂ h2 ⟨k, hk⟩) hmr
    ext ⟨k, hk⟩; simpa [hk] using hall k hk
  have hmon_val : ∀ m : Fin n →₀ ℕ,
      (∏ i : Fin n, ((2 ^ (bits * s i) : ℕ) : ℤ) ^ m i) = ((B ^ E m : ℕ) : ℤ) := by
    intro m
    have hprod : ∏ i : Fin n, ((2 ^ (bits * s i) : ℕ) : ℤ) ^ m i =
        ∏ i : Fin n, ((B ^ (m i * s i) : ℕ) : ℤ) := by
      refine Finset.prod_congr rfl fun i _ => ?_
      push_cast [B]; rw [← pow_mul, ← pow_mul]; congr 1; ring
    rw [hprod, ← Nat.cast_prod, Finset.prod_pow_eq_pow_sum]
  have hsum0 : ∑ m ∈ p.support, p.coeff m * ((B ^ E m : ℕ) : ℤ) = 0 := by
    rw [MvPolynomial.eval_eq'] at heval
    rw [← heval]
    refine Finset.sum_congr rfl fun m _ => ?_
    congr 1; exact (hmon_val m).symm
  have hsplit : p.coeff m₀ * ((B ^ E m₀ : ℕ) : ℤ) =
      -(∑ m ∈ p.support.erase m₀, p.coeff m * ((B ^ E m : ℕ) : ℤ)) := by
    have := Finset.add_sum_erase p.support (fun m => p.coeff m * ((B ^ E m : ℕ) : ℤ)) hm₀
    linarith
  have hc0 : 1 ≤ (p.coeff m₀).natAbs :=
    Int.natAbs_pos.mpr (MvPolynomial.mem_support_iff.mp hm₀)
  have hnat_le : ∀ (t : Finset (Fin n →₀ ℕ)) (f : (Fin n →₀ ℕ) → ℤ),
      (∑ x ∈ t, f x).natAbs ≤ ∑ x ∈ t, (f x).natAbs := by
    intro t f; induction t using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add_left ih _)
  have hstep1 : B ^ E m₀ ≤ ∑ m ∈ p.support.erase m₀, (p.coeff m).natAbs * B ^ E m := by
    calc B ^ E m₀
        ≤ (p.coeff m₀).natAbs * B ^ E m₀ := Nat.le_mul_of_pos_left _ hc0
      _ = (p.coeff m₀ * ((B ^ E m₀ : ℕ) : ℤ)).natAbs := by simp [Int.natAbs_mul]
      _ = (∑ m ∈ p.support.erase m₀, p.coeff m * ((B ^ E m : ℕ) : ℤ)).natAbs := by
          rw [hsplit, Int.natAbs_neg]
      _ ≤ ∑ m ∈ p.support.erase m₀, (p.coeff m * ((B ^ E m : ℕ) : ℤ)).natAbs := hnat_le _ _
      _ = ∑ m ∈ p.support.erase m₀, (p.coeff m).natAbs * B ^ E m := by
          refine Finset.sum_congr rfl fun m _ => by simp [Int.natAbs_mul]
  have hstep2 : B * B ^ E m₀ ≤ (∑ m ∈ p.support.erase m₀, (p.coeff m).natAbs) * B ^ E m₀ := by
    calc B * B ^ E m₀
        ≤ B * ∑ m ∈ p.support.erase m₀, (p.coeff m).natAbs * B ^ E m :=
          Nat.mul_le_mul_left B hstep1
      _ = ∑ m ∈ p.support.erase m₀, (p.coeff m).natAbs * (B * B ^ E m) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ => by ring
      _ ≤ ∑ m ∈ p.support.erase m₀, (p.coeff m).natAbs * B ^ E m₀ := by
          refine Finset.sum_le_sum fun m hm => ?_
          have hm_supp : m ∈ p.support := Finset.mem_of_mem_erase hm
          have hne_m : m ≠ m₀ := Finset.ne_of_mem_erase hm
          have hlt : E m < E m₀ := lt_of_le_of_ne (hmax m hm_supp) fun h =>
            hne_m (hE_inj m hm_supp m₀ hm₀ h)
          have hpow : B * B ^ E m ≤ B ^ E m₀ := by
            rw [← pow_succ']; exact Nat.pow_le_pow_right (by omega) hlt
          exact Nat.mul_le_mul_left _ hpow
      _ = (∑ m ∈ p.support.erase m₀, (p.coeff m).natAbs) * B ^ E m₀ := by rw [Finset.sum_mul]
  have hsum_lt : ∑ m ∈ p.support.erase m₀, (p.coeff m).natAbs < B :=
    lt_of_le_of_lt (Finset.sum_le_sum_of_subset (Finset.erase_subset m₀ p.support)) hnorm
  have hpos : 0 < B ^ E m₀ := pow_pos (by omega) _
  exact absurd (lt_of_le_of_lt hstep2 (Nat.mul_lt_mul_of_pos_right hsum_lt hpos)) (lt_irrefl _)

private theorem pcEqB_sound {n : ℕ} (bits : ℕ) (hbits : 1 ≤ bits) (D : List ℕ)
    (hD : D.length = n) {a b : PC} {p q : MvPolynomial (Fin n) ℤ}
    (ha : PCInv (fun i : Fin n => ((2 ^ (bits * (stridesAux 1 D).getD i.val 0) : ℕ) : ℤ)) a p)
    (hb : PCInv (fun i : Fin n => ((2 ^ (bits * (stridesAux 1 D).getD i.val 0) : ℕ) : ℤ)) b q)
    (hchk : pcEqB D (2 ^ bits) a b = true) : p = q := by
  rcases a with ⟨va, da, ma⟩; rcases b with ⟨vb, db, mb⟩
  simp only [pcEqB, Bool.and_eq_true, Nat.blt_eq] at hchk
  rcases hchk with ⟨⟨⟨hda, hdb⟩, hnm⟩, heq⟩
  have hdeg : mvDegBound D (p - q) := fun m hm i => by
    have h1 := mvDegBound_sub ha.2.1 hb.2.1 m hm i
    rw [degMax_getD] at h1
    exact h1.trans (max_le (degLe_sound da D hda i.val) (degLe_sound db D hdb i.val))
  have hnorm : mvNorm1 (p - q) < 2 ^ bits :=
    lt_of_le_of_lt ((mvNorm1_sub p q).trans (Nat.add_le_add ha.2.2 hb.2.2)) hnm
  have hev : MvPolynomial.eval
      (fun i : Fin n => ((2 ^ (bits * (stridesAux 1 D).getD i.val 0) : ℕ) : ℤ)) (p - q) = 0 := by
    rw [map_sub, ← ha.1, ← hb.1, nnEq_sound va vb heq, sub_self]
  exact sub_eq_zero.mp (kron_eq_zero bits hbits D hD (p - q) hdeg hnorm hev)

private theorem checkPCheckAux_sound {n : ℕ} (bits : ℕ) (hbits : 1 ≤ bits) (D : List ℕ)
    (hD : D.length = n) :
    ∀ (prog : PCheck) (envPC : List PC) (envMV : List (MvPolynomial (Fin n) ℤ)),
    List.Forall₂
      (PCInv (fun i : Fin n => ((2 ^ (bits * (stridesAux 1 D).getD i.val 0) : ℕ) : ℤ)))
      envPC envMV →
    checkPCheckAux D (2 ^ bits) envPC prog = true →
    evalPCheckR envMV prog
  | .nil, _, _, _, _ => trivial
  | .letC rhs rest, envPC, envMV, henv, hchk => by
    intro v hv; subst hv
    exact checkPCheckAux_sound bits hbits D hD rest (evalPC envPC rhs :: envPC)
      (evalR envMV rhs :: envMV) (List.Forall₂.cons (evalPC_sound rhs henv) henv) hchk
  | .eqC lhs rhs rest, envPC, envMV, henv, hchk => by
    simp only [checkPCheckAux, Bool.and_eq_true] at hchk
    exact ⟨pcEqB_sound bits hbits D hD (evalPC_sound lhs henv) (evalPC_sound rhs henv) hchk.1,
      checkPCheckAux_sound bits hbits D hD rest envPC envMV henv hchk.2⟩

private theorem initEnv_forall₂ {n : ℕ} (bits : ℕ) (D : List ℕ) (hD : D.length = n) :
    List.Forall₂
      (PCInv (fun i : Fin n => ((2 ^ (bits * (stridesAux 1 D).getD i.val 0) : ℕ) : ℤ)))
      (initEnvPC bits D)
      (List.ofFn (fun i : Fin n => MvPolynomial.X i)) := by
  have hlenS : (stridesAux 1 D).length = n := by
    suffices ∀ cur L, (stridesAux cur L).length = L.length by rw [this, hD]
    intro cur L; induction L generalizing cur with
    | nil => rfl
    | cons _ _ ih => simp [stridesAux, ih]
  rw [List.forall₂_iff_get]
  refine ⟨by simp [initEnvPC, kronWeights, hlenS], fun i hi1 hi2 => ?_⟩
  have hi : i < n := by simpa using hi2
  simp only [initEnvPC, kronWeights, List.get_eq_getElem, List.getElem_mapIdx, List.getElem_map,
    List.getElem_ofFn]
  refine ⟨?_, mvDegBound_X ⟨i, hi⟩, mvNorm1_X ⟨i, hi⟩⟩
  simp only [nnInt, Nat.cast_zero, sub_zero, MvPolynomial.eval_X]
  have hget : (stridesAux 1 D).getD i 0 = (stridesAux 1 D)[i]'(by omega) := by
    have hlt : i < (stridesAux 1 D).length := by omega
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
  rw [hget]

/-- Main soundness theorem: if `checkPCheck bits D prog = true`, then `evalPCheckR` holds
    for every `vals : Fin n → R` in any `CommRing R` (in particular `ℚ`). -/
theorem checkPCheck_sound {n : ℕ} {R : Type*} [CommRing R]
    (bits : ℕ) (D : List ℕ) (hD : D.length = n) (hbits : 1 ≤ bits) (prog : PCheck)
    (hchk : checkPCheck bits D prog = true) (vals : Fin n → R) :
    evalPCheckR (List.ofFn vals) prog := by
  have hmv := checkPCheckAux_sound bits hbits D hD prog (initEnvPC bits D)
    (List.ofFn (fun i : Fin n => MvPolynomial.X i)) (initEnv_forall₂ bits D hD) hchk
  have hmap := evalPCheckR_map (MvPolynomial.aeval (R := ℤ) vals).toRingHom prog _ hmv
  have hlist : (List.ofFn (fun i : Fin n => (MvPolynomial.X i : MvPolynomial (Fin n) ℤ))).map
      (MvPolynomial.aeval (R := ℤ) vals).toRingHom = List.ofFn vals := by
    simp [List.map_ofFn, Function.comp_def]
  rwa [hlist] at hmap

instance : Add PExpr := ⟨.add⟩
instance : Sub PExpr := ⟨.sub⟩
instance : Mul PExpr := ⟨.mul⟩
instance : Neg PExpr := ⟨.neg⟩
instance : Pow PExpr ℕ := ⟨.pow⟩
instance (n : ℕ) : OfNat PExpr n := ⟨.cst (n : ℤ)⟩

@[simp] theorem evalR_var {R : Type*} [CommRing R] (env : List R) (k : ℕ) :
    evalR env (.var k) = env.getD k 0 := rfl
@[simp] theorem evalR_cst {R : Type*} [CommRing R] (env : List R) (c : ℤ) :
    evalR env (.cst c) = (c : R) := rfl
@[simp] theorem evalR_sc {R : Type*} [CommRing R] (env : List R) (c : ℤ) (a : PExpr) :
    evalR env (.sc c a) = (c : R) * evalR env a := rfl
@[simp] theorem evalR_add {R : Type*} [CommRing R] (env : List R) (a b : PExpr) :
    evalR env (a + b) = evalR env a + evalR env b := rfl
@[simp] theorem evalR_sub {R : Type*} [CommRing R] (env : List R) (a b : PExpr) :
    evalR env (a - b) = evalR env a - evalR env b := rfl
@[simp] theorem evalR_mul {R : Type*} [CommRing R] (env : List R) (a b : PExpr) :
    evalR env (a * b) = evalR env a * evalR env b := rfl
@[simp] theorem evalR_neg {R : Type*} [CommRing R] (env : List R) (a : PExpr) :
    evalR env (-a) = -evalR env a := rfl
@[simp] theorem evalR_pow {R : Type*} [CommRing R] (env : List R) (a : PExpr) (k : ℕ) :
    evalR env (a ^ k) = evalR env a ^ k := rfl
@[simp] theorem evalR_ofNat {R : Type*} [CommRing R] (env : List R) (n : ℕ) :
    evalR env (no_index (OfNat.ofNat n) : PExpr) = (n : R) := by
  change ((n : ℤ) : R) = (n : R); simp

def quarticE (k : Fin 4 → PExpr) : PExpr :=
  let k1 := k 0; let k2 := k 1; let k3 := k 2; let k4 := k 3
  16 * k1 ^ 4 + 100 * k1 ^ 3 * k2 + 40 * k1 ^ 3 * k3 - 20 * k1 ^ 3 * k4 +
  20 * k1 ^ 2 * k2 * k3 - 8 * k1 ^ 2 * k2 * k4 + 33 * k1 ^ 2 * k3 ^ 2 -
  20 * k1 * k2 ^ 3 - 16 * k1 * k2 ^ 2 * k3 + 10 * k1 * k2 * k3 * k4 +
  10 * k1 * k3 ^ 3 - 4 * k1 * k3 * k4 ^ 2 + k2 ^ 2 * k4 ^ 2 -
  2 * k2 * k3 ^ 2 * k4 + k3 ^ 4

theorem evalR_quarticE {R : Type*} [CommRing R] (env : List R) (k : Fin 4 → PExpr) :
    evalR env (quarticE k) = rkummerQuarticR45 (fun i => evalR env (k i)) := by
  simp only [quarticE, rkummerQuarticR45, evalR_add, evalR_sub, evalR_mul, evalR_pow, evalR_ofNat]
  push_cast; ring

def symPairE (X Y : Fin 4 → PExpr) (a b c d : Fin 4) : PExpr :=
  (X a * X b) * (Y c * Y d) + (X c * X d) * (Y a * Y b)

def diagPairE (X Y : Fin 4 → PExpr) (a b : Fin 4) : PExpr :=
  (X a * X b) * (Y a * Y b)

def biquadE (i j : Fin 4) (X Y : Fin 4 → PExpr) : PExpr :=
  let S := symPairE X Y; let D := diagPairE X Y
  match i, j with
  | 0, 0 =>
    S 0 0 3 3 - 2 * S 0 1 2 3 + 2 * S 0 2 1 3 - 2 * D 0 3 + S 1 1 2 2 - 2 * D 1 2
  | 0, 1 | 1, 0 =>
    10 * S 0 0 1 1 + 8 * S 0 0 1 2 - 5 * S 0 0 2 3 - 20 * D 0 1 - 8 * S 0 1 0 2 -
    5 * S 0 1 2 2 + S 0 1 3 3 + 5 * S 0 2 0 3 + 5 * S 0 2 1 2 - 2 * S 0 2 2 3 -
    S 0 3 1 3 + 2 * S 0 3 2 2 + S 1 1 2 3 - S 1 2 1 3
  | 0, 2 | 2, 0 =>
    (-16) * D 0 0 - 50 * S 0 0 0 1 - 20 * S 0 0 0 2 + 10 * S 0 0 0 3 - 10 * S 0 0 1 2 -
    4 * S 0 0 2 2 + 4 * S 0 1 0 3 + 10 * S 0 1 1 1 + 4 * S 0 1 1 2 - 25 * D 0 2 +
    4 * S 0 2 1 1 - 5 * S 0 2 1 3 - 5 * S 0 2 2 2 + S 0 2 3 3 + S 0 3 2 3 +
    S 1 2 2 3 - D 1 3 - D 2 2
  | 0, 3 | 3, 0 =>
    250 * D 0 0 + 32 * S 0 0 0 1 + 100 * S 0 0 0 2 - 20 * S 0 0 0 3 - 10 * S 0 0 1 3 +
    10 * S 0 0 2 2 + 100 * D 0 1 + 20 * S 0 1 0 2 - 30 * S 0 1 0 3 - 10 * S 0 1 1 2 -
    4 * S 0 1 1 3 + 20 * D 0 2 - 8 * S 0 2 0 3 - 10 * S 0 2 1 1 - 8 * S 0 2 1 2 +
    5 * S 0 2 2 3 + S 0 3 3 3 + 10 * D 1 1 + 4 * S 1 1 1 2 - 5 * S 1 2 2 2 -
    S 1 3 2 3 + 2 * S 2 2 2 3
  | 1, 1 =>
    32 * D 0 0 + 100 * S 0 0 0 1 + 40 * S 0 0 0 2 - 20 * S 0 0 0 3 - 20 * S 0 0 1 2 -
    8 * S 0 0 1 3 + 17 * S 0 0 2 2 + 40 * S 0 1 0 2 - 20 * S 0 1 1 1 - 16 * S 0 1 1 2 +
    10 * S 0 1 2 3 + 32 * D 0 2 - 10 * S 0 2 1 3 + 10 * S 0 2 2 2 + 10 * S 0 3 1 2 -
    4 * S 0 3 2 3 + S 1 1 3 3 - 2 * S 1 3 2 2 + 2 * D 2 2
  | 1, 2 | 2, 1 =>
    (-50) * S 0 0 1 1 - 20 * S 0 0 1 2 + 10 * S 0 0 1 3 + 10 * S 0 0 2 2 + 8 * S 0 0 2 3 +
    100 * D 0 1 + 20 * S 0 1 0 2 - 10 * S 0 1 0 3 + 10 * S 0 1 1 2 - 4 * S 0 1 1 3 +
    8 * S 0 1 2 2 - 20 * D 0 2 - 8 * S 0 2 0 3 - 10 * S 0 2 1 1 - 8 * S 0 2 1 2 +
    5 * S 0 2 2 3 + 4 * S 0 3 1 1 - 5 * S 0 3 2 2 + S 1 2 3 3 - S 1 3 2 3
  | 1, 3 | 3, 1 =>
    280 * D 0 0 + 330 * S 0 0 0 1 + 64 * S 0 0 0 2 - 100 * S 0 0 0 3 - 20 * S 0 0 1 3 +
    20 * S 0 0 2 2 + 32 * D 0 1 + 200 * S 0 1 0 2 - 20 * S 0 1 0 3 - 50 * S 0 1 1 1 -
    20 * S 0 1 1 2 + 20 * S 0 1 2 2 + 8 * S 0 1 2 3 + 35 * D 0 2 - 20 * S 0 2 0 3 +
    20 * S 0 2 1 2 - 25 * S 0 2 1 3 + 16 * S 0 2 2 2 + 8 * D 0 3 + 10 * S 0 3 1 1 +
    8 * S 0 3 1 2 - 5 * S 0 3 2 3 + 10 * S 1 1 1 2 + 4 * S 1 1 1 3 + 8 * D 1 2 -
    5 * S 1 2 2 3 - 5 * D 1 3 - 5 * S 1 3 2 2 + S 1 3 3 3 + 5 * D 2 2 + 2 * D 2 3
  | 2, 2 =>
    16 * S 0 0 1 1 + 100 * S 0 0 1 2 - 20 * S 0 0 2 3 - 32 * D 0 1 - 100 * S 0 1 0 2 +
    20 * S 0 1 1 3 - 20 * S 0 1 2 2 + 20 * S 0 2 0 3 + 20 * S 0 2 1 2 + 8 * S 0 2 1 3 -
    20 * S 0 3 1 1 - 8 * S 0 3 1 2 + S 2 2 3 3 - 2 * D 2 3
  | 2, 3 | 3, 2 =>
    (-400) * D 0 0 - 280 * S 0 0 0 1 - 330 * S 0 0 0 2 + 32 * S 0 0 0 3 + 50 * S 0 0 1 3 -
    50 * S 0 0 2 2 - 80 * D 0 1 - 32 * S 0 1 0 2 + 100 * S 0 1 0 3 + 16 * S 0 1 1 1 +
    100 * S 0 1 1 2 - 20 * S 0 1 2 3 - 200 * D 0 2 + 20 * S 0 2 0 3 + 50 * S 0 2 1 1 +
    20 * S 0 2 1 2 - 20 * S 0 2 2 2 - 8 * S 0 2 2 3 - 30 * D 0 3 - 10 * S 0 3 1 2 -
    4 * S 0 3 1 3 - 10 * S 1 1 1 3 + 10 * S 1 1 2 2 + 10 * D 1 2 - 4 * S 1 2 1 3 +
    8 * S 1 2 2 2 - 5 * S 2 2 2 3 + S 2 3 3 3
  | 3, 3 =>
    2272 * D 0 0 + 800 * S 0 0 0 1 + 560 * S 0 0 0 2 - 500 * S 0 0 0 3 - 32 * S 0 0 1 3 +
    32 * S 0 0 2 2 + 560 * D 0 1 + 660 * S 0 1 0 2 - 64 * S 0 1 0 3 - 100 * S 0 1 1 3 +
    100 * S 0 1 2 2 + 128 * D 0 2 - 200 * S 0 2 0 3 - 40 * S 0 2 1 3 + 40 * S 0 2 2 2 +
    40 * D 0 3 + 20 * S 0 3 1 3 - 20 * S 0 3 2 2 + 16 * D 1 1 + 100 * S 1 1 1 2 -
    20 * S 1 1 2 3 + 40 * D 1 2 - 20 * S 1 2 1 3 - 20 * S 1 2 2 2 - 16 * S 1 2 2 3 -
    8 * S 1 3 2 2 + 17 * D 2 2 + 10 * D 2 3 + D 3 3

theorem evalR_biquadE {R : Type*} [CommRing R] (env : List R) (i j : Fin 4)
    (X Y : Fin 4 → PExpr) :
    evalR env (biquadE i j X Y) =
      rkummerBiquad45 i j (fun t => evalR env (X t)) (fun t => evalR env (Y t)) := by
  have hS : ∀ a b c d : Fin 4, evalR env (symPairE X Y a b c d) =
      rkummerSymPair45 (fun t => evalR env (X t)) (fun t => evalR env (Y t)) a b c d :=
    fun _ _ _ _ => rfl
  have hD : ∀ a b : Fin 4, evalR env (diagPairE X Y a b) =
      rkummerDiagPair45 (fun t => evalR env (X t)) (fun t => evalR env (Y t)) a b :=
    fun _ _ => rfl
  fin_cases i <;> fin_cases j <;>
    simp only [biquadE, rkummerBiquad45, rkummerB11_45, rkummerB12_45, rkummerB13_45,
      rkummerB14_45, rkummerB22_45, rkummerB23_45, rkummerB24_45, rkummerB33_45, rkummerB34_45,
      rkummerB44_45, evalR_add, evalR_sub, evalR_mul, evalR_neg, evalR_ofNat, hS, hD] <;>
    push_cast <;> ring

end SingmastersConjecture.KronPoly
