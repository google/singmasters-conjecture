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
public import SingmastersConjecture.FourFive.Sieve.Defs

/-!
# Stage 1 Shared Trace, Projection, and Filter Verifier

Generic sound verifiers for FourFive Sieve Stage 1 projections, HNF filters,
and HNF state transitions.
-/

@[expose] public section

namespace SingmastersConjecture

/-- Four nonnegative integer coefficients for a linear form on `Fin 4 → ℤ` or `ℕ⁴`. -/
abbrev Coeff4 := ℕ × ℕ × ℕ × ℕ

/-- Linear form coefficients paired with its modulus. -/
abbrev LinTerm := Coeff4 × ℕ

/-- Upper-triangular (transpose) HNF matrix entries stored column-wise. -/
structure HNFMat where
  h00 : ℕ
  h01 : ℕ
  h02 : ℕ
  h03 : ℕ
  h11 : ℕ
  h12 : ℕ
  h13 : ℕ
  h22 : ℕ
  h23 : ℕ
  h33 : ℕ
  deriving DecidableEq

/-- Linear congruence relation `m = n + qd * H`. -/
def HNFRel (m : Fin 4 → ℤ) (h : HNFMat) (n0 n1 n2 n3 : ℕ) (qd0 qd1 qd2 qd3 : ℤ) : Prop :=
  m 0 = (n0 : ℤ) + qd0 * (h.h00 : ℤ) ∧
  m 1 = (n1 : ℤ) + qd0 * (h.h01 : ℤ) + qd1 * (h.h11 : ℤ) ∧
  m 2 = (n2 : ℤ) + qd0 * (h.h02 : ℤ) + qd1 * (h.h12 : ℤ) + qd2 * (h.h22 : ℤ) ∧
  m 3 = (n3 : ℤ) + qd0 * (h.h03 : ℤ) + qd1 * (h.h13 : ℤ) + qd2 * (h.h23 : ℤ) +
    qd3 * (h.h33 : ℤ)

def linZ (c : Coeff4) (m : Fin 4 → ℤ) : ℤ :=
  (c.1 : ℤ) * m 0 + (c.2.1 : ℤ) * m 1 + (c.2.2.1 : ℤ) * m 2 + (c.2.2.2 : ℤ) * m 3

def linN (c : Coeff4) (n0 n1 n2 n3 : ℕ) : ℕ :=
  c.1 * n0 + c.2.1 * n1 + c.2.2.1 * n2 + c.2.2.2 * n3

def evalHornerZ (m : Fin 4 → ℤ) : List LinTerm → ℤ → ℤ
  | [], acc => acc
  | (c, s) :: rest, acc => evalHornerZ m rest (acc * (s : ℤ) + linZ c m % (s : ℤ))

def evalHornerN (n0 n1 n2 n3 : ℕ) : List LinTerm → ℕ → ℕ
  | [], acc => acc
  | (c, s) :: rest, acc =>
      evalHornerN n0 n1 n2 n3 rest (acc * s + linN c n0 n1 n2 n3 % s)

def ModPred (m : Fin 4 → ℤ) (terms : List LinTerm) (mask : ℕ) : Prop :=
  Nat.testBit mask (evalHornerZ m terms 0).toNat = true

theorem div_lt_mod_eq (z : ℤ) (s : ℕ) (hs : 0 < s) :
    (z % (s : ℤ)).toNat < s ∧ ((z % (s : ℤ)).toNat : ℤ) = z % (s : ℤ) ∧
    z = (s : ℤ) * (z / (s : ℤ)) + ((z % (s : ℤ)).toNat : ℤ) := by
  have hnn := Int.emod_nonneg z (by omega : (s : ℤ) ≠ 0)
  have hlt := Int.emod_lt_of_pos z (by omega : (0 : ℤ) < s)
  have hca := Int.toNat_of_nonneg hnn
  exact ⟨by omega, hca, by linarith only [Int.mul_ediv_add_emod z (s : ℤ), hca]⟩

theorem modPred_one (mask : ℕ) (m : Fin 4 → ℤ) (c0 : Coeff4) (s0 : ℕ) (e0 : ℤ)
    (h0 : e0 = linZ c0 m)
    (hp : Nat.testBit mask (e0 % (s0 : ℤ)).toNat = true) :
    ModPred m [(c0, s0)] mask := by
  unfold ModPred
  rw [evalHornerZ, evalHornerZ, Int.zero_mul, Int.zero_add, ← h0]
  exact hp

theorem modPred_two (mask : ℕ) (m : Fin 4 → ℤ) (c0 c1 : Coeff4) (s0 s1 : ℕ) (e0 e1 : ℤ)
    (h0 : e0 = linZ c0 m) (h1 : e1 = linZ c1 m)
    (hp : Nat.testBit mask (((e0 % (s0 : ℤ)) * (s1 : ℤ) + e1 % (s1 : ℤ))).toNat = true) :
    ModPred m [(c0, s0), (c1, s1)] mask := by
  unfold ModPred
  rw [evalHornerZ, evalHornerZ, evalHornerZ, Int.zero_mul, Int.zero_add, ← h0, ← h1]
  exact hp

theorem modPred_three (mask : ℕ) (m : Fin 4 → ℤ) (c0 c1 c2 : Coeff4)
    (s0 s1 s2 : ℕ) (e0 e1 e2 : ℤ)
    (h0 : e0 = linZ c0 m) (h1 : e1 = linZ c1 m) (h2 : e2 = linZ c2 m)
    (hp : Nat.testBit mask
      ((((e0 % (s0 : ℤ)) * (s1 : ℤ) + e1 % (s1 : ℤ)) * (s2 : ℤ) +
        e2 % (s2 : ℤ))).toNat = true) :
    ModPred m [(c0, s0), (c1, s1), (c2, s2)] mask := by
  unfold ModPred
  rw [evalHornerZ, evalHornerZ, evalHornerZ, evalHornerZ, Int.zero_mul, Int.zero_add,
    ← h0, ← h1, ← h2]
  exact hp

-- ## Projection Verifier

def encodeMsb : List (ℕ × ℕ) → ℕ → ℕ
  | [], acc => acc
  | (a, s) :: rest, acc => encodeMsb rest (acc * s + a)

def decodeLsb : List ℕ → ℕ → List ℕ
  | [], _ => []
  | s :: rest, c => (c % s) :: decodeLsb rest (c / s)

def decodeMsb (mods : List ℕ) (c : ℕ) : List ℕ :=
  (decodeLsb mods.reverse c).reverse

def dotProd : List ℕ → List ℕ → ℕ
  | [], _ => 0
  | _, [] => 0
  | x :: xs, y :: ys => x * y + dotProd xs ys

def evalHornerPairs : List (ℕ × ℕ) → ℕ → ℕ
  | [], acc => acc
  | (v, s) :: rest, acc => evalHornerPairs rest (acc * s + v % s)

def projEval (sRevMods tMods : List ℕ) (weights : List (List ℕ)) (c : ℕ) : ℕ :=
  let aVec := (decodeLsb sRevMods c).reverse
  evalHornerPairs (List.zip (weights.map (fun w => dotProd w aVec)) tMods) 0

def rowDivides (sTerms : List LinTerm) (w : List ℕ) (d : Coeff4) (t : ℕ) : Bool :=
  0 < t && w.length == sTerms.length &&
  ((d.1 : ℤ) - (dotProd w (sTerms.map (fun p => p.1.1)) : ℤ)) % (t : ℤ) == 0 &&
  ((d.2.1 : ℤ) - (dotProd w (sTerms.map (fun p => p.1.2.1)) : ℤ)) % (t : ℤ) == 0 &&
  ((d.2.2.1 : ℤ) - (dotProd w (sTerms.map (fun p => p.1.2.2.1)) : ℤ)) % (t : ℤ) == 0 &&
  ((d.2.2.2 : ℤ) - (dotProd w (sTerms.map (fun p => p.1.2.2.2)) : ℤ)) % (t : ℤ) == 0 &&
  (List.zipWith (fun wi si => (wi * si.2) % t == 0) w sTerms).all id

def projValid (sTerms tTerms : List LinTerm) (weights : List (List ℕ)) : Bool :=
  sTerms.all (fun p => 0 < p.2) &&
  weights.length == tTerms.length &&
  (List.zipWith (fun w t => rowDivides sTerms w t.1 t.2) weights tTerms).all id

def treeAll (f : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, k => f k
  | d + 1, k => treeAll f d (2 * k) && treeAll f d (2 * k + 1)

theorem treeAll_sound (f : ℕ → Bool) (d : ℕ) :
    ∀ k, treeAll f d k = true → ∀ j, k * 2 ^ d ≤ j → j < (k + 1) * 2 ^ d →
      f j = true := by
  induction d with
  | zero =>
    intro k h j h1 h2
    have hj : j = k := by omega
    subst hj; exact h
  | succ d' ih =>
    intro k h j h1 h2; simp only [treeAll, Bool.and_eq_true] at h
    by_cases hmid : j < (2 * k + 1) * 2 ^ d'
    · exact ih (2 * k) h.1 j (by ring_nf at h1 ⊢; omega) hmid
    · exact ih (2 * k + 1) h.2 j (by omega) (by ring_nf at h2 ⊢; omega)

theorem encodeMsb_append (ds : List (ℕ × ℕ)) (p : ℕ × ℕ) (acc : ℕ) :
    encodeMsb (ds ++ [p]) acc = encodeMsb ds acc * p.2 + p.1 := by
  induction ds generalizing acc with
  | nil => rfl
  | cons hd tl ih => exact ih (acc * hd.2 + hd.1)

theorem decode_encode_lt (ds : List (ℕ × ℕ)) :
    (∀ p ∈ ds, p.1 < p.2) →
    encodeMsb ds 0 < (ds.map Prod.snd).prod ∧
    decodeMsb (ds.map Prod.snd) (encodeMsb ds 0) = ds.map Prod.fst := by
  induction ds using List.reverseRecOn with
  | nil => intro _; exact ⟨by decide, rfl⟩
  | append_singleton init p ih =>
    intro hlt
    have hinit : ∀ q ∈ init, q.1 < q.2 := fun q hq => hlt q (List.mem_append_left _ hq)
    have hp : p.1 < p.2 := hlt p (List.mem_append_right _ (List.mem_singleton_self _))
    have hpos : 0 < p.2 := lt_of_le_of_lt (Nat.zero_le _) hp
    rcases ih hinit with ⟨hk_lt, hdec⟩
    rw [encodeMsb_append]
    have hmod : (encodeMsb init 0 * p.2 + p.1) % p.2 = p.1 := by
      rw [Nat.mul_comm _ p.2, Nat.mul_add_mod, Nat.mod_eq_of_lt hp]
    have hdiv : (encodeMsb init 0 * p.2 + p.1) / p.2 = encodeMsb init 0 := by
      rw [Nat.mul_comm _ p.2, Nat.mul_add_div hpos, Nat.div_eq_of_lt hp, Nat.add_zero]
    refine ⟨?_, ?_⟩
    · rw [List.map_append, List.prod_append, List.map_singleton, List.prod_singleton]
      nlinarith
    · unfold decodeMsb at hdec ⊢
      rw [List.map_append, List.map_singleton, List.reverse_append, List.reverse_singleton,
        List.singleton_append, decodeLsb, hmod, hdiv, List.reverse_cons, List.map_append,
        List.map_singleton]
      congr 1

theorem evalHornerZ_eq_encodeMsb (m : Fin 4 → ℤ) (terms : List LinTerm) :
    terms.all (fun p => 0 < p.2) = true →
    ∀ acc : ℕ, evalHornerZ m terms (acc : ℤ) =
      (encodeMsb (terms.map (fun p => ((linZ p.1 m % (p.2 : ℤ)).toNat, p.2))) acc : ℤ) := by
  induction terms with
  | nil => intro _ acc; rfl
  | cons hd tl ih =>
    intro hpos acc; simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hpos
    rcases div_lt_mod_eq (linZ hd.1 m) hd.2 hpos.1 with ⟨_, hm_z, _⟩
    simp only [evalHornerZ, List.map_cons, encodeMsb]
    have hacc : (acc : ℤ) * (hd.2 : ℤ) + linZ hd.1 m % (hd.2 : ℤ) =
        ((acc * hd.2 + (linZ hd.1 m % (hd.2 : ℤ)).toNat : ℕ) : ℤ) := by
      push_cast; rw [hm_z]
    rw [hacc]
    exact ih hpos.2 _

def linSumZ : List LinTerm → List ℕ → (Fin 4 → ℤ) → ℤ
  | [], _, _ => 0
  | _, [], _ => 0
  | (c, _) :: ts, wi :: ws, m => (wi : ℤ) * linZ c m + linSumZ ts ws m

theorem linSumZ_sub_dotProd_mod (m : Fin 4 → ℤ) (t : ℕ) :
    ∀ (sTerms : List LinTerm) (w : List ℕ), sTerms.all (fun p => 0 < p.2) = true →
    (List.zipWith (fun wi si => (wi * si.2) % t == 0) w sTerms).all id = true →
    (linSumZ sTerms w m -
      (dotProd w (sTerms.map (fun p => (linZ p.1 m % (p.2 : ℤ)).toNat)) : ℤ)) %
      (t : ℤ) = 0 := by
  intro sTerms w; induction sTerms generalizing w with
  | nil => intro _ _; cases w <;> simp [linSumZ, dotProd]
  | cons hd tl ih =>
    cases w with
    | nil => intro _ _; simp [linSumZ, dotProd]
    | cons wi ws =>
      intro hpos hdiv
      simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hpos
      simp only [List.zipWith_cons_cons, List.all_cons, id_eq, Bool.and_eq_true,
        beq_iff_eq] at hdiv
      rcases div_lt_mod_eq (linZ hd.1 m) hd.2 hpos.1 with ⟨_, _, hm_eq⟩
      obtain ⟨kq, hkq⟩ := Nat.dvd_of_mod_eq_zero hdiv.1
      have hk' : (wi : ℤ) * (hd.2 : ℤ) = (t : ℤ) * (kq : ℤ) := by exact_mod_cast hkq
      have hmod1 : ((wi : ℤ) * linZ hd.1 m -
          (wi : ℤ) * ((linZ hd.1 m % (hd.2 : ℤ)).toNat : ℤ)) % (t : ℤ) = 0 := by
        rw [show (wi : ℤ) * linZ hd.1 m - (wi : ℤ) * ((linZ hd.1 m % (hd.2 : ℤ)).toNat : ℤ) =
            (t : ℤ) * ((kq : ℤ) * (linZ hd.1 m / hd.2)) by
          linear_combination (wi : ℤ) * hm_eq + (linZ hd.1 m / hd.2) * hk',
          Int.mul_emod_right]
      simp only [linSumZ, List.map_cons, dotProd, Nat.cast_add, Nat.cast_mul]
      rw [show (wi : ℤ) * linZ hd.1 m + linSumZ tl ws m -
          ((wi : ℤ) * ((linZ hd.1 m % (hd.2 : ℤ)).toNat : ℤ) +
            (dotProd ws (tl.map (fun p => (linZ p.1 m % (p.2 : ℤ)).toNat)) : ℤ)) =
          ((wi : ℤ) * linZ hd.1 m - (wi : ℤ) * ((linZ hd.1 m % (hd.2 : ℤ)).toNat : ℤ)) +
          (linSumZ tl ws m -
            (dotProd ws (tl.map (fun p => (linZ p.1 m % (p.2 : ℤ)).toNat)) : ℤ)) by ring,
        Int.add_emod, hmod1, ih ws hpos.2 hdiv.2, Int.zero_add, Int.zero_emod]
theorem linSumZ_expand (m : Fin 4 → ℤ) : ∀ (sTerms : List LinTerm) (w : List ℕ),
    linSumZ sTerms w m = (dotProd w (sTerms.map (fun p => p.1.1)) : ℤ) * m 0 +
      (dotProd w (sTerms.map (fun p => p.1.2.1)) : ℤ) * m 1 +
      (dotProd w (sTerms.map (fun p => p.1.2.2.1)) : ℤ) * m 2 +
      (dotProd w (sTerms.map (fun p => p.1.2.2.2)) : ℤ) * m 3 := by
  intro sTerms w; induction sTerms generalizing w with
  | nil => cases w <;> simp [linSumZ, dotProd]
  | cons hd tl ih =>
    cases w with | nil => simp [linSumZ, dotProd] | cons wi ws =>
    have hih := ih ws
    simp only [linSumZ, linZ, List.map_cons, dotProd, Nat.cast_add, Nat.cast_mul] at hih ⊢
    linear_combination hih
theorem linZ_mod_eq_dotProd (m : Fin 4 → ℤ) (sTerms : List LinTerm) (w : List ℕ)
    (d : Coeff4) (t : ℕ) (hspos : sTerms.all (fun p => 0 < p.2) = true)
    (hrow : rowDivides sTerms w d t = true) :
    linZ d m % (t : ℤ) =
      ((dotProd w (sTerms.map (fun p => (linZ p.1 m % (p.2 : ℤ)).toNat)) % t : ℕ) : ℤ) := by
  simp only [rowDivides, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hrow
  rcases hrow with ⟨⟨⟨⟨⟨⟨_, _⟩, hm0⟩, hm1⟩, hm2⟩, hm3⟩, hzip⟩
  obtain ⟨q0, hq0⟩ := Int.dvd_of_emod_eq_zero hm0
  obtain ⟨q1, hq1⟩ := Int.dvd_of_emod_eq_zero hm1
  obtain ⟨q2, hq2⟩ := Int.dvd_of_emod_eq_zero hm2
  obtain ⟨q3, hq3⟩ := Int.dvd_of_emod_eq_zero hm3
  have hdiffA : (linZ d m - linSumZ sTerms w m) % (t : ℤ) = 0 := by
    rw [show linZ d m - linSumZ sTerms w m =
        (t : ℤ) * (q0 * m 0 + q1 * m 1 + q2 * m 2 + q3 * m 3) by
      unfold linZ; rw [linSumZ_expand]
      linear_combination m 0 * hq0 + m 1 * hq1 + m 2 * hq2 + m 3 * hq3, Int.mul_emod_right]
  have htot : (linZ d m -
      (dotProd w (sTerms.map (fun p => (linZ p.1 m % (p.2 : ℤ)).toNat)) : ℤ)) %
      (t : ℤ) = 0 := by
    rw [show linZ d m -
        (dotProd w (sTerms.map (fun p => (linZ p.1 m % (p.2 : ℤ)).toNat)) : ℤ) =
        (linZ d m - linSumZ sTerms w m) + (linSumZ sTerms w m -
          (dotProd w (sTerms.map (fun p => (linZ p.1 m % (p.2 : ℤ)).toNat)) : ℤ)) by ring,
      Int.add_emod, hdiffA, linSumZ_sub_dotProd_mod m t sTerms w hspos hzip,
      Int.zero_add, Int.zero_emod]
  rw [Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr htot]; norm_cast
theorem evalHornerZ_eq_projPairs (m : Fin 4 → ℤ) (sTerms : List LinTerm)
    (hspos : sTerms.all (fun p => 0 < p.2) = true) :
    ∀ (tTerms : List LinTerm) (weights : List (List ℕ)) (acc : ℕ),
    weights.length = tTerms.length →
    (List.zipWith (fun w t => rowDivides sTerms w t.1 t.2) weights tTerms).all id = true →
    evalHornerZ m tTerms (acc : ℤ) =
      (evalHornerPairs (List.zip (weights.map (fun w => dotProd w
        (sTerms.map (fun p => (linZ p.1 m % (p.2 : ℤ)).toNat))))
        (tTerms.map Prod.snd)) acc : ℤ) := by
  intro tTerms weights; induction tTerms generalizing weights with
  | nil => intro acc hlen _; cases weights <;> simp_all [evalHornerZ, evalHornerPairs]
  | cons td ttl ih =>
    intro acc hlen hdiv; cases weights with | nil => simp at hlen | cons wi ws =>
    simp only [List.length_cons, Nat.succ.injEq] at hlen
    simp only [List.zipWith_cons_cons, List.all_cons, id_eq, Bool.and_eq_true] at hdiv
    have hmod := linZ_mod_eq_dotProd m sTerms wi td.1 td.2 hspos hdiv.1
    simp only [evalHornerZ, List.map_cons, List.zip_cons_cons, evalHornerPairs]
    rw [show (acc : ℤ) * (td.2 : ℤ) + linZ td.1 m % (td.2 : ℤ) = ((acc * td.2 + dotProd wi
        (sTerms.map (fun p => (linZ p.1 m % (p.2 : ℤ)).toNat)) % td.2 : ℕ) : ℤ) by
      rw [hmod]; push_cast; rfl]
    exact ih ws _ hlen hdiv.2
theorem proj_sound (m : Fin 4 → ℤ) (smask : ℕ) (sTerms : List LinTerm)
    (tmask : ℕ) (tTerms : List LinTerm) (weights : List (List ℕ)) (depth : ℕ)
    (hp : ModPred m sTerms smask) (hval : projValid sTerms tTerms weights = true)
    (hbound : (sTerms.map Prod.snd).prod ≤ 2 ^ depth)
    (hok : treeAll (fun c => !(Nat.blt c (sTerms.map Prod.snd).prod) ||
        !(Nat.testBit smask c) || Nat.testBit tmask
          (projEval (sTerms.map Prod.snd).reverse (tTerms.map Prod.snd) weights c))
      depth 0 = true) :
    ModPred m tTerms tmask := by
  simp only [projValid, Bool.and_eq_true, beq_iff_eq] at hval
  rcases hval with ⟨⟨hspos, hlen⟩, hrows⟩
  let ds := sTerms.map (fun p => ((linZ p.1 m % (p.2 : ℤ)).toNat, p.2))
  have hds_lt : ∀ p ∈ ds, p.1 < p.2 := by
    rintro p hp_m; simp only [ds, List.mem_map] at hp_m; rcases hp_m with ⟨⟨c, s⟩, hm_s, rfl⟩
    exact (div_lt_mod_eq (linZ c m) s (decide_eq_true_eq.mp
      (List.all_eq_true.mp hspos (c, s) hm_s))).1
  rcases decode_encode_lt ds hds_lt with ⟨hc_lt, hdec⟩
  have hds_snd : ds.map Prod.snd = sTerms.map Prod.snd := by simp [ds, Function.comp_def]
  have hds_fst : ds.map Prod.fst =
      sTerms.map (fun p => (linZ p.1 m % (p.2 : ℤ)).toNat) := by
    simp [ds, Function.comp_def]
  rw [hds_snd] at hc_lt hdec; rw [hds_fst] at hdec
  set c : ℕ := encodeMsb ds 0
  have hc_z : (evalHornerZ m sTerms 0).toNat = c := by
    have hz := evalHornerZ_eq_encodeMsb m sTerms hspos 0
    change (evalHornerZ m sTerms (0 : ℕ)).toNat = c
    change evalHornerZ m sTerms (0 : ℕ) = (c : ℤ) at hz; rw [hz, Int.toNat_natCast]
  have hchk := treeAll_sound _ depth 0 hok c (by omega)
    (by rw [Nat.zero_add, Nat.one_mul]; exact lt_of_lt_of_le hc_lt hbound)
  simp only [Nat.blt_eq.mpr hc_lt, Bool.not_true, Bool.false_or, Bool.or_eq_true,
    Bool.not_eq_true'] at hchk
  unfold ModPred at hp ⊢; rw [hc_z] at hp
  rcases hchk with hf | ht
  · rw [hp] at hf; cases hf
  · have hz := evalHornerZ_eq_projPairs m sTerms hspos tTerms weights 0 hlen hrows
    have hzm : (evalHornerZ m tTerms 0).toNat = evalHornerPairs ((weights.map (fun w =>
        dotProd w (sTerms.map (fun p => (linZ p.1 m % (p.2 : ℤ)).toNat)))).zip
        (tTerms.map Prod.snd)) 0 := by
      change (evalHornerZ m tTerms (0 : ℕ)).toNat = _
      change evalHornerZ m tTerms (0 : ℕ) = _ at hz; rw [hz, Int.toNat_natCast]
    unfold decodeMsb at hdec; dsimp only [projEval] at ht; rw [hdec, ← hzm] at ht; exact ht

-- ## Filter Lifting Verifier

def termsDivHNF (terms : List LinTerm) (h : HNFMat) : Bool :=
  terms.all (fun ((c0, c1, c2, c3), s) =>
    0 < s &&
    (c0 * h.h00 + c1 * h.h01 + c2 * h.h02 + c3 * h.h03) % s == 0 &&
    (c1 * h.h11 + c2 * h.h12 + c3 * h.h13) % s == 0 &&
    (c2 * h.h22 + c3 * h.h23) % s == 0 &&
    (c3 * h.h33) % s == 0)

theorem linZ_mod_eq_linN_mod (m : Fin 4 → ℤ) (h : HNFMat) (n0 n1 n2 n3 : ℕ)
    (qd0 qd1 qd2 qd3 : ℤ) (hm : HNFRel m h n0 n1 n2 n3 qd0 qd1 qd2 qd3)
    (c : Coeff4) (s : ℕ)
    (h0 : (c.1 * h.h00 + c.2.1 * h.h01 + c.2.2.1 * h.h02 + c.2.2.2 * h.h03) % s = 0)
    (h1 : (c.2.1 * h.h11 + c.2.2.1 * h.h12 + c.2.2.2 * h.h13) % s = 0)
    (h2 : (c.2.2.1 * h.h22 + c.2.2.2 * h.h23) % s = 0) (h3 : (c.2.2.2 * h.h33) % s = 0) :
    linZ c m % (s : ℤ) = ((linN c n0 n1 n2 n3 % s : ℕ) : ℤ) := by
  rcases hm with ⟨hm0, hm1, hm2, hm3⟩
  obtain ⟨k0, hk0⟩ := Nat.dvd_of_mod_eq_zero h0
  obtain ⟨k1, hk1⟩ := Nat.dvd_of_mod_eq_zero h1
  obtain ⟨k2, hk2⟩ := Nat.dvd_of_mod_eq_zero h2
  obtain ⟨k3, hk3⟩ := Nat.dvd_of_mod_eq_zero h3
  have hkz0 : (c.1 : ℤ) * (h.h00 : ℤ) + (c.2.1 : ℤ) * (h.h01 : ℤ) +
      (c.2.2.1 : ℤ) * (h.h02 : ℤ) + (c.2.2.2 : ℤ) * (h.h03 : ℤ) =
      (s : ℤ) * (k0 : ℤ) := by exact_mod_cast hk0
  have hkz1 : (c.2.1 : ℤ) * (h.h11 : ℤ) + (c.2.2.1 : ℤ) * (h.h12 : ℤ) +
      (c.2.2.2 : ℤ) * (h.h13 : ℤ) = (s : ℤ) * (k1 : ℤ) := by exact_mod_cast hk1
  have hkz2 : (c.2.2.1 : ℤ) * (h.h22 : ℤ) + (c.2.2.2 : ℤ) * (h.h23 : ℤ) =
      (s : ℤ) * (k2 : ℤ) := by exact_mod_cast hk2
  have hkz3 : (c.2.2.2 : ℤ) * (h.h33 : ℤ) = (s : ℤ) * (k3 : ℤ) := by exact_mod_cast hk3
  rw [show linZ c m = (linN c n0 n1 n2 n3 : ℤ) +
      (s : ℤ) * (qd0 * k0 + qd1 * k1 + qd2 * k2 + qd3 * k3) by
    unfold linZ linN; push_cast; rw [hm0, hm1, hm2, hm3]
    linear_combination qd0 * hkz0 + qd1 * hkz1 + qd2 * hkz2 + qd3 * hkz3,
    Int.add_mul_emod_self_left]; norm_cast
theorem evalHornerZ_eq_evalHornerN (m : Fin 4 → ℤ) (h : HNFMat) (n0 n1 n2 n3 : ℕ)
    (qd0 qd1 qd2 qd3 : ℤ) (hm : HNFRel m h n0 n1 n2 n3 qd0 qd1 qd2 qd3) :
    ∀ (terms : List LinTerm) (acc : ℕ), termsDivHNF terms h = true →
    evalHornerZ m terms (acc : ℤ) = (evalHornerN n0 n1 n2 n3 terms acc : ℤ) := by
  intro terms; induction terms with
  | nil => intro acc _; rfl
  | cons hd tl ih =>
    intro acc hdiv; rcases hd with ⟨c, s⟩
    simp only [termsDivHNF, List.all_cons, Bool.and_eq_true, decide_eq_true_eq,
      beq_iff_eq] at hdiv
    rcases hdiv with ⟨⟨⟨⟨⟨_, h0⟩, h1⟩, h2⟩, h3⟩, htl⟩
    have hmod := linZ_mod_eq_linN_mod m h n0 n1 n2 n3 qd0 qd1 qd2 qd3 hm c s h0 h1 h2 h3
    simp only [evalHornerZ, evalHornerN]
    rw [show (acc : ℤ) * (s : ℤ) + linZ c m % (s : ℤ) =
      ((acc * s + linN c n0 n1 n2 n3 % s : ℕ) : ℤ) by rw [hmod]; push_cast; rfl]
    exact ih _ htl
theorem flift {m : Fin 4 → ℤ} {h : HNFMat} {n0 n1 n2 n3 : ℕ} {qd0 qd1 qd2 qd3 : ℤ}
    (hm : HNFRel m h n0 n1 n2 n3 qd0 qd1 qd2 qd3) {mask : ℕ} {terms : List LinTerm}
    (hp : ModPred m terms mask) (hdiv : termsDivHNF terms h = true) :
    Nat.testBit mask (evalHornerN n0 n1 n2 n3 terms 0) = true := by
  have hz := evalHornerZ_eq_evalHornerN m h n0 n1 n2 n3 qd0 qd1 qd2 qd3 hm terms 0 hdiv
  unfold ModPred at hp
  change Nat.testBit mask (evalHornerZ m terms (0 : ℕ)).toNat = true at hp
  rw [hz, Int.toNat_natCast] at hp; exact hp

-- ## Stage 1 Trace Definitions, Filters, and Soundness

def filt_0 (n0 n1 n2 n3 : ℕ) : Bool :=
  Nat.testBit 0x5368f6 ((((1 * n0 + 1 * n1) % 2) * 2 + ((1 * n0 + 1 * n2) % 2)) * 6 + ((2 * n0 + 5
    * n1 + 1 * n3) % 6))
def filt_1 (n0 n1 n2 n3 : ℕ) : Bool :=
  Nat.testBit 0x8a20848900c1824502 ((((1 * n0 + 1 * n1) % 2) * 2 + ((1 * n0 + 1 * n2) % 2)) * 18 +
    ((17 * n0 + 14 * n1 + 12 * n2 + 1 * n3) % 18))
def filt_2 (n0 n1 n2 n3 : ℕ) : Bool := Nat.testBit 0x6 (((1 * n0 + 1 * n1 + 2 * n2 + 1 * n3) % 3))
def filt_3 (n0 n1 n2 n3 : ℕ) : Bool :=
  Nat.testBit 0x132 (((1 * n0 + 4 * n1 + 8 * n2 + 1 * n3) % 9))
def filt_4 (n0 n1 n2 n3 : ℕ) : Bool :=
  Nat.testBit 0x790fb6d5f (((1 * n0 + 1 * n2) % 2) * 18 + ((2 * n0 + 14 * n1 + 15 * n2 + 1 * n3) %
    18)) &&
  Nat.testBit 0x3e (((3 * n0 + 2 * n1 + 4 * n2 + 4 * n3) % 6))
def filt_5 (n0 n1 n2 n3 : ℕ) : Bool :=
  Nat.testBit 0x12f34 (((9 * n0 + 2 * n1 + 10 * n2 + 10 * n3) % 18))
def filt_6 (n0 n1 n2 n3 : ℕ) : Bool :=
  Nat.testBit 0x37 (((2 * n0 + 1 * n1 + 1 * n2 + 4 * n3) % 6))
def filt_7 (n0 n1 n2 n3 : ℕ) : Bool :=
  Nat.testBit 0x1800000300430018400100001001060a2d00 ((((1 * n1 + 1 * n2) % 2) * 2 + ((1 * n1 + 1
    * n3) % 2)) * 36 + ((17 * n0 + 5 * n1 + 12 * n2 + 28 * n3) % 36)) &&
  Nat.testBit 0xf5e (((9 * n0 + 3 * n1 + 8 * n2 + 10 * n3) % 12))
def filt_8 (n0 n1 n2 n3 : ℕ) : Bool :=
  Nat.testBit 0x70882994285f9c529 (((1 * n0 + 1 * n3) % 2) * 36 + ((29 * n0 + 14 * n1 + 15 * n2 +
    28 * n3) % 36)) &&
  Nat.testBit 0x9f2 (((8 * n0 + 7 * n1 + 1 * n2 + 4 * n3) % 12))
def filt_9 (n0 n1 n2 n3 : ℕ) : Bool :=
  Nat.testBit 0x80801c114404c18710b82008c810c0107 (((3 * n0 + 2 * n1 + 1 * n2) % 4) * 36 + ((2 *
    n0 + 14 * n1 + 33 * n2 + 1 * n3) % 36))
def filt_10 (n0 n1 n2 n3 : ℕ) : Bool :=
  Nat.testBit 0xceffff (((7 * n0 + 23 * n1 + 15 * n2 + 1 * n3) % 24))
def filt_11 (n0 n1 n2 n3 : ℕ) : Bool :=
  Nat.testBit 0x7fcb1afbffbf ((((1 * n1) % 2) * 2 + ((1 * n0 + 1 * n3) % 2)) * 12 + ((5 * n0 + 1 *
    n1 + 11 * n2 + 10 * n3) % 12)) &&
  Nat.testBit 0xdffe (((1 * n0 + 1 * n2) % 4) * 4 + ((2 * n0 + 1 * n1 + 2 * n3) % 4)) &&
  Nat.testBit 0xfbfff3 (((1 * n1) % 2) * 12 + ((4 * n0 + 9 * n1 + 7 * n2 + 1 * n3) % 12)) &&
  Nat.testBit 0xeffb7f (((1 * n1 + 1 * n2) % 2) * 12 + ((6 * n0 + 7 * n1 + 11 * n2 + 1 * n3) %
    12))
def filt_12 (n0 n1 n2 n3 : ℕ) : Bool :=
  Nat.testBit 0x84cc167483b82080a872e8a3e9cb855b9a3a ((((1 * n1) % 2) * 2 + ((1 * n0 + 1 * n3) %
    2)) * 36 + ((11 * n0 + 7 * n1 + 5 * n2 + 34 * n3) % 36)) &&
  Nat.testBit 0xe79fffbc7fdfdff76f (((1 * n1) % 2) * 36 + ((18 * n0 + 35 * n1 + 35 * n2 + 18 * n3)
    % 36)) &&
  Nat.testBit 0xeffffdfff7fefffb5efbbfff53ffdfffef6e6fffffeeffffdd77ff (((1 * n2) % 6) * 36 + ((32
    * n0 + 7 * n1 + 1 * n2 + 33 * n3) % 36)) &&
  Nat.testBit 0x1fb (((4 * n0 + 4 * n1 + 4 * n2 + 1 * n3) % 9)) &&
  Nat.testBit 0xffebbfffefefdbfbfedfbffbfff (((1 * n1 + 1 * n2) % 3) * 36 + ((35 * n0 + 4 * n1 +
    34 * n2 + 18 * n3) % 36)) &&
  Nat.testBit 0xfbfbffffffffffff77 (((1 * n1 + 1 * n2) % 2) * 36 + ((19 * n0 + 7 * n1 + 33 * n2 +
    1 * n3) % 36))
set_option linter.style.longLine false in
def filt_13 (n0 n1 n2 n3 : ℕ) : Bool :=
  Nat.testBit
    0x80001040000000000041000020000000000000000000002000010000000000100000800000000000000000000010020000002002800000080100000000000100000000000000400000000100004000000000000000
   ((((1 * n1 + 1 * n2) % 2) * 2 + ((1 * n0 + 1 * n1 + 1 * n2 + 1 * n3) % 2)) * 180 + ((125 * n0 +
      41 * n1 + 120 * n2 + 136 * n3) % 180))
set_option linter.style.longLine false in
def filt_14 (n0 n1 n2 n3 : ℕ) : Bool :=
  Nat.testBit
    0x20200000800080000000020c000000202000200200e0800100030010022000048400012000c000010018001000420080c10200002a8000c001600002800008100020484205100a001800080020000a8000000400030800011008
   ((((1 * n1) % 2) * 2 + ((1 * n0 + 1 * n1 + 1 * n3) % 2)) * 180 + ((119 * n0 + 169 * n1 + 41 *
      n2 + 178 * n3) % 180))
set_option linter.style.longLine false in
def filt_15 (n0 n1 n2 n3 : ℕ) : Bool :=
  Nat.testBit
    0x9d009a68501802cd94050407811d6862090062241b25fc9040141aa460331602d055682d6d8040280510c526b
   (((1 * n2) % 2) * 180 + ((90 * n0 + 175 * n1 + 175 * n2 + 18 * n3) % 180)) &&
  Nat.testBit
    0xf7bfff7ffffff3ffffbf7defffbffffbfffbffffffe7fffffffefffffefffffffffffffffffffffeffeffffffe
   (((1 * n0) % 2) * 180 + ((105 * n0 + 94 * n1 + 110 * n2 + 1 * n3) % 180)) &&
  Nat.testBit 0x3fffffff (((24 * n0 + 4 * n1 + 26 * n2 + 1 * n3) % 30))
set_option linter.style.longLine false in
def filt_16 (n0 n1 n2 n3 : ℕ) : Bool :=
  Nat.testBit
    0x1001600200005008000a20003080004400000000a0402000008000001000001000000001000000004026000200000000200020000404041000800000000000080000804100000010000004014008000000006010008040a00000000000002180000000024004000000c001100001099040042400001108000081200000002000080200100804000020000400000000000000008600024000002044080020000004000000000150000000100000004080020840000010404000000000002804001004000081000400011000001000000000009020000240800026840041125
   (((1 * n1) % 2) * 900 + ((450 * n0 + 775 * n1 + 865 * n2 + 18 * n3) % 900))
set_option linter.style.longLine false in
def filt_17 (n0 n1 n2 n3 : ℕ) : Bool :=
  Nat.testBit 0x740a4080241855c (((57 * n0 + 15 * n1 + 56 * n2 + 58 * n3) % 60)) &&
  Nat.testBit
    0x59ffe53fbb9e5e32ede0a6edf577fbee15d4ffb33cbe269aadeeef6ef35f9366adf7f6eef6e4fcfb0eeab7eaed8e86d9bfe7e0563b6c75def9b9faff9fffb2fbd97ce7f7ee3efb7df4b9b3ffe0e87dcaeaaffaf3ecc65defbfd5
   (((3 * n0 + 1 * n2 + 2 * n3) % 4) * 180 + ((54 * n0 + 28 * n1 + 179 * n2) % 180)) &&
  Nat.testBit 0x3ef6b7dfdbfadbcf6d7bf3f (((75 * n0 + 64 * n1 + 82 * n2 + 18 * n3) % 90)) &&
  Nat.testBit 0xfff7fdfbf7bdfff (((57 * n0 + 2 * n1 + 25 * n2 + 10 * n3) % 60)) &&
  Nat.testBit 0x1f7dffeff7ff (((1 * n0 + 2 * n1) % 3) * 15 + ((11 * n0 + 11 * n1 + 2 * n2 + 1 *
    n3) % 15)) &&
  Nat.testBit 0xf7ffdfffdfffffbffffbb77f9effbefffeffdfdffffff (((84 * n0 + 61 * n1 + 13 * n2 + 1 *
    n3) % 180)) &&
  Nat.testBit 0xfeffbff3fefbefffffff (((1 * n0 + 2 * n2 + 3 * n3) % 4) * 20 + ((19 * n1 + 2 * n2 +
    15 * n3) % 20)) &&
  Nat.testBit 0xfd7fffffbfffbfffff7feffefffeefffffff7fbffff7b (((129 * n0 + 166 * n1 + 87 * n2 +
    120 * n3) % 180)) &&
  Nat.testBit 0xffffffddffffffbfffffff3fffffff (((1 * n1 + 1 * n2) % 2) * 60 + ((44 * n0 + 23 * n1
    + 50 * n2 + 1 * n3) % 60)) &&
  Nat.testBit 0xeffffffffffffff (((48 * n0 + 23 * n1 + 13 * n2 + 1 * n3) % 60))
def filt_18 (n0 n1 n2 n3 : ℕ) : Bool :=
  Nat.testBit 0x400121800401285110604a800ec (((1 * n0 + 1 * n2) % 4) * 28 + ((20 * n0 + 5 * n1 + 6
    * n2 + 26 * n3) % 28))
set_option linter.style.longLine false in
def filt_19 (n0 n1 n2 n3 : ℕ) : Bool :=
  Nat.testBit
    0xe464012baa34ae0a8d5a014283040383914f54800813a39156f9f101701502e4c0ba0994286f7d17427350d642003aa008120ca4bc720a6a0874602c45b361380fd0b6a296a02610b2138985b606f5e817843a9901a00014a9020c72be831881bc070055c20a8f98c7a246090204a293194761594919033010942247a044008501c212dbfc5138b8362b241c583891203c2254096068aee18e53922644a
   (((129 * n0 + 1246 * n1 + 627 * n2 + 660 * n3) % 1260)) &&
  Nat.testBit
    0xf0423ac019c088108386e413700f6a194ce1d870806a0934bb295b83a7d2ca81298851265302c26bc105e8742925203381cb8f111c001ccc05c25d2328ef09f202ab2555085dd4132952400b42159079181a9844523a04785f1454102001a27ea298d709232e77191f
   (((1 * n1 + 1 * n2) % 2) * 420 + ((164 * n0 + 23 * n1 + 230 * n2 + 1 * n3) % 420))
set_option linter.style.longLine false in
def filt_20 (n0 n1 n2 n3 : ℕ) : Bool :=
  Nat.testBit
    0xb4c51188928621401c784441a0420ec200600702a0026111d49201462884c48001012808250d200140729840843282842c800651870601c78810220ca40ad4310320032412100c140821028a1400b0000508945100010700000c3a081811b4820c0d4ac3c220d08880314004050478008220c0220011004610a0308b12002060a3ccb6012550004884680400c2806e494830cc0386004480066a33146566a90013c1131420900312d811c408c1100404510f60084021811110a005070e
   (((1 * n2) % 6) * 252 + ((164 * n0 + 55 * n1 + 25 * n2 + 249 * n3) % 252)) &&
  Nat.testBit 0x7b9e22fedfe57fd6d3aedfedf3bb06b7ff4dbe25390997fb7a8fd2dbbcfd717cbd6a7aa7ff363b7
    (((4 * n0 + 175 * n1 + 187 * n2 + 1 * n3) % 315)) &&
  Nat.testBit 0x7ade3f5c64efcf (((1 * n0 + 1 * n3) % 2) * 28 + ((7 * n1 + 1 * n2 + 26 * n3) % 28))
    &&
  Nat.testBit 0xff75ff7 (((2 * n0 + 18 * n1 + 14 * n2 + 1 * n3) % 28)) &&
  Nat.testBit 0x1fffff (((5 * n1 + 18 * n3) % 21))
set_option linter.style.longLine false in
def filt_21 (n0 n1 n2 n3 : ℕ) : Bool :=
  Nat.testBit 0x1cb10260050b0180180424a0208080cd882418211a1080481522542551300124030a9000222200a
    (((1 * n0 + 2 * n1) % 3) * 105 + ((11 * n0 + 101 * n1 + 17 * n2 + 1 * n3) % 105)) &&
  Nat.testBit
    0x2c1002b0494104d121989a3200a082e0f4a00193a210d060100050be05609091c208021a00699046a10185b64074b191600eb4745238410a8003482222113
   (((1 * n1 + 1 * n2) % 2) * 252 + ((199 * n0 + 223 * n1 + 141 * n2 + 1 * n3) % 252)) &&
  Nat.testBit
    0x94508817254bc568740e80110403d99654246e5088006aa54952bccbcc880121007180040897a0b449018004f002a4ce080524a490b8b016f481f9ce9d09a8e51520d013464015220e406886d1000080536822caaaca9806649108c0151e68728f3e95e9013de190810c809447aa800048c042a052674295031c0002c05e1402267b068e4208b701ae899ae4154d2164441841ee09c2b4463c961b21c76b08608a244b6a5a9e00890936e24e4b41821b20241d66cda827e1bdcf663aa8402589c68b93a987a1ea3594048f38228ca12e4a144c00544343d5420c0614adc6df783a152d140034418b748112410000f120da3220c60d14110ae16f2cf44504043e157149554016c80c46982aa29290244424aa77b04214128c697c802a8b80ef6780f5022524878c1813a022480b4aa8286b20ce360cd2482d03d71e
   (((1 * n0) % 2) * 1260 + ((1095 * n0 + 454 * n1 + 110 * n2 + 1 * n3) % 1260)) &&
  Nat.testBit 0x317e8f0047994e883ae0ed2568e174a89063d572e5b6c40c43fc6a07295069 (((147 * n0 + 44 *
    n1 + 226 * n2 + 14 * n3) % 252)) &&
  Nat.testBit 0x35418d5e51e (((1 * n0 + 2 * n1 + 28 * n2 + 15 * n3) % 42)) &&
  Nat.testBit
    0x38b77f2d7271d35fec4d7fcb2eaf57ff01f4dc7faf6f4db5a160f2ca6eee39a989aa5ea7169dadabbffbf4768fded2da492baa21b5cf52b6d338fe771edde06bb49c286ad5d113ef3186a5a67f67ee
   (((265 * n0 + 134 * n1 + 267 * n2 + 1 * n3) % 630)) &&
  Nat.testBit 0xf72af7acfffeefc7bf733 (((1 * n2) % 2) * 42 + ((22 * n0 + 4 * n1 + 34 * n2 + 1 *
    n3) % 42)) &&
  Nat.testBit 0xfffffffffefffffff7ffffffffffeefffffffffffdf7dffff7ffffffdfffeff (((95 * n0 + 105 *
    n1 + 35 * n2 + 250 * n3) % 252)) &&
  Nat.testBit 0x1fdfffbeffffffff7ffffffffff (((88 * n0 + 91 * n1 + 72 * n2 + 1 * n3) % 105)) &&
  Nat.testBit 0x3ffffeffffffffffffffffffffffffff (((41 * n0 + 23 * n1 + 17 * n2 + 119 * n3) %
    126)) &&
  Nat.testBit 0x3ffffffffff (((5 * n0 + 30 * n1 + 38 * n2 + 1 * n3) % 42)) &&
  Nat.testBit 0x3ffffffffff (((40 * n0 + 3 * n1 + 36 * n2 + 7 * n3) % 42))
set_option linter.style.longLine false in
def filt_22 (n0 n1 n2 n3 : ℕ) : Bool :=
  Nat.testBit
    0x20000040020000000004000400000080001210000480010000000040004000000000800400800000000010000000808000800803020000000000000000000000820000000000000000000800808000020002000000000040008000020000088000c001000000800000100000480020080c10000002200000000600002000008000020004201000000080008000000028000000400010800011000005100a00100000002000080000000000020000001008
   ((((1 * n1) % 2) * 2 + ((1 * n0 + 1 * n3) % 2)) * 360 + ((299 * n0 + 79 * n1 + 41 * n2 + 358 *
      n3) % 360)) &&
  Nat.testBit 0xe735ed67e759b7 (((2 * n0 + 18 * n1 + 14 * n2 + 1 * n3) % 56)) &&
  Nat.testBit 0xfffffffffefffffff7ffffffffffeefffffffffffdf7dffff7ffffffdfffeff (((95 * n0 + 105 *
    n1 + 35 * n2 + 250 * n3) % 252))
set_option linter.style.longLine false in
def filt_23 (n0 n1 n2 n3 : ℕ) : Bool :=
  Nat.testBit
    0x2014d200900ab0a2018904423005470a1883c78130404a78202043202510a88000020010800400c02500870000b0068400889ac023808200c00b2004a1014108090104100a82400c110b01820010925042200c852710a190100040000340594081384020010280014a722f1000048400420000024c00d124060013c00292080000121000404019c006e0021404218050024044110004082101a21a440000000480822a882040011204000054090142108246a00070044000000200142200010300028149950a540c0000000150100019e818290002d406882623804534058100200710030a100842404c861c80140005811090500402a0004100d26101010a1020000aa15240a830022200004018400102056825000000000000803302014808242e2804a52018738602682144481000d180050881801200140000a08600200424a0a060008091420000a41000b200019248da801c08c0c021a08402580c402038906a08a11140081282288002248140400540003d44204000408841e30381509000024010b240010010000d020c822000205140108004228f445040022144149510012480c06982a001200044024825410000000880960000a8100ef6180c4022000060400102022480b4a28002820ca3404d2402c0010001002088240962509a00890022c24e43008210002404424808266131cb6420a0000089028992208101e82480040e18000ca12c020048001043400100080614a542c9480210241400144080508102400000a1001a1020c408141102e12d0c600400041c0570401440048000429002a282902004202a33b04214120c603c80220b808406007102252483881803a000080000802843000c020840080103c71e
   (((1 * n0) % 2) * 2520 + ((1725 * n0 + 1714 * n1 + 1370 * n2 + 1 * n3) % 2520)) &&
  Nat.testBit 0x87aec7968a5f (((1 * n1 + 1 * n2) % 2) * 24 + ((18 * n0 + 7 * n1 + 23 * n2 + 1 *
    n3) % 24)) &&
  Nat.testBit 0xbdeab7b9affebaece6dcfcbfbf67ecd9f36ed992fbcf7d73f69bbb (((1 * n1 + 1 * n2) % 3) *
    72 + ((71 * n0 + 40 * n1 + 70 * n2 + 54 * n3) % 72)) &&
  Nat.testBit 0xfffffffffff7fffefff7 (((1 * n1 + 1 * n2) % 2) * 40 + ((26 * n0 + 33 * n1 + 33 * n2
    + 1 * n3) % 40))
set_option linter.style.longLine false in
def filt_24 (n0 n1 n2 n3 : ℕ) : Bool :=
  Nat.testBit
    0x6a0a8f420800a0204091040b00a3000601d00490004a030e38405c000080067022042060b104040388805200741c000a824526404440c95092a04060104094c02090c0413a000a00480cc0420240460108e300240000400e10800d8005a061138420020100008088a5c000048058058222042094200232450005cc4130902000002100038101a8040500204784e14101020012216a210160923243609110001c8401420d0108ad08b0028b0105080954012150400b42059049080018041238040051104410000082680088c300000e61110e
   (((1 * n1 + 1 * n2) % 2) * 840 + ((164 * n0 + 233 * n1 + 440 * n2 + 1 * n3) % 840)) &&
  Nat.testBit 0x8807308c445f95c7426afd73c6126a2693c7934da870079f5fb8874642f1347a11c0206c2c68486c
    (((7 * n0 + 5 * n1 + 2 * n3) % 8) * 40 + ((35 * n0 + 36 * n1 + 38 * n2 + 5 * n3) % 40)) &&
  Nat.testBit 0xfffffe9f75f97f7fff6dfcfd7df5fbdffee2dfff9d7f77ffedffb57ffdef1dfbfffbff (((166 * n0
    + 1 * n1 + 152 * n2 + 272 * n3) % 280))
set_option linter.style.longLine false in
def filt_25 (n0 n1 n2 n3 : ℕ) : Bool :=
  Nat.testBit
    0x80010084080012080040806000000000510000000000004401b80c54000001002000840000000600484000202000100000081220010481801460000441000020200000010002040c000220090c000000003009100240000004c0211038000040006120188000200090860000202000000184400100504102010008902300000000080800040400800000001200200000000054602b00460000000000801000030000040200002018000007010002040004800282020080040040400404004006008480808080004
   (((7 * n0 + 5 * n1 + 2 * n3) % 8) * 200 + ((115 * n0 + 156 * n1 + 198 * n2 + 5 * n3) % 200)) &&
  Nat.testBit
    0xc4150789216224087064008047439c043420002e34802da0780433226040042ea0014aa480011110c40a0229402c74812a242d95014d000
   (((285 * n0 + 404 * n1 + 422 * n2 + 18 * n3) % 450))
set_option linter.style.longLine false in
def filt_26 (n0 n1 n2 n3 : ℕ) : Bool :=
  Nat.testBit
    0x108020000000000400208040012a00080000080040000000000002000400000008000000000000211000000001000080008000000800000000200000000a002300020180008000020002000044000000065000000000810000010080000010040000000002004000000000000000000010800000404010000800000080000200000100600000000000000000080005000002000000000000000000080002420000a00040100400000000000000040000080300304000000080000020000000200000000000400020080002820124400040004000800040004000000000800000000000000000400000000000000000000000040000010000200001000000000000008005400a8000000000000000000000000000004000100000000008000800000000000004000000000000800002004404000200040000000049009280002000000040000000000800020048000042000002000881002000004000100004000000000284000200000000082000020500000000000080000100800004000000000000000c000010000000000000002040100404000000100000100000004000000400801000004000100080000010000002000000000cc0000040440000800000000000020080018000a0400000200000000000000022000000080000000091000000000000001000000040000000000400000000200200202081000402080040000000000802000000080000480100480200000000000020000018040201020000000000000000000000000058400000000000020000000008000420001000000000040010108080020000000010801000101000002400000000000080000000000010004000000004000808000000000010000000000000100200400000002020000000000000000000000000100000000000000000080000000000000000000600000004000000000000000000000200000008100040000500000400008000090410800000002100000100000000000020000000000000400000c00000000080000000020000000100400040000001000000000000000010004010000400000000000001001420000000210002080100018000000000000850010008a000000000400010040010004000000001000100000004000441000000028000041000000601008400000004000000000009000000000000004011000000000210002010028000400000600404001020002000800000010020000000000040000000c0000000080020001000008000000100000000100080000000400000000001000000000800000080000000000000000000000000002020000042000204100004800008000000000000080008000000020010021010000000000202101000020010010000000840102000000000800000000000000000020000000020000000000000010280400000000000000000000080200000a010002
   (((1 * n1 + 1 * n2) % 2) * 4200 + ((1844 * n0 + 1493 * n1 + 2540 * n2 + 1 * n3) % 4200))
set_option linter.style.longLine false in
def filt_27 (n0 n1 n2 n3 : ℕ) : Bool :=
  Nat.testBit
    0x4400008020022088848000000000200010404800801000144208001400000040030010000220801020000400200200000020c009800004800004028041100000c0014020400021000000104140414e00080221000000000800200000000080198010004020080008002020000002200000000084000000000000000000400850082028880010088000120100028000000024008400082000000020004220600100a000a2020050000081000081810a000000010280421000001001000040080084000409034011108000000020000000002462080000000000010041080a008020000024002000000502021040000400810180001029000c422881100004000011800000000400000900000000004000400000000010140041200000000000004010000000000000004020100024001400200804008040002200000040001081000000000014002040000000000000002a081028911000001000080000810004110100242001440001000080000240000022200500004048020100510008010000000820200808006000802002008002000040100041014010080240400014008880000204000020000021845000048090110000002000004000000001012281030a0000800000000000008200000000000010210000400000000003002004020d0000000000010280401000000001010040400020000040009000142800040400204002400000200010008000100000003020004422010000c02200120000001010000400004000000000000000000000000020820200000001000000000388c4000000020480000103211101000220000420068040000401000003e0402800342200080810100010200001404820a004119000008c4000020000408000002000200000102900540800012201010202000201402a400020100000a60000040000000000a80000000000000002008040000013000200000000080a00000800188802200e10015003800000000000000040002000001840200404002041003a00608000000910800400008100210008000018004000000420082044000100200041410088120040000004020084008020000400
   (((3909 * n0 + 3766 * n1 + 5667 * n2 + 5700 * n3) % 6300)) &&
  Nat.testBit 0x2c462e8a1f8c2170099001a078094201002020a100120112a308b4053b1cdc022b4aae8ee69 (((3 *
    n0 + 278 * n1 + 295 * n2 + 10 * n3) % 300))

def filtByIdx : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0 => filt_0 | 1 => filt_1 | 2 => filt_2 | 3 => filt_3 | 4 => filt_4 | 5 => filt_5
  | 6 => filt_6 | 7 => filt_7 | 8 => filt_8 | 9 => filt_9 | 10 => filt_10 | 11 => filt_11
  | 12 => filt_12 | 13 => filt_13 | 14 => filt_14 | 15 => filt_15 | 16 => filt_16 | 17 => filt_17
  | 18 => filt_18 | 19 => filt_19 | 20 => filt_20 | 21 => filt_21 | 22 => filt_22 | 23 => filt_23
  | 24 => filt_24 | 25 => filt_25 | 26 => filt_26 | _ => filt_27

structure StepSpec where
  kind : ℕ
  hp : HNFMat
  hn : HNFMat
  c01 : ℤ
  c02 : ℤ
  c03 : ℤ
  c12 : ℤ
  c13 : ℤ
  c23 : ℤ
  pad1 : ℕ
  pad2 : ℕ
  pad3 : ℕ
  P1 : ℕ
  P2 : ℕ
  P3 : ℕ
  sIdx : ℕ
  maxD0 : ℕ
  maxD1 : ℕ
  maxD2 : ℕ
  fIdx : ℕ

def chainSteps (prev : HNFMat) :
    List (ℕ × HNFMat × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) →
    List StepSpec
  | [] => []
  | (k, hn, c01, c02, c03, c12, c13, c23, p1, p2, p3, P1, P2, P3, s, d0, d1, d2, fi) :: r =>
      ⟨k, prev, hn, c01, c02, c03, c12, c13, c23, p1, p2, p3, P1, P2, P3, s, d0, d1, d2, fi⟩ ::
        chainSteps hn r

def initHNF : HNFMat := ⟨2, 0, 0, 0, 2, 0, 0, 2, 0, 2⟩
def finalHNF : HNFMat := ⟨12600, 0, 0, 0, 12600, 0, 0, 12600, 0, 12600⟩

def stage1Steps : List StepSpec := chainSteps initHNF [
  (3, ⟨2, 0, 0, 2, 2, 0, 2, 2, 0, 6⟩, 0, 0, 1, 0, 1, 0, 0, 0, 32766, 0, 0, 5461, 3, 8191, 8191,
    8191, 0),
  (3, ⟨2, 0, 0, 2, 2, 0, 8, 2, 12, 18⟩, 0, 0, 0, 0, 1, 2, 0, 0, 180216, 0, 0, 10012, 3, 8191,
    8191, 8191, 1),
  (2, ⟨2, 0, 4, 8, 2, 4, 14, 6, 0, 18⟩, 0, 2, (-1), 2, (-1), (-2), 0, 65532, 180216, 0, 10922,
    10012, 3, 8191, 8191, 13653, 2),
  (2, ⟨2, 0, 10, 8, 2, 4, 14, 18, 0, 18⟩, 0, 1, 0, 0, 0, 0, 0, 114678, 180216, 0, 6371, 10012, 3,
    8191, 8191, 7281, 3),
  (1, ⟨2, 0, 10, 8, 6, 12, 6, 18, 0, 18⟩, 0, 0, 0, 0, (-2), 0, 0, 114696, 81918, 0, 6372, 4551, 3,
    8191, 2731, 7282, 4),
  (1, ⟨2, 0, 10, 8, 18, 0, 0, 18, 0, 18⟩, 0, 0, 0, (-2), (-1), 0, 0, 81918, 65538, 0, 4551, 3641,
    3, 8191, 910, 5462, 5),
  (0, ⟨6, 0, 12, 6, 18, 0, 0, 18, 0, 18⟩, 0, (-1), (-1), 0, 0, 0, 0, 32778, 16398, 0, 1821, 911,
    3, 2731, 910, 2732, 6),
  (1, ⟨6, 18, 12, 6, 36, 0, 0, 18, 0, 18⟩, 1, 0, 0, 0, 0, 0, 49140, 32760, 16380, 1365, 1820, 910,
    2, 2730, 1820, 2730, 7),
  (2, ⟨6, 18, 30, 6, 36, 0, 0, 36, 0, 18⟩, 0, 1, 0, 0, 0, 0, 49140, 81900, 16380, 1365, 2275, 910,
    2, 2730, 1820, 2730, 8),
  (3, ⟨6, 18, 30, 6, 36, 0, 0, 36, 0, 36⟩, 0, 0, 0, 0, 0, 0, 49140, 81900, 16380, 1365, 2275, 455,
    2, 2730, 1820, 2730, 9),
  (3, ⟨6, 18, 30, 6, 36, 0, 36, 36, 36, 72⟩, 0, 0, 0, 0, 1, 1, 49140, 81900, 311256, 1365, 2275,
    2503, 2, 2730, 1820, 2730, 10),
  (0, ⟨12, 0, 24, 12, 36, 0, 36, 36, 36, 72⟩, (-1), (-1), 1, 0, 0, 0, 0, 32760, 114696, 0, 910,
    1138, 2, 1365, 455, 1365, 11),
  (0, ⟨36, 0, 0, 36, 36, 0, 36, 36, 36, 72⟩, 0, (-2), 1, 0, 0, 0, 0, 0, 49176, 0, 0, 683, 3, 455,
    455, 456, 12),
  (3, ⟨36, 0, 0, 180, 36, 0, 324, 36, 180, 360⟩, 0, 0, 2, 0, 4, 2, 0, 0, 311400, 0, 0, 865, 5,
    455, 455, 455, 13),
  (2, ⟨36, 0, 36, 0, 36, 144, 324, 180, 180, 360⟩, 0, 1, (-1), 4, (-2), (-2), 0, 81900, 327780, 0,
    455, 683, 5, 455, 455, 546, 14),
  (1, ⟨36, 0, 36, 0, 180, 0, 180, 180, 180, 360⟩, 0, 0, 0, (-4), (-2), 0, 0, 16380, 66060, 0, 91,
    138, 5, 455, 91, 185, 15),
  (3, ⟨36, 0, 36, 720, 180, 0, 900, 180, 900, 1800⟩, 0, 0, 2, 0, 2, 2, 0, 16380, 656100, 0, 91,
    319, 5, 455, 91, 182, 16),
  (0, ⟨180, 0, 0, 900, 180, 0, 900, 180, 900, 1800⟩, 0, (-1), (-1), 0, 0, 0, 0, 0, 246600, 0, 0,
    137, 5, 91, 91, 91, 17),
  (3, ⟨180, 0, 0, 8100, 180, 0, 9900, 180, 8100, 12600⟩, 0, 0, 4, 0, 5, 4, 0, 0, 2381400, 0, 0,
    189, 7, 91, 91, 91, 18),
  (2, ⟨180, 0, 720, 2700, 180, 540, 9000, 1260, 6300, 12600⟩, 0, 4, (-3), 3, (-2), (-4), 0,
    114660, 2299500, 0, 91, 137, 7, 91, 91, 104, 19),
  (1, ⟨180, 900, 900, 9900, 1260, 0, 6300, 1260, 6300, 12600⟩, 5, (-2), (-2), (-3), (-3), 0,
    81900, 81900, 2721600, 65, 65, 151, 7, 91, 78, 80, 20),
  (0, ⟨1260, 0, 0, 6300, 1260, 0, 6300, 1260, 6300, 12600⟩, (-5), (-5), 0, 0, 0, 0, 0, 0, 302400,
    0, 0, 24, 7, 13, 17, 17, 21),
  (2, ⟨1260, 0, 1260, 0, 1260, 1260, 0, 2520, 0, 12600⟩, 0, 1, (-1), 1, (-1), (-1), 0, 32760, 0,
    0, 13, 0, 2, 13, 13, 20, 22),
  (0, ⟨2520, 0, 0, 0, 1260, 1260, 0, 2520, 0, 12600⟩, 0, (-1), 0, 0, 0, 0, 0, 17640, 0, 0, 7, 0,
    2, 7, 13, 14, 23),
  (1, ⟨2520, 0, 0, 0, 2520, 0, 0, 2520, 0, 12600⟩, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 2, 6, 7,
    7, 24),
  (2, ⟨2520, 0, 0, 0, 2520, 7560, 0, 12600, 0, 12600⟩, 0, 0, 0, 3, 0, 0, 0, 50400, 0, 0, 4, 0, 5,
    6, 6, 6, 25),
  (1, ⟨2520, 5040, 2520, 0, 12600, 0, 0, 12600, 0, 12600⟩, 2, (-1), 0, (-3), 0, 0, 37800, 25200,
    0, 3, 2, 0, 5, 6, 5, 5, 26),
  (0, ⟨12600, 0, 0, 0, 12600, 0, 0, 12600, 0, 12600⟩, (-2), (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5,
    2, 2, 2, 27),
]

def stage1OutHNF (k : ℕ) : HNFMat :=
  match stage1Steps[k]? with | some sp => sp.hn | none => finalHNF

def HNF (m : Fin 4 → ℤ) (h : HNFMat) (xs : List ℕ) : Prop :=
  ∃ r0 r1 r2 r3 : ℕ, r0 < 16384 ∧ r1 < 16384 ∧ r2 < 16384 ∧
    (r0 + 16384 * (r1 + 16384 * (r2 + 16384 * r3))) ∈ xs ∧
    ∃ q0 q1 q2 q3 : ℤ, HNFRel m h r0 r1 r2 r3 q0 q1 q2 q3

def FilterCond (m : Fin 4 → ℤ) (h : HNFMat) (f : ℕ → ℕ → ℕ → ℕ → Bool) : Prop :=
  ∀ n0 n1 n2 n3 : ℕ, ∀ qd0 qd1 qd2 qd3 : ℤ,
    HNFRel m h n0 n1 n2 n3 qd0 qd1 qd2 qd3 → f n0 n1 n2 n3 = true

def Stage1AllFiltersHold (m : Fin 4 → ℤ) : Prop :=
  ∀ i : Fin 28, FilterCond m (stage1OutHNF i.val) (filtByIdx i.val)

def pushH (hk0 hk1 hk2 hk3 hn00 hn01 hn02 hn03 hn11 hn12 hn13 hn22 hn23 hn33
    pad1 pad2 pad3 : ℕ) (filt : ℕ → ℕ → ℕ → ℕ → Bool)
    (pk ti : ℕ) (acc : List ℕ) : List ℕ :=
  let u0 := pk % 16384; let q1 := pk / 16384
  let u1 := q1 % 16384; let q2 := q1 / 16384
  let u2 := q2 % 16384; let u3 := q2 / 16384
  let c0 := u0 + ti * hk0; let d0 := c0 / hn00; let n0 := c0 % hn00
  let s1 := u1 + ti * hk1 + pad1 - d0 * hn01; let d1 := s1 / hn11; let n1 := s1 % hn11
  let s2 := u2 + ti * hk2 + pad2 - (d0 * hn02 + d1 * hn12)
  let d2 := s2 / hn22; let n2 := s2 % hn22
  let s3 := u3 + ti * hk3 + pad3 - (d0 * hn03 + d1 * hn13 + d2 * hn23); let n3 := s3 % hn33
  if filt n0 n1 n2 n3 then (n0 + 16384 * (n1 + 16384 * (n2 + 16384 * n3))) :: acc else acc

def pushLoop (hk0 hk1 hk2 hk3 hn00 hn01 hn02 hn03 hn11 hn12 hn13 hn22 hn23 hn33
    pad1 pad2 pad3 : ℕ) (filt : ℕ → ℕ → ℕ → ℕ → Bool) (pk : ℕ) :
    ℕ → List ℕ → List ℕ
  | 0, acc => acc
  | ti + 1, acc => pushH hk0 hk1 hk2 hk3 hn00 hn01 hn02 hn03 hn11 hn12 hn13 hn22 hn23 hn33
      pad1 pad2 pad3 filt pk ti (pushLoop hk0 hk1 hk2 hk3 hn00 hn01 hn02 hn03 hn11 hn12 hn13
        hn22 hn23 hn33 pad1 pad2 pad3 filt pk ti acc)

def stepH (hk0 hk1 hk2 hk3 hn00 hn01 hn02 hn03 hn11 hn12 hn13 hn22 hn23 hn33
    pad1 pad2 pad3 sIdx : ℕ) (filt : ℕ → ℕ → ℕ → ℕ → Bool) : List ℕ → List ℕ
  | [] => []
  | pk :: rest => pushLoop hk0 hk1 hk2 hk3 hn00 hn01 hn02 hn03 hn11 hn12 hn13 hn22 hn23 hn33
      pad1 pad2 pad3 filt pk sIdx (stepH hk0 hk1 hk2 hk3 hn00 hn01 hn02 hn03 hn11 hn12 hn13
        hn22 hn23 hn33 pad1 pad2 pad3 sIdx filt rest)

def stepHk (sp : StepSpec) : ℕ × ℕ × ℕ × ℕ :=
  match sp.kind with
  | 0 => (sp.hp.h00, sp.hp.h01, sp.hp.h02, sp.hp.h03)
  | 1 => (0, sp.hp.h11, sp.hp.h12, sp.hp.h13)
  | 2 => (0, 0, sp.hp.h22, sp.hp.h23)
  | _ => (0, 0, 0, sp.hp.h33)

def runStep (sp : StepSpec) (xs : List ℕ) : List ℕ :=
  let (hk0, hk1, hk2, hk3) := stepHk sp
  stepH hk0 hk1 hk2 hk3 sp.hn.h00 sp.hn.h01 sp.hn.h02 sp.hn.h03 sp.hn.h11 sp.hn.h12
    sp.hn.h13 sp.hn.h22 sp.hn.h23 sp.hn.h33 sp.pad1 sp.pad2 sp.pad3 sp.sIdx
    (filtByIdx sp.fIdx) xs

def runSteps : List StepSpec → List ℕ → List ℕ
  | [], xs => xs
  | sp :: rest, xs => runSteps rest (runStep sp xs)

def stepBoundsValid (sp : StepSpec) : Bool :=
  let (hk0, hk1, hk2, _) := stepHk sp
  0 < sp.sIdx && 0 < sp.hn.h00 && 0 < sp.hn.h11 && 0 < sp.hn.h22 && 0 < sp.hn.h33 &&
  sp.hn.h00 ≤ 16384 && sp.hn.h11 ≤ 16384 && sp.hn.h22 ≤ 16384 &&
  sp.pad1 == sp.P1 * sp.hn.h11 && sp.pad2 == sp.P1 * sp.hn.h12 + sp.P2 * sp.hn.h22 &&
  sp.pad3 == sp.P1 * sp.hn.h13 + sp.P2 * sp.hn.h23 + sp.P3 * sp.hn.h33 &&
  (16383 + (sp.sIdx - 1) * hk0) / sp.hn.h00 ≤ sp.maxD0 && sp.maxD0 * sp.hn.h01 ≤ sp.pad1 &&
  (16383 + (sp.sIdx - 1) * hk1 + sp.pad1) / sp.hn.h11 ≤ sp.maxD1 &&
  sp.maxD0 * sp.hn.h02 + sp.maxD1 * sp.hn.h12 ≤ sp.pad2 &&
  (16383 + (sp.sIdx - 1) * hk2 + sp.pad2) / sp.hn.h22 ≤ sp.maxD2 &&
  sp.maxD0 * sp.hn.h03 + sp.maxD1 * sp.hn.h13 + sp.maxD2 * sp.hn.h23 ≤ sp.pad3

def stepMatValid (sp : StepSpec) : Bool :=
  let s : ℤ := sp.sIdx; let hp := sp.hp; let hn := sp.hn
  match sp.kind with
  | 0 => (hn.h00 : ℤ) == s * hp.h00 && (hn.h01 : ℤ) == s * hp.h01 + sp.c01 * hp.h11 &&
    (hn.h02 : ℤ) == s * hp.h02 + sp.c01 * hp.h12 + sp.c02 * hp.h22 &&
    (hn.h03 : ℤ) == s * hp.h03 + sp.c01 * hp.h13 + sp.c02 * hp.h23 + sp.c03 * hp.h33 &&
    hn.h11 == hp.h11 && (hn.h12 : ℤ) == hp.h12 + sp.c12 * hp.h22 &&
    (hn.h13 : ℤ) == hp.h13 + sp.c12 * hp.h23 + sp.c13 * hp.h33 &&
    hn.h22 == hp.h22 && (hn.h23 : ℤ) == hp.h23 + sp.c23 * hp.h33 && hn.h33 == hp.h33
  | 1 => hn.h00 == hp.h00 && (hn.h01 : ℤ) == hp.h01 + sp.c01 * hp.h11 &&
    (hn.h02 : ℤ) == hp.h02 + sp.c01 * hp.h12 + sp.c02 * hp.h22 &&
    (hn.h03 : ℤ) == hp.h03 + sp.c01 * hp.h13 + sp.c02 * hp.h23 + sp.c03 * hp.h33 &&
    (hn.h11 : ℤ) == s * hp.h11 && (hn.h12 : ℤ) == s * hp.h12 + sp.c12 * hp.h22 &&
    (hn.h13 : ℤ) == s * hp.h13 + sp.c12 * hp.h23 + sp.c13 * hp.h33 &&
    hn.h22 == hp.h22 && (hn.h23 : ℤ) == hp.h23 + sp.c23 * hp.h33 && hn.h33 == hp.h33
  | 2 => hn.h00 == hp.h00 && hn.h01 == hp.h01 &&
    (hn.h02 : ℤ) == hp.h02 + sp.c02 * hp.h22 &&
    (hn.h03 : ℤ) == hp.h03 + sp.c02 * hp.h23 + sp.c03 * hp.h33 &&
    hn.h11 == hp.h11 && (hn.h12 : ℤ) == hp.h12 + sp.c12 * hp.h22 &&
    (hn.h13 : ℤ) == hp.h13 + sp.c12 * hp.h23 + sp.c13 * hp.h33 &&
    (hn.h22 : ℤ) == s * hp.h22 && (hn.h23 : ℤ) == s * hp.h23 + sp.c23 * hp.h33 &&
    hn.h33 == hp.h33
  | 3 => hn.h00 == hp.h00 && hn.h01 == hp.h01 && hn.h02 == hp.h02 &&
    (hn.h03 : ℤ) == hp.h03 + sp.c03 * hp.h33 && hn.h11 == hp.h11 && hn.h12 == hp.h12 &&
    (hn.h13 : ℤ) == hp.h13 + sp.c13 * hp.h33 && hn.h22 == hp.h22 &&
    (hn.h23 : ℤ) == hp.h23 + sp.c23 * hp.h33 && (hn.h33 : ℤ) == s * hp.h33
  | _ => false

def stepSpecValid (sp : StepSpec) : Bool :=
  sp.fIdx < 28 && sp.hn == stage1OutHNF sp.fIdx && stepBoundsValid sp && stepMatValid sp

def stepChainValid : HNFMat → List StepSpec → Bool
  | prev, [] => prev == finalHNF
  | prev, sp :: rest => (sp.hp == prev) && stepSpecValid sp && stepChainValid sp.hn rest

theorem unpack4 (a b c d : ℕ) (ha : a < 16384) (hb : b < 16384) (hc : c < 16384) :
    let pk := a + 16384 * (b + 16384 * (c + 16384 * d))
    pk % 16384 = a ∧ (pk / 16384) % 16384 = b ∧
    ((pk / 16384) / 16384) % 16384 = c ∧ ((pk / 16384) / 16384) / 16384 = d := by
  have hq1 : (a + 16384 * (b + 16384 * (c + 16384 * d))) / 16384 =
      b + 16384 * (c + 16384 * d) := by
    rw [Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt ha, Nat.zero_add]
  have hq2 : (b + 16384 * (c + 16384 * d)) / 16384 = c + 16384 * d := by
    rw [Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt hb, Nat.zero_add]
  have hq3 : (c + 16384 * d) / 16384 = d := by
    rw [Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt hc, Nat.zero_add]
  exact ⟨by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha],
    by rw [hq1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hb],
    by rw [hq1, hq2, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hc], by rw [hq1, hq2, hq3]⟩

theorem nat_sub_div_z (a b d : ℕ) (hle : b ≤ a) :
    (a : ℤ) = (((a - b) % d : ℕ) : ℤ) + (b : ℤ) + (((a - b) / d : ℕ) : ℤ) * (d : ℤ) := by
  have h1 : a = (a - b) % d + b + ((a - b) / d) * d := by
    calc a = (a - b) + b := (Nat.sub_add_cancel hle).symm
      _ = (d * ((a - b) / d) + (a - b) % d) + b := by rw [Nat.div_add_mod]
      _ = (a - b) % d + b + ((a - b) / d) * d := by ring
  exact_mod_cast h1

theorem nat_div_z (a d : ℕ) :
    (a : ℤ) = ((a % d : ℕ) : ℤ) + ((a / d : ℕ) : ℤ) * (d : ℤ) := by
  have h1 : a = a % d + (a / d) * d := by
    calc a = d * (a / d) + a % d := (Nat.div_add_mod a d).symm
      _ = a % d + (a / d) * d := by ring
  exact_mod_cast h1

theorem pushH_mono {hk0 hk1 hk2 hk3 hn00 hn01 hn02 hn03 hn11 hn12 hn13 hn22 hn23 hn33
    pad1 pad2 pad3 : ℕ} {filt : ℕ → ℕ → ℕ → ℕ → Bool} {pk ti : ℕ} {acc : List ℕ}
    {y : ℕ} (hy : y ∈ acc) :
    y ∈ pushH hk0 hk1 hk2 hk3 hn00 hn01 hn02 hn03 hn11 hn12 hn13 hn22 hn23 hn33
      pad1 pad2 pad3 filt pk ti acc := by
  dsimp only [pushH]; split
  · exact List.mem_cons_of_mem _ hy
  · exact hy

theorem pushLoop_mono {hk0 hk1 hk2 hk3 hn00 hn01 hn02 hn03 hn11 hn12 hn13 hn22 hn23 hn33
    pad1 pad2 pad3 : ℕ} {filt : ℕ → ℕ → ℕ → ℕ → Bool} {pk : ℕ} :
    ∀ n acc y, y ∈ acc → y ∈ pushLoop hk0 hk1 hk2 hk3 hn00 hn01 hn02 hn03 hn11 hn12 hn13
      hn22 hn23 hn33 pad1 pad2 pad3 filt pk n acc := by
  intro n; induction n with
  | zero => exact fun _ _ hy => hy
  | succ _ ih => exact fun acc y hy => pushH_mono (ih acc y hy)

theorem pushLoop_hit {hk0 hk1 hk2 hk3 hn00 hn01 hn02 hn03 hn11 hn12 hn13 hn22 hn23 hn33
    pad1 pad2 pad3 : ℕ} {filt : ℕ → ℕ → ℕ → ℕ → Bool} {pk : ℕ} :
    ∀ n acc t y, t < n →
    (∀ a, y ∈ pushH hk0 hk1 hk2 hk3 hn00 hn01 hn02 hn03 hn11 hn12 hn13 hn22 hn23 hn33
      pad1 pad2 pad3 filt pk t a) →
    y ∈ pushLoop hk0 hk1 hk2 hk3 hn00 hn01 hn02 hn03 hn11 hn12 hn13 hn22 hn23 hn33
      pad1 pad2 pad3 filt pk n acc := by
  intro n; induction n with
  | zero => exact fun _ t _ ht _ => absurd ht (Nat.not_lt_zero _)
  | succ k ih =>
    intro acc t y ht hhit
    by_cases heq : t = k
    · subst heq; exact hhit _
    · exact pushH_mono (ih acc t y (lt_of_le_of_ne (Nat.lt_succ_iff.mp ht) heq) hhit)

theorem stepH_hit {hk0 hk1 hk2 hk3 hn00 hn01 hn02 hn03 hn11 hn12 hn13 hn22 hn23 hn33
    pad1 pad2 pad3 sIdx : ℕ} {filt : ℕ → ℕ → ℕ → ℕ → Bool} :
    ∀ xs x y, x ∈ xs →
    (∀ acc, y ∈ pushLoop hk0 hk1 hk2 hk3 hn00 hn01 hn02 hn03 hn11 hn12 hn13 hn22 hn23 hn33
      pad1 pad2 pad3 filt x sIdx acc) →
    y ∈ stepH hk0 hk1 hk2 hk3 hn00 hn01 hn02 hn03 hn11 hn12 hn13 hn22 hn23 hn33
      pad1 pad2 pad3 sIdx filt xs := by
  intro xs; induction xs with
  | nil => exact fun _ _ hx _ => nomatch hx
  | cons _ tl ih =>
    intro x y hx hhit
    rcases List.mem_cons.mp hx with rfl | htl
    · exact hhit _
    · exact pushLoop_mono _ _ _ (ih x y htl hhit)

theorem trans_gen (m : Fin 4 → ℤ)
    (hk0 hk1 hk2 hk3 hn00 hn01 hn02 hn03 hn11 hn12 hn13 hn22 hn23 hn33
      pad1 pad2 pad3 P1 P2 P3 sIdx maxD0 maxD1 maxD2 : ℕ)
    (hconds : 0 < sIdx ∧ 0 < hn00 ∧ 0 < hn11 ∧ 0 < hn22 ∧ 0 < hn33 ∧
      hn00 ≤ 16384 ∧ hn11 ≤ 16384 ∧ hn22 ≤ 16384 ∧ pad1 = P1 * hn11 ∧
      pad2 = P1 * hn12 + P2 * hn22 ∧ pad3 = P1 * hn13 + P2 * hn23 + P3 * hn33 ∧
      (16383 + (sIdx - 1) * hk0) / hn00 ≤ maxD0 ∧ maxD0 * hn01 ≤ pad1 ∧
      (16383 + (sIdx - 1) * hk1 + pad1) / hn11 ≤ maxD1 ∧ maxD0 * hn02 + maxD1 * hn12 ≤ pad2 ∧
      (16383 + (sIdx - 1) * hk2 + pad2) / hn22 ≤ maxD2 ∧
      maxD0 * hn03 + maxD1 * hn13 + maxD2 * hn23 ≤ pad3)
    (filt : ℕ → ℕ → ℕ → ℕ → Bool) (r0 r1 r2 r3 : ℕ)
    (hr0_lt : r0 < 16384) (hr1_lt : r1 < 16384) (hr2_lt : r2 < 16384)
    (t : ℕ) (ht_lt : t < sIdx) (xs : List ℕ)
    (hrmem : (r0 + 16384 * (r1 + 16384 * (r2 + 16384 * r3))) ∈ xs) (qp0 qp1 qp2 qp3 : ℤ)
    (hm0 : m 0 = ((r0 + t * hk0 : ℕ) : ℤ) + qp0 * (hn00 : ℤ))
    (hm1 : m 1 = ((r1 + t * hk1 : ℕ) : ℤ) + qp0 * (hn01 : ℤ) + qp1 * (hn11 : ℤ))
    (hm2 : m 2 = ((r2 + t * hk2 : ℕ) : ℤ) + qp0 * (hn02 : ℤ) + qp1 * (hn12 : ℤ) +
      qp2 * (hn22 : ℤ))
    (hm3 : m 3 = ((r3 + t * hk3 : ℕ) : ℤ) + qp0 * (hn03 : ℤ) + qp1 * (hn13 : ℤ) +
      qp2 * (hn23 : ℤ) + qp3 * (hn33 : ℤ))
    (hfilt : FilterCond m ⟨hn00, hn01, hn02, hn03, hn11, hn12, hn13, hn22, hn23, hn33⟩ filt) :
    HNF m ⟨hn00, hn01, hn02, hn03, hn11, hn12, hn13, hn22, hn23, hn33⟩
      (stepH hk0 hk1 hk2 hk3 hn00 hn01 hn02 hn03 hn11 hn12 hn13 hn22 hn23 hn33
        pad1 pad2 pad3 sIdx filt xs) := by
  rcases hconds with ⟨hs_pos, hp0, hp1, hp2, hp3, hle0, hle1, hle2, hpad1, hpad2, hpad3,
    hd0b, hb1, hd1b, hb2, hd2b, hb3⟩
  set c0 : ℕ := r0 + t * hk0; set c1 : ℕ := r1 + t * hk1
  set c2 : ℕ := r2 + t * hk2; set c3 : ℕ := r3 + t * hk3
  set d0 : ℕ := c0 / hn00; set n0 : ℕ := c0 % hn00
  set s1 : ℕ := c1 + pad1 - d0 * hn01; set d1 : ℕ := s1 / hn11; set n1 : ℕ := s1 % hn11
  set s2 : ℕ := c2 + pad2 - (d0 * hn02 + d1 * hn12); set d2 : ℕ := s2 / hn22
  set n2 : ℕ := s2 % hn22
  set s3 : ℕ := c3 + pad3 - (d0 * hn03 + d1 * hn13 + d2 * hn23); set n3 : ℕ := s3 % hn33
  have hr0_le := Nat.le_pred_of_lt hr0_lt; have hr1_le := Nat.le_pred_of_lt hr1_lt
  have hr2_le := Nat.le_pred_of_lt hr2_lt; have ht_le := Nat.le_pred_of_lt ht_lt
  have hc0_le := Nat.add_le_add hr0_le (Nat.mul_le_mul_right hk0 ht_le)
  have hd0_le : d0 ≤ maxD0 := Nat.le_trans (Nat.div_le_div_right hc0_le) hd0b
  have hge1 : d0 * hn01 ≤ c1 + pad1 :=
    Nat.le_trans (Nat.mul_le_mul_right _ hd0_le) (Nat.le_trans hb1 (Nat.le_add_left _ _))
  have hc1_le := Nat.add_le_add_right (Nat.add_le_add hr1_le (Nat.mul_le_mul_right hk1 ht_le)) pad1
  have hd1_le : d1 ≤ maxD1 :=
    Nat.le_trans (Nat.div_le_div_right (Nat.le_trans (Nat.sub_le _ _) hc1_le)) hd1b
  have hge2 : d0 * hn02 + d1 * hn12 ≤ c2 + pad2 :=
    Nat.le_trans (Nat.add_le_add (Nat.mul_le_mul_right _ hd0_le)
      (Nat.mul_le_mul_right _ hd1_le)) (Nat.le_trans hb2 (Nat.le_add_left _ _))
  have hc2_le := Nat.add_le_add_right (Nat.add_le_add hr2_le (Nat.mul_le_mul_right hk2 ht_le)) pad2
  have hd2_le : d2 ≤ maxD2 :=
    Nat.le_trans (Nat.div_le_div_right (Nat.le_trans (Nat.sub_le _ _) hc2_le)) hd2b
  have hge3 : d0 * hn03 + d1 * hn13 + d2 * hn23 ≤ c3 + pad3 :=
    Nat.le_trans (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_right _ hd0_le)
      (Nat.mul_le_mul_right _ hd1_le)) (Nat.mul_le_mul_right _ hd2_le))
      (Nat.le_trans hb3 (Nat.le_add_left _ _))
  have hc0_z : (c0 : ℤ) = (n0 : ℤ) + (d0 : ℤ) * (hn00 : ℤ) := nat_div_z c0 hn00
  have hc1_z : (c1 : ℤ) + (pad1 : ℤ) =
      (n1 : ℤ) + (d0 : ℤ) * (hn01 : ℤ) + (d1 : ℤ) * (hn11 : ℤ) := by
    have h := nat_sub_div_z (c1 + pad1) (d0 * hn01) hn11 hge1
    simp only [Nat.cast_add, Nat.cast_mul] at h; exact h
  have hc2_z : (c2 : ℤ) + (pad2 : ℤ) = (n2 : ℤ) + ((d0 : ℤ) * (hn02 : ℤ) +
      (d1 : ℤ) * (hn12 : ℤ)) + (d2 : ℤ) * (hn22 : ℤ) := by
    have h := nat_sub_div_z (c2 + pad2) (d0 * hn02 + d1 * hn12) hn22 hge2
    simp only [Nat.cast_add, Nat.cast_mul] at h; exact h
  have hc3_z : (c3 : ℤ) + (pad3 : ℤ) = (n3 : ℤ) + ((d0 : ℤ) * (hn03 : ℤ) +
      (d1 : ℤ) * (hn13 : ℤ) + (d2 : ℤ) * (hn23 : ℤ)) +
      ((s3 / hn33 : ℕ) : ℤ) * (hn33 : ℤ) := by
    have h := nat_sub_div_z (c3 + pad3) (d0 * hn03 + d1 * hn13 + d2 * hn23) hn33 hge3
    simp only [Nat.cast_add, Nat.cast_mul] at h; exact h
  have hpad1z : (pad1 : ℤ) = (P1 : ℤ) * (hn11 : ℤ) := by exact_mod_cast hpad1
  have hpad2z : (pad2 : ℤ) = (P1 : ℤ) * (hn12 : ℤ) + (P2 : ℤ) * (hn22 : ℤ) := by
    exact_mod_cast hpad2
  have hpad3z : (pad3 : ℤ) = (P1 : ℤ) * (hn13 : ℤ) + (P2 : ℤ) * (hn23 : ℤ) +
      (P3 : ℤ) * (hn33 : ℤ) := by exact_mod_cast hpad3
  set qd0 : ℤ := qp0 + (d0 : ℤ); set qd1 : ℤ := qp1 + (d1 : ℤ) - (P1 : ℤ)
  set qd2 : ℤ := qp2 + (d2 : ℤ) - (P2 : ℤ)
  set qd3 : ℤ := qp3 + ((s3 / hn33 : ℕ) : ℤ) - (P3 : ℤ)
  have hm0' : m 0 = (n0 : ℤ) + qd0 * (hn00 : ℤ) := by rw [hm0]; linear_combination hc0_z
  have hm1' : m 1 = (n1 : ℤ) + qd0 * (hn01 : ℤ) + qd1 * (hn11 : ℤ) := by
    rw [hm1]; linear_combination hc1_z - hpad1z
  have hm2' : m 2 = (n2 : ℤ) + qd0 * (hn02 : ℤ) + qd1 * (hn12 : ℤ) + qd2 * (hn22 : ℤ) := by
    rw [hm2]; linear_combination hc2_z - hpad2z
  have hm3' : m 3 = (n3 : ℤ) + qd0 * (hn03 : ℤ) + qd1 * (hn13 : ℤ) + qd2 * (hn23 : ℤ) +
      qd3 * (hn33 : ℤ) := by rw [hm3]; linear_combination hc3_z - hpad3z
  have hok_f := hfilt n0 n1 n2 n3 qd0 qd1 qd2 qd3 ⟨hm0', hm1', hm2', hm3'⟩
  rcases unpack4 r0 r1 r2 r3 hr0_lt hr1_lt hr2_lt with ⟨hpk_u0, hpk_u1, hpk_u2, hpk_u3⟩
  have hhit_t : ∀ acc, (n0 + 16384 * (n1 + 16384 * (n2 + 16384 * n3))) ∈
      pushH hk0 hk1 hk2 hk3 hn00 hn01 hn02 hn03 hn11 hn12 hn13 hn22 hn23 hn33
        pad1 pad2 pad3 filt (r0 + 16384 * (r1 + 16384 * (r2 + 16384 * r3))) t acc := by
    intro acc; dsimp only [pushH]; rw [hpk_u0, hpk_u1, hpk_u2, hpk_u3, hok_f]
    exact List.mem_cons_self
  have hmem' := stepH_hit xs _ _ hrmem (fun acc => pushLoop_hit sIdx acc t _ ht_lt hhit_t)
  exact ⟨n0, n1, n2, n3, lt_of_lt_of_le (Nat.mod_lt _ hp0) hle0,
    lt_of_lt_of_le (Nat.mod_lt _ hp1) hle1, lt_of_lt_of_le (Nat.mod_lt _ hp2) hle2,
    hmem', qd0, qd1, qd2, qd3, hm0', hm1', hm2', hm3'⟩

theorem runStep_sound (m : Fin 4 → ℤ) (sp : StepSpec) (xs : List ℕ)
    (hval : stepSpecValid sp = true) (hhs : HNF m sp.hp xs)
    (hfilts : Stage1AllFiltersHold m) : HNF m sp.hn (runStep sp xs) := by
  have hfilt : FilterCond m sp.hn (filtByIdx sp.fIdx) := by
    have hf := hfilts ⟨sp.fIdx, by
      simp only [stepSpecValid, Bool.and_eq_true, decide_eq_true_eq] at hval; exact hval.1.1.1⟩
    have heq_h : sp.hn = stage1OutHNF sp.fIdx := by
      simp only [stepSpecValid, Bool.and_eq_true, beq_iff_eq] at hval; exact hval.1.1.2
    rw [heq_h]; exact hf
  simp only [stepSpecValid, Bool.and_eq_true] at hval
  rcases hval with ⟨⟨_, hbnds⟩, hmat⟩
  rcases hhs with ⟨r0, r1, r2, r3, hr0_lt, hr1_lt, hr2_lt, hrmem, q0, q1, q2, q3,
    hm0, hm1, hm2, hm3⟩
  simp only [stepBoundsValid, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hbnds
  rcases hbnds with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hs_pos, hp0⟩, hp1⟩, hp2⟩, hp3⟩, hle0⟩, hle1⟩, hle2⟩,
    hpad1⟩, hpad2⟩, hpad3⟩, hd0b⟩, hb1⟩, hd1b⟩, hb2⟩, hd2b⟩, hb3⟩
  have hconds : 0 < sp.sIdx ∧ 0 < sp.hn.h00 ∧ 0 < sp.hn.h11 ∧ 0 < sp.hn.h22 ∧ 0 < sp.hn.h33 ∧
      sp.hn.h00 ≤ 16384 ∧ sp.hn.h11 ≤ 16384 ∧ sp.hn.h22 ≤ 16384 ∧
      sp.pad1 = sp.P1 * sp.hn.h11 ∧ sp.pad2 = sp.P1 * sp.hn.h12 + sp.P2 * sp.hn.h22 ∧
      sp.pad3 = sp.P1 * sp.hn.h13 + sp.P2 * sp.hn.h23 + sp.P3 * sp.hn.h33 ∧
      (16383 + (sp.sIdx - 1) * (stepHk sp).1) / sp.hn.h00 ≤ sp.maxD0 ∧
      sp.maxD0 * sp.hn.h01 ≤ sp.pad1 ∧
      (16383 + (sp.sIdx - 1) * (stepHk sp).2.1 + sp.pad1) / sp.hn.h11 ≤ sp.maxD1 ∧
      sp.maxD0 * sp.hn.h02 + sp.maxD1 * sp.hn.h12 ≤ sp.pad2 ∧
      (16383 + (sp.sIdx - 1) * (stepHk sp).2.2.1 + sp.pad2) / sp.hn.h22 ≤ sp.maxD2 ∧
      sp.maxD0 * sp.hn.h03 + sp.maxD1 * sp.hn.h13 + sp.maxD2 * sp.hn.h23 ≤ sp.pad3 :=
    ⟨hs_pos, hp0, hp1, hp2, hp3, hle0, hle1, hle2, hpad1, hpad2, hpad3,
      hd0b, hb1, hd1b, hb2, hd2b, hb3⟩
  dsimp only [runStep, stepHk] at *
  have go : ∀ hk0 hk1 hk2 hk3, (hk0 = (stepHk sp).1 ∧ hk1 = (stepHk sp).2.1 ∧
      hk2 = (stepHk sp).2.2.1 ∧ hk3 = (stepHk sp).2.2.2) →
      ∀ (qp0 qp1 qp2 qp3 : ℤ) (t : ℕ), t < sp.sIdx →
      (m 0 = ((r0 + t * hk0 : ℕ) : ℤ) + qp0 * (sp.hn.h00 : ℤ)) →
      (m 1 = ((r1 + t * hk1 : ℕ) : ℤ) + qp0 * (sp.hn.h01 : ℤ) + qp1 * (sp.hn.h11 : ℤ)) →
      (m 2 = ((r2 + t * hk2 : ℕ) : ℤ) + qp0 * (sp.hn.h02 : ℤ) + qp1 * (sp.hn.h12 : ℤ) +
        qp2 * (sp.hn.h22 : ℤ)) →
      (m 3 = ((r3 + t * hk3 : ℕ) : ℤ) + qp0 * (sp.hn.h03 : ℤ) + qp1 * (sp.hn.h13 : ℤ) +
        qp2 * (sp.hn.h23 : ℤ) + qp3 * (sp.hn.h33 : ℤ)) →
      HNF m sp.hn (stepH hk0 hk1 hk2 hk3 sp.hn.h00 sp.hn.h01 sp.hn.h02 sp.hn.h03 sp.hn.h11
        sp.hn.h12 sp.hn.h13 sp.hn.h22 sp.hn.h23 sp.hn.h33 sp.pad1 sp.pad2 sp.pad3 sp.sIdx
        (filtByIdx sp.fIdx) xs) := by
    rintro hk0 hk1 hk2 hk3 ⟨rfl, rfl, rfl, rfl⟩ qp0 qp1 qp2 qp3 t ht hm0' hm1' hm2' hm3'
    exact trans_gen m _ _ _ _ sp.hn.h00 sp.hn.h01 sp.hn.h02 sp.hn.h03 sp.hn.h11
      sp.hn.h12 sp.hn.h13 sp.hn.h22 sp.hn.h23 sp.hn.h33 sp.pad1 sp.pad2 sp.pad3 sp.P1 sp.P2
      sp.P3 sp.sIdx sp.maxD0 sp.maxD1 sp.maxD2 hconds _ r0 r1 r2 r3 hr0_lt hr1_lt hr2_lt t
      ht xs hrmem qp0 qp1 qp2 qp3 hm0' hm1' hm2' hm3' hfilt
  cases hkd : sp.kind with
  | zero =>
    simp only [hkd, stepMatValid, Bool.and_eq_true, beq_iff_eq] at hmat
    rcases hmat with ⟨⟨⟨⟨⟨⟨⟨⟨⟨e00, e01⟩, e02⟩, e03⟩, e11⟩, e12⟩, e13⟩, e22⟩, e23⟩, e33⟩
    rcases div_lt_mod_eq q0 sp.sIdx hs_pos with ⟨ht_lt, _, hq0_eq⟩
    set qp0 : ℤ := q0 / (sp.sIdx : ℤ); set t : ℕ := (q0 % (sp.sIdx : ℤ)).toNat
    let qp1 : ℤ := q1 - qp0 * sp.c01; let qp2 : ℤ := q2 - qp0 * sp.c02 - qp1 * sp.c12
    let qp3 : ℤ := q3 - qp0 * sp.c03 - qp1 * sp.c13 - qp2 * sp.c23
    refine go _ _ _ _ (by simp [stepHk, hkd]) qp0 qp1 qp2 qp3 t ht_lt
      (by rw [hm0, hq0_eq, e00]; push_cast; ring)
      (by rw [hm1, hq0_eq, e01, e11]; push_cast; ring)
      (by rw [hm2, hq0_eq, e02, e12, e22]; push_cast; ring)
      (by rw [hm3, hq0_eq, e03, e13, e23, e33]; push_cast; ring)
  | succ k1 => cases k1 with
    | zero =>
      simp only [hkd, stepMatValid, Bool.and_eq_true, beq_iff_eq] at hmat
      rcases hmat with ⟨⟨⟨⟨⟨⟨⟨⟨⟨e00, e01⟩, e02⟩, e03⟩, e11⟩, e12⟩, e13⟩, e22⟩, e23⟩, e33⟩
      let num : ℤ := q1 - q0 * sp.c01; let qp1 : ℤ := num / (sp.sIdx : ℤ)
      let t : ℕ := (num % (sp.sIdx : ℤ)).toNat
      rcases div_lt_mod_eq num sp.sIdx hs_pos with ⟨ht_lt, _, hnum_eq⟩
      have hq1_eq : q1 = (sp.sIdx : ℤ) * qp1 + (t : ℤ) + q0 * sp.c01 := by
        linear_combination hnum_eq
      let qp2 : ℤ := q2 - q0 * sp.c02 - qp1 * sp.c12
      let qp3 : ℤ := q3 - q0 * sp.c03 - qp1 * sp.c13 - qp2 * sp.c23
      refine go _ _ _ _ (by simp [stepHk, hkd]) q0 qp1 qp2 qp3 t ht_lt
        (by rw [hm0, e00]; push_cast; ring)
        (by rw [hm1, hq1_eq, e01, e11]; push_cast; ring)
        (by rw [hm2, hq1_eq, e02, e12, e22]; push_cast; ring)
        (by rw [hm3, hq1_eq, e03, e13, e23, e33]; push_cast; ring)
    | succ k2 => cases k2 with
      | zero =>
        simp only [hkd, stepMatValid, Bool.and_eq_true, beq_iff_eq] at hmat
        rcases hmat with ⟨⟨⟨⟨⟨⟨⟨⟨⟨e00, e01⟩, e02⟩, e03⟩, e11⟩, e12⟩, e13⟩, e22⟩, e23⟩, e33⟩
        let num : ℤ := q2 - q0 * sp.c02 - q1 * sp.c12; let qp2 : ℤ := num / (sp.sIdx : ℤ)
        let t : ℕ := (num % (sp.sIdx : ℤ)).toNat
        rcases div_lt_mod_eq num sp.sIdx hs_pos with ⟨ht_lt, _, hnum_eq⟩
        have hq2_eq : q2 = (sp.sIdx : ℤ) * qp2 + (t : ℤ) + q0 * sp.c02 + q1 * sp.c12 := by
          linear_combination hnum_eq
        let qp3 : ℤ := q3 - q0 * sp.c03 - q1 * sp.c13 - qp2 * sp.c23
        refine go _ _ _ _ (by simp [stepHk, hkd]) q0 q1 qp2 qp3 t ht_lt
          (by rw [hm0, e00]; push_cast; ring) (by rw [hm1, e01, e11]; push_cast; ring)
          (by rw [hm2, hq2_eq, e02, e12, e22]; push_cast; ring)
          (by rw [hm3, hq2_eq, e03, e13, e23, e33]; push_cast; ring)
      | succ k3 => cases k3 with
        | zero =>
          simp only [hkd, stepMatValid, Bool.and_eq_true, beq_iff_eq] at hmat
          rcases hmat with ⟨⟨⟨⟨⟨⟨⟨⟨⟨e00, e01⟩, e02⟩, e03⟩, e11⟩, e12⟩, e13⟩, e22⟩, e23⟩, e33⟩
          let num : ℤ := q3 - q0 * sp.c03 - q1 * sp.c13 - q2 * sp.c23
          let qp3 : ℤ := num / (sp.sIdx : ℤ); let t : ℕ := (num % (sp.sIdx : ℤ)).toNat
          rcases div_lt_mod_eq num sp.sIdx hs_pos with ⟨ht_lt, _, hnum_eq⟩
          have hq3_eq : q3 = (sp.sIdx : ℤ) * qp3 + (t : ℤ) + q0 * sp.c03 +
              q1 * sp.c13 + q2 * sp.c23 := by linear_combination hnum_eq
          refine go _ _ _ _ (by simp [stepHk, hkd]) q0 q1 q2 qp3 t ht_lt
            (by rw [hm0, e00]; push_cast; ring) (by rw [hm1, e01, e11]; push_cast; ring)
            (by rw [hm2, e02, e12, e22]; push_cast; ring)
            (by rw [hm3, hq3_eq, e03, e13, e23, e33]; push_cast; ring)
        | succ _ => simp [hkd, stepMatValid] at hmat

theorem runSteps_sound (m : Fin 4 → ℤ) (hfilts : Stage1AllFiltersHold m) :
    ∀ (steps : List StepSpec) (prev : HNFMat) (xs : List ℕ),
    stepChainValid prev steps = true → HNF m prev xs →
    HNF m finalHNF (runSteps steps xs) := by
  intro steps; induction steps with
  | nil =>
    intro prev xs hch hh
    simp only [stepChainValid, beq_iff_eq] at hch; rw [← hch]; exact hh
  | cons sp rest ih =>
    intro prev xs hch hh
    simp only [stepChainValid, Bool.and_eq_true, beq_iff_eq] at hch
    rcases hch with ⟨⟨heq, hval⟩, hrest⟩
    rw [← heq] at hh
    exact ih sp.hn (runStep sp xs) hrest (runStep_sound m sp xs hval hh hfilts)

theorem stage1Steps_valid : stepChainValid initHNF stage1Steps = true := by decide

theorem hnf_init_of_coset (m : Fin 4 → ℤ) (c0 c1 c2 c3 : ℕ)
    (hc0 : c0 < 2) (hc1 : c1 < 2) (hc2 : c2 < 2)
    (hcos : (fun i => (m i : ZMod 2)) = ![(c0 : ZMod 2), (c1 : ZMod 2),
      (c2 : ZMod 2), (c3 : ZMod 2)]) :
    HNF m initHNF [c0 + 16384 * (c1 + 16384 * (c2 + 16384 * c3))] := by
  have mod2 : ∀ i : Fin 4, ∀ c : ℕ, (m i : ZMod 2) = (c : ZMod 2) →
      ∃ q : ℤ, m i = (c : ℤ) + q * (2 : ℤ) := by
    intro i c hc
    have h0 : ((m i - (c : ℤ) : ℤ) : ZMod 2) = 0 := by
      rw [Int.cast_sub, Int.cast_natCast, hc, sub_self]
    rcases (ZMod.intCast_zmod_eq_zero_iff_dvd (m i - (c : ℤ)) 2).mp h0 with ⟨q, hq⟩
    have hq' : m i - (c : ℤ) = 2 * q := by simpa using hq
    exact ⟨q, by linarith only [hq']⟩
  rcases mod2 0 c0 (by simpa using congrFun hcos 0) with ⟨q0, hq0⟩
  rcases mod2 1 c1 (by simpa using congrFun hcos 1) with ⟨q1, hq1⟩
  rcases mod2 2 c2 (by simpa using congrFun hcos 2) with ⟨q2, hq2⟩
  rcases mod2 3 c3 (by simpa using congrFun hcos 3) with ⟨q3, hq3⟩
  refine ⟨c0, c1, c2, c3, by omega, by omega, by omega, List.mem_singleton_self _,
    q0, q1, q2, q3, hq0, ?_, ?_, ?_⟩
  · simp [initHNF, hq1]
  · simp [initHNF, hq2]
  · simp [initHNF, hq3]

def unpackVecZ (pk : ℕ) : Fin 4 → ℤ
  | 0 => ((pk % 16384 : ℕ) : ℤ)
  | 1 => (((pk / 16384) % 16384 : ℕ) : ℤ)
  | 2 => ((((pk / 16384) / 16384) % 16384 : ℕ) : ℤ)
  | 3 => ((((pk / 16384) / 16384) / 16384 : ℕ) : ℤ)

def vecOk (pk : ℕ) (v : Fin 4 → ℤ) : Bool :=
  (unpackVecZ pk 0 - v 0) % 12600 == 0 && (unpackVecZ pk 1 - v 1) % 12600 == 0 &&
  (unpackVecZ pk 2 - v 2) % 12600 == 0 && (unpackVecZ pk 3 - v 3) % 12600 == 0

def stage1Known : List (ℕ × (Fin 4 → ℤ)) := [
  (12599, ![-1, 0, 0, 0]), (1, ![1, 0, 0, 0]), (8796629893121, ![1, 0, 2, 2]),
  (16384, ![0, 1, 0, 0]), (206422016, ![0, -1, 0, 0]), (268435456, ![0, 0, 1, 0]),
  (3382018310144, ![0, 0, -1, 0]), (4398046511104, ![0, 0, 0, 1]),
  (55410987993399296, ![0, 0, 0, -1]), (55410988261863735, ![-1, 1, 1, -1]),
  (55414370218144055, ![-1, -1, -1, -1]), (4398314962945, ![1, 1, 1, 1])
]

def stage1Impostors : List (ℕ × (Fin 4 → ℤ)) := [
  (2705953267081, ![7561, 7560, 10080, 0]), (27716489753073821, ![6301, 6300, 2, 6302]),
  (27707693391616156, ![6300, 6300, 1, 6300]), (27712091169691804, ![6300, 6300, 0, 6301]),
  (27703295345121435, ![6299, 6301, 1, 6299])
]

def stage1Survivors : List (ℕ × (Fin 4 → ℤ)) := stage1Known ++ stage1Impostors

def inStage1Fin (pk : ℕ) : Bool := stage1Survivors.any (fun p => Nat.beq pk p.1)

theorem stage1Survivors_mem : ∀ p ∈ stage1Survivors,
    p.2 ∈ knownVectors45 ∪ sieve45Stage1Impostors := by
  intro p hp; simp only [stage1Survivors, List.mem_append] at hp
  rcases hp with h | h
  · apply Finset.mem_union_left
    simp only [stage1Known, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
      [knownVectors45]
  · apply Finset.mem_union_right
    simp only [stage1Impostors, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl <;> simp [sieve45Stage1Impostors]

theorem stage1Survivors_vecOk : stage1Survivors.all (fun p => vecOk p.1 p.2) = true := by
  decide

theorem finish_stage1 (m : Fin 4 → ℤ) (xs : List ℕ)
    (h : HNF m finalHNF xs) (hok : xs.all inStage1Fin = true) :
    ∃ v ∈ knownVectors45 ∪ sieve45Stage1Impostors, ∀ i : Fin 4, (12600 : ℤ) ∣ (m i - v i) := by
  rcases h with ⟨r0, r1, r2, r3, hr0, hr1, hr2, hmem, q0, q1, q2, q3, hm0, hm1, hm2, hm3⟩
  have hfin := List.all_eq_true.mp hok _ hmem
  simp only [inStage1Fin, List.any_eq_true, Nat.beq_eq] at hfin
  rcases hfin with ⟨p, hp_mem, hp_eq⟩
  have hp_ok := List.all_eq_true.mp stage1Survivors_vecOk p hp_mem
  simp only [vecOk, Bool.and_eq_true, beq_iff_eq] at hp_ok
  rcases hp_ok with ⟨⟨⟨hd0, hd1⟩, hd2⟩, hd3⟩
  rcases unpack4 r0 r1 r2 r3 hr0 hr1 hr2 with ⟨u0, u1, u2, u3⟩
  rw [hp_eq] at u0 u1 u2 u3
  refine ⟨p.2, stage1Survivors_mem p hp_mem, ?_⟩
  have hstep : ∀ a r v q : ℤ, a = r + q * 12600 → (12600 : ℤ) ∣ r - v →
      (12600 : ℤ) ∣ a - v := fun a r v q ha hr => by
    rw [show a - v = 12600 * q + (r - v) by linarith only [ha]]
    exact dvd_add (dvd_mul_right _ _) hr
  intro i; fin_cases i
  · exact hstep _ (r0 : ℤ) _ q0
      (by change m 0 = _; rw [hm0]; dsimp only [finalHNF]; push_cast; ring)
      (by change (12600 : ℤ) ∣ _ - p.2 0; dsimp only [unpackVecZ] at hd0
          rw [← u0]; exact Int.dvd_of_emod_eq_zero hd0)
  · exact hstep _ (r1 : ℤ) _ q1
      (by change m 1 = _; rw [hm1]; dsimp only [finalHNF]; push_cast; ring)
      (by change (12600 : ℤ) ∣ _ - p.2 1; dsimp only [unpackVecZ] at hd1
          rw [← u1]; exact Int.dvd_of_emod_eq_zero hd1)
  · exact hstep _ (r2 : ℤ) _ q2
      (by change m 2 = _; rw [hm2]; dsimp only [finalHNF]; push_cast; ring)
      (by change (12600 : ℤ) ∣ _ - p.2 2; dsimp only [unpackVecZ] at hd2
          rw [← u2]; exact Int.dvd_of_emod_eq_zero hd2)
  · exact hstep _ (r3 : ℤ) _ q3
      (by change m 3 = _; rw [hm3]; dsimp only [finalHNF]; push_cast; ring)
      (by change (12600 : ℤ) ∣ _ - p.2 3; dsimp only [unpackVecZ] at hd3
          rw [← u3]; exact Int.dvd_of_emod_eq_zero hd3)

theorem coset_solve (m : Fin 4 → ℤ) (c0 c1 c2 c3 : ℕ)
    (hc0 : c0 < 2) (hc1 : c1 < 2) (hc2 : c2 < 2)
    (hcos : (fun i => (m i : ZMod 2)) = ![(c0 : ZMod 2), (c1 : ZMod 2),
      (c2 : ZMod 2), (c3 : ZMod 2)])
    (hfilts : Stage1AllFiltersHold m)
    (hok : (runSteps stage1Steps [c0 + 16384 * (c1 + 16384 * (c2 + 16384 * c3))]).all
      inStage1Fin = true) :
    ∃ v ∈ knownVectors45 ∪ sieve45Stage1Impostors, ∀ i : Fin 4, (12600 : ℤ) ∣ (m i - v i) :=
  finish_stage1 m _
    (runSteps_sound m hfilts stage1Steps initHNF _ stage1Steps_valid
      (hnf_init_of_coset m c0 c1 c2 c3 hc0 hc1 hc2 hcos))
    hok

theorem stage1AllFiltersHold_of_28 (m : Fin 4 → ℤ)
    (h0 : FilterCond m (stage1OutHNF 0) filt_0) (h1 : FilterCond m (stage1OutHNF 1) filt_1)
    (h2 : FilterCond m (stage1OutHNF 2) filt_2) (h3 : FilterCond m (stage1OutHNF 3) filt_3)
    (h4 : FilterCond m (stage1OutHNF 4) filt_4) (h5 : FilterCond m (stage1OutHNF 5) filt_5)
    (h6 : FilterCond m (stage1OutHNF 6) filt_6) (h7 : FilterCond m (stage1OutHNF 7) filt_7)
    (h8 : FilterCond m (stage1OutHNF 8) filt_8) (h9 : FilterCond m (stage1OutHNF 9) filt_9)
    (h10 : FilterCond m (stage1OutHNF 10) filt_10) (h11 : FilterCond m (stage1OutHNF 11) filt_11)
    (h12 : FilterCond m (stage1OutHNF 12) filt_12) (h13 : FilterCond m (stage1OutHNF 13) filt_13)
    (h14 : FilterCond m (stage1OutHNF 14) filt_14) (h15 : FilterCond m (stage1OutHNF 15) filt_15)
    (h16 : FilterCond m (stage1OutHNF 16) filt_16) (h17 : FilterCond m (stage1OutHNF 17) filt_17)
    (h18 : FilterCond m (stage1OutHNF 18) filt_18) (h19 : FilterCond m (stage1OutHNF 19) filt_19)
    (h20 : FilterCond m (stage1OutHNF 20) filt_20) (h21 : FilterCond m (stage1OutHNF 21) filt_21)
    (h22 : FilterCond m (stage1OutHNF 22) filt_22) (h23 : FilterCond m (stage1OutHNF 23) filt_23)
    (h24 : FilterCond m (stage1OutHNF 24) filt_24) (h25 : FilterCond m (stage1OutHNF 25) filt_25)
    (h26 : FilterCond m (stage1OutHNF 26) filt_26) (h27 : FilterCond m (stage1OutHNF 27) filt_27)
    : Stage1AllFiltersHold m := by
  intro i; fin_cases i <;> dsimp only <;> assumption

end SingmastersConjecture
