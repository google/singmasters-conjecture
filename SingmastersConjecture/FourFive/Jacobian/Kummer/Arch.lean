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

@[expose] public section

namespace SingmastersConjecture

private abbrev P1 := List ℤ
private abbrev P2 := List P1
private abbrev P3 := List P2

private def lEval {α : Type} (ev : α → ℝ) (t : ℝ) : List α → ℝ
  | [] => 0
  | a :: as => ev a + t * lEval ev t as

private def lAdd {α : Type} (add : α → α → α) : List α → List α → List α
  | [], q => q
  | p, [] => p
  | a :: as, b :: bs => add a b :: lAdd add as bs

private def lMul {α : Type} (z : α) (add mul : α → α → α) : List α → List α → List α
  | [], _ => []
  | a :: as, q => lAdd add (q.map (mul a)) (z :: lMul z add mul as q)

private def lAddAt {α : Type} (z : α) (upd : α → α) : ℕ → List α → List α
  | 0, [] => [upd z]
  | 0, a :: as => upd a :: as
  | n + 1, [] => z :: lAddAt z upd n []
  | n + 1, a :: as => a :: lAddAt z upd n as

private def p1Add : P1 → P1 → P1 := lAdd (· + ·)
private def p1Scale (c : ℤ) : P1 → P1 := List.map (c * ·)
private def p1Mul : P1 → P1 → P1 := lMul 0 (· + ·) (· * ·)
private def p2Add : P2 → P2 → P2 := lAdd p1Add
private def p2Scale (c : ℤ) : P2 → P2 := List.map (p1Scale c)
private def p2Mul : P2 → P2 → P2 := lMul [] p1Add p1Mul
private def p3Add : P3 → P3 → P3 := lAdd p2Add
private def p3Scale (c : ℤ) : P3 → P3 := List.map (p2Scale c)
private def p3Mul : P3 → P3 → P3 := lMul [] p2Add p2Mul

private def p3AddMono (a b g : ℕ) (c : ℤ) : P3 → P3 :=
  lAddAt [] (lAddAt [] (lAddAt 0 (· + c) g) b) a

private def p1Eval (z : ℝ) : P1 → ℝ := lEval (Int.cast) z
private def p2Eval (y z : ℝ) : P2 → ℝ := lEval (p1Eval z) y
private def p3Eval (x y z : ℝ) : P3 → ℝ := lEval (p2Eval y z) x
private def p3Zero (p : P3) : Bool := p.all (·.all (·.all (· == 0)))

private lemma lEval_lAdd {α} (ev : α → ℝ) (add : α → α → α) (t : ℝ)
    (h : ∀ a b, ev (add a b) = ev a + ev b) :
    ∀ p q, lEval ev t (lAdd add p q) = lEval ev t p + lEval ev t q
  | [], _ => by simp [lAdd, lEval]
  | _ :: _, [] => by simp [lAdd, lEval]
  | a :: as, b :: bs => by simp [lAdd, lEval, h, lEval_lAdd ev add t h as bs]; ring

private lemma lEval_map {α} (ev : α → ℝ) (f : α → α) (c t : ℝ)
    (h : ∀ a, ev (f a) = c * ev a) : ∀ p, lEval ev t (p.map f) = c * lEval ev t p
  | [] => by simp [lEval]
  | a :: as => by simp [lEval, h, lEval_map ev f c t h as]; ring

private lemma lEval_lMul {α} (ev : α → ℝ) (z : α) (add mul : α → α → α) (t : ℝ)
    (hz : ev z = 0) (ha : ∀ a b, ev (add a b) = ev a + ev b)
    (hm : ∀ a b, ev (mul a b) = ev a * ev b) :
    ∀ p q, lEval ev t (lMul z add mul p q) = lEval ev t p * lEval ev t q
  | [], _ => by simp [lMul, lEval]
  | a :: as, q => by
    simp [lMul, lEval_lAdd ev add t ha, lEval_map ev (mul a) (ev a) t (hm a), lEval, hz,
      lEval_lMul ev z add mul t hz ha hm as q]; ring

private lemma lEval_lAddAt {α} (ev : α → ℝ) (z : α) (upd : α → α) (δ t : ℝ)
    (hz : ev z = 0) (hu : ∀ a, ev (upd a) = ev a + δ) :
    ∀ n p, lEval ev t (lAddAt z upd n p) = lEval ev t p + δ * t ^ n
  | 0, [] => by simp [lAddAt, lEval, hu, hz]
  | 0, _ :: _ => by simp [lAddAt, lEval, hu]; ring
  | n + 1, [] => by
    simp [lAddAt, lEval, hz, lEval_lAddAt ev z upd δ t hz hu n [], pow_succ]; ring
  | n + 1, _ :: _ => by
    simp [lAddAt, lEval, lEval_lAddAt ev z upd δ t hz hu n _, pow_succ]; ring

private lemma lEval_zero {α} (ev : α → ℝ) (iz : α → Bool) (t : ℝ)
    (h : ∀ a, iz a = true → ev a = 0) : ∀ p, p.all iz = true → lEval ev t p = 0
  | [], _ => rfl
  | a :: as, hp => by
    simp only [List.all_cons, Bool.and_eq_true] at hp
    simp [lEval, h a hp.1, lEval_zero ev iz t h as hp.2]

private lemma p1_ev (z : ℝ) :
    (∀ p q, p1Eval z (p1Add p q) = p1Eval z p + p1Eval z q) ∧
    (∀ c p, p1Eval z (p1Scale c p) = c * p1Eval z p) ∧
    (∀ p q, p1Eval z (p1Mul p q) = p1Eval z p * p1Eval z q) :=
  ⟨lEval_lAdd _ _ z (by intro a b; push_cast; rfl),
   fun c => lEval_map _ _ c z (by intro a; push_cast; rfl),
   lEval_lMul _ 0 _ _ z (by simp) (by intro a b; push_cast; rfl) (by intro a b; push_cast; rfl)⟩

private lemma p3_ev (x y z : ℝ) :
    (∀ p q, p3Eval x y z (p3Add p q) = p3Eval x y z p + p3Eval x y z q) ∧
    (∀ c p, p3Eval x y z (p3Scale c p) = c * p3Eval x y z p) ∧
    (∀ p q, p3Eval x y z (p3Mul p q) = p3Eval x y z p * p3Eval x y z q) :=
  have ⟨h1a, h1s, h1m⟩ := p1_ev z
  have h2a := lEval_lAdd _ _ y h1a
  have h2s (c : ℤ) := lEval_map _ _ c y (h1s c)
  have h2m := lEval_lMul _ [] _ _ y rfl h1a h1m
  ⟨lEval_lAdd _ _ x h2a, fun c => lEval_map _ _ c x (h2s c), lEval_lMul _ [] _ _ x rfl h2a h2m⟩

private lemma p3AddMono_ev (x y z : ℝ) (a b g : ℕ) (c : ℤ) (p : P3) :
    p3Eval x y z (p3AddMono a b g c p) = p3Eval x y z p + (c : ℝ) * x ^ a * y ^ b * z ^ g := by
  have h1 : ∀ q, p1Eval z (lAddAt 0 (· + c) g q) = p1Eval z q + (c : ℝ) * z ^ g :=
    lEval_lAddAt _ 0 _ c z (by simp) (by intro t; push_cast; rfl) g
  have h2 : ∀ q, p2Eval y z (lAddAt [] (lAddAt 0 (· + c) g) b q) =
      p2Eval y z q + (c : ℝ) * z ^ g * y ^ b :=
    lEval_lAddAt _ [] _ ((c : ℝ) * z ^ g) y rfl h1 b
  rw [p3AddMono, p3Eval, lEval_lAddAt _ [] _ ((c : ℝ) * z ^ g * y ^ b) x rfl h2 a]
  ring

private lemma p3Zero_ev (x y z : ℝ) (p : P3) (hp : p3Zero p = true) : p3Eval x y z p = 0 :=
  lEval_zero _ _ x (fun _ h2 => lEval_zero _ _ y
    (fun _ h1 => lEval_zero _ _ z (fun a ha => by simp at ha; simp [ha]) _ h1) _ h2) p hp

private def dotR : List ℝ → List ℤ → ℝ
  | [], _ | _, [] => 0
  | x :: xs, c :: cs => (c : ℝ) * x + dotR xs cs

private def quadForm : List ℝ → List (List ℤ) → ℝ
  | [], _ | _, [] => 0
  | x :: xs, (a :: b) :: rs => (a : ℝ) * x * x + 2 * x * dotR xs b + quadForm xs rs
  | _ :: _, [] :: _ => 0

private def schurRow (a d bi : ℤ) : List ℤ → List ℤ → Option (List ℤ)
  | [], [] => some []
  | bj :: bjs, c :: cs =>
    let v := a * c - bi * bj
    if v % d == 0 then
      match schurRow a d bi bjs cs with | some tl => some (v / d :: tl) | none => none
    else none
  | _, _ => none

private def schurTri (a d : ℤ) : List ℤ → List (List ℤ) → Option (List (List ℤ))
  | [], [] => some []
  | bi :: bjs, r :: rs =>
    match schurRow a d bi (bi :: bjs) r, schurTri a d bjs rs with
    | some r', some rs' => some (r' :: rs')
    | _, _ => none
  | _, _ => none

private def bareissPD : ℕ → ℤ → List (List ℤ) → Bool
  | 0, _, [] => true
  | n + 1, d, (a :: b) :: rs =>
    decide (0 < a) && match schurTri a d b rs with | some rs' => bareissPD n a rs' | none => false
  | _, _, _ => false

private lemma schurRow_ev (a d bi : ℤ) :
    ∀ bs r r' xs, schurRow a d bi bs r = some r' →
      (d : ℝ) * dotR xs r' = (a : ℝ) * dotR xs r - (bi : ℝ) * dotR xs bs
  | [], [], r', xs, h => by
    simp only [schurRow, Option.some.injEq] at h; subst h; cases xs <;> simp [dotR]
  | _ :: _, _ :: _, _, [], _ => by simp [dotR]
  | bj :: bjs, c :: cs, r', x :: xs, h => by
    simp only [schurRow] at h; split at h
    · rename_i hmod
      cases htl : schurRow a d bi bjs cs with
      | none => simp [htl] at h
      | some tl =>
        simp only [htl, Option.some.injEq] at h; subst h
        have hdR : (d : ℝ) * (((a * c - bi * bj) / d : ℤ) : ℝ) =
            (a : ℝ) * (c : ℝ) - (bi : ℝ) * (bj : ℝ) := by
          exact_mod_cast Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero (by simpa using hmod))
        have ih := schurRow_ev a d bi bjs cs tl xs htl
        simp only [dotR]; linear_combination x * hdR + ih
    · cases h
  | _ :: _, [], _, _, h | [], _ :: _, _, _, h => by simp [schurRow] at h

private lemma schurTri_ev (a d : ℤ) :
    ∀ b rs rs' xs, schurTri a d b rs = some rs' →
      (d : ℝ) * quadForm xs rs' = (a : ℝ) * quadForm xs rs - (dotR xs b) ^ 2
  | [], [], rs', xs, h => by
    simp only [schurTri, Option.some.injEq] at h; subst h; cases xs <;> simp [quadForm, dotR]
  | _ :: _, _ :: _, _, [], _ => by simp [quadForm, dotR]
  | bi :: bjs, r :: rs, rs', x :: xs, h => by
    simp only [schurTri] at h
    cases hr' : schurRow a d bi (bi :: bjs) r with
    | none => simp [hr'] at h
    | some r' =>
      cases hrs'' : schurTri a d bjs rs with
      | none => simp [hr', hrs''] at h
      | some rs'' =>
        simp only [hr', hrs'', Option.some.injEq] at h; subst h
        cases r with
        | nil => simp [schurRow] at hr'
        | cons c cs =>
          simp only [schurRow] at hr'; split at hr'
          · rename_i hmod
            cases hcs' : schurRow a d bi bjs cs with
            | none => simp [hcs'] at hr'
            | some cs' =>
              simp only [hcs', Option.some.injEq] at hr'; subst hr'
              have hdR : (d : ℝ) * (((a * c - bi * bi) / d : ℤ) : ℝ) =
                  (a : ℝ) * (c : ℝ) - (bi : ℝ) * (bi : ℝ) := by
                exact_mod_cast Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero (by simpa using hmod))
              have hrow := schurRow_ev a d bi bjs cs cs' xs hcs'
              have ih := schurTri_ev a d bjs rs rs'' xs hrs''
              simp only [quadForm, dotR]; linear_combination x * x * hdR + 2 * x * hrow + ih
          · cases hr'
  | _ :: _, [], _, _, h | [], _ :: _, _, _, h => by simp [schurTri] at h

private lemma bareissPD_nonneg :
    ∀ (n : ℕ) (tri : List (List ℤ)) (d : ℤ) (xs : List ℝ),
      0 < d → bareissPD n d tri = true → 0 ≤ quadForm xs tri
  | 0, [], _, xs, _, _ => by cases xs <;> simp [quadForm]
  | _ + 1, _ :: _, _, [], _, _ => by simp [quadForm]
  | n + 1, (a :: b) :: rs, d, x :: xs, hd, hpd => by
    simp only [bareissPD, Bool.and_eq_true, decide_eq_true_eq] at hpd
    rcases hpd with ⟨ha, hmatch⟩
    cases hst : schurTri a d b rs with
    | none => simp [hst] at hmatch
    | some rs' =>
      simp only [hst] at hmatch
      have hev := schurTri_ev a d b rs rs' xs hst
      have ih := bareissPD_nonneg n rs' a xs ha hmatch
      have haR : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
      have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
      have hsub : 0 ≤ (a : ℝ) * quadForm xs rs - (dotR xs b) ^ 2 := by
        rw [← hev]; exact mul_nonneg hdR.le ih
      have hid : (a : ℝ) * quadForm (x :: xs) ((a :: b) :: rs) =
          ((a : ℝ) * x + dotR xs b) ^ 2 + ((a : ℝ) * quadForm xs rs - (dotR xs b) ^ 2) := by
        simp only [quadForm]; ring
      exact nonneg_of_mul_nonneg_right (hid ▸ add_nonneg (sq_nonneg _) hsub) haR
  | 0, _ :: _, _, _, _, hpd | _ + 1, [], _, _, _, hpd | _ + 1, [] :: _, _, _, _, hpd => by
    simp [bareissPD] at hpd

private def mon4 : List (ℕ × ℕ × ℕ) :=
  (List.range 5).flatMap fun a =>
    (List.range (5 - a)).flatMap fun b =>
      (List.range (5 - a - b)).map fun g => (a, b, g)

private def evalM (x y z : ℝ) (m : ℕ × ℕ × ℕ) : ℝ := x ^ m.1 * y ^ m.2.1 * z ^ m.2.2

private def addRowToP3 (m : ℕ × ℕ × ℕ) : List (ℕ × ℕ × ℕ) → List ℤ → P3 → P3
  | m' :: ms, c :: cs, acc =>
    addRowToP3 m ms cs (p3AddMono (m.1 + m'.1) (m.2.1 + m'.2.1) (m.2.2 + m'.2.2) (2 * c) acc)
  | _, _, acc => acc

private def gramToP3 : List (ℕ × ℕ × ℕ) → List (List ℤ) → P3
  | m :: ms, (a :: b) :: rs =>
    p3Add (addRowToP3 m ms b (p3AddMono (2 * m.1) (2 * m.2.1) (2 * m.2.2) a [])) (gramToP3 ms rs)
  | _, _ => []

private lemma addRowToP3_ev (x y z : ℝ) (m : ℕ × ℕ × ℕ) :
    ∀ ms cs acc, p3Eval x y z (addRowToP3 m ms cs acc) =
      p3Eval x y z acc + 2 * evalM x y z m * dotR (ms.map (evalM x y z)) cs
  | [], _, acc => by simp [addRowToP3, dotR]
  | _ :: _, [], acc => by simp [addRowToP3, dotR]
  | m' :: ms, c :: cs, acc => by
    rw [addRowToP3, addRowToP3_ev x y z m ms cs, p3AddMono_ev]
    simp only [List.map_cons, dotR, evalM, pow_add, Int.cast_mul, Int.cast_ofNat]
    ring

private lemma gramToP3_ev (x y z : ℝ) :
    ∀ ms tri, p3Eval x y z (gramToP3 ms tri) = quadForm (ms.map (evalM x y z)) tri
  | [], _ => by simp [gramToP3, p3Eval, lEval, quadForm]
  | _ :: _, [] => by simp [gramToP3, p3Eval, lEval, quadForm]
  | _ :: _, [] :: _ => by simp [gramToP3, p3Eval, lEval, quadForm]
  | m :: ms, (a :: b) :: rs => by
    rw [gramToP3, (p3_ev x y z).1, addRowToP3_ev, p3AddMono_ev, gramToP3_ev x y z ms rs]
    have hnil : p3Eval x y z [] = 0 := rfl
    rw [hnil]; simp only [List.map_cons, quadForm, evalM, two_mul, pow_add]; ring

private def archK : P3 :=
  [[[0,0,0,0,1],[0,0,-2],[1]],[[0,-4,0,10],[0,10],[0,-16],[-20]],[[0,0,33],[-8,20]],[[-20,40],
    [100]],[[16]]]

private def archD2 : P3 :=
  [[[0,0,4,0,20],[4,0,-60],[0,0,16],[16,40]],[[0,-60,0,164],[0,64,160],[40,-240],[-400]],[[16,-80,
    480],[-240,1000],[64]],[[-600,656],[2320]],[[720]]]

private def archD3 : P3 :=
  [[[0,4,0,-20],[0,0,0,32],[0,-16,60],[-40]],[[0,0,-32,-80],[-16,-120,80],[0,600],[64]],[[-60,80,
    -600],[600,-128],[-160]],[[128,-1320],[-1120]],[[-800]]]

private def archD4 : P3 :=
  [[[1,0,10,0,17],[0,0,-48,-40],[0,-80,40],[0,200],[16]],[[0,0,-40,80],[40,-80,200],[-200]],[[40,
    -400,192],[-192,1320],[560]],[[-1000,1120],[1600]],[[2272]]]

private def archQ : P3 :=
  [[[-186,-46,-480,-56,-74],[3164,1796,204,230],[-736,652,-716],[1192,2894],[-5268]],[[940,-1112,
    -388,-178],[6088,1388,764],[620,-1856],[6064]],[[714,266,-160],[5504,2444],[-896]],[[3408,
    -1296],[5408]],[[10112]]]

set_option maxHeartbeats 2000000 in
-- 630-entry 35x35 symmetric integer Gram matrix literal.
private def archG : List (List ℤ) :=
  [[40,0,405,-58,776,0,18,-2185,-1431,100,-3109,1842,-203,8000,636,0,-457,-1710,3822,1598,-3138,
    9245,-7512,190,-2275,1216,-16039,8373,-6963,57660,21232,-43034,43273,73781,91264],[918,58,
    -3899,31,-18,-191,-394,5709,-34,-4199,11632,-7262,1715,218,85,-134,-6578,-15399,-2472,-23341,
    15983,-3473,115380,14533,-11378,12643,-114786,115763,-17372,-23507,22991,-243309,-211318,
    -136728],[8256,-8,23635,2958,-426,-69281,-19328,-777,-38334,31938,11633,126671,7957,-168,
    -45485,-19368,165541,19841,10486,218822,-64510,-183255,-307849,32230,-255251,464713,-279475,
    1402495,322074,-949092,1046864,2553121,1644866],[19450,28,285,288,-64,-30733,-507,15735,
    -57683,37783,543,-402,-173,-167,31414,76927,14799,114159,-76136,109,-577634,-61768,55681,
    -76101,576929,-581221,124245,149485,-126010,1267673,1075697,767817],[90738,13606,-762,-269731,
    -32755,-122,-65533,94292,61147,315483,15354,22,-229475,-32293,695499,29781,179527,776741,
    -9270,-920878,-1538845,95847,-633229,1999974,-1082870,4914988,702320,-3119792,3435301,
    10209746,4612935],[3058,-674,-41201,-585,-1379,-666,10647,10775,27856,709,322,-40083,932,
    111766,-2080,39856,107190,26756,-166103,-267440,12377,-54044,329931,-174328,675940,46512,
    -407568,462031,1567315,503316],[1014,2738,-1176,950,-765,-1388,1126,1004,-66,-41,3920,-334,
    -6405,-717,-707,-6705,-3083,3892,17183,3120,-3691,-14574,2621,-27812,6885,14881,-899,-69106,
    5996],[803956,92400,508,185552,-276409,-183972,-917762,-44176,-75,690975,90826,-2075155,
    -81671,-548631,-2304447,1507,2769526,4615453,-281473,1836631,-5974687,3221491,-14563251,
    -2025847,9201425,-10149940,-30407236,-13510571],[126244,1359,127391,15230,-61034,-384698,
    -28588,825,25,27970,-277153,-101319,-30762,-260469,383436,919098,104918,-168406,889492,
    -1292978,1293126,-2733566,-1313968,2120557,-4176539,-4805928,-5580034],[4026,1194,-52,-1305,
    -1836,95,-478,-3493,-1890,-1213,2467,5076,6034,-1401,-297,-9075,-5159,77,-9349,21872,16215,
    -14109,1195,-29661,23665,-16396],[319434,-200628,31175,-766160,-59445,-1435,3509,178066,
    -248178,-138730,396129,-831745,763590,-463571,-35384,-100482,1467595,-279086,269429,-4976467,
    -2016697,3734897,-3261862,-5320376,-8064857],[300820,-65844,504748,32936,1577,-182987,-169153,
    429551,30101,-301502,1103900,-257646,1001457,-1052802,-44756,-785562,120272,619133,5236415,
    821086,-3402468,370303,7001781,4280079],[131030,120885,0,-1132,-179628,62412,650976,23611,
    425215,330339,123305,-1863988,-1350222,171345,-383036,2595376,-1871256,3274506,491368,
    -2034560,4483587,9175399,3652339],[2222768,153600,493,-456372,-383351,2018485,379319,-278622,
    3135615,-1616248,-1839969,-3060599,503834,-4448775,5509772,-3695261,20290790,5850998,
    -14167119,15771405,33061334,27282649],[12280,80,-9498,-30303,80186,28978,-54656,174683,
    -143138,-24605,-52680,28639,-305657,195239,-163469,1119634,415744,-823264,891675,1482999,
    1768759],[1408,-1423,475,-1357,-3086,-3600,1277,857,13061,-1870,-6826,3927,-12153,7656,-2769,
    -7682,2756,-28867,-9663,-12065],[697576,-44,-1885208,7373,-735015,-1843520,-449314,2774282,
    4608132,-171487,915915,-5521506,2761503,-11513858,-732912,6887717,-7563034,-26707344,
    -8295373],[130584,-29289,-57198,332684,-505625,385707,-925632,-98149,12501,653477,554248,
    -569650,-2334067,-835552,1728198,-124261,-1351870,-3136719],[5782610,193747,2162853,5495653,
    491952,-9851512,-12866644,892529,-4360461,18159044,-10626385,37038918,4780571,-23241349,
    30033796,83471318,34401017],[113602,-57145,304076,-404651,-422764,-510,109711,-838848,768559,
    -774674,2512522,1198113,-1974770,3076393,3617912,4890328],[1808672,729430,1247383,-6380871,
    -5288214,377826,79394,8599916,-5620103,7927171,-402819,-4269183,11325065,28764198,4638182],
    [7154592,-696244,-5095514,-12041791,647630,-5987932,14270825,-6932192,42911743,6720661,
    -27525760,25835364,82276517,40827976],[2258440,-1810901,-3058419,-237866,3225220,1831325,
    -7677,-5036219,-4846167,4954990,-5753201,2396876,-16326728],[28446548,20268480,-2438097,
    5978916,-39373861,28405319,-49802291,-7445757,31331082,-68244737,-138960966,-56068456],
    [31066560,-1427905,6400059,-38759580,20361208,-77302536,-5406479,46552545,-54558967,
    -181955310,-57814937],[350600,-1230618,3559837,-2826723,5969768,1703162,-4120155,7900936,
    13352662,8740278],[9253904,-13359608,9664942,-41188467,-12339788,28992289,-36640912,-70624186,
    -57703848],[63298202,-41249585,107952326,15668916,-68263217,108837151,260660791,110091076],
    [30352168,-62043250,-12590584,40692958,-78729917,-154088495,-77206067],[276474130,48720916,
    -179321899,205083649,553618569,286880671],[17283694,-35276905,48171079,80276505,75690832],
    [118238772,-137574280,-351015469,-196841344],[226677368,449252257,263324288],[1216729312,
    537665536],[377866232]]

private def archK8 : P3 :=
  p3AddMono 8 0 0 1 (p3AddMono 0 8 0 1 (p3AddMono 0 0 8 1 (p3AddMono 0 0 0 1 [])))

private def archLHS : P3 :=
  p3Add (p3Scale 8 (p3Add (p3Scale 24 (p3Mul archD2 archD2))
    (p3Add (p3Scale 6 (p3Mul archD3 archD3))
      (p3Add (p3Scale 6 (p3Mul archD4 archD4)) (p3Scale (-1) archK8)))))
    (p3Scale (-1) (p3Mul archQ archK))

set_option maxHeartbeats 2000000 in
-- Degree-8 3-variable polynomial identity checked by kernel reduction.
private lemma arch_cert_eq :
    p3Zero (p3Add archLHS (p3Scale (-1) (gramToP3 mon4 archG))) = true := rfl

set_option maxHeartbeats 4000000 in
-- 35x35 fraction-free Bareiss positive-definiteness check by kernel reduction.
private lemma arch_cert_pd : bareissPD 35 1 archG = true := rfl

private lemma arch_aff_nonneg (x y z : ℝ) :
    0 ≤ 8 * (24 * rkummerDelta2R45 ![x, y, z, 1] ^ 2 +
      6 * rkummerDelta3R45 ![x, y, z, 1] ^ 2 + 6 * rkummerDelta4R45 ![x, y, z, 1] ^ 2 -
      (x ^ 8 + y ^ 8 + z ^ 8 + 1)) - p3Eval x y z archQ * rkummerQuarticR45 ![x, y, z, 1] := by
  have ⟨h3a, h3s, h3m⟩ := p3_ev x y z
  have h0 := p3Zero_ev x y z _ arch_cert_eq
  rw [h3a, h3s, gramToP3_ev] at h0
  have hpd := bareissPD_nonneg 35 archG 1 (mon4.map (evalM x y z)) (by omega) arch_cert_pd
  have hbr : p3Eval x y z archK = rkummerQuarticR45 ![x, y, z, 1] ∧
      p3Eval x y z archD2 = rkummerDelta2R45 ![x, y, z, 1] ∧
      p3Eval x y z archD3 = rkummerDelta3R45 ![x, y, z, 1] ∧
      p3Eval x y z archD4 = rkummerDelta4R45 ![x, y, z, 1] := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      (simp only [archK, archD2, archD3, archD4, p3Eval, p2Eval, p1Eval, lEval,
        rkummerQuarticR45, rkummerDelta2R45, rkummerDelta3R45, rkummerDelta4R45,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]; ring)
  have hK8 : p3Eval x y z archK8 = x ^ 8 + y ^ 8 + z ^ 8 + 1 := by
    dsimp only [archK8]
    rw [p3AddMono_ev, p3AddMono_ev, p3AddMono_ev, p3AddMono_ev]
    simp only [p3Eval, lEval, Int.cast_one]; ring
  have hlhs : p3Eval x y z archLHS =
      8 * (24 * rkummerDelta2R45 ![x, y, z, 1] ^ 2 +
        6 * rkummerDelta3R45 ![x, y, z, 1] ^ 2 + 6 * rkummerDelta4R45 ![x, y, z, 1] ^ 2 -
        (x ^ 8 + y ^ 8 + z ^ 8 + 1)) - p3Eval x y z archQ * rkummerQuarticR45 ![x, y, z, 1] := by
    simp only [archLHS, h3a, h3s, h3m, hbr.1, hbr.2.1, hbr.2.2.1, hbr.2.2.2, hK8]
    push_cast; ring
  rw [hlhs] at h0; push_cast at h0; linarith

private lemma rkummer_hom (k : Fin 4 → ℝ) (t : ℝ) :
    rkummerQuarticR45 (fun i => t * k i) = t ^ 4 * rkummerQuarticR45 k ∧
    rkummerDelta2R45 (fun i => t * k i) = t ^ 4 * rkummerDelta2R45 k ∧
    rkummerDelta3R45 (fun i => t * k i) = t ^ 4 * rkummerDelta3R45 k ∧
    rkummerDelta4R45 (fun i => t * k i) = t ^ 4 * rkummerDelta4R45 k := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    (simp only [rkummerQuarticR45, rkummerDelta2R45, rkummerDelta3R45, rkummerDelta4R45]; ring)

private def p3EvalHom (d : ℕ) (p : P3) (k : Fin 4 → ℝ) : ℝ :=
  (p.zipIdx.map fun (p2, a) =>
    (p2.zipIdx.map fun (p1, b) =>
      (p1.zipIdx.map fun (c, g) =>
        (c : ℝ) * k 0 ^ a * k 1 ^ b * k 2 ^ g * k 3 ^ (d - a - b - g)).sum).sum).sum

private lemma archQ_hom (k : Fin 4 → ℝ) (ht : k 3 ≠ 0) :
    p3EvalHom 4 archQ k = k 3 ^ 4 * p3Eval (k 0 / k 3) (k 1 / k 3) (k 2 / k 3) archQ := by
  simp only [archQ, p3EvalHom, p3Eval, p2Eval, p1Eval, lEval, List.zipIdx, List.map, List.sum_cons,
    List.sum_nil, Int.cast_ofNat, Int.cast_neg]
  field_simp [ht]; ring

theorem j45_kummer_archimedean_lower_bound (k : Fin 4 → ℝ)
    (hk : rkummerQuarticR45 k = 0) :
    (1 / 6 : ℝ) * (max (max |k 0| |k 1|) (max |k 2| |k 3|)) ^ 4 ≤
      max (max |rkummerDelta1R45 k| |rkummerDelta2R45 k|)
        (max |rkummerDelta3R45 k| |rkummerDelta4R45 k|) := by
  let F : (Fin 4 → ℝ) → ℝ := fun v =>
    8 * (24 * rkummerDelta2R45 v ^ 2 + 6 * rkummerDelta3R45 v ^ 2 + 6 * rkummerDelta4R45 v ^ 2 -
      (v 0 ^ 8 + v 1 ^ 8 + v 2 ^ 8 + v 3 ^ 8)) - p3EvalHom 4 archQ v * rkummerQuarticR45 v
  have hF_nz : ∀ v : Fin 4 → ℝ, v 3 ≠ 0 → 0 ≤ F v := by
    intro v hv3
    let u : Fin 4 → ℝ := ![v 0 / v 3, v 1 / v 3, v 2 / v 3, 1]
    have hv_eq : (fun i => v 3 * u i) = v := by
      ext i; fin_cases i <;> simp [u, mul_div_cancel₀ _ hv3]
    have ⟨hKq, hD2, hD3, hD4⟩ := rkummer_hom u (v 3)
    rw [hv_eq] at hKq hD2 hD3 hD4
    have hq := archQ_hom v hv3
    have haff := arch_aff_nonneg (v 0 / v 3) (v 1 / v 3) (v 2 / v 3)
    have hF_eq : F v = v 3 ^ 8 * (8 * (24 * rkummerDelta2R45 u ^ 2 + 6 * rkummerDelta3R45 u ^ 2 +
        6 * rkummerDelta4R45 u ^ 2 - ((v 0 / v 3) ^ 8 + (v 1 / v 3) ^ 8 + (v 2 / v 3) ^ 8 + 1)) -
        p3Eval (v 0 / v 3) (v 1 / v 3) (v 2 / v 3) archQ * rkummerQuarticR45 u) := by
      dsimp only [F]
      rw [hq, hKq, hD2, hD3, hD4]
      field_simp [hv3]
    rw [hF_eq]
    exact mul_nonneg (by positivity) haff
  have hFk : 0 ≤ F k := by
    by_cases hk3 : k 3 = 0
    · let g : ℝ → ℝ := fun t => F ![k 0, k 1, k 2, t]
      have hcont : Continuous g := by
        dsimp only [g, F, rkummerDelta2R45, rkummerDelta3R45, rkummerDelta4R45, rkummerQuarticR45,
          p3EvalHom, archQ]
        simp only [List.zipIdx, List.map, List.sum_cons, List.sum_nil,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        fun_prop
      have htend : Filter.Tendsto (fun n : ℕ => g (1 / ((n : ℝ) + 1))) Filter.atTop (nhds (g 0)) :=
        hcont.continuousAt.tendsto.comp tendsto_one_div_add_atTop_nhds_zero_nat
      have hge : 0 ≤ g 0 := ge_of_tendsto' htend fun n =>
        hF_nz _ (by simp only [Matrix.cons_val]; positivity)
      have hkeq : k = ![k 0, k 1, k 2, 0] := by ext i; fin_cases i <;> simp [hk3]
      rwa [hkeq]
    · exact hF_nz k hk3
  have hsos : k 0 ^ 8 + k 1 ^ 8 + k 2 ^ 8 + k 3 ^ 8 ≤
      24 * rkummerDelta2R45 k ^ 2 + 6 * rkummerDelta3R45 k ^ 2 + 6 * rkummerDelta4R45 k ^ 2 := by
    dsimp only [F] at hFk; rw [hk, mul_zero, sub_zero] at hFk; linarith
  set A : ℝ := max (max |k 0| |k 1|) (max |k 2| |k 3|)
  set B : ℝ := max (max |rkummerDelta1R45 k| |rkummerDelta2R45 k|)
    (max |rkummerDelta3R45 k| |rkummerDelta4R45 k|)
  have hpow8 : ∀ x : ℝ, (|x| ^ 4) ^ 2 = x ^ 8 := fun x => by
    calc (|x| ^ 4) ^ 2 = (|x| ^ 2) ^ 4 := by ring
      _ = (x ^ 2) ^ 4 := by rw [sq_abs]
      _ = x ^ 8 := by ring
  have hA8 : (A ^ 4) ^ 2 ≤ k 0 ^ 8 + k 1 ^ 8 + k 2 ^ 8 + k 3 ^ 8 := by
    have hA_mem : A = |k 0| ∨ A = |k 1| ∨ A = |k 2| ∨ A = |k 3| := by
      rcases max_choice (max |k 0| |k 1|) (max |k 2| |k 3|) with h | h <;> rw [show A = _ from h]
      · rcases max_choice |k 0| |k 1| with h' | h' <;> simp [h']
      · rcases max_choice |k 2| |k 3| with h' | h' <;> simp [h']
    rcases hA_mem with h | h | h | h <;> rw [h, hpow8] <;>
      linarith [show 0 ≤ k 0 ^ 8 by positivity, show 0 ≤ k 1 ^ 8 by positivity,
        show 0 ≤ k 2 ^ 8 by positivity, show 0 ≤ k 3 ^ 8 by positivity]
  have hsq : ∀ x : ℝ, |x| ≤ B → x ^ 2 ≤ B ^ 2 := fun x hx => by
    rw [← sq_abs x]; exact pow_le_pow_left₀ (abs_nonneg _) hx 2
  have h2sq := hsq _ ((le_max_right _ _).trans (le_max_left _ _))
  have h3sq := hsq _ ((le_max_left _ _).trans (le_max_right _ _))
  have h4sq := hsq _ ((le_max_right _ _).trans (le_max_right _ _))
  have hB_nn : 0 ≤ B := (abs_nonneg _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have h_le : A ^ 4 ≤ 6 * B := le_of_sq_le_sq (by linarith) (by linarith)
  linarith

end SingmastersConjecture
