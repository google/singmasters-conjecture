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
public import SingmastersConjecture.FourFive.Jacobian.Kummer.SharedRoot.Defs

@[expose] public section

namespace SingmastersConjecture

abbrev sr03_HP1 := List ℤ
abbrev sr03_HP2 := List sr03_HP1
abbrev sr03_HP3 := List sr03_HP2
abbrev sr03_HP4 := List sr03_HP3
abbrev sr03_HP5 := List sr03_HP4

def sr03_Add1 : sr03_HP1 → sr03_HP1 → sr03_HP1
  | [], q => q
  | p, [] => p
  | a :: as, b :: bs => (a + b) :: sr03_Add1 as bs

def sr03_Scale1 (c : ℤ) : sr03_HP1 → sr03_HP1
  | [] => []
  | a :: as => (c * a) :: sr03_Scale1 c as

def sr03_Mul1 : sr03_HP1 → sr03_HP1 → sr03_HP1
  | [], _ => []
  | _, [] => []
  | [a], q => if a == 0 then [] else sr03_Scale1 a q
  | a :: as, q =>
    if a == 0 then 0 :: sr03_Mul1 as q
    else sr03_Add1 (sr03_Scale1 a q) (0 :: sr03_Mul1 as q)

def sr03_lAdd {α : Type} (addS : α → α → α) : List α → List α → List α
  | [], q => q
  | p, [] => p
  | a :: as, b :: bs => addS a b :: sr03_lAdd addS as bs

def sr03_lScale {α : Type} (scS : ℤ → α → α) (c : ℤ) : List α → List α := List.map (scS c)

def sr03_lMul {α : Type} (z : α) (addS : α → α → α) (mulS : α → α → α) : List α → List α → List α
  | [], _ => []
  | _, [] => []
  | [a], q => q.map (mulS a)
  | a :: as, q => sr03_lAdd addS (q.map (mulS a)) (z :: sr03_lMul z addS mulS as q)

def sr03_Add2 := sr03_lAdd sr03_Add1
def sr03_Scale2 := sr03_lScale sr03_Scale1
def sr03_Mul2 := sr03_lMul ([] : sr03_HP1) sr03_Add1 sr03_Mul1
def sr03_Add3 := sr03_lAdd sr03_Add2
def sr03_Scale3 := sr03_lScale sr03_Scale2
def sr03_Mul3 := sr03_lMul ([] : sr03_HP2) sr03_Add2 sr03_Mul2
def sr03_Add4 := sr03_lAdd sr03_Add3
def sr03_Scale4 := sr03_lScale sr03_Scale3
def sr03_Mul4 := sr03_lMul ([] : sr03_HP3) sr03_Add3 sr03_Mul3
def sr03_Add5 := sr03_lAdd sr03_Add4
def sr03_Scale5 := sr03_lScale sr03_Scale4
def sr03_Mul5 := sr03_lMul ([] : sr03_HP4) sr03_Add4 sr03_Mul4

def sr03_Zero1 (l : sr03_HP1) : Bool := l.all (· == 0)
def sr03_Zero2 (l : sr03_HP2) : Bool := l.all sr03_Zero1
def sr03_Zero3 (l : sr03_HP3) : Bool := l.all sr03_Zero2
def sr03_Zero4 (l : sr03_HP4) : Bool := l.all sr03_Zero3
def sr03_Zero5 (l : sr03_HP5) : Bool := l.all sr03_Zero4

def sr03_Ev1 (r : ℚ) : sr03_HP1 → ℚ
  | [] => 0
  | a :: as => (a : ℚ) + r * sr03_Ev1 r as

def sr03_lEv {α : Type} (evS : α → ℚ) (x : ℚ) : List α → ℚ
  | [] => 0
  | a :: as => evS a + x * sr03_lEv evS x as

def sr03_Ev2 (r h2 : ℚ) : sr03_HP2 → ℚ := sr03_lEv (sr03_Ev1 r) h2
def sr03_Ev3 (r h1 h2 : ℚ) : sr03_HP3 → ℚ := sr03_lEv (sr03_Ev2 r h2) h1
def sr03_Ev4 (r h1 h2 y4 : ℚ) : sr03_HP4 → ℚ := sr03_lEv (sr03_Ev3 r h1 h2) y4
def sr03_Ev5 (r h1 h2 x4 y4 : ℚ) : sr03_HP5 → ℚ := sr03_lEv (sr03_Ev4 r h1 h2 y4) x4

def sr03_pFr1 : sr03_HP5 := [[[[[5,4,0,-5,0,1]]]]]
def sr03_pH1 : sr03_HP5 := [[[[],[[1]]]]]
def sr03_pH2 : sr03_HP5 := [[[[[],[1]]]]]
def sr03_pHdiff : sr03_HP5 := [[[[[],[-1]],[[1]]]]]
def sr03_pU1 : sr03_HP5 := [[[[[0,1]],[[1]]]]]
def sr03_pU2 : sr03_HP5 := [[[[[0,1],[1]]]]]
def sr03_pE1 : sr03_HP5 := [[[[[0,4],[1]],[[1]]]]]
def sr03_pE2 : sr03_HP5 := [[[[[0,0,6],[0,3]],[[0,3],[1]]]]]
def sr03_pC3n : sr03_HP5 := [[[[[],[0,0,-1]],[[0,0,1]]],[[[1]]]],[[[[-1]]]]]
def sr03_pC2n : sr03_HP5 := [[[[[],[0,5,0,-1]],[[0,-5,0,1]]],[[[0,-3]],[[-1]]]],[[[[0,3],[1]]]]]
def sr03_pC1n : sr03_HP5 := [[[[[],[-4,0,5]],[[4,0,-5]]],[[[0,0,3]],[[0,2]]]],[[[[0,0,-3],[0,-2]]]]]
def sr03_pT1 : sr03_HP5 :=
  [[[[],[[0,0,0,0,-25,0,11],[],[0,0,0,0,-1]],[[0,0,0,-5,0,4],[0,0,0,0,1]]],[[],[[],[0,0,1]],[[0,0,
  -1]]]],[[[],[[],[0,0,-1]]]]]
def sr03_pT2 : sr03_HP5 :=
  [[[[[],[],[0,0,0,5,0,-4]],[[0,0,21]]],[[],[[0,5,0,-4]]]],[[[[],[],[0,0,1]],[[0,5,0,-4]]],[[],
  [[1]]]]]
def sr03_pT3 : sr03_HP5 :=
  [[[[[],[0,0,-21,0,25,0,-11]]],[[[],[0,-5,0,4]]]],[[[[],[0,-5,0,4]]],[[[],[-1]]]]]
def sr03_pT4 : sr03_HP5 := [[[],[[[-4,0,15,0,-5]]]],[[[[4,0,-15,0,5]]]]]
def sr03_pG1x : sr03_HP5 := [[[[[4,0,-15,0,5]],[[0,-15,0,10]],[[-5,0,10]],[[0,5]],[[1]]]]]
def sr03_pG1y : sr03_HP5 := [[[[[4,0,-15,0,5],[0,-15,0,10],[-5,0,10],[0,5],[1]]]]]
def sr03_pB1sq : sr03_HP5 := [[[[[0,-10,0,6]],[[-5,0,9]],[[0,5]],[[1]]]],[[[[1]]]]]
def sr03_pD1sq : sr03_HP5 := [[[[[0,-10,0,6],[-5,0,9],[0,5],[1]]],[[[1]]]]]
def sr03_pX0 : sr03_HP5 := [[[[[1]]]]]
def sr03_pX1 : sr03_HP5 := [[[[[0,2]],[[1]]]]]
def sr03_pX2 : sr03_HP5 := [[[[[0,0,1]],[[0,1]]]]]
def sr03_pX3 : sr03_HP5 := [[],[[[[1]]]]]
def sr03_pY0 : sr03_HP5 := [[[[[1]]]]]
def sr03_pY1 : sr03_HP5 := [[[[[0,2],[1]]]]]
def sr03_pY2 : sr03_HP5 := [[[[[0,0,1],[0,1]]]]]
def sr03_pY3 : sr03_HP5 := [[[],[[[1]]]]]

def sr03_pKx : sr03_HP5 :=
  [[[[[16,200,40,-120,-31,0,10,0,1]],[[100,40,-180,-62,0,30,0,4]],[[0,-100,-47,0,30,0,6]],[[-20,
  -16,0,10,0,4]],[[0,0,0,0,1]]]],[[[[-20,-16,0,20,0,-4]],[[-8,0,30,0,-10]],[[0,10,0,-8]],[[0,0,
  -2]]]],[[[],[],[[1]]]]]
def sr03_pKy : sr03_HP5 :=
  [[[[[16,200,40,-120,-31,0,10,0,1],[100,40,-180,-62,0,30,0,4],[0,-100,-47,0,30,0,6],[-20,-16,0,
  10,0,4],[0,0,0,0,1]]],[[[-20,-16,0,20,0,-4],[-8,0,30,0,-10],[0,10,0,-8],[0,0,-2]]],[[[],[],
  [1]]]]]
def sr03_pZi : sr03_HP5 :=
  [[[[[],[],[0,0,0,0,1]],[[],[0,0,0,0,-2]],[[0,0,0,0,1]]],[[[],[0,0,-2]],[[0,0,2]]],[[[1]]]],
  [[[[],[0,0,2]],[[0,0,-2]]],[[[-2]]]],[[[[1]]]]]
def sr03_pZ4 : sr03_HP5 :=
  [[[[[],[],[2000,2400,3040,0,-295,-1600,-650,-80,255,0,90,0,9],[0,1200,1420,368,-1100,-590,-140,
  106,0,90,0,12],[0,0,0,0,0,-60,-23,0,20,0,4]],[[],[-4000,-4800,-6080,0,590,3200,1300,160,-510,0,
  -180,0,-18],[0,-1200,-1420,-368,1100,590,140,-106,0,-90,0,-12],[400,640,256,-400,-320,0,42,0,30,
  0,6],[0,0,0,0,-20,-16,0,10,0,4]],[[2000,2400,3040,0,-295,-1600,-650,-80,255,0,90,0,9],[0,-1200,
  -1420,-368,1100,590,140,-106,0,-90,0,-12],[-800,-1280,-512,800,640,120,-38,0,-100,0,-20],[0,0,0,
  0,20,16,0,-10,0,-4],[0,0,0,0,0,0,0,0,1]],[[0,1200,1420,368,-1100,-590,-140,106,0,90,0,12],[400,
  640,256,-400,-320,0,42,0,30,0,6],[0,0,0,0,20,16,0,-10,0,-4],[0,0,0,0,0,0,0,0,-2]],[[0,0,0,0,0,
  -60,-23,0,20,0,4],[0,0,0,0,-20,-16,0,10,0,4],[0,0,0,0,0,0,0,0,1]]],[[[],[0,-520,-248,400,10,
  -600,64,0,100,0,-10],[0,0,-400,-150,120,260,0,-60,0,-24],[0,0,0,120,46,0,-40,0,-8]],[[0,520,248,
  -400,-10,600,-64,0,-100,0,10],[160,128,800,60,-720,-508,0,260,0,32],[0,-200,-160,-160,88,0,60,0,
  -12],[0,0,40,32,0,-20,0,-8]],[[-160,-128,-400,90,600,248,0,-200,0,-8],[0,400,320,-120,-370,0,50,
  0,42],[0,0,-80,-64,0,50,0,8],[0,0,0,0,0,0,-2]],[[0,-200,-160,160,236,0,-70,0,-22],[0,0,40,32,0,
  -40,0,8],[0,0,0,0,0,0,4]],[[0,0,0,0,0,10,0,-8],[0,0,0,0,0,0,-2]]],[[[16,200,40,-120,-31,0,10,0,
  1],[-100,-40,180,62,0,-30,0,-4],[0,-60,-23,0,20,0,4]],[[100,40,-180,-62,0,30,0,4],[0,160,70,0,
  -50,0,-10],[-20,-16,0,10,0,4]],[[0,-100,-47,0,30,0,6],[40,32,0,-20,0,-8],[0,0,0,0,1]],[[-20,-16,
  0,10,0,4],[0,0,0,0,-2]],[[0,0,0,0,1]]]],[[[[],[0,520,248,-400,-10,600,-64,0,-100,0,10],[-160,
  -128,-400,90,600,248,0,-200,0,-8],[0,-200,-160,160,236,0,-70,0,-22],[0,0,0,0,0,10,0,-8]],[[0,
  -520,-248,400,10,-600,64,0,100,0,-10],[160,128,800,60,-720,-508,0,260,0,32],[0,400,320,-120,
  -370,0,50,0,42],[0,0,40,32,0,-40,0,8],[0,0,0,0,0,0,-2]],[[0,0,-400,-150,120,260,0,-60,0,-24],[0,
  -200,-160,-160,88,0,60,0,-12],[0,0,-80,-64,0,50,0,8],[0,0,0,0,0,0,4]],[[0,0,0,120,46,0,-40,0,
  -8],[0,0,40,32,0,-20,0,-8],[0,0,0,0,0,0,-2]]],[[[-32,-400,-80,240,62,0,-20,0,-2],[],[0,0,84,0,
  -100,0,44],[0,0,0,-20,0,16]],[[],[0,0,-168,0,200,0,-88],[0,0,0,20,0,-16],[0,0,0,0,4]],[[0,0,84,
  0,-100,0,44],[0,0,0,20,0,-16],[0,0,0,0,-8]],[[0,0,0,-20,0,16],[0,0,0,0,4]]],[[[],[8,0,-30,0,10],
  [0,10,0,-8]],[[-8,0,30,0,-10],[0,-20,0,16],[0,0,-2]],[[0,10,0,-8],[0,0,4]],[[0,0,-2]]]],[[[[16,
  200,40,-120,-31,0,10,0,1],[100,40,-180,-62,0,30,0,4],[0,-100,-47,0,30,0,6],[-20,-16,0,10,0,4],
  [0,0,0,0,1]],[[-100,-40,180,62,0,-30,0,-4],[0,160,70,0,-50,0,-10],[40,32,0,-20,0,-8],[0,0,0,0,
  -2]],[[0,-60,-23,0,20,0,4],[-20,-16,0,10,0,4],[0,0,0,0,1]]],[[[],[-8,0,30,0,-10],[0,10,0,-8],[0,
  0,-2]],[[8,0,-30,0,10],[0,-20,0,16],[0,0,4]],[[0,10,0,-8],[0,0,-2]]],[[[],[],[1]],[[],[-2]],
  [[1]]]]]
def sr03_pWi : sr03_HP5 := [[[[[],[],[1]],[[],[-2]],[[1]]]]]
def sr03_pW3 : sr03_HP5 :=
  [[[[[200,320,128,-400,-320,80,264,0,-80,0,8],[80,64,-300,-320,100,396,0,-160,0,20],[0,-100,-80,
  80,164,0,-100,0,16],[0,0,20,16,0,-20,0,4]],[[80,64,-300,-320,100,396,0,-160,0,20],[16,-200,-280,
  120,561,0,-310,0,49],[-50,-60,90,213,0,-185,0,38],[0,20,20,0,-35,0,9]],[[0,-100,-80,80,164,0,
  -100,0,16],[-50,-60,90,213,0,-185,0,38],[0,60,73,0,-100,0,28],[10,8,0,-15,0,6]],[[0,0,20,16,0,
  -20,0,4],[0,20,20,0,-35,0,9],[10,8,0,-15,0,6],[0,0,0,0,1]]],[[[],[],[-10,-8,0,10,0,-2]],[[],[],
  [-4,0,15,0,-5]],[[],[],[0,5,0,-4]],[[],[],[0,0,-1]]]],[[[],[],[[-10,-8,0,10,0,-2],[-4,0,15,0,
  -5],[0,5,0,-4],[0,0,-1]]],[[],[],[[],[],[1]]]]]
def sr03_pLam : sr03_HP5 := [[[[[],[],[5,4,0,-5,0,1]],[[],[-10,-8,0,10,0,-2]],[[5,4,0,-5,0,1]]]]]
def sr03_pBi : sr03_HP5 :=
  [[[[[250,128,600,80,40,32,0,-20],[32,300,60,40,40,0,-35],[0,0,20,16,0,-15]],[[32,300,60,40,40,0,
  -35],[100,40,40,48,0,-60],[0,20,20,0,-25]],[[0,0,20,16,0,-15],[0,20,20,0,-25],[10,8,0,-10]]],
  [[[-20,-80,-24,0,5,0,2],[-10,-8,0,5,0,2]],[[-30,-16,0,5,0,4],[-4,0,5,0,4]],[[0,0,0,0,2],[0,0,0,
  2]]]],[[[[-20,-80,-24,0,5,0,2],[-30,-16,0,5,0,4],[0,0,0,0,2]],[[-10,-8,0,5,0,2],[-4,0,5,0,4],[0,
  0,0,2]]],[[[0,0,0,-4],[0,0,-3]],[[0,0,-3],[0,-2]]],[[[1]]]],[[],[[[1]]]]]
def sr03_pQx : sr03_HP5 :=
  [[[[[],[100,40,-220,-94,0,70,0,-4],[0,-260,-133,0,140,0,-4],[-80,-64,0,60],[0,0,0,0,1]],[[-100,
  -40,220,94,0,-70,0,4],[0,320,156,0,-160],[100,80,0,-70,0,-4],[0,0,0,0,-2]],[[0,-60,-23,0,20,0,
  4],[-20,-16,0,10,0,4],[0,0,0,0,1]]],[[[20,16,0,-20,0,4],[],[0,20,0,-16],[0,0,-2]],[[8,0,-30,0,
  10],[0,-40,0,32],[0,0,6]],[[0,10,0,-8],[0,0,-2]]],[[[],[],[1]],[[],[-4]],[[1]]]],[[[[-20,-16,0,
  20,0,-4],[-8,0,30,0,-10],[0,10,0,-8],[0,0,-2]]],[[[],[],[2]]]]]
def sr03_pQy : sr03_HP5 :=
  [[[[[],[-100,-40,220,94,0,-70,0,4],[0,-60,-23,0,20,0,4]],[[100,40,-220,-94,0,70,0,-4],[0,320,
  156,0,-160],[-20,-16,0,10,0,4]],[[0,-260,-133,0,140,0,-4],[100,80,0,-70,0,-4],[0,0,0,0,1]],
  [[-80,-64,0,60],[0,0,0,0,-2]],[[0,0,0,0,1]]],[[[-20,-16,0,20,0,-4]],[[-8,0,30,0,-10]],[[0,10,0,
  -8]],[[0,0,-2]]]],[[[[20,16,0,-20,0,4],[8,0,-30,0,10],[0,10,0,-8]],[[],[0,-40,0,32],[0,0,-2]],
  [[0,20,0,-16],[0,0,6]],[[0,0,-2]]],[[],[],[[2]]]],[[[[],[],[1]],[[],[-4]],[[1]]]]]

def sr03_pZ0_expr : sr03_HP5 := sr03_Mul5 sr03_pC3n sr03_pC3n
def sr03_pDcl_expr : sr03_HP5 := sr03_Mul5 sr03_pFr1 (sr03_Mul5 sr03_pHdiff sr03_pHdiff)
def sr03_pZ1_expr : sr03_HP5 :=
  sr03_Add5 (sr03_Add5 (sr03_Scale5 4 sr03_pDcl_expr) (sr03_Scale5 (-2) (sr03_Mul5 sr03_pC3n
    sr03_pC2n)))
    (sr03_Scale5 (-1) (sr03_Mul5 sr03_pE1 sr03_pZ0_expr))
def sr03_pZ2_expr : sr03_HP5 :=
  sr03_Add5 (sr03_Add5 (sr03_Mul5 sr03_pC2n sr03_pC2n) (sr03_Scale5 2 (sr03_Mul5 sr03_pC3n
    sr03_pC1n)))
    (sr03_Add5 (sr03_Scale5 (-1) (sr03_Mul5 sr03_pE1 sr03_pZ1_expr)) (sr03_Scale5 (-1) (sr03_Mul5
      sr03_pE2 sr03_pZ0_expr)))
def sr03_pWu_expr : sr03_HP5 :=
  sr03_Add5 (sr03_Add5 sr03_pT1 sr03_pT2) (sr03_Add5 sr03_pT3 sr03_pT4)
def sr03_pRest_expr : sr03_HP5 :=
  sr03_Add5
    (sr03_Add5
      (sr03_Add5 (sr03_Scale5 (-1) (sr03_Mul5 (sr03_Mul5 sr03_pE1 sr03_pE2) sr03_pZ0_expr))
                 (sr03_Scale5 (-1) (sr03_Mul5 sr03_pE1 (sr03_Mul5 sr03_pC2n sr03_pC2n))))
      (sr03_Add5 (sr03_Scale5 (-5) (sr03_Mul5 sr03_pE1 sr03_pZ0_expr))
                 (sr03_Scale5 4 (sr03_Mul5 sr03_pE2 sr03_pDcl_expr))))
    (sr03_Add5
      (sr03_Add5 (sr03_Scale5 (-4) (sr03_Mul5 sr03_pE2 (sr03_Mul5 sr03_pC2n sr03_pC3n)))
                 (sr03_Scale5 20 sr03_pDcl_expr))
      (sr03_Add5 (sr03_Scale5 2 (sr03_Mul5 sr03_pC1n sr03_pC2n))
                 (sr03_Scale5 (-10) (sr03_Mul5 sr03_pC2n sr03_pC3n))))
def sr03_pZ4_expr : sr03_HP5 :=
  sr03_Add5 (sr03_Mul5 sr03_pWu_expr sr03_pWu_expr) (sr03_Scale5 4 (sr03_Mul5 sr03_pFr1
  sr03_pRest_expr))

def sr03_pW0_expr : sr03_HP5 := sr03_Mul5 sr03_pHdiff sr03_pHdiff
def sr03_pW1_expr : sr03_HP5 := sr03_Mul5 sr03_pW0_expr (sr03_Add5 sr03_pU1 sr03_pU2)
def sr03_pW2_expr : sr03_HP5 := sr03_Mul5 sr03_pW0_expr (sr03_Mul5 sr03_pU1 sr03_pU2)
def sr03_pA1 : sr03_HP5 := sr03_Add5 sr03_pG1x (sr03_Scale5 (-1) (sr03_Mul5 sr03_pB1sq sr03_pH1))
def sr03_pA2 : sr03_HP5 := sr03_Add5 sr03_pG1y (sr03_Scale5 (-1) (sr03_Mul5 sr03_pD1sq sr03_pH2))
def sr03_pW3_expr : sr03_HP5 :=
  let u12 := sr03_Add5 sr03_pU1 sr03_pU2
  let u1m2 := sr03_Mul5 sr03_pU1 sr03_pU2
  let h1sq := sr03_Mul5 sr03_pH1 sr03_pH1
  let h2sq := sr03_Mul5 sr03_pH2 sr03_pH2
  let inner := sr03_Add5 (sr03_Add5 (sr03_Scale5 4 sr03_pFr1)
    (sr03_Add5 (sr03_Scale5 2 (sr03_Mul5 sr03_pA1 sr03_pH1)) (sr03_Scale5 2 (sr03_Mul5 sr03_pA2
      sr03_pH2))))
    (sr03_Add5 (sr03_Mul5 sr03_pB1sq h1sq) (sr03_Mul5 sr03_pD1sq h2sq))
  let term1 := sr03_Add5 (sr03_Scale5 2 (sr03_Mul5 sr03_pFr1 inner))
    (sr03_Mul5 (sr03_Mul5 sr03_pA1 sr03_pA2) (sr03_Mul5 sr03_pH1 sr03_pH2))
  let polyU :=
      sr03_Add5 (sr03_Add5 (sr03_Mul5 u12 u12) (sr03_Scale5 (-1) u1m2)) (sr03_Scale5 (-5) sr03_pX0)
  let term2 := sr03_Scale5 (-2) (sr03_Mul5 (sr03_Mul5 u12 polyU) sr03_pDcl_expr)
  sr03_Add5 term1 term2

def sr03_pLam_expr : sr03_HP5 := sr03_pDcl_expr

def sr03_pQuartic (k0 k1 k2 k3 : sr03_HP5) : sr03_HP5 :=
  let k0_2 := sr03_Mul5 k0 k0; let k0_3 := sr03_Mul5 k0_2 k0; let k0_4 := sr03_Mul5 k0_2 k0_2
  let k1_2 := sr03_Mul5 k1 k1; let k1_3 := sr03_Mul5 k1_2 k1
  let k2_2 := sr03_Mul5 k2 k2; let k2_3 := sr03_Mul5 k2_2 k2; let k2_4 := sr03_Mul5 k2_2 k2_2
  let k3_2 := sr03_Mul5 k3 k3
  sr03_Add5
    (sr03_Add5
      (sr03_Add5 (sr03_Scale5 16 k0_4) (sr03_Scale5 100 (sr03_Mul5 k0_3 k1)))
      (sr03_Add5 (sr03_Scale5 40 (sr03_Mul5 k0_3 k2)) (sr03_Scale5 (-20) (sr03_Mul5 k0_3 k3))))
    (sr03_Add5
      (sr03_Add5
        (sr03_Add5 (sr03_Scale5 20 (sr03_Mul5 (sr03_Mul5 k0_2 k1) k2)) (sr03_Scale5 (-8) (sr03_Mul5
          (sr03_Mul5 k0_2 k1) k3)))
        (sr03_Add5 (sr03_Scale5 33 (sr03_Mul5 k0_2 k2_2)) (sr03_Scale5 (-20) (sr03_Mul5 k0 k1_3))))
      (sr03_Add5
        (sr03_Add5 (sr03_Scale5 (-16) (sr03_Mul5 (sr03_Mul5 k0 k1_2) k2)) (sr03_Scale5 10 (sr03_Mul5
          (sr03_Mul5 (sr03_Mul5 k0 k1) k2) k3)))
        (sr03_Add5
          (sr03_Add5 (sr03_Scale5 10 (sr03_Mul5 k0 k2_3)) (sr03_Scale5 (-4) (sr03_Mul5 (sr03_Mul5 k0
            k2) k3_2)))
          (sr03_Add5 (sr03_Mul5 k1_2 k3_2) (sr03_Add5 (sr03_Scale5 (-2) (sr03_Mul5 (sr03_Mul5 k1
            k2_2) k3)) k2_4)))))

def sr03_pBi_expr : sr03_HP5 :=
  sr03_Add5 (sr03_Add5 (sr03_Add5 (sr03_Add5 (sr03_Add5 (sr03_Add5 (sr03_Add5 (sr03_Add5 (sr03_Add5
  (sr03_Add5 (sr03_Add5 (sr03_Add5 (sr03_Add5 (sr03_Add5 (sr03_Add5 (sr03_Add5 (sr03_Add5 (sr03_Add5
  (sr03_Add5 (sr03_Add5 (sr03_Add5 ((sr03_Scale5 (250) (sr03_Mul5 (sr03_Mul5 sr03_pX0 sr03_pX0)
  (sr03_Mul5 sr03_pY0 sr03_pY0)))) (sr03_Scale5 (32) (sr03_Add5 (sr03_Mul5 (sr03_Mul5 sr03_pX0
  sr03_pX0) (sr03_Mul5 sr03_pY0 sr03_pY1)) (sr03_Mul5 (sr03_Mul5 sr03_pX0 sr03_pX1) (sr03_Mul5
  sr03_pY0 sr03_pY0))))) (sr03_Scale5 (100) (sr03_Add5 (sr03_Mul5 (sr03_Mul5 sr03_pX0 sr03_pX0)
  (sr03_Mul5 sr03_pY0 sr03_pY2)) (sr03_Mul5 (sr03_Mul5 sr03_pX0 sr03_pX2) (sr03_Mul5 sr03_pY0
  sr03_pY0))))) (sr03_Scale5 (-20) (sr03_Add5 (sr03_Mul5 (sr03_Mul5 sr03_pX0 sr03_pX0) (sr03_Mul5
  sr03_pY0 sr03_pY3)) (sr03_Mul5 (sr03_Mul5 sr03_pX0 sr03_pX3) (sr03_Mul5 sr03_pY0 sr03_pY0)))))
  (sr03_Scale5 (-10) (sr03_Add5 (sr03_Mul5 (sr03_Mul5 sr03_pX0 sr03_pX0) (sr03_Mul5 sr03_pY1
  sr03_pY3)) (sr03_Mul5 (sr03_Mul5 sr03_pX1 sr03_pX3) (sr03_Mul5 sr03_pY0 sr03_pY0))))) (sr03_Scale5
  (10) (sr03_Add5 (sr03_Mul5 (sr03_Mul5 sr03_pX0 sr03_pX0) (sr03_Mul5 sr03_pY2 sr03_pY2)) (sr03_Mul5
  (sr03_Mul5 sr03_pX2 sr03_pX2) (sr03_Mul5 sr03_pY0 sr03_pY0))))) (sr03_Scale5 (100) (sr03_Mul5
  (sr03_Mul5 sr03_pX0 sr03_pX1) (sr03_Mul5 sr03_pY0 sr03_pY1)))) (sr03_Scale5 (20) (sr03_Add5
  (sr03_Mul5 (sr03_Mul5 sr03_pX0 sr03_pX1) (sr03_Mul5 sr03_pY0 sr03_pY2)) (sr03_Mul5 (sr03_Mul5
  sr03_pX0 sr03_pX2) (sr03_Mul5 sr03_pY0 sr03_pY1))))) (sr03_Scale5 (-30) (sr03_Add5 (sr03_Mul5
  (sr03_Mul5 sr03_pX0 sr03_pX1) (sr03_Mul5 sr03_pY0 sr03_pY3)) (sr03_Mul5 (sr03_Mul5 sr03_pX0
  sr03_pX3) (sr03_Mul5 sr03_pY0 sr03_pY1))))) (sr03_Scale5 (-10) (sr03_Add5 (sr03_Mul5 (sr03_Mul5
  sr03_pX0 sr03_pX1) (sr03_Mul5 sr03_pY1 sr03_pY2)) (sr03_Mul5 (sr03_Mul5 sr03_pX1 sr03_pX2)
  (sr03_Mul5 sr03_pY0 sr03_pY1))))) (sr03_Scale5 (-4) (sr03_Add5 (sr03_Mul5 (sr03_Mul5 sr03_pX0
    sr03_pX1) (sr03_Mul5 sr03_pY1 sr03_pY3)) (sr03_Mul5 (sr03_Mul5 sr03_pX1 sr03_pX3) (sr03_Mul5
    sr03_pY0 sr03_pY1))))) (sr03_Scale5 (20) (sr03_Mul5 (sr03_Mul5 sr03_pX0 sr03_pX2) (sr03_Mul5
    sr03_pY0 sr03_pY2)))) (sr03_Scale5 (-8) (sr03_Add5 (sr03_Mul5 (sr03_Mul5 sr03_pX0 sr03_pX2)
    (sr03_Mul5 sr03_pY0 sr03_pY3)) (sr03_Mul5 (sr03_Mul5 sr03_pX0 sr03_pX3) (sr03_Mul5 sr03_pY0
    sr03_pY2))))) (sr03_Scale5 (-10) (sr03_Add5 (sr03_Mul5 (sr03_Mul5 sr03_pX0 sr03_pX2)
    (sr03_Mul5 sr03_pY1 sr03_pY1)) (sr03_Mul5 (sr03_Mul5 sr03_pX1 sr03_pX1) (sr03_Mul5 sr03_pY0
    sr03_pY2))))) (sr03_Scale5 (-8) (sr03_Add5 (sr03_Mul5 (sr03_Mul5 sr03_pX0 sr03_pX2) (sr03_Mul5
    sr03_pY1 sr03_pY2)) (sr03_Mul5 (sr03_Mul5 sr03_pX1 sr03_pX2) (sr03_Mul5 sr03_pY0 sr03_pY2)))))
    (sr03_Scale5 (5) (sr03_Add5 (sr03_Mul5 (sr03_Mul5 sr03_pX0 sr03_pX2) (sr03_Mul5 sr03_pY2
    sr03_pY3)) (sr03_Mul5 (sr03_Mul5 sr03_pX2 sr03_pX3) (sr03_Mul5 sr03_pY0 sr03_pY2)))))
    (sr03_Add5 (sr03_Mul5 (sr03_Mul5 sr03_pX0 sr03_pX3) (sr03_Mul5 sr03_pY3 sr03_pY3)) (sr03_Mul5
    (sr03_Mul5 sr03_pX3 sr03_pX3) (sr03_Mul5 sr03_pY0 sr03_pY3)))) (sr03_Scale5 (10) (sr03_Mul5
    (sr03_Mul5 sr03_pX1 sr03_pX1) (sr03_Mul5 sr03_pY1 sr03_pY1)))) (sr03_Scale5 (4) (sr03_Add5
    (sr03_Mul5 (sr03_Mul5 sr03_pX1 sr03_pX1) (sr03_Mul5 sr03_pY1 sr03_pY2)) (sr03_Mul5 (sr03_Mul5
    sr03_pX1 sr03_pX2) (sr03_Mul5 sr03_pY1 sr03_pY1))))) (sr03_Scale5 (-5) (sr03_Add5 (sr03_Mul5
    (sr03_Mul5 sr03_pX1 sr03_pX2) (sr03_Mul5 sr03_pY2 sr03_pY2)) (sr03_Mul5 (sr03_Mul5 sr03_pX2
    sr03_pX2) (sr03_Mul5 sr03_pY1 sr03_pY2))))) (sr03_Scale5 (-1) (sr03_Add5 (sr03_Mul5 (sr03_Mul5
    sr03_pX1 sr03_pX3) (sr03_Mul5 sr03_pY2 sr03_pY3)) (sr03_Mul5 (sr03_Mul5 sr03_pX2 sr03_pX3)
    (sr03_Mul5 sr03_pY1 sr03_pY3))))) (sr03_Scale5 (2) (sr03_Add5 (sr03_Mul5 (sr03_Mul5 sr03_pX2
    sr03_pX2) (sr03_Mul5 sr03_pY2 sr03_pY3)) (sr03_Mul5 (sr03_Mul5 sr03_pX2 sr03_pX3) (sr03_Mul5
    sr03_pY2 sr03_pY2))))

set_option maxHeartbeats 2000000 in
-- Ported proof from LEMMA proof graph.
theorem j45_sr2_row4_03 (r h₁ h₂ x₄ y₄ : ℚ)
    (hKx : rkummerQuarticR45 (j45Sr2X r h₁ x₄) = 0)
    (hKy : rkummerQuarticR45 (j45Sr2X r h₂ y₄) = 0) :
    20 * j45Sr2Fr r * j45Sr2ZVecC r h₁ h₂ x₄ y₄ 0 * j45Sr2WPoly r h₁ h₂ x₄ y₄ 3 +
      j45Sr2ZVecC r h₁ h₂ x₄ y₄ 3 * j45Sr2WPoly r h₁ h₂ x₄ y₄ 0 =
      40 * j45Sr2Fr r * (100 * j45Sr2Fr r * (h₁ - h₂) ^ 2) *
        rkummerBiquad45 0 3 (j45Sr2X r h₁ x₄) (j45Sr2X r h₂ y₄) := by
  exact
    let rec ev1_add (r : ℚ) : ∀ p q : sr03_HP1, sr03_Ev1 r (sr03_Add1 p q) =
        sr03_Ev1 r p + sr03_Ev1 r q
      | [], q => by simp [sr03_Add1, sr03_Ev1]
      | a :: as, [] => by simp [sr03_Add1, sr03_Ev1]
      | a :: as, b :: bs => by
        simp only [sr03_Add1, sr03_Ev1, Int.cast_add]
        rw [ev1_add r as bs]; ring
    let rec ev1_scale (r : ℚ) (c : ℤ) : ∀ p : sr03_HP1, sr03_Ev1 r (sr03_Scale1 c p) =
        (c : ℚ) * sr03_Ev1 r p
      | [] => by simp [sr03_Scale1, sr03_Ev1]
      | a :: as => by
        simp only [sr03_Scale1, sr03_Ev1, Int.cast_mul]
        rw [ev1_scale r c as]; ring
    let rec ev1_mul (r : ℚ) : ∀ p q : sr03_HP1, sr03_Ev1 r (sr03_Mul1 p q) =
        sr03_Ev1 r p * sr03_Ev1 r q
      | [], _ => by simp [sr03_Mul1, sr03_Ev1]
      | _ :: _, [] => by simp [sr03_Mul1, sr03_Ev1]
      | [a], b :: bs => by
        simp only [sr03_Mul1]
        by_cases ha : a = 0
        · subst ha; simp [sr03_Ev1]
        · have hne : (a == 0) = false := beq_false_of_ne ha
          rw [hne]; simp only [Bool.false_eq_true, ↓reduceIte, ev1_scale, sr03_Ev1]; ring
      | a :: a2 :: as, b :: bs => by
        simp only [sr03_Mul1]
        by_cases ha : a = 0
        · subst ha
          simp only [beq_self_eq_true, ↓reduceIte, sr03_Ev1, Int.cast_zero, zero_add]
          rw [ev1_mul r (a2 :: as) (b :: bs)]; simp only [sr03_Ev1]; ring
        · have hne : (a == 0) = false := beq_false_of_ne ha
          rw [hne]; simp only [Bool.false_eq_true, ↓reduceIte, ev1_add, ev1_scale, sr03_Ev1,
              Int.cast_zero, zero_add]
          rw [ev1_mul r (a2 :: as) (b :: bs)]; simp only [sr03_Ev1]; ring
    let rec ev1_zero (r : ℚ) : ∀ p : sr03_HP1, sr03_Zero1 p = true → sr03_Ev1 r p = 0
      | [], _ => rfl
      | a :: as, h => by
        simp only [sr03_Zero1, List.all_cons, Bool.and_eq_true, beq_iff_eq] at h
        simp only [sr03_Ev1, h.1, Int.cast_zero, zero_add, ev1_zero r as h.2, mul_zero]
    let rec lEv_add {α : Type} (evS : α → ℚ) (addS : α → α → α) (x : ℚ)
        (hA : ∀ a b, evS (addS a b) = evS a + evS b) :
        ∀ p q : List α, sr03_lEv evS x (sr03_lAdd addS p q) = sr03_lEv evS x p + sr03_lEv evS x q
      | [], q => by simp [sr03_lAdd, sr03_lEv]
      | a :: as, [] => by simp [sr03_lAdd, sr03_lEv]
      | a :: as, b :: bs => by
        simp only [sr03_lAdd, sr03_lEv, hA]
        rw [lEv_add evS addS x hA as bs]; ring
    let rec lEv_scale {α : Type} (evS : α → ℚ) (scS : ℤ → α → α) (x : ℚ) (c : ℤ)
        (hS : ∀ a, evS (scS c a) = (c : ℚ) * evS a) :
        ∀ p : List α, sr03_lEv evS x (sr03_lScale scS c p) = (c : ℚ) * sr03_lEv evS x p
      | [] => by simp [sr03_lScale, sr03_lEv]
      | a :: as => by
        change evS (scS c a) + x * sr03_lEv evS x (sr03_lScale scS c as) = _
        rw [hS, lEv_scale evS scS x c hS as]; simp only [sr03_lEv]; ring
    let rec lEv_map_mul {α : Type} (evS : α → ℚ) (mulS : α → α → α) (x : ℚ)
        (hM : ∀ a b, evS (mulS a b) = evS a * evS b) (a : α) :
        ∀ q : List α, sr03_lEv evS x (q.map (mulS a)) = evS a * sr03_lEv evS x q
      | [] => by simp [sr03_lEv]
      | b :: bs => by
        simp only [List.map_cons, sr03_lEv, hM]
        rw [lEv_map_mul evS mulS x hM a bs]; ring
    let rec lEv_mul {α : Type} (evS : α → ℚ) (z : α) (addS : α → α → α) (mulS : α → α → α) (x : ℚ)
        (hz : evS z = 0)
        (hA : ∀ a b, evS (addS a b) = evS a + evS b)
        (hM : ∀ a b, evS (mulS a b) = evS a * evS b) :
        ∀ p q : List α, sr03_lEv evS x (sr03_lMul z addS mulS p q) =
          sr03_lEv evS x p * sr03_lEv evS x q
      | [], _ => by simp [sr03_lMul, sr03_lEv]
      | _ :: _, [] => by simp [sr03_lMul, sr03_lEv]
      | [a], b :: bs => by
        simp only [sr03_lMul, lEv_map_mul evS mulS x hM, sr03_lEv]; ring
      | a :: a2 :: as, b :: bs => by
        simp only [sr03_lMul]
        rw [lEv_add evS addS x hA, lEv_map_mul evS mulS x hM]
        simp only [sr03_lEv, hz, zero_add]
        rw [lEv_mul evS z addS mulS x hz hA hM (a2 :: as) (b :: bs)]; simp only [sr03_lEv]; ring
    let rec lEv_zero {α : Type} (evS : α → ℚ) (zS : α → Bool) (x : ℚ)
        (hZ : ∀ a, zS a = true → evS a = 0) :
        ∀ p : List α, p.all zS = true → sr03_lEv evS x p = 0
      | [], _ => rfl
      | a :: as, h => by
        simp only [List.all_cons, Bool.and_eq_true] at h
        simp only [sr03_lEv, hZ a h.1, zero_add, lEv_zero evS zS x hZ as h.2, mul_zero]
    have ev2_add := lEv_add (sr03_Ev1 r) sr03_Add1 h₂ (ev1_add r)
    have ev2_scale := fun c => lEv_scale (sr03_Ev1 r) sr03_Scale1 h₂ c (ev1_scale r c)
    have ev2_mul := lEv_mul (sr03_Ev1 r) [] sr03_Add1 sr03_Mul1 h₂ rfl (ev1_add r) (ev1_mul r)
    have ev2_zero := lEv_zero (sr03_Ev1 r) sr03_Zero1 h₂ (ev1_zero r)
    have ev3_add := lEv_add (sr03_Ev2 r h₂) sr03_Add2 h₁ ev2_add
    have ev3_scale := fun c => lEv_scale (sr03_Ev2 r h₂) sr03_Scale2 h₁ c (ev2_scale c)
    have ev3_mul := lEv_mul (sr03_Ev2 r h₂) [] sr03_Add2 sr03_Mul2 h₁ rfl ev2_add ev2_mul
    have ev3_zero := lEv_zero (sr03_Ev2 r h₂) sr03_Zero2 h₁ ev2_zero
    have ev4_add := lEv_add (sr03_Ev3 r h₁ h₂) sr03_Add3 y₄ ev3_add
    have ev4_scale := fun c => lEv_scale (sr03_Ev3 r h₁ h₂) sr03_Scale3 y₄ c (ev3_scale c)
    have ev4_mul := lEv_mul (sr03_Ev3 r h₁ h₂) [] sr03_Add3 sr03_Mul3 y₄ rfl ev3_add ev3_mul
    have ev4_zero := lEv_zero (sr03_Ev3 r h₁ h₂) sr03_Zero3 y₄ ev3_zero
    have ev5_add : ∀ p q, sr03_Ev5 r h₁ h₂ x₄ y₄ (sr03_Add5 p q) =
        sr03_Ev5 r h₁ h₂ x₄ y₄ p + sr03_Ev5 r h₁ h₂ x₄ y₄ q :=
      lEv_add (sr03_Ev4 r h₁ h₂ y₄) sr03_Add4 x₄ ev4_add
    have ev5_scale : ∀ c p, sr03_Ev5 r h₁ h₂ x₄ y₄ (sr03_Scale5 c p) =
        (c : ℚ) * sr03_Ev5 r h₁ h₂ x₄ y₄ p :=
      fun c => lEv_scale (sr03_Ev4 r h₁ h₂ y₄) sr03_Scale4 x₄ c (ev4_scale c)
    have ev5_mul : ∀ p q, sr03_Ev5 r h₁ h₂ x₄ y₄ (sr03_Mul5 p q) =
        sr03_Ev5 r h₁ h₂ x₄ y₄ p * sr03_Ev5 r h₁ h₂ x₄ y₄ q :=
      lEv_mul (sr03_Ev4 r h₁ h₂ y₄) [] sr03_Add4 sr03_Mul4 x₄ rfl ev4_add ev4_mul
    have ev5_zero : ∀ p, sr03_Zero5 p = true → sr03_Ev5 r h₁ h₂ x₄ y₄ p = 0 :=
      lEv_zero (sr03_Ev4 r h₁ h₂ y₄) sr03_Zero4 x₄ ev4_zero
    have ev5_eq_of_zero : ∀ p q : sr03_HP5,
        sr03_Zero5 (sr03_Add5 p (sr03_Scale5 (-1) q)) = true →
        sr03_Ev5 r h₁ h₂ x₄ y₄ p = sr03_Ev5 r h₁ h₂ x₄ y₄ q := by
      intro p q h
      have h0 := ev5_zero _ h
      rw [ev5_add, ev5_scale] at h0
      push_cast at h0
      linarith
    by
      set f_r : ℚ := r ^ 5 - 5 * r ^ 3 + 4 * r + 5
      have hFr1 : sr03_Ev5 r h₁ h₂ x₄ y₄ sr03_pFr1 = f_r := by
        simp only [sr03_pFr1, sr03_Ev5, sr03_Ev4, sr03_Ev3, sr03_Ev2, sr03_lEv, sr03_Ev1, f_r]
        push_cast; ring
      have hFr : j45Sr2Fr r = 5 * f_r := rfl
      have hH1 : sr03_Ev5 r h₁ h₂ x₄ y₄ sr03_pH1 = h₁ := by
        simp only [sr03_pH1, sr03_Ev5, sr03_Ev4, sr03_Ev3, sr03_Ev2, sr03_lEv,
            sr03_Ev1]; push_cast; ring
      have hH2 : sr03_Ev5 r h₁ h₂ x₄ y₄ sr03_pH2 = h₂ := by
        simp only [sr03_pH2, sr03_Ev5, sr03_Ev4, sr03_Ev3, sr03_Ev2, sr03_lEv,
            sr03_Ev1]; push_cast; ring
      have hHdiff : sr03_Ev5 r h₁ h₂ x₄ y₄ sr03_pHdiff = h₁ - h₂ := by
        simp only [sr03_pHdiff, sr03_Ev5, sr03_Ev4, sr03_Ev3, sr03_Ev2, sr03_lEv,
            sr03_Ev1]; push_cast; ring
      have hU1 : sr03_Ev5 r h₁ h₂ x₄ y₄ sr03_pU1 = r + h₁ := by
        simp only [sr03_pU1, sr03_Ev5, sr03_Ev4, sr03_Ev3, sr03_Ev2, sr03_lEv,
            sr03_Ev1]; push_cast; ring
      have hU2 : sr03_Ev5 r h₁ h₂ x₄ y₄ sr03_pU2 = r + h₂ := by
        simp only [sr03_pU2, sr03_Ev5, sr03_Ev4, sr03_Ev3, sr03_Ev2, sr03_lEv,
            sr03_Ev1]; push_cast; ring
      have hE1 : sr03_Ev5 r h₁ h₂ x₄ y₄ sr03_pE1 = 2 * r + (r + h₁) + (r + h₂) := by
        simp only [sr03_pE1, sr03_Ev5, sr03_Ev4, sr03_Ev3, sr03_Ev2, sr03_lEv,
            sr03_Ev1]; push_cast; ring
      have hE2 : sr03_Ev5 r h₁ h₂ x₄ y₄ sr03_pE2 = r ^ 2 + 2 * r * ((r + h₁) + (r + h₂)) + (r +
          h₁) * (r + h₂) := by
        simp only [sr03_pE2, sr03_Ev5, sr03_Ev4, sr03_Ev3, sr03_Ev2, sr03_lEv,
            sr03_Ev1]; push_cast; ring
      have hC3n : j45Sr2C3 r h₁ h₂ x₄ y₄ = 5 * sr03_Ev5 r h₁ h₂ x₄ y₄ sr03_pC3n := by
        simp only [j45Sr2C3, sr03_pC3n, sr03_Ev5, sr03_Ev4, sr03_Ev3, sr03_Ev2, sr03_lEv,
            sr03_Ev1]; push_cast; ring
      have hC2n : j45Sr2C2 r h₁ h₂ x₄ y₄ = 5 * sr03_Ev5 r h₁ h₂ x₄ y₄ sr03_pC2n := by
        simp only [j45Sr2C2, sr03_pC2n, sr03_Ev5, sr03_Ev4, sr03_Ev3, sr03_Ev2, sr03_lEv,
            sr03_Ev1]; push_cast; ring
      have hC1n : j45Sr2C1 r h₁ h₂ x₄ y₄ = 5 * sr03_Ev5 r h₁ h₂ x₄ y₄ sr03_pC1n := by
        simp only [j45Sr2C1, sr03_pC1n, sr03_Ev5, sr03_Ev4, sr03_Ev3, sr03_Ev2, sr03_lEv,
            sr03_Ev1]; push_cast; ring
      have hWu_expr : j45Sr2Wu r h₁ h₂ x₄ y₄ = 25 * sr03_Ev5 r h₁ h₂ x₄ y₄ sr03_pWu_expr := by
        have ht1 : 5 * sr03_Ev5 r h₁ h₂ x₄ y₄ sr03_pT1 =
            5 * h₁ ^ 2 * h₂ * r ^ 4 + 20 * h₁ ^ 2 * r ^ 5 - 25 * h₁ ^ 2 * r ^ 3 -
              5 * h₁ ^ 2 * r ^ 2 * y₄ -
            5 * h₁ * h₂ ^ 2 * r ^ 4 - 5 * h₁ * h₂ * r ^ 2 * x₄ + 5 * h₁ * h₂ * r ^ 2 * y₄ +
              55 * h₁ * r ^ 6 - 125 * h₁ * r ^ 4 := by
          simp only [sr03_pT1, sr03_Ev5, sr03_Ev4, sr03_Ev3, sr03_Ev2, sr03_lEv,
              sr03_Ev1]; push_cast; ring
        have ht2 : 5 * sr03_Ev5 r h₁ h₂ x₄ y₄ sr03_pT2 =
            -20 * h₁ * r ^ 3 * x₄ - 20 * h₁ * r ^ 3 * y₄ + 105 * h₁ * r ^ 2 + 25 * h₁ * r * x₄ +
            25 * h₁ * r * y₄ + 5 * h₁ * x₄ * y₄ - 20 * h₂ ^ 2 * r ^ 5 + 25 * h₂ ^ 2 * r ^ 3 +
              5 * h₂ ^ 2 * r ^ 2 * x₄ := by
          simp only [sr03_pT2, sr03_Ev5, sr03_Ev4, sr03_Ev3, sr03_Ev2, sr03_lEv,
              sr03_Ev1]; push_cast; ring
        have ht3 : 5 * sr03_Ev5 r h₁ h₂ x₄ y₄ sr03_pT3 =
            -55 * h₂ * r ^ 6 + 125 * h₂ * r ^ 4 + 20 * h₂ * r ^ 3 * x₄ + 20 * h₂ * r ^ 3 * y₄ -
            105 * h₂ * r ^ 2 - 25 * h₂ * r * x₄ - 25 * h₂ * r * y₄ - 5 * h₂ * x₄ * y₄ := by
          simp only [sr03_pT3, sr03_Ev5, sr03_Ev4, sr03_Ev3, sr03_Ev2, sr03_lEv,
              sr03_Ev1]; push_cast; ring
        have ht4 : 5 * sr03_Ev5 r h₁ h₂ x₄ y₄ sr03_pT4 =
            25 * r ^ 4 * x₄ - 25 * r ^ 4 * y₄ - 75 * r ^ 2 * x₄ + 75 * r ^ 2 * y₄ +
              20 * x₄ - 20 * y₄ := by
          simp only [sr03_pT4, sr03_Ev5, sr03_Ev4, sr03_Ev3, sr03_Ev2, sr03_lEv,
              sr03_Ev1]; push_cast; ring
        simp only [j45Sr2Wu, sr03_pWu_expr, ev5_add]
        linarith
      have hG1x : j45Sr2G1 r h₁ = 5 * sr03_Ev5 r h₁ h₂ x₄ y₄ sr03_pG1x := by
        simp only [j45Sr2G1, sr03_pG1x, sr03_Ev5, sr03_Ev4, sr03_Ev3, sr03_Ev2, sr03_lEv,
            sr03_Ev1]; push_cast; ring
      have hG1y : j45Sr2G1 r h₂ = 5 * sr03_Ev5 r h₁ h₂ x₄ y₄ sr03_pG1y := by
        simp only [j45Sr2G1, sr03_pG1y, sr03_Ev5, sr03_Ev4, sr03_Ev3, sr03_Ev2, sr03_lEv,
            sr03_Ev1]; push_cast; ring
      have hB1sq : 5 * (x₄ + (r + (r + h₁)) * ((r + (r + h₁)) ^ 2 - r * (r + h₁) - 5)) =
          5 * sr03_Ev5 r h₁ h₂ x₄ y₄ sr03_pB1sq := by
        simp only [sr03_pB1sq, sr03_Ev5, sr03_Ev4, sr03_Ev3, sr03_Ev2, sr03_lEv,
            sr03_Ev1]; push_cast; ring
      have hD1sq : 5 * (y₄ + (r + (r + h₂)) * ((r + (r + h₂)) ^ 2 - r * (r + h₂) - 5)) =
          5 * sr03_Ev5 r h₁ h₂ x₄ y₄ sr03_pD1sq := by
        simp only [sr03_pD1sq, sr03_Ev5, sr03_Ev4, sr03_Ev3, sr03_Ev2, sr03_lEv,
            sr03_Ev1]; push_cast; ring
      have hX0 : j45Sr2X r h₁ x₄ 0 = sr03_Ev5 r h₁ h₂ x₄ y₄ sr03_pX0 := by
        simp only [j45Sr2X, sr03_pX0, sr03_Ev5, sr03_Ev4, sr03_Ev3, sr03_Ev2, sr03_lEv, sr03_Ev1,
            Matrix.cons_val_zero]; push_cast; ring
      have hX1 : j45Sr2X r h₁ x₄ 1 = sr03_Ev5 r h₁ h₂ x₄ y₄ sr03_pX1 := by
        simp only [j45Sr2X, sr03_pX1, sr03_Ev5, sr03_Ev4, sr03_Ev3, sr03_Ev2, sr03_lEv, sr03_Ev1,
            Matrix.cons_val_one, Matrix.cons_val_zero]; push_cast; ring
      have hX2 : j45Sr2X r h₁ x₄ 2 = sr03_Ev5 r h₁ h₂ x₄ y₄ sr03_pX2 := by
        simp only [j45Sr2X, sr03_pX2, sr03_Ev5, sr03_Ev4, sr03_Ev3, sr03_Ev2, sr03_lEv, sr03_Ev1,
            Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]; push_cast; ring
      have hX3 : j45Sr2X r h₁ x₄ 3 = sr03_Ev5 r h₁ h₂ x₄ y₄ sr03_pX3 := by
        simp only [j45Sr2X, sr03_pX3, sr03_Ev5, sr03_Ev4, sr03_Ev3, sr03_Ev2, sr03_lEv, sr03_Ev1,
            Matrix.cons_val_three, Matrix.tail_cons, Matrix.head_cons]; push_cast; ring
      have hY0 : j45Sr2X r h₂ y₄ 0 = sr03_Ev5 r h₁ h₂ x₄ y₄ sr03_pY0 := by
        simp only [j45Sr2X, sr03_pY0, sr03_Ev5, sr03_Ev4, sr03_Ev3, sr03_Ev2, sr03_lEv, sr03_Ev1,
            Matrix.cons_val_zero]; push_cast; ring
      have hY1 : j45Sr2X r h₂ y₄ 1 = sr03_Ev5 r h₁ h₂ x₄ y₄ sr03_pY1 := by
        simp only [j45Sr2X, sr03_pY1, sr03_Ev5, sr03_Ev4, sr03_Ev3, sr03_Ev2, sr03_lEv, sr03_Ev1,
            Matrix.cons_val_one, Matrix.cons_val_zero]; push_cast; ring
      have hY2 : j45Sr2X r h₂ y₄ 2 = sr03_Ev5 r h₁ h₂ x₄ y₄ sr03_pY2 := by
        simp only [j45Sr2X, sr03_pY2, sr03_Ev5, sr03_Ev4, sr03_Ev3, sr03_Ev2, sr03_lEv, sr03_Ev1,
            Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]; push_cast; ring
      have hY3 : j45Sr2X r h₂ y₄ 3 = sr03_Ev5 r h₁ h₂ x₄ y₄ sr03_pY3 := by
        simp only [j45Sr2X, sr03_pY3, sr03_Ev5, sr03_Ev4, sr03_Ev3, sr03_Ev2, sr03_lEv, sr03_Ev1,
            Matrix.cons_val_three, Matrix.tail_cons, Matrix.head_cons]; push_cast; ring
      have hDcl : sr03_Ev5 r h₁ h₂ x₄ y₄ sr03_pDcl_expr = f_r * (h₁ - h₂) ^ 2 := by
        simp only [sr03_pDcl_expr, ev5_mul, hFr1, hHdiff]; ring
      have hZi_expr : j45Sr2ZVecC r h₁ h₂ x₄ y₄ 0 = 25 * sr03_Ev5 r h₁ h₂ x₄ y₄ sr03_pZ0_expr := by
        simp only [j45Sr2ZVecC, sr03_pZ0_expr, ev5_mul, Matrix.cons_val_zero]
        rw [hC3n]; ring
      have hWi_expr : j45Sr2WPoly r h₁ h₂ x₄ y₄ 0 = 20 * f_r *
          sr03_Ev5 r h₁ h₂ x₄ y₄ sr03_pW0_expr := by
        simp only [j45Sr2WPoly, sr03_pW0_expr, ev5_mul, Matrix.cons_val_zero]
        rw [hFr, hHdiff]; ring
      have hZ4_expr : j45Sr2ZVecC r h₁ h₂ x₄ y₄ 3 = 625 * sr03_Ev5 r h₁ h₂ x₄ y₄ sr03_pZ4_expr := by
        have hRest : (-((2 * r + (r + h₁) + (r + h₂)) * (r ^ 2 + 2 * r * ((r + h₁) + (r + h₂)) +
            (r + h₁) * (r + h₂))) * (j45Sr2C3 r h₁ h₂ x₄ y₄) ^ 2 -
            (2 * r + (r + h₁) + (r + h₂)) * (j45Sr2C2 r h₁ h₂ x₄ y₄) ^ 2 -
            5 * (2 * r + (r + h₁) + (r + h₂)) * (j45Sr2C3 r h₁ h₂ x₄ y₄) ^ 2 +
            5 * (r ^ 2 + 2 * r * ((r + h₁) + (r + h₂)) + (r + h₁) * (r +
              h₂)) * (4 * j45Sr2Fr r * (h₁ - h₂) ^ 2) -
            4 * (r ^ 2 + 2 * r * ((r + h₁) + (r + h₂)) + (r + h₁) * (r +
              h₂)) * j45Sr2C2 r h₁ h₂ x₄ y₄ * j45Sr2C3 r h₁ h₂ x₄ y₄ +
            25 * (4 * j45Sr2Fr r * (h₁ - h₂) ^ 2) +
            2 * j45Sr2C1 r h₁ h₂ x₄ y₄ * j45Sr2C2 r h₁ h₂ x₄ y₄ -
            10 * j45Sr2C2 r h₁ h₂ x₄ y₄ * j45Sr2C3 r h₁ h₂ x₄ y₄) =
            25 * sr03_Ev5 r h₁ h₂ x₄ y₄ sr03_pRest_expr := by
          simp only [sr03_pRest_expr, sr03_pZ0_expr, ev5_add, ev5_scale, ev5_mul]
          rw [hDcl, hC3n, hC2n, hC1n, hE1, hE2, hFr]; push_cast; ring
        simp only [j45Sr2ZVecC, sr03_pZ4_expr, ev5_add, ev5_scale, ev5_mul, Matrix.cons_val_three,
            Matrix.tail_cons, Matrix.head_cons]
        have h20 : 20 * j45Sr2Fr r = 100 * f_r := by rw [hFr]; ring
        rw [hWu_expr, hFr1]
        push_cast
        linear_combination (20 * j45Sr2Fr r) * hRest + (25 *
          sr03_Ev5 r h₁ h₂ x₄ y₄ sr03_pRest_expr) * h20
      have hW3_expr : j45Sr2WPoly r h₁ h₂ x₄ y₄ 3 = 10 * sr03_Ev5 r h₁ h₂ x₄ y₄ sr03_pW3_expr := by
        simp only [j45Sr2WPoly, sr03_pW3_expr, sr03_pA1, sr03_pA2, ev5_add, ev5_scale, ev5_mul,
            Matrix.cons_val_three, Matrix.tail_cons, Matrix.head_cons]
        rw [hFr, hFr1, hDcl, hG1x, hG1y, hB1sq, hD1sq, hH1, hH2, hU1, hU2, ← hX0]
        simp only [j45Sr2X, Matrix.cons_val_zero]; push_cast; ring
      have hLam_expr : 100 * j45Sr2Fr r * (h₁ - h₂) ^ 2 = 500 *
          sr03_Ev5 r h₁ h₂ x₄ y₄ sr03_pLam_expr := by
        dsimp only [sr03_pLam_expr]; rw [hDcl, hFr]; ring
      have hKx_expr : rkummerQuarticR45 (j45Sr2X r h₁ x₄) =
          sr03_Ev5 r h₁ h₂ x₄ y₄ (sr03_pQuartic sr03_pX0 sr03_pX1 sr03_pX2 sr03_pX3) := by
        simp only [rkummerQuarticR45, sr03_pQuartic, ev5_add, ev5_scale, ev5_mul]
        rw [hX0, hX1, hX2, hX3]; push_cast; ring
      have hKy_expr : rkummerQuarticR45 (j45Sr2X r h₂ y₄) =
          sr03_Ev5 r h₁ h₂ x₄ y₄ (sr03_pQuartic sr03_pY0 sr03_pY1 sr03_pY2 sr03_pY3) := by
        simp only [rkummerQuarticR45, sr03_pQuartic, ev5_add, ev5_scale, ev5_mul]
        rw [hY0, hY1, hY2, hY3]; push_cast; ring
      have hBi_expr : rkummerBiquad45 0 3 (j45Sr2X r h₁ x₄) (j45Sr2X r h₂ y₄) =
          sr03_Ev5 r h₁ h₂ x₄ y₄ sr03_pBi_expr := by
        simp only [rkummerBiquad45, rkummerB14_45, rkummerSymPair45, rkummerDiagPair45,
            sr03_pBi_expr, ev5_add, ev5_scale, ev5_mul]
        rw [hX0, hX1, hX2, hX3, hY0, hY1, hY2, hY3]; push_cast; ring
      have hZi : j45Sr2ZVecC r h₁ h₂ x₄ y₄ 0 = 25 * sr03_Ev5 r h₁ h₂ x₄ y₄ sr03_pZi := by
        rw [hZi_expr, ev5_eq_of_zero sr03_pZ0_expr sr03_pZi rfl]
      have hZ4 : j45Sr2ZVecC r h₁ h₂ x₄ y₄ 3 = 625 * sr03_Ev5 r h₁ h₂ x₄ y₄ sr03_pZ4 := by
        rw [hZ4_expr, ev5_eq_of_zero sr03_pZ4_expr sr03_pZ4 rfl]
      have hWi : j45Sr2WPoly r h₁ h₂ x₄ y₄ 0 = 20 * f_r * sr03_Ev5 r h₁ h₂ x₄ y₄ sr03_pWi := by
        rw [hWi_expr, ev5_eq_of_zero sr03_pW0_expr sr03_pWi rfl]
      have hW3 : j45Sr2WPoly r h₁ h₂ x₄ y₄ 3 = 10 * sr03_Ev5 r h₁ h₂ x₄ y₄ sr03_pW3 := by
        rw [hW3_expr, ev5_eq_of_zero sr03_pW3_expr sr03_pW3 rfl]
      have hLam : 100 * j45Sr2Fr r * (h₁ - h₂) ^ 2 = 500 * sr03_Ev5 r h₁ h₂ x₄ y₄ sr03_pLam := by
        rw [hLam_expr, ev5_eq_of_zero sr03_pLam_expr sr03_pLam rfl]
      have hBi : rkummerBiquad45 0 3 (j45Sr2X r h₁ x₄) (j45Sr2X r h₂ y₄) =
          sr03_Ev5 r h₁ h₂ x₄ y₄ sr03_pBi := by
        rw [hBi_expr, ev5_eq_of_zero sr03_pBi_expr sr03_pBi rfl]
      have hKx_ev : sr03_Ev5 r h₁ h₂ x₄ y₄ sr03_pKx = 0 := by
        rw [← ev5_eq_of_zero (sr03_pQuartic sr03_pX0 sr03_pX1 sr03_pX2 sr03_pX3) sr03_pKx rfl,
            ← hKx_expr, hKx]
      have hKy_ev : sr03_Ev5 r h₁ h₂ x₄ y₄ sr03_pKy = 0 := by
        rw [← ev5_eq_of_zero (sr03_pQuartic sr03_pY0 sr03_pY1 sr03_pY2 sr03_pY3) sr03_pKy rfl,
            ← hKy_expr, hKy]
      have hMain : sr03_Zero5
          (sr03_Add5 (sr03_Add5 (sr03_Scale5 2 (sr03_Mul5 sr03_pZi sr03_pW3)) (sr03_Mul5 sr03_pZ4
            sr03_pWi))
            (sr03_Scale5 (-1) (sr03_Add5 (sr03_Scale5 8 (sr03_Mul5 sr03_pLam sr03_pBi))
              (sr03_Add5 (sr03_Mul5 sr03_pQx sr03_pKx) (sr03_Mul5 sr03_pQy sr03_pKy))))) = true :=
                rfl
      have hMain_ev := ev5_zero _ hMain
      simp only [ev5_add, ev5_scale, ev5_mul, hKx_ev, hKy_ev, mul_zero, add_zero] at hMain_ev
      push_cast at hMain_ev
      rw [hZi, hZ4, hWi, hW3, hLam, hBi, hFr]
      linear_combination (12500 * f_r) * hMain_ev

end SingmastersConjecture
