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

abbrev sr13_HP1 := List ℤ
abbrev sr13_HP2 := List sr13_HP1
abbrev sr13_HP3 := List sr13_HP2
abbrev sr13_HP4 := List sr13_HP3
abbrev sr13_HP5 := List sr13_HP4

def sr13_Add1 : sr13_HP1 → sr13_HP1 → sr13_HP1
  | [], q => q
  | p, [] => p
  | a :: as, b :: bs => (a + b) :: sr13_Add1 as bs

def sr13_Scale1 (c : ℤ) : sr13_HP1 → sr13_HP1
  | [] => []
  | a :: as => (c * a) :: sr13_Scale1 c as

def sr13_Mul1 : sr13_HP1 → sr13_HP1 → sr13_HP1
  | [], _ => []
  | _, [] => []
  | [a], q => if a == 0 then [] else sr13_Scale1 a q
  | a :: as, q =>
    if a == 0 then 0 :: sr13_Mul1 as q
    else sr13_Add1 (sr13_Scale1 a q) (0 :: sr13_Mul1 as q)

def sr13_lAdd {α : Type} (addS : α → α → α) : List α → List α → List α
  | [], q => q
  | p, [] => p
  | a :: as, b :: bs => addS a b :: sr13_lAdd addS as bs

def sr13_lScale {α : Type} (scS : ℤ → α → α) (c : ℤ) : List α → List α := List.map (scS c)

def sr13_lMul {α : Type} (z : α) (addS : α → α → α) (mulS : α → α → α) : List α → List α → List α
  | [], _ => []
  | _, [] => []
  | [a], q => q.map (mulS a)
  | a :: as, q => sr13_lAdd addS (q.map (mulS a)) (z :: sr13_lMul z addS mulS as q)

def sr13_Add2 := sr13_lAdd sr13_Add1
def sr13_Scale2 := sr13_lScale sr13_Scale1
def sr13_Mul2 := sr13_lMul ([] : sr13_HP1) sr13_Add1 sr13_Mul1
def sr13_Add3 := sr13_lAdd sr13_Add2
def sr13_Scale3 := sr13_lScale sr13_Scale2
def sr13_Mul3 := sr13_lMul ([] : sr13_HP2) sr13_Add2 sr13_Mul2
def sr13_Add4 := sr13_lAdd sr13_Add3
def sr13_Scale4 := sr13_lScale sr13_Scale3
def sr13_Mul4 := sr13_lMul ([] : sr13_HP3) sr13_Add3 sr13_Mul3
def sr13_Add5 := sr13_lAdd sr13_Add4
def sr13_Scale5 := sr13_lScale sr13_Scale4
def sr13_Mul5 := sr13_lMul ([] : sr13_HP4) sr13_Add4 sr13_Mul4

def sr13_Zero1 (l : sr13_HP1) : Bool := l.all (· == 0)
def sr13_Zero2 (l : sr13_HP2) : Bool := l.all sr13_Zero1
def sr13_Zero3 (l : sr13_HP3) : Bool := l.all sr13_Zero2
def sr13_Zero4 (l : sr13_HP4) : Bool := l.all sr13_Zero3
def sr13_Zero5 (l : sr13_HP5) : Bool := l.all sr13_Zero4

def sr13_Ev1 (r : ℚ) : sr13_HP1 → ℚ
  | [] => 0
  | a :: as => (a : ℚ) + r * sr13_Ev1 r as

def sr13_lEv {α : Type} (evS : α → ℚ) (x : ℚ) : List α → ℚ
  | [] => 0
  | a :: as => evS a + x * sr13_lEv evS x as

def sr13_Ev2 (r h2 : ℚ) : sr13_HP2 → ℚ := sr13_lEv (sr13_Ev1 r) h2
def sr13_Ev3 (r h1 h2 : ℚ) : sr13_HP3 → ℚ := sr13_lEv (sr13_Ev2 r h2) h1
def sr13_Ev4 (r h1 h2 y4 : ℚ) : sr13_HP4 → ℚ := sr13_lEv (sr13_Ev3 r h1 h2) y4
def sr13_Ev5 (r h1 h2 x4 y4 : ℚ) : sr13_HP5 → ℚ := sr13_lEv (sr13_Ev4 r h1 h2 y4) x4

def sr13_pFr1 : sr13_HP5 := [[[[[5,4,0,-5,0,1]]]]]
def sr13_pH1 : sr13_HP5 := [[[[],[[1]]]]]
def sr13_pH2 : sr13_HP5 := [[[[[],[1]]]]]
def sr13_pHdiff : sr13_HP5 := [[[[[],[-1]],[[1]]]]]
def sr13_pU1 : sr13_HP5 := [[[[[0,1]],[[1]]]]]
def sr13_pU2 : sr13_HP5 := [[[[[0,1],[1]]]]]
def sr13_pE1 : sr13_HP5 := [[[[[0,4],[1]],[[1]]]]]
def sr13_pE2 : sr13_HP5 := [[[[[0,0,6],[0,3]],[[0,3],[1]]]]]
def sr13_pC3n : sr13_HP5 := [[[[[],[0,0,-1]],[[0,0,1]]],[[[1]]]],[[[[-1]]]]]
def sr13_pC2n : sr13_HP5 := [[[[[],[0,5,0,-1]],[[0,-5,0,1]]],[[[0,-3]],[[-1]]]],[[[[0,3],[1]]]]]
def sr13_pC1n : sr13_HP5 := [[[[[],[-4,0,5]],[[4,0,-5]]],[[[0,0,3]],[[0,2]]]],[[[[0,0,-3],[0,-2]]]]]
def sr13_pT1 : sr13_HP5 :=
  [[[[],[[0,0,0,0,-25,0,11],[],[0,0,0,0,-1]],[[0,0,0,-5,0,4],[0,0,0,0,1]]],[[],[[],[0,0,1]],[[0,0,
    -1]]]],[[[],[[],[0,0,-1]]]]]
def sr13_pT2 : sr13_HP5 :=
  [[[[[],[],[0,0,0,5,0,-4]],[[0,0,21]]],[[],[[0,5,0,-4]]]],[[[[],[],[0,0,1]],[[0,5,0,-4]]],[[],
    [[1]]]]]
def sr13_pT3 : sr13_HP5 :=
  [[[[[],[0,0,-21,0,25,0,-11]]],[[[],[0,-5,0,4]]]],[[[[],[0,-5,0,4]]],[[[],[-1]]]]]
def sr13_pT4 : sr13_HP5 := [[[],[[[-4,0,15,0,-5]]]],[[[[4,0,-15,0,5]]]]]
def sr13_pG1x : sr13_HP5 := [[[[[4,0,-15,0,5]],[[0,-15,0,10]],[[-5,0,10]],[[0,5]],[[1]]]]]
def sr13_pG1y : sr13_HP5 := [[[[[4,0,-15,0,5],[0,-15,0,10],[-5,0,10],[0,5],[1]]]]]
def sr13_pB1sq : sr13_HP5 := [[[[[0,-10,0,6]],[[-5,0,9]],[[0,5]],[[1]]]],[[[[1]]]]]
def sr13_pD1sq : sr13_HP5 := [[[[[0,-10,0,6],[-5,0,9],[0,5],[1]]],[[[1]]]]]
def sr13_pX0 : sr13_HP5 := [[[[[1]]]]]
def sr13_pX1 : sr13_HP5 := [[[[[0,2]],[[1]]]]]
def sr13_pX2 : sr13_HP5 := [[[[[0,0,1]],[[0,1]]]]]
def sr13_pX3 : sr13_HP5 := [[],[[[[1]]]]]
def sr13_pY0 : sr13_HP5 := [[[[[1]]]]]
def sr13_pY1 : sr13_HP5 := [[[[[0,2],[1]]]]]
def sr13_pY2 : sr13_HP5 := [[[[[0,0,1],[0,1]]]]]
def sr13_pY3 : sr13_HP5 := [[[],[[[1]]]]]

def sr13_pKx : sr13_HP5 :=
  [[[[[16,200,40,-120,-31,0,10,0,1]],[[100,40,-180,-62,0,30,0,4]],[[0,-100,-47,0,30,0,6]],[[-20,
    -16,0,10,0,4]],[[0,0,0,0,1]]]],[[[[-20,-16,0,20,0,-4]],[[-8,0,30,0,-10]],[[0,10,0,-8]],[[0,0,
    -2]]]],[[[],[],[[1]]]]]
def sr13_pKy : sr13_HP5 :=
  [[[[[16,200,40,-120,-31,0,10,0,1],[100,40,-180,-62,0,30,0,4],[0,-100,-47,0,30,0,6],[-20,-16,0,10,
    0,4],[0,0,0,0,1]]],[[[-20,-16,0,20,0,-4],[-8,0,30,0,-10],[0,10,0,-8],[0,0,-2]]],[[[],[],[1]]]]]
def sr13_pZi : sr13_HP5 :=
  [[[[[],[],[20,16,0,-10,0,-2],[0,0,0,0,-1]],[[],[-40,-32,0,20,0,4],[0,0,0,0,1]],[[20,16,0,-10,0,
    -2],[0,0,0,0,1]],[[0,0,0,0,-1]]],[[[],[0,-10,0,4],[0,0,2]],[[0,10,0,-4],[0,0,-2]]],[[[0,2],
    [-1]],[[1]]]],[[[[],[0,10,0,-4]],[[0,-10,0,4],[0,0,-2]],[[0,0,2]]],[[[0,-4]]]],[[[[0,2],[1]],
    [[-1]]]]]
def sr13_pZ4 : sr13_HP5 :=
  [[[[[],[],[2000,2400,3040,0,-295,-1600,-650,-80,255,0,90,0,9],[0,1200,1420,368,-1100,-590,-140,
    106,0,90,0,12],[0,0,0,0,0,-60,-23,0,20,0,4]],[[],[-4000,-4800,-6080,0,590,3200,1300,160,-510,0,
    -180,0,-18],[0,-1200,-1420,-368,1100,590,140,-106,0,-90,0,-12],[400,640,256,-400,-320,0,42,0,
    30,0,6],[0,0,0,0,-20,-16,0,10,0,4]],[[2000,2400,3040,0,-295,-1600,-650,-80,255,0,90,0,9],[0,
    -1200,-1420,-368,1100,590,140,-106,0,-90,0,-12],[-800,-1280,-512,800,640,120,-38,0,-100,0,-20],
    [0,0,0,0,20,16,0,-10,0,-4],[0,0,0,0,0,0,0,0,1]],[[0,1200,1420,368,-1100,-590,-140,106,0,90,0,
    12],[400,640,256,-400,-320,0,42,0,30,0,6],[0,0,0,0,20,16,0,-10,0,-4],[0,0,0,0,0,0,0,0,-2]],[[0,
    0,0,0,0,-60,-23,0,20,0,4],[0,0,0,0,-20,-16,0,10,0,4],[0,0,0,0,0,0,0,0,1]]],[[[],[0,-520,-248,
    400,10,-600,64,0,100,0,-10],[0,0,-400,-150,120,260,0,-60,0,-24],[0,0,0,120,46,0,-40,0,-8]],[[0,
    520,248,-400,-10,600,-64,0,-100,0,10],[160,128,800,60,-720,-508,0,260,0,32],[0,-200,-160,-160,
    88,0,60,0,-12],[0,0,40,32,0,-20,0,-8]],[[-160,-128,-400,90,600,248,0,-200,0,-8],[0,400,320,
    -120,-370,0,50,0,42],[0,0,-80,-64,0,50,0,8],[0,0,0,0,0,0,-2]],[[0,-200,-160,160,236,0,-70,0,
    -22],[0,0,40,32,0,-40,0,8],[0,0,0,0,0,0,4]],[[0,0,0,0,0,10,0,-8],[0,0,0,0,0,0,-2]]],[[[16,200,
    40,-120,-31,0,10,0,1],[-100,-40,180,62,0,-30,0,-4],[0,-60,-23,0,20,0,4]],[[100,40,-180,-62,0,
    30,0,4],[0,160,70,0,-50,0,-10],[-20,-16,0,10,0,4]],[[0,-100,-47,0,30,0,6],[40,32,0,-20,0,-8],
    [0,0,0,0,1]],[[-20,-16,0,10,0,4],[0,0,0,0,-2]],[[0,0,0,0,1]]]],[[[[],[0,520,248,-400,-10,600,
    -64,0,-100,0,10],[-160,-128,-400,90,600,248,0,-200,0,-8],[0,-200,-160,160,236,0,-70,0,-22],[0,
    0,0,0,0,10,0,-8]],[[0,-520,-248,400,10,-600,64,0,100,0,-10],[160,128,800,60,-720,-508,0,260,0,
    32],[0,400,320,-120,-370,0,50,0,42],[0,0,40,32,0,-40,0,8],[0,0,0,0,0,0,-2]],[[0,0,-400,-150,
    120,260,0,-60,0,-24],[0,-200,-160,-160,88,0,60,0,-12],[0,0,-80,-64,0,50,0,8],[0,0,0,0,0,0,4]],
    [[0,0,0,120,46,0,-40,0,-8],[0,0,40,32,0,-20,0,-8],[0,0,0,0,0,0,-2]]],[[[-32,-400,-80,240,62,0,
    -20,0,-2],[],[0,0,84,0,-100,0,44],[0,0,0,-20,0,16]],[[],[0,0,-168,0,200,0,-88],[0,0,0,20,0,
    -16],[0,0,0,0,4]],[[0,0,84,0,-100,0,44],[0,0,0,20,0,-16],[0,0,0,0,-8]],[[0,0,0,-20,0,16],[0,0,
    0,0,4]]],[[[],[8,0,-30,0,10],[0,10,0,-8]],[[-8,0,30,0,-10],[0,-20,0,16],[0,0,-2]],[[0,10,0,-8],
    [0,0,4]],[[0,0,-2]]]],[[[[16,200,40,-120,-31,0,10,0,1],[100,40,-180,-62,0,30,0,4],[0,-100,-47,
    0,30,0,6],[-20,-16,0,10,0,4],[0,0,0,0,1]],[[-100,-40,180,62,0,-30,0,-4],[0,160,70,0,-50,0,-10],
    [40,32,0,-20,0,-8],[0,0,0,0,-2]],[[0,-60,-23,0,20,0,4],[-20,-16,0,10,0,4],[0,0,0,0,1]]],[[[],
    [-8,0,30,0,-10],[0,10,0,-8],[0,0,-2]],[[8,0,-30,0,10],[0,-20,0,16],[0,0,4]],[[0,10,0,-8],[0,0,
    -2]]],[[[],[],[1]],[[],[-2]],[[1]]]]]
def sr13_pWi : sr13_HP5 := [[[[[],[],[0,2],[1]],[[],[0,-4],[-1]],[[0,2],[-1]],[[1]]]]]
def sr13_pW3 : sr13_HP5 :=
  [[[[[200,320,128,-400,-320,80,264,0,-80,0,8],[80,64,-300,-320,100,396,0,-160,0,20],[0,-100,-80,
    80,164,0,-100,0,16],[0,0,20,16,0,-20,0,4]],[[80,64,-300,-320,100,396,0,-160,0,20],[16,-200,
    -280,120,561,0,-310,0,49],[-50,-60,90,213,0,-185,0,38],[0,20,20,0,-35,0,9]],[[0,-100,-80,80,
    164,0,-100,0,16],[-50,-60,90,213,0,-185,0,38],[0,60,73,0,-100,0,28],[10,8,0,-15,0,6]],[[0,0,20,
    16,0,-20,0,4],[0,20,20,0,-35,0,9],[10,8,0,-15,0,6],[0,0,0,0,1]]],[[[],[],[-10,-8,0,10,0,-2]],
    [[],[],[-4,0,15,0,-5]],[[],[],[0,5,0,-4]],[[],[],[0,0,-1]]]],[[[],[],[[-10,-8,0,10,0,-2],[-4,0,
    15,0,-5],[0,5,0,-4],[0,0,-1]]],[[],[],[[],[],[1]]]]]
def sr13_pLam : sr13_HP5 := [[[[[],[],[5,4,0,-5,0,1]],[[],[-10,-8,0,10,0,-2]],[[5,4,0,-5,0,1]]]]]
def sr13_pBi : sr13_HP5 :=
  [[[[[280,1320,256,0,-85,320,64,0,5],[330,128,0,-85,400,96,0,10],[0,-100,-20,120,32,0,5]],[[330,
    128,0,-85,400,96,0,10],[32,0,-85,440,136,0,20],[-50,-20,110,40,0,10]],[[0,-100,-20,120,32,0,5],
    [-50,-20,110,40,0,10],[0,20,8,0,5]]],[[[-100,-80,20,14,0,-20],[-20,0,7,0,-15]],[[-20,20,14,0,
    -35],[0,-1,0,-25]],[[10,16,0,-15],[4,0,-10]]]],[[[[-100,-80,20,14,0,-20],[-20,20,14,0,-35],[10,
    16,0,-15]],[[-20,0,7,0,-15],[0,-1,0,-25],[4,0,-10]]],[[[8,0,-30,0,2],[0,-15,0,2]],[[0,-15,0,2],
    [-5,0,2]]],[[[0,2]],[[1]]]],[[],[[[0,2],[1]]]]]
def sr13_pQx : sr13_HP5 :=
  [[[[[],[0,0,-80,-280,140,0,-60,0,24],[-100,-120,-340,160,0,-90,0,68],[0,-100,-5,0,-60,0,60],[0,0,
    0,-20,0,18],[0,0,0,0,1]],[[0,0,80,280,-140,0,60,0,-24],[200,160,320,-144,0,40,0,-64],[0,20,7,0,
    20,0,-40],[-20,-16,0,10],[0,0,0,0,3]],[[-100,-40,20,-16,0,50,0,-4],[0,140,21,0,20,0,-24],[40,
    32,0,0,0,-22],[0,0,0,0,-5]],[[0,-60,-23,0,20,0,4],[-20,-16,0,10,0,4],[0,0,0,0,1]]],[[[0,40,32,
    0,-40,0,8],[-20,-16,0,20,0,-4],[0,0,40,0,-32],[0,20,0,-20],[0,0,-2]],[[20,32,0,-80,0,24],[-8,0,
    -50,0,54],[0,0,0,12],[0,0,-4]],[[8,0,-10,0,-6],[0,-30,0,20],[0,0,8]],[[0,10,0,-8],[0,0,-2]]],
    [[[],[],[0,2],[1]],[[],[0,-8],[1]],[[0,2],[-3]],[[1]]]],[[[[0,-40,-32,0,40,0,-8],[-20,-32,0,80,
    0,-24],[-8,0,50,0,-26],[0,10,0,-12],[0,0,-2]],[[20,16,0,-20,0,4],[8,0,-30,0,10],[0,-10,0,8],[0,
    0,2]]],[[[],[],[0,4],[2]],[[],[],[-2]]]]]
def sr13_pQy : sr13_HP5 :=
  [[[[[],[0,0,80,280,-140,0,60,0,-24],[-100,-40,20,-16,0,50,0,-4],[0,-60,-23,0,20,0,4]],[[0,0,-80,
    -280,140,0,-60,0,24],[200,160,320,-144,0,40,0,-64],[0,140,21,0,20,0,-24],[-20,-16,0,10,0,4]],
    [[-100,-120,-340,160,0,-90,0,68],[0,20,7,0,20,0,-40],[40,32,0,0,0,-22],[0,0,0,0,1]],[[0,-100,
    -5,0,-60,0,60],[-20,-16,0,10],[0,0,0,0,-5]],[[0,0,0,-20,0,18],[0,0,0,0,3]],[[0,0,0,0,1]]],[[[0,
    -40,-32,0,40,0,-8],[20,16,0,-20,0,4]],[[-20,-32,0,80,0,-24],[8,0,-30,0,10]],[[-8,0,50,0,-26],
    [0,-10,0,8]],[[0,10,0,-12],[0,0,2]],[[0,0,-2]]]],[[[[0,40,32,0,-40,0,8],[20,32,0,-80,0,24],[8,
    0,-10,0,-6],[0,10,0,-8]],[[-20,-16,0,20,0,-4],[-8,0,-50,0,54],[0,-30,0,20],[0,0,-2]],[[0,0,40,
    0,-32],[0,0,0,12],[0,0,8]],[[0,20,0,-20],[0,0,-4]],[[0,0,-2]]],[[],[],[[0,4],[-2]],[[2]]]],
    [[[[],[],[0,2],[1]],[[],[0,-8],[-3]],[[0,2],[1]],[[1]]]]]

def sr13_pZ0_expr : sr13_HP5 := sr13_Mul5 sr13_pC3n sr13_pC3n
def sr13_pDcl_expr : sr13_HP5 := sr13_Mul5 sr13_pFr1 (sr13_Mul5 sr13_pHdiff sr13_pHdiff)
def sr13_pZ1_expr : sr13_HP5 :=
  sr13_Add5 (sr13_Add5 (sr13_Scale5 4 sr13_pDcl_expr) (sr13_Scale5 (-2) (sr13_Mul5 sr13_pC3n
    sr13_pC2n)))
    (sr13_Scale5 (-1) (sr13_Mul5 sr13_pE1 sr13_pZ0_expr))
def sr13_pZ2_expr : sr13_HP5 :=
  sr13_Add5 (sr13_Add5 (sr13_Mul5 sr13_pC2n sr13_pC2n) (sr13_Scale5 2 (sr13_Mul5 sr13_pC3n
    sr13_pC1n)))
    (sr13_Add5 (sr13_Scale5 (-1) (sr13_Mul5 sr13_pE1 sr13_pZ1_expr)) (sr13_Scale5 (-1) (sr13_Mul5
      sr13_pE2 sr13_pZ0_expr)))
def sr13_pWu_expr : sr13_HP5 :=
  sr13_Add5 (sr13_Add5 sr13_pT1 sr13_pT2) (sr13_Add5 sr13_pT3 sr13_pT4)
def sr13_pRest_expr : sr13_HP5 :=
  sr13_Add5
    (sr13_Add5
      (sr13_Add5 (sr13_Scale5 (-1) (sr13_Mul5 (sr13_Mul5 sr13_pE1 sr13_pE2) sr13_pZ0_expr))
                 (sr13_Scale5 (-1) (sr13_Mul5 sr13_pE1 (sr13_Mul5 sr13_pC2n sr13_pC2n))))
      (sr13_Add5 (sr13_Scale5 (-5) (sr13_Mul5 sr13_pE1 sr13_pZ0_expr))
                 (sr13_Scale5 4 (sr13_Mul5 sr13_pE2 sr13_pDcl_expr))))
    (sr13_Add5
      (sr13_Add5 (sr13_Scale5 (-4) (sr13_Mul5 sr13_pE2 (sr13_Mul5 sr13_pC2n sr13_pC3n)))
                 (sr13_Scale5 20 sr13_pDcl_expr))
      (sr13_Add5 (sr13_Scale5 2 (sr13_Mul5 sr13_pC1n sr13_pC2n))
                 (sr13_Scale5 (-10) (sr13_Mul5 sr13_pC2n sr13_pC3n))))
def sr13_pZ4_expr : sr13_HP5 :=
  sr13_Add5 (sr13_Mul5 sr13_pWu_expr sr13_pWu_expr) (sr13_Scale5 4 (sr13_Mul5 sr13_pFr1
  sr13_pRest_expr))

def sr13_pW0_expr : sr13_HP5 := sr13_Mul5 sr13_pHdiff sr13_pHdiff
def sr13_pW1_expr : sr13_HP5 := sr13_Mul5 sr13_pW0_expr (sr13_Add5 sr13_pU1 sr13_pU2)
def sr13_pW2_expr : sr13_HP5 := sr13_Mul5 sr13_pW0_expr (sr13_Mul5 sr13_pU1 sr13_pU2)
def sr13_pA1 : sr13_HP5 := sr13_Add5 sr13_pG1x (sr13_Scale5 (-1) (sr13_Mul5 sr13_pB1sq sr13_pH1))
def sr13_pA2 : sr13_HP5 := sr13_Add5 sr13_pG1y (sr13_Scale5 (-1) (sr13_Mul5 sr13_pD1sq sr13_pH2))
def sr13_pW3_expr : sr13_HP5 :=
  let u12 := sr13_Add5 sr13_pU1 sr13_pU2
  let u1m2 := sr13_Mul5 sr13_pU1 sr13_pU2
  let h1sq := sr13_Mul5 sr13_pH1 sr13_pH1
  let h2sq := sr13_Mul5 sr13_pH2 sr13_pH2
  let inner := sr13_Add5 (sr13_Add5 (sr13_Scale5 4 sr13_pFr1)
    (sr13_Add5 (sr13_Scale5 2 (sr13_Mul5 sr13_pA1 sr13_pH1)) (sr13_Scale5 2 (sr13_Mul5 sr13_pA2
      sr13_pH2))))
    (sr13_Add5 (sr13_Mul5 sr13_pB1sq h1sq) (sr13_Mul5 sr13_pD1sq h2sq))
  let term1 := sr13_Add5 (sr13_Scale5 2 (sr13_Mul5 sr13_pFr1 inner))
    (sr13_Mul5 (sr13_Mul5 sr13_pA1 sr13_pA2) (sr13_Mul5 sr13_pH1 sr13_pH2))
  let polyU :=
      sr13_Add5 (sr13_Add5 (sr13_Mul5 u12 u12) (sr13_Scale5 (-1) u1m2)) (sr13_Scale5 (-5) sr13_pX0)
  let term2 := sr13_Scale5 (-2) (sr13_Mul5 (sr13_Mul5 u12 polyU) sr13_pDcl_expr)
  sr13_Add5 term1 term2

def sr13_pLam_expr : sr13_HP5 := sr13_pDcl_expr

def sr13_pQuartic (k0 k1 k2 k3 : sr13_HP5) : sr13_HP5 :=
  let k0_2 := sr13_Mul5 k0 k0; let k0_3 := sr13_Mul5 k0_2 k0; let k0_4 := sr13_Mul5 k0_2 k0_2
  let k1_2 := sr13_Mul5 k1 k1; let k1_3 := sr13_Mul5 k1_2 k1
  let k2_2 := sr13_Mul5 k2 k2; let k2_3 := sr13_Mul5 k2_2 k2; let k2_4 := sr13_Mul5 k2_2 k2_2
  let k3_2 := sr13_Mul5 k3 k3
  sr13_Add5
    (sr13_Add5
      (sr13_Add5 (sr13_Scale5 16 k0_4) (sr13_Scale5 100 (sr13_Mul5 k0_3 k1)))
      (sr13_Add5 (sr13_Scale5 40 (sr13_Mul5 k0_3 k2)) (sr13_Scale5 (-20) (sr13_Mul5 k0_3 k3))))
    (sr13_Add5
      (sr13_Add5
        (sr13_Add5 (sr13_Scale5 20 (sr13_Mul5 (sr13_Mul5 k0_2 k1) k2)) (sr13_Scale5 (-8) (sr13_Mul5
          (sr13_Mul5 k0_2 k1) k3)))
        (sr13_Add5 (sr13_Scale5 33 (sr13_Mul5 k0_2 k2_2)) (sr13_Scale5 (-20) (sr13_Mul5 k0 k1_3))))
      (sr13_Add5
        (sr13_Add5 (sr13_Scale5 (-16) (sr13_Mul5 (sr13_Mul5 k0 k1_2) k2)) (sr13_Scale5 10 (sr13_Mul5
          (sr13_Mul5 (sr13_Mul5 k0 k1) k2) k3)))
        (sr13_Add5
          (sr13_Add5 (sr13_Scale5 10 (sr13_Mul5 k0 k2_3)) (sr13_Scale5 (-4) (sr13_Mul5 (sr13_Mul5 k0
            k2) k3_2)))
          (sr13_Add5 (sr13_Mul5 k1_2 k3_2) (sr13_Add5 (sr13_Scale5 (-2) (sr13_Mul5 (sr13_Mul5 k1
            k2_2) k3)) k2_4)))))

def sr13_pBi_expr : sr13_HP5 :=
  sr13_Add5 (sr13_Add5 (sr13_Add5 (sr13_Add5 (sr13_Add5 (sr13_Add5 (sr13_Add5 (sr13_Add5 (sr13_Add5
  (sr13_Add5 (sr13_Add5 (sr13_Add5 (sr13_Add5 (sr13_Add5 (sr13_Add5 (sr13_Add5 (sr13_Add5 (sr13_Add5
  (sr13_Add5 (sr13_Add5 (sr13_Add5 (sr13_Add5 (sr13_Add5 (sr13_Add5 (sr13_Add5 (sr13_Add5 (sr13_Add5
  (sr13_Add5 (sr13_Add5 (sr13_Add5 ((sr13_Scale5 (280) (sr13_Mul5 (sr13_Mul5 sr13_pX0 sr13_pX0)
  (sr13_Mul5 sr13_pY0 sr13_pY0)))) (sr13_Scale5 (330) (sr13_Add5 (sr13_Mul5 (sr13_Mul5 sr13_pX0
  sr13_pX0) (sr13_Mul5 sr13_pY0 sr13_pY1)) (sr13_Mul5 (sr13_Mul5 sr13_pX0 sr13_pX1) (sr13_Mul5
  sr13_pY0 sr13_pY0))))) (sr13_Scale5 (64) (sr13_Add5 (sr13_Mul5 (sr13_Mul5 sr13_pX0 sr13_pX0)
  (sr13_Mul5 sr13_pY0 sr13_pY2)) (sr13_Mul5 (sr13_Mul5 sr13_pX0 sr13_pX2) (sr13_Mul5 sr13_pY0
  sr13_pY0))))) (sr13_Scale5 (-100) (sr13_Add5 (sr13_Mul5 (sr13_Mul5 sr13_pX0 sr13_pX0) (sr13_Mul5
  sr13_pY0 sr13_pY3)) (sr13_Mul5 (sr13_Mul5 sr13_pX0 sr13_pX3) (sr13_Mul5 sr13_pY0 sr13_pY0)))))
  (sr13_Scale5 (-20) (sr13_Add5 (sr13_Mul5 (sr13_Mul5 sr13_pX0 sr13_pX0) (sr13_Mul5 sr13_pY1
  sr13_pY3)) (sr13_Mul5 (sr13_Mul5 sr13_pX1 sr13_pX3) (sr13_Mul5 sr13_pY0 sr13_pY0))))) (sr13_Scale5
  (20) (sr13_Add5 (sr13_Mul5 (sr13_Mul5 sr13_pX0 sr13_pX0) (sr13_Mul5 sr13_pY2 sr13_pY2)) (sr13_Mul5
  (sr13_Mul5 sr13_pX2 sr13_pX2) (sr13_Mul5 sr13_pY0 sr13_pY0))))) (sr13_Scale5 (32) (sr13_Mul5
  (sr13_Mul5 sr13_pX0 sr13_pX1) (sr13_Mul5 sr13_pY0 sr13_pY1)))) (sr13_Scale5 (200) (sr13_Add5
  (sr13_Mul5 (sr13_Mul5 sr13_pX0 sr13_pX1) (sr13_Mul5 sr13_pY0 sr13_pY2)) (sr13_Mul5 (sr13_Mul5
  sr13_pX0 sr13_pX2) (sr13_Mul5 sr13_pY0 sr13_pY1))))) (sr13_Scale5 (-20) (sr13_Add5 (sr13_Mul5
  (sr13_Mul5 sr13_pX0 sr13_pX1) (sr13_Mul5 sr13_pY0 sr13_pY3)) (sr13_Mul5 (sr13_Mul5 sr13_pX0
  sr13_pX3) (sr13_Mul5 sr13_pY0 sr13_pY1))))) (sr13_Scale5 (-50) (sr13_Add5 (sr13_Mul5 (sr13_Mul5
  sr13_pX0 sr13_pX1) (sr13_Mul5 sr13_pY1 sr13_pY1)) (sr13_Mul5 (sr13_Mul5 sr13_pX1 sr13_pX1)
  (sr13_Mul5 sr13_pY0 sr13_pY1))))) (sr13_Scale5 (-20) (sr13_Add5 (sr13_Mul5 (sr13_Mul5 sr13_pX0
  sr13_pX1) (sr13_Mul5 sr13_pY1 sr13_pY2)) (sr13_Mul5 (sr13_Mul5 sr13_pX1 sr13_pX2) (sr13_Mul5
  sr13_pY0 sr13_pY1))))) (sr13_Scale5 (20) (sr13_Add5 (sr13_Mul5 (sr13_Mul5 sr13_pX0 sr13_pX1)
  (sr13_Mul5 sr13_pY2 sr13_pY2)) (sr13_Mul5 (sr13_Mul5 sr13_pX2 sr13_pX2) (sr13_Mul5 sr13_pY0
  sr13_pY1))))) (sr13_Scale5 (8) (sr13_Add5 (sr13_Mul5 (sr13_Mul5 sr13_pX0 sr13_pX1) (sr13_Mul5
  sr13_pY2 sr13_pY3)) (sr13_Mul5 (sr13_Mul5 sr13_pX2 sr13_pX3) (sr13_Mul5 sr13_pY0 sr13_pY1)))))
  (sr13_Scale5 (35) (sr13_Mul5 (sr13_Mul5 sr13_pX0 sr13_pX2) (sr13_Mul5 sr13_pY0 sr13_pY2))))
  (sr13_Scale5 (-20) (sr13_Add5 (sr13_Mul5 (sr13_Mul5 sr13_pX0 sr13_pX2) (sr13_Mul5 sr13_pY0
  sr13_pY3)) (sr13_Mul5 (sr13_Mul5 sr13_pX0 sr13_pX3) (sr13_Mul5 sr13_pY0 sr13_pY2)))))
  (sr13_Scale5 (20) (sr13_Add5 (sr13_Mul5 (sr13_Mul5 sr13_pX0 sr13_pX2) (sr13_Mul5 sr13_pY1
  sr13_pY2)) (sr13_Mul5 (sr13_Mul5 sr13_pX1 sr13_pX2) (sr13_Mul5 sr13_pY0 sr13_pY2)))))
  (sr13_Scale5 (-25) (sr13_Add5 (sr13_Mul5 (sr13_Mul5 sr13_pX0 sr13_pX2) (sr13_Mul5 sr13_pY1
  sr13_pY3)) (sr13_Mul5 (sr13_Mul5 sr13_pX1 sr13_pX3) (sr13_Mul5 sr13_pY0 sr13_pY2)))))
  (sr13_Scale5 (16) (sr13_Add5 (sr13_Mul5 (sr13_Mul5 sr13_pX0 sr13_pX2) (sr13_Mul5 sr13_pY2
  sr13_pY2)) (sr13_Mul5 (sr13_Mul5 sr13_pX2 sr13_pX2) (sr13_Mul5 sr13_pY0 sr13_pY2)))))
  (sr13_Scale5 (8) (sr13_Mul5 (sr13_Mul5 sr13_pX0 sr13_pX3) (sr13_Mul5 sr13_pY0 sr13_pY3))))
  (sr13_Scale5 (10) (sr13_Add5 (sr13_Mul5 (sr13_Mul5 sr13_pX0 sr13_pX3) (sr13_Mul5 sr13_pY1
  sr13_pY1)) (sr13_Mul5 (sr13_Mul5 sr13_pX1 sr13_pX1) (sr13_Mul5 sr13_pY0 sr13_pY3)))))
  (sr13_Scale5 (8) (sr13_Add5 (sr13_Mul5 (sr13_Mul5 sr13_pX0 sr13_pX3) (sr13_Mul5 sr13_pY1
  sr13_pY2)) (sr13_Mul5 (sr13_Mul5 sr13_pX1 sr13_pX2) (sr13_Mul5 sr13_pY0 sr13_pY3)))))
  (sr13_Scale5 (-5) (sr13_Add5 (sr13_Mul5 (sr13_Mul5 sr13_pX0 sr13_pX3) (sr13_Mul5 sr13_pY2
  sr13_pY3)) (sr13_Mul5 (sr13_Mul5 sr13_pX2 sr13_pX3) (sr13_Mul5 sr13_pY0 sr13_pY3)))))
  (sr13_Scale5 (10) (sr13_Add5 (sr13_Mul5 (sr13_Mul5 sr13_pX1 sr13_pX1) (sr13_Mul5 sr13_pY1
  sr13_pY2)) (sr13_Mul5 (sr13_Mul5 sr13_pX1 sr13_pX2) (sr13_Mul5 sr13_pY1 sr13_pY1)))))
  (sr13_Scale5 (4) (sr13_Add5 (sr13_Mul5 (sr13_Mul5 sr13_pX1 sr13_pX1) (sr13_Mul5 sr13_pY1
  sr13_pY3)) (sr13_Mul5 (sr13_Mul5 sr13_pX1 sr13_pX3) (sr13_Mul5 sr13_pY1 sr13_pY1)))))
  (sr13_Scale5 (8) (sr13_Mul5 (sr13_Mul5 sr13_pX1 sr13_pX2) (sr13_Mul5 sr13_pY1 sr13_pY2))))
  (sr13_Scale5 (-5) (sr13_Add5 (sr13_Mul5 (sr13_Mul5 sr13_pX1 sr13_pX2) (sr13_Mul5 sr13_pY2
  sr13_pY3)) (sr13_Mul5 (sr13_Mul5 sr13_pX2 sr13_pX3) (sr13_Mul5 sr13_pY1 sr13_pY2)))))
  (sr13_Scale5 (-5) (sr13_Mul5 (sr13_Mul5 sr13_pX1 sr13_pX3) (sr13_Mul5 sr13_pY1 sr13_pY3))))
  (sr13_Scale5 (-5) (sr13_Add5 (sr13_Mul5 (sr13_Mul5 sr13_pX1 sr13_pX3) (sr13_Mul5 sr13_pY2
  sr13_pY2)) (sr13_Mul5 (sr13_Mul5 sr13_pX2 sr13_pX2) (sr13_Mul5 sr13_pY1 sr13_pY3))))) (sr13_Add5
  (sr13_Mul5 (sr13_Mul5 sr13_pX1 sr13_pX3) (sr13_Mul5 sr13_pY3 sr13_pY3)) (sr13_Mul5 (sr13_Mul5
  sr13_pX3 sr13_pX3) (sr13_Mul5 sr13_pY1 sr13_pY3)))) (sr13_Scale5 (5) (sr13_Mul5 (sr13_Mul5
  sr13_pX2 sr13_pX2) (sr13_Mul5 sr13_pY2 sr13_pY2)))) (sr13_Scale5 (2) (sr13_Mul5 (sr13_Mul5
  sr13_pX2 sr13_pX3) (sr13_Mul5 sr13_pY2 sr13_pY3)))

set_option maxHeartbeats 2000000 in
-- Ported proof from LEMMA proof graph.
theorem j45_sr2_row4_13 (r h₁ h₂ x₄ y₄ : ℚ)
    (hKx : rkummerQuarticR45 (j45Sr2X r h₁ x₄) = 0)
    (hKy : rkummerQuarticR45 (j45Sr2X r h₂ y₄) = 0) :
    20 * j45Sr2Fr r * j45Sr2ZVecC r h₁ h₂ x₄ y₄ 1 * j45Sr2WPoly r h₁ h₂ x₄ y₄ 3 +
      j45Sr2ZVecC r h₁ h₂ x₄ y₄ 3 * j45Sr2WPoly r h₁ h₂ x₄ y₄ 1 =
      40 * j45Sr2Fr r * (100 * j45Sr2Fr r * (h₁ - h₂) ^ 2) *
        rkummerBiquad45 1 3 (j45Sr2X r h₁ x₄) (j45Sr2X r h₂ y₄) :=
by
  exact
    let rec ev1_add (r : ℚ) : ∀ p q : sr13_HP1, sr13_Ev1 r (sr13_Add1 p q) =
        sr13_Ev1 r p + sr13_Ev1 r q
      | [], q => by simp [sr13_Add1, sr13_Ev1]
      | a :: as, [] => by simp [sr13_Add1, sr13_Ev1]
      | a :: as, b :: bs => by
        simp only [sr13_Add1, sr13_Ev1, Int.cast_add]
        rw [ev1_add r as bs]; ring
    let rec ev1_scale (r : ℚ) (c : ℤ) : ∀ p : sr13_HP1, sr13_Ev1 r (sr13_Scale1 c p) =
        (c : ℚ) * sr13_Ev1 r p
      | [] => by simp [sr13_Scale1, sr13_Ev1]
      | a :: as => by
        simp only [sr13_Scale1, sr13_Ev1, Int.cast_mul]
        rw [ev1_scale r c as]; ring
    let rec ev1_mul (r : ℚ) : ∀ p q : sr13_HP1, sr13_Ev1 r (sr13_Mul1 p q) =
        sr13_Ev1 r p * sr13_Ev1 r q
      | [], _ => by simp [sr13_Mul1, sr13_Ev1]
      | _ :: _, [] => by simp [sr13_Mul1, sr13_Ev1]
      | [a], b :: bs => by
        simp only [sr13_Mul1]
        by_cases ha : a = 0
        · subst ha; simp [sr13_Ev1]
        · have hne : (a == 0) = false := beq_false_of_ne ha
          rw [hne]; simp only [Bool.false_eq_true, ↓reduceIte, ev1_scale, sr13_Ev1]; ring
      | a :: a2 :: as, b :: bs => by
        simp only [sr13_Mul1]
        by_cases ha : a = 0
        · subst ha
          simp only [beq_self_eq_true, ↓reduceIte, sr13_Ev1, Int.cast_zero, zero_add]
          rw [ev1_mul r (a2 :: as) (b :: bs)]; simp only [sr13_Ev1]; ring
        · have hne : (a == 0) = false := beq_false_of_ne ha
          rw [hne]; simp only [Bool.false_eq_true, ↓reduceIte, ev1_add, ev1_scale, sr13_Ev1,
              Int.cast_zero, zero_add]
          rw [ev1_mul r (a2 :: as) (b :: bs)]; simp only [sr13_Ev1]; ring
    let rec ev1_zero (r : ℚ) : ∀ p : sr13_HP1, sr13_Zero1 p = true → sr13_Ev1 r p = 0
      | [], _ => rfl
      | a :: as, h => by
        simp only [sr13_Zero1, List.all_cons, Bool.and_eq_true, beq_iff_eq] at h
        simp only [sr13_Ev1, h.1, Int.cast_zero, zero_add, ev1_zero r as h.2, mul_zero]
    let rec lEv_add {α : Type} (evS : α → ℚ) (addS : α → α → α) (x : ℚ)
        (hA : ∀ a b, evS (addS a b) = evS a + evS b) :
        ∀ p q : List α, sr13_lEv evS x (sr13_lAdd addS p q) = sr13_lEv evS x p + sr13_lEv evS x q
      | [], q => by simp [sr13_lAdd, sr13_lEv]
      | a :: as, [] => by simp [sr13_lAdd, sr13_lEv]
      | a :: as, b :: bs => by
        simp only [sr13_lAdd, sr13_lEv, hA]
        rw [lEv_add evS addS x hA as bs]; ring
    let rec lEv_scale {α : Type} (evS : α → ℚ) (scS : ℤ → α → α) (x : ℚ) (c : ℤ)
        (hS : ∀ a, evS (scS c a) = (c : ℚ) * evS a) :
        ∀ p : List α, sr13_lEv evS x (sr13_lScale scS c p) = (c : ℚ) * sr13_lEv evS x p
      | [] => by simp [sr13_lScale, sr13_lEv]
      | a :: as => by
        change evS (scS c a) + x * sr13_lEv evS x (sr13_lScale scS c as) = _
        rw [hS, lEv_scale evS scS x c hS as]; simp only [sr13_lEv]; ring
    let rec lEv_map_mul {α : Type} (evS : α → ℚ) (mulS : α → α → α) (x : ℚ)
        (hM : ∀ a b, evS (mulS a b) = evS a * evS b) (a : α) :
        ∀ q : List α, sr13_lEv evS x (q.map (mulS a)) = evS a * sr13_lEv evS x q
      | [] => by simp [sr13_lEv]
      | b :: bs => by
        simp only [List.map_cons, sr13_lEv, hM]
        rw [lEv_map_mul evS mulS x hM a bs]; ring
    let rec lEv_mul {α : Type} (evS : α → ℚ) (z : α) (addS : α → α → α) (mulS : α → α → α) (x : ℚ)
        (hz : evS z = 0)
        (hA : ∀ a b, evS (addS a b) = evS a + evS b)
        (hM : ∀ a b, evS (mulS a b) = evS a * evS b) :
        ∀ p q : List α, sr13_lEv evS x (sr13_lMul z addS mulS p q) =
          sr13_lEv evS x p * sr13_lEv evS x q
      | [], _ => by simp [sr13_lMul, sr13_lEv]
      | _ :: _, [] => by simp [sr13_lMul, sr13_lEv]
      | [a], b :: bs => by
        simp only [sr13_lMul, lEv_map_mul evS mulS x hM, sr13_lEv]; ring
      | a :: a2 :: as, b :: bs => by
        simp only [sr13_lMul]
        rw [lEv_add evS addS x hA, lEv_map_mul evS mulS x hM]
        simp only [sr13_lEv, hz, zero_add]
        rw [lEv_mul evS z addS mulS x hz hA hM (a2 :: as) (b :: bs)]; simp only [sr13_lEv]; ring
    let rec lEv_zero {α : Type} (evS : α → ℚ) (zS : α → Bool) (x : ℚ)
        (hZ : ∀ a, zS a = true → evS a = 0) :
        ∀ p : List α, p.all zS = true → sr13_lEv evS x p = 0
      | [], _ => rfl
      | a :: as, h => by
        simp only [List.all_cons, Bool.and_eq_true] at h
        simp only [sr13_lEv, hZ a h.1, zero_add, lEv_zero evS zS x hZ as h.2, mul_zero]
    have ev2_add := lEv_add (sr13_Ev1 r) sr13_Add1 h₂ (ev1_add r)
    have ev2_scale := fun c => lEv_scale (sr13_Ev1 r) sr13_Scale1 h₂ c (ev1_scale r c)
    have ev2_mul := lEv_mul (sr13_Ev1 r) [] sr13_Add1 sr13_Mul1 h₂ rfl (ev1_add r) (ev1_mul r)
    have ev2_zero := lEv_zero (sr13_Ev1 r) sr13_Zero1 h₂ (ev1_zero r)
    have ev3_add := lEv_add (sr13_Ev2 r h₂) sr13_Add2 h₁ ev2_add
    have ev3_scale := fun c => lEv_scale (sr13_Ev2 r h₂) sr13_Scale2 h₁ c (ev2_scale c)
    have ev3_mul := lEv_mul (sr13_Ev2 r h₂) [] sr13_Add2 sr13_Mul2 h₁ rfl ev2_add ev2_mul
    have ev3_zero := lEv_zero (sr13_Ev2 r h₂) sr13_Zero2 h₁ ev2_zero
    have ev4_add := lEv_add (sr13_Ev3 r h₁ h₂) sr13_Add3 y₄ ev3_add
    have ev4_scale := fun c => lEv_scale (sr13_Ev3 r h₁ h₂) sr13_Scale3 y₄ c (ev3_scale c)
    have ev4_mul := lEv_mul (sr13_Ev3 r h₁ h₂) [] sr13_Add3 sr13_Mul3 y₄ rfl ev3_add ev3_mul
    have ev4_zero := lEv_zero (sr13_Ev3 r h₁ h₂) sr13_Zero3 y₄ ev3_zero
    have ev5_add : ∀ p q, sr13_Ev5 r h₁ h₂ x₄ y₄ (sr13_Add5 p q) =
        sr13_Ev5 r h₁ h₂ x₄ y₄ p + sr13_Ev5 r h₁ h₂ x₄ y₄ q :=
      lEv_add (sr13_Ev4 r h₁ h₂ y₄) sr13_Add4 x₄ ev4_add
    have ev5_scale : ∀ c p, sr13_Ev5 r h₁ h₂ x₄ y₄ (sr13_Scale5 c p) =
        (c : ℚ) * sr13_Ev5 r h₁ h₂ x₄ y₄ p :=
      fun c => lEv_scale (sr13_Ev4 r h₁ h₂ y₄) sr13_Scale4 x₄ c (ev4_scale c)
    have ev5_mul : ∀ p q, sr13_Ev5 r h₁ h₂ x₄ y₄ (sr13_Mul5 p q) =
        sr13_Ev5 r h₁ h₂ x₄ y₄ p * sr13_Ev5 r h₁ h₂ x₄ y₄ q :=
      lEv_mul (sr13_Ev4 r h₁ h₂ y₄) [] sr13_Add4 sr13_Mul4 x₄ rfl ev4_add ev4_mul
    have ev5_zero : ∀ p, sr13_Zero5 p = true → sr13_Ev5 r h₁ h₂ x₄ y₄ p = 0 :=
      lEv_zero (sr13_Ev4 r h₁ h₂ y₄) sr13_Zero4 x₄ ev4_zero
    have ev5_eq_of_zero : ∀ p q : sr13_HP5,
        sr13_Zero5 (sr13_Add5 p (sr13_Scale5 (-1) q)) = true →
        sr13_Ev5 r h₁ h₂ x₄ y₄ p = sr13_Ev5 r h₁ h₂ x₄ y₄ q := by
      intro p q h
      have h0 := ev5_zero _ h
      rw [ev5_add, ev5_scale] at h0
      push_cast at h0
      linarith
    by
      set f_r : ℚ := r ^ 5 - 5 * r ^ 3 + 4 * r + 5
      have hFr1 : sr13_Ev5 r h₁ h₂ x₄ y₄ sr13_pFr1 = f_r := by
        simp only [sr13_pFr1, sr13_Ev5, sr13_Ev4, sr13_Ev3, sr13_Ev2, sr13_lEv, sr13_Ev1, f_r]
        push_cast; ring
      have hFr : j45Sr2Fr r = 5 * f_r := rfl
      have hH1 : sr13_Ev5 r h₁ h₂ x₄ y₄ sr13_pH1 = h₁ := by
        simp only [sr13_pH1, sr13_Ev5, sr13_Ev4, sr13_Ev3, sr13_Ev2, sr13_lEv,
            sr13_Ev1]; push_cast; ring
      have hH2 : sr13_Ev5 r h₁ h₂ x₄ y₄ sr13_pH2 = h₂ := by
        simp only [sr13_pH2, sr13_Ev5, sr13_Ev4, sr13_Ev3, sr13_Ev2, sr13_lEv,
            sr13_Ev1]; push_cast; ring
      have hHdiff : sr13_Ev5 r h₁ h₂ x₄ y₄ sr13_pHdiff = h₁ - h₂ := by
        simp only [sr13_pHdiff, sr13_Ev5, sr13_Ev4, sr13_Ev3, sr13_Ev2, sr13_lEv,
            sr13_Ev1]; push_cast; ring
      have hU1 : sr13_Ev5 r h₁ h₂ x₄ y₄ sr13_pU1 = r + h₁ := by
        simp only [sr13_pU1, sr13_Ev5, sr13_Ev4, sr13_Ev3, sr13_Ev2, sr13_lEv,
            sr13_Ev1]; push_cast; ring
      have hU2 : sr13_Ev5 r h₁ h₂ x₄ y₄ sr13_pU2 = r + h₂ := by
        simp only [sr13_pU2, sr13_Ev5, sr13_Ev4, sr13_Ev3, sr13_Ev2, sr13_lEv,
            sr13_Ev1]; push_cast; ring
      have hE1 : sr13_Ev5 r h₁ h₂ x₄ y₄ sr13_pE1 = 2 * r + (r + h₁) + (r + h₂) := by
        simp only [sr13_pE1, sr13_Ev5, sr13_Ev4, sr13_Ev3, sr13_Ev2, sr13_lEv,
            sr13_Ev1]; push_cast; ring
      have hE2 : sr13_Ev5 r h₁ h₂ x₄ y₄ sr13_pE2 = r ^ 2 + 2 * r * ((r + h₁) + (r + h₂)) + (r +
          h₁) * (r + h₂) := by
        simp only [sr13_pE2, sr13_Ev5, sr13_Ev4, sr13_Ev3, sr13_Ev2, sr13_lEv,
            sr13_Ev1]; push_cast; ring
      have hC3n : j45Sr2C3 r h₁ h₂ x₄ y₄ = 5 * sr13_Ev5 r h₁ h₂ x₄ y₄ sr13_pC3n := by
        simp only [j45Sr2C3, sr13_pC3n, sr13_Ev5, sr13_Ev4, sr13_Ev3, sr13_Ev2, sr13_lEv,
            sr13_Ev1]; push_cast; ring
      have hC2n : j45Sr2C2 r h₁ h₂ x₄ y₄ = 5 * sr13_Ev5 r h₁ h₂ x₄ y₄ sr13_pC2n := by
        simp only [j45Sr2C2, sr13_pC2n, sr13_Ev5, sr13_Ev4, sr13_Ev3, sr13_Ev2, sr13_lEv,
            sr13_Ev1]; push_cast; ring
      have hC1n : j45Sr2C1 r h₁ h₂ x₄ y₄ = 5 * sr13_Ev5 r h₁ h₂ x₄ y₄ sr13_pC1n := by
        simp only [j45Sr2C1, sr13_pC1n, sr13_Ev5, sr13_Ev4, sr13_Ev3, sr13_Ev2, sr13_lEv,
            sr13_Ev1]; push_cast; ring
      have hWu_expr : j45Sr2Wu r h₁ h₂ x₄ y₄ = 25 * sr13_Ev5 r h₁ h₂ x₄ y₄ sr13_pWu_expr := by
        have ht1 : 5 * sr13_Ev5 r h₁ h₂ x₄ y₄ sr13_pT1 =
            5 * h₁ ^ 2 * h₂ * r ^ 4 + 20 * h₁ ^ 2 * r ^ 5 - 25 * h₁ ^ 2 * r ^ 3 -
              5 * h₁ ^ 2 * r ^ 2 * y₄ -
            5 * h₁ * h₂ ^ 2 * r ^ 4 - 5 * h₁ * h₂ * r ^ 2 * x₄ + 5 * h₁ * h₂ * r ^ 2 * y₄ +
              55 * h₁ * r ^ 6 - 125 * h₁ * r ^ 4 := by
          simp only [sr13_pT1, sr13_Ev5, sr13_Ev4, sr13_Ev3, sr13_Ev2, sr13_lEv,
              sr13_Ev1]; push_cast; ring
        have ht2 : 5 * sr13_Ev5 r h₁ h₂ x₄ y₄ sr13_pT2 =
            -20 * h₁ * r ^ 3 * x₄ - 20 * h₁ * r ^ 3 * y₄ + 105 * h₁ * r ^ 2 + 25 * h₁ * r * x₄ +
            25 * h₁ * r * y₄ + 5 * h₁ * x₄ * y₄ - 20 * h₂ ^ 2 * r ^ 5 + 25 * h₂ ^ 2 * r ^ 3 +
              5 * h₂ ^ 2 * r ^ 2 * x₄ := by
          simp only [sr13_pT2, sr13_Ev5, sr13_Ev4, sr13_Ev3, sr13_Ev2, sr13_lEv,
              sr13_Ev1]; push_cast; ring
        have ht3 : 5 * sr13_Ev5 r h₁ h₂ x₄ y₄ sr13_pT3 =
            -55 * h₂ * r ^ 6 + 125 * h₂ * r ^ 4 + 20 * h₂ * r ^ 3 * x₄ + 20 * h₂ * r ^ 3 * y₄ -
            105 * h₂ * r ^ 2 - 25 * h₂ * r * x₄ - 25 * h₂ * r * y₄ - 5 * h₂ * x₄ * y₄ := by
          simp only [sr13_pT3, sr13_Ev5, sr13_Ev4, sr13_Ev3, sr13_Ev2, sr13_lEv,
              sr13_Ev1]; push_cast; ring
        have ht4 : 5 * sr13_Ev5 r h₁ h₂ x₄ y₄ sr13_pT4 =
            25 * r ^ 4 * x₄ - 25 * r ^ 4 * y₄ - 75 * r ^ 2 * x₄ + 75 * r ^ 2 * y₄ +
              20 * x₄ - 20 * y₄ := by
          simp only [sr13_pT4, sr13_Ev5, sr13_Ev4, sr13_Ev3, sr13_Ev2, sr13_lEv,
              sr13_Ev1]; push_cast; ring
        simp only [j45Sr2Wu, sr13_pWu_expr, ev5_add]
        linarith
      have hG1x : j45Sr2G1 r h₁ = 5 * sr13_Ev5 r h₁ h₂ x₄ y₄ sr13_pG1x := by
        simp only [j45Sr2G1, sr13_pG1x, sr13_Ev5, sr13_Ev4, sr13_Ev3, sr13_Ev2, sr13_lEv,
            sr13_Ev1]; push_cast; ring
      have hG1y : j45Sr2G1 r h₂ = 5 * sr13_Ev5 r h₁ h₂ x₄ y₄ sr13_pG1y := by
        simp only [j45Sr2G1, sr13_pG1y, sr13_Ev5, sr13_Ev4, sr13_Ev3, sr13_Ev2, sr13_lEv,
            sr13_Ev1]; push_cast; ring
      have hB1sq : 5 * (x₄ + (r + (r + h₁)) * ((r + (r + h₁)) ^ 2 - r * (r + h₁) - 5)) =
          5 * sr13_Ev5 r h₁ h₂ x₄ y₄ sr13_pB1sq := by
        simp only [sr13_pB1sq, sr13_Ev5, sr13_Ev4, sr13_Ev3, sr13_Ev2, sr13_lEv,
            sr13_Ev1]; push_cast; ring
      have hD1sq : 5 * (y₄ + (r + (r + h₂)) * ((r + (r + h₂)) ^ 2 - r * (r + h₂) - 5)) =
          5 * sr13_Ev5 r h₁ h₂ x₄ y₄ sr13_pD1sq := by
        simp only [sr13_pD1sq, sr13_Ev5, sr13_Ev4, sr13_Ev3, sr13_Ev2, sr13_lEv,
            sr13_Ev1]; push_cast; ring
      have hX0 : j45Sr2X r h₁ x₄ 0 = sr13_Ev5 r h₁ h₂ x₄ y₄ sr13_pX0 := by
        simp only [j45Sr2X, sr13_pX0, sr13_Ev5, sr13_Ev4, sr13_Ev3, sr13_Ev2, sr13_lEv, sr13_Ev1,
            Matrix.cons_val_zero]; push_cast; ring
      have hX1 : j45Sr2X r h₁ x₄ 1 = sr13_Ev5 r h₁ h₂ x₄ y₄ sr13_pX1 := by
        simp only [j45Sr2X, sr13_pX1, sr13_Ev5, sr13_Ev4, sr13_Ev3, sr13_Ev2, sr13_lEv, sr13_Ev1,
            Matrix.cons_val_one]; push_cast; ring
      have hX2 : j45Sr2X r h₁ x₄ 2 = sr13_Ev5 r h₁ h₂ x₄ y₄ sr13_pX2 := by
        simp only [j45Sr2X, sr13_pX2, sr13_Ev5, sr13_Ev4, sr13_Ev3, sr13_Ev2, sr13_lEv, sr13_Ev1,
            Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]; push_cast; ring
      have hX3 : j45Sr2X r h₁ x₄ 3 = sr13_Ev5 r h₁ h₂ x₄ y₄ sr13_pX3 := by
        simp only [j45Sr2X, sr13_pX3, sr13_Ev5, sr13_Ev4, sr13_Ev3, sr13_Ev2, sr13_lEv, sr13_Ev1,
            Matrix.cons_val_three, Matrix.tail_cons, Matrix.head_cons]; push_cast; ring
      have hY0 : j45Sr2X r h₂ y₄ 0 = sr13_Ev5 r h₁ h₂ x₄ y₄ sr13_pY0 := by
        simp only [j45Sr2X, sr13_pY0, sr13_Ev5, sr13_Ev4, sr13_Ev3, sr13_Ev2, sr13_lEv, sr13_Ev1,
            Matrix.cons_val_zero]; push_cast; ring
      have hY1 : j45Sr2X r h₂ y₄ 1 = sr13_Ev5 r h₁ h₂ x₄ y₄ sr13_pY1 := by
        simp only [j45Sr2X, sr13_pY1, sr13_Ev5, sr13_Ev4, sr13_Ev3, sr13_Ev2, sr13_lEv, sr13_Ev1,
            Matrix.cons_val_one]; push_cast; ring
      have hY2 : j45Sr2X r h₂ y₄ 2 = sr13_Ev5 r h₁ h₂ x₄ y₄ sr13_pY2 := by
        simp only [j45Sr2X, sr13_pY2, sr13_Ev5, sr13_Ev4, sr13_Ev3, sr13_Ev2, sr13_lEv, sr13_Ev1,
            Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]; push_cast; ring
      have hY3 : j45Sr2X r h₂ y₄ 3 = sr13_Ev5 r h₁ h₂ x₄ y₄ sr13_pY3 := by
        simp only [j45Sr2X, sr13_pY3, sr13_Ev5, sr13_Ev4, sr13_Ev3, sr13_Ev2, sr13_lEv, sr13_Ev1,
            Matrix.cons_val_three, Matrix.tail_cons, Matrix.head_cons]; push_cast; ring
      have hDcl : sr13_Ev5 r h₁ h₂ x₄ y₄ sr13_pDcl_expr = f_r * (h₁ - h₂) ^ 2 := by
        simp only [sr13_pDcl_expr, ev5_mul, hFr1, hHdiff]; ring
      have hZi_expr : j45Sr2ZVecC r h₁ h₂ x₄ y₄ 1 = 25 * sr13_Ev5 r h₁ h₂ x₄ y₄ sr13_pZ1_expr := by
        simp only [j45Sr2ZVecC, sr13_pZ1_expr, sr13_pZ0_expr, ev5_add, ev5_scale, ev5_mul,
            Matrix.cons_val_one, Matrix.cons_val_zero]
        rw [hDcl, hC3n, hC2n, hE1, hFr]; push_cast; ring
      have hWi_expr : j45Sr2WPoly r h₁ h₂ x₄ y₄ 1 = 20 * f_r *
          sr13_Ev5 r h₁ h₂ x₄ y₄ sr13_pW1_expr := by
        simp only [j45Sr2WPoly, sr13_pW1_expr, sr13_pW0_expr, ev5_add, ev5_mul,
            Matrix.cons_val_one, Matrix.cons_val_zero]
        rw [hFr, hHdiff, hU1, hU2]; ring
      have hZ4_expr : j45Sr2ZVecC r h₁ h₂ x₄ y₄ 3 = 625 * sr13_Ev5 r h₁ h₂ x₄ y₄ sr13_pZ4_expr := by
        have hRest : (-(2 * r + (r + h₁) + (r + h₂)) * (r ^ 2 + 2 * r * ((r + h₁) + (r + h₂)) +
            (r + h₁) * (r + h₂)) * (j45Sr2C3 r h₁ h₂ x₄ y₄) ^ 2 -
            (2 * r + (r + h₁) + (r + h₂)) * (j45Sr2C2 r h₁ h₂ x₄ y₄) ^ 2 -
            5 * (2 * r + (r + h₁) + (r + h₂)) * (j45Sr2C3 r h₁ h₂ x₄ y₄) ^ 2 +
            5 * (r ^ 2 + 2 * r * ((r + h₁) + (r + h₂)) + (r + h₁) * (r +
              h₂)) * (4 * j45Sr2Fr r * (h₁ - h₂) ^ 2) -
            4 * (r ^ 2 + 2 * r * ((r + h₁) + (r + h₂)) + (r + h₁) * (r +
              h₂)) * j45Sr2C2 r h₁ h₂ x₄ y₄ * j45Sr2C3 r h₁ h₂ x₄ y₄ +
            25 * (4 * j45Sr2Fr r * (h₁ - h₂) ^ 2) +
            2 * j45Sr2C1 r h₁ h₂ x₄ y₄ * j45Sr2C2 r h₁ h₂ x₄ y₄ -
            10 * j45Sr2C2 r h₁ h₂ x₄ y₄ * j45Sr2C3 r h₁ h₂ x₄ y₄) =
            25 * sr13_Ev5 r h₁ h₂ x₄ y₄ sr13_pRest_expr := by
          simp only [sr13_pRest_expr, sr13_pZ0_expr, ev5_add, ev5_scale, ev5_mul]
          rw [hDcl, hC3n, hC2n, hC1n, hE1, hE2, hFr]; push_cast; ring
        simp only [j45Sr2ZVecC, sr13_pZ4_expr, ev5_add, ev5_scale, ev5_mul, Matrix.cons_val_three,
            Matrix.tail_cons, Matrix.head_cons]
        rw [hWu_expr, hFr1]
        have h20 : 20 * j45Sr2Fr r = 100 * f_r := by rw [hFr]; ring
        push_cast
        linear_combination 20 * j45Sr2Fr r * hRest + (25 *
          sr13_Ev5 r h₁ h₂ x₄ y₄ sr13_pRest_expr) * h20
      have hW3_expr : j45Sr2WPoly r h₁ h₂ x₄ y₄ 3 = 10 * sr13_Ev5 r h₁ h₂ x₄ y₄ sr13_pW3_expr := by
        simp only [j45Sr2WPoly, sr13_pW3_expr, sr13_pA1, sr13_pA2, ev5_add, ev5_scale, ev5_mul,
            Matrix.cons_val_three, Matrix.tail_cons, Matrix.head_cons]
        rw [hFr, hFr1, hDcl, hG1x, hG1y, hB1sq, hD1sq, hH1, hH2, hU1, hU2, ← hX0]
        simp only [j45Sr2X, Matrix.cons_val_zero]; push_cast; ring
      have hLam_expr : 100 * j45Sr2Fr r * (h₁ - h₂) ^ 2 = 500 *
          sr13_Ev5 r h₁ h₂ x₄ y₄ sr13_pLam_expr := by
        dsimp only [sr13_pLam_expr]; rw [hDcl, hFr]; ring
      have hKx_expr : rkummerQuarticR45 (j45Sr2X r h₁ x₄) =
          sr13_Ev5 r h₁ h₂ x₄ y₄ (sr13_pQuartic sr13_pX0 sr13_pX1 sr13_pX2 sr13_pX3) := by
        simp only [rkummerQuarticR45, sr13_pQuartic, ev5_add, ev5_scale, ev5_mul]
        rw [hX0, hX1, hX2, hX3]; push_cast; ring
      have hKy_expr : rkummerQuarticR45 (j45Sr2X r h₂ y₄) =
          sr13_Ev5 r h₁ h₂ x₄ y₄ (sr13_pQuartic sr13_pY0 sr13_pY1 sr13_pY2 sr13_pY3) := by
        simp only [rkummerQuarticR45, sr13_pQuartic, ev5_add, ev5_scale, ev5_mul]
        rw [hY0, hY1, hY2, hY3]; push_cast; ring
      have hBi_expr : rkummerBiquad45 1 3 (j45Sr2X r h₁ x₄) (j45Sr2X r h₂ y₄) =
          sr13_Ev5 r h₁ h₂ x₄ y₄ sr13_pBi_expr := by
        simp only [rkummerBiquad45, rkummerB24_45, rkummerSymPair45, rkummerDiagPair45,
            sr13_pBi_expr, ev5_add, ev5_scale, ev5_mul]
        rw [hX0, hX1, hX2, hX3, hY0, hY1, hY2, hY3]; push_cast; ring
      have hZi : j45Sr2ZVecC r h₁ h₂ x₄ y₄ 1 = 25 * sr13_Ev5 r h₁ h₂ x₄ y₄ sr13_pZi := by
        rw [hZi_expr, ev5_eq_of_zero sr13_pZ1_expr sr13_pZi rfl]
      have hZ4 : j45Sr2ZVecC r h₁ h₂ x₄ y₄ 3 = 625 * sr13_Ev5 r h₁ h₂ x₄ y₄ sr13_pZ4 := by
        rw [hZ4_expr, ev5_eq_of_zero sr13_pZ4_expr sr13_pZ4 rfl]
      have hWi : j45Sr2WPoly r h₁ h₂ x₄ y₄ 1 = 20 * f_r * sr13_Ev5 r h₁ h₂ x₄ y₄ sr13_pWi := by
        rw [hWi_expr, ev5_eq_of_zero sr13_pW1_expr sr13_pWi rfl]
      have hW3 : j45Sr2WPoly r h₁ h₂ x₄ y₄ 3 = 10 * sr13_Ev5 r h₁ h₂ x₄ y₄ sr13_pW3 := by
        rw [hW3_expr, ev5_eq_of_zero sr13_pW3_expr sr13_pW3 rfl]
      have hLam : 100 * j45Sr2Fr r * (h₁ - h₂) ^ 2 = 500 * sr13_Ev5 r h₁ h₂ x₄ y₄ sr13_pLam := by
        rw [hLam_expr, ev5_eq_of_zero sr13_pLam_expr sr13_pLam rfl]
      have hBi : rkummerBiquad45 1 3 (j45Sr2X r h₁ x₄) (j45Sr2X r h₂ y₄) =
          sr13_Ev5 r h₁ h₂ x₄ y₄ sr13_pBi := by
        rw [hBi_expr, ev5_eq_of_zero sr13_pBi_expr sr13_pBi rfl]
      have hKx_ev : sr13_Ev5 r h₁ h₂ x₄ y₄ sr13_pKx = 0 := by
        rw [← ev5_eq_of_zero (sr13_pQuartic sr13_pX0 sr13_pX1 sr13_pX2 sr13_pX3) sr13_pKx rfl,
            ← hKx_expr, hKx]
      have hKy_ev : sr13_Ev5 r h₁ h₂ x₄ y₄ sr13_pKy = 0 := by
        rw [← ev5_eq_of_zero (sr13_pQuartic sr13_pY0 sr13_pY1 sr13_pY2 sr13_pY3) sr13_pKy rfl,
            ← hKy_expr, hKy]
      have hMain : sr13_Zero5
          (sr13_Add5 (sr13_Add5 (sr13_Scale5 2 (sr13_Mul5 sr13_pZi sr13_pW3)) (sr13_Mul5 sr13_pZ4
            sr13_pWi))
            (sr13_Scale5 (-1) (sr13_Add5 (sr13_Scale5 8 (sr13_Mul5 sr13_pLam sr13_pBi))
              (sr13_Add5 (sr13_Mul5 sr13_pQx sr13_pKx) (sr13_Mul5 sr13_pQy sr13_pKy))))) = true :=
                rfl
      have hMain_ev := ev5_zero _ hMain
      simp only [ev5_add, ev5_scale, ev5_mul, hKx_ev, hKy_ev, mul_zero, add_zero] at hMain_ev
      push_cast at hMain_ev
      rw [hZi, hZ4, hWi, hW3, hLam, hBi, hFr]
      linear_combination (12500 * f_r) * hMain_ev

end SingmastersConjecture
