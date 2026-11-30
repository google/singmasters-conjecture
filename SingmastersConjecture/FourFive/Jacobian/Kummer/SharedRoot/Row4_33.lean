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

abbrev sr33_HP1 := List ℤ
abbrev sr33_HP2 := List sr33_HP1
abbrev sr33_HP3 := List sr33_HP2
abbrev sr33_HP4 := List sr33_HP3
abbrev sr33_HP5 := List sr33_HP4

def sr33_Add1 : sr33_HP1 → sr33_HP1 → sr33_HP1
  | [], q => q
  | p, [] => p
  | a :: as, b :: bs =>
    match a with
    | Int.ofNat 0 => b :: sr33_Add1 as bs
    | _ =>
      match b with
      | Int.ofNat 0 => a :: sr33_Add1 as bs
      | _ => (a + b) :: sr33_Add1 as bs

def sr33_Scale1 (c : ℤ) : sr33_HP1 → sr33_HP1
  | [] => []
  | a :: as =>
    match a with
    | Int.ofNat 0 => 0 :: sr33_Scale1 c as
    | _ => (c * a) :: sr33_Scale1 c as

def sr33_Mul1 : sr33_HP1 → sr33_HP1 → sr33_HP1
  | [], _ => []
  | _, [] => []
  | [a], q => match a with | Int.ofNat 0 => [] | _ => sr33_Scale1 a q
  | a :: as, q =>
    match a with
    | Int.ofNat 0 => 0 :: sr33_Mul1 as q
    | _ => sr33_Add1 (sr33_Scale1 a q) (0 :: sr33_Mul1 as q)

def sr33_lAdd {α : Type} (addS : α → α → α) : List α → List α → List α
  | [], q => q
  | p, [] => p
  | a :: as, b :: bs => addS a b :: sr33_lAdd addS as bs

def sr33_lScale {α : Type} (scS : ℤ → α → α) (c : ℤ) : List α → List α := List.map (scS c)

def sr33_lMulL {α : Type} (addS : List α → List α → List α) (mulS : List α → List α → List α) :
    List (List α) → List (List α) → List (List α)
  | [], _ => []
  | _, [] => []
  | [a], q => match a with | [] => [] | _ => q.map (mulS a)
  | a :: as, q =>
    match a with
    | [] => [] :: sr33_lMulL addS mulS as q
    | _ => sr33_lAdd addS (q.map (mulS a)) ([] :: sr33_lMulL addS mulS as q)

def sr33_Add2 := sr33_lAdd sr33_Add1
def sr33_Scale2 := sr33_lScale sr33_Scale1
def sr33_Mul2 := sr33_lMulL sr33_Add1 sr33_Mul1
def sr33_Add3 := sr33_lAdd sr33_Add2
def sr33_Scale3 := sr33_lScale sr33_Scale2
def sr33_Mul3 := sr33_lMulL sr33_Add2 sr33_Mul2
def sr33_Add4 := sr33_lAdd sr33_Add3
def sr33_Scale4 := sr33_lScale sr33_Scale3
def sr33_Mul4 := sr33_lMulL sr33_Add3 sr33_Mul3
def sr33_Add5 := sr33_lAdd sr33_Add4
def sr33_Scale5 := sr33_lScale sr33_Scale4
def sr33_Mul5 := sr33_lMulL sr33_Add4 sr33_Mul4

def sr33_Zero1 : sr33_HP1 → Bool
  | [] => true
  | a :: as => match a with | Int.ofNat 0 => sr33_Zero1 as | _ => false

def sr33_Zero2 (l : sr33_HP2) : Bool := l.all sr33_Zero1
def sr33_Zero3 (l : sr33_HP3) : Bool := l.all sr33_Zero2
def sr33_Zero4 (l : sr33_HP4) : Bool := l.all sr33_Zero3
def sr33_Zero5 (l : sr33_HP5) : Bool := l.all sr33_Zero4

def sr33_ConsCol : sr33_HP2 → sr33_HP3 → sr33_HP3
  | [], m => m.map ([] :: ·)
  | a :: as, [] => [a] :: sr33_ConsCol as []
  | a :: as, r :: rs => (a :: r) :: sr33_ConsCol as rs

def sr33_Swap3 : sr33_HP3 → sr33_HP3
  | [] => []
  | r :: rs => sr33_ConsCol r (sr33_Swap3 rs)

def sr33_Ev1 (r : ℚ) : sr33_HP1 → ℚ
  | [] => 0
  | a :: as => (a : ℚ) + r * sr33_Ev1 r as

def sr33_lEv {α : Type} (evS : α → ℚ) (x : ℚ) : List α → ℚ
  | [] => 0
  | a :: as => evS a + x * sr33_lEv evS x as

def sr33_Ev2 (r h2 : ℚ) : sr33_HP2 → ℚ := sr33_lEv (sr33_Ev1 r) h2
def sr33_Ev3 (r h1 h2 : ℚ) : sr33_HP3 → ℚ := sr33_lEv (sr33_Ev2 r h2) h1
def sr33_Ev4 (r h1 h2 y4 : ℚ) : sr33_HP4 → ℚ := sr33_lEv (sr33_Ev3 r h1 h2) y4
def sr33_Ev5 (r h1 h2 x4 y4 : ℚ) : sr33_HP5 → ℚ := sr33_lEv (sr33_Ev4 r h1 h2 y4) x4

def sr33_FD3 : sr33_HP3 :=
  [[[],[],[25,40,16,-50,-40,10,33,0,-10,0,1]],[[],[-50,-80,-32,100,80,-20,-66,0,20,0,-2]],
  [[25,40,16,-50,-40,10,33,0,-10,0,1]]]
def sr33_Fr3 : sr33_HP3 := [[[5,4,0,-5,0,1]]]
def sr33_Lam3 : sr33_HP3 := [[[],[],[5,4,0,-5,0,1]],[[],[-10,-8,0,10,0,-2]],[[5,4,0,-5,0,1]]]
def sr33_KX_00 : sr33_HP3 :=
  [[[16,200,40,-120,-31,0,10,0,1]],[[100,40,-180,-62,0,30,0,4]],[[0,-100,-47,0,30,0,6]],
  [[-20,-16,0,10,0,4]],[[0,0,0,0,1]]]
def sr33_KX_10 : sr33_HP3 := [[[-20,-16,0,20,0,-4]],[[-8,0,30,0,-10]],[[0,10,0,-8]],[[0,0,-2]]]
def sr33_KX_20 : sr33_HP3 := [[],[],[[1]]]
def sr33_pKx : sr33_HP5 := [[sr33_KX_00], [sr33_KX_10], [sr33_KX_20]]
def sr33_KY_00 : sr33_HP3 :=
  [[[16,200,40,-120,-31,0,10,0,1],[100,40,-180,-62,0,30,0,4],[0,-100,-47,0,30,0,6],
  [-20,-16,0,10,0,4],[0,0,0,0,1]]]
def sr33_KY_01 : sr33_HP3 := [[[-20,-16,0,20,0,-4],[-8,0,30,0,-10],[0,10,0,-8],[0,0,-2]]]
def sr33_KY_02 : sr33_HP3 := [[[],[],[1]]]
def sr33_pKy : sr33_HP5 := [[sr33_KY_00, sr33_KY_01, sr33_KY_02]]
def sr33_Z_00 : sr33_HP3 :=
  [[[],[],[2000,2400,3040,0,-295,-1600,-650,-80,255,0,90,0,9],
  [0,1200,1420,368,-1100,-590,-140,106,0,90,0,12],[0,0,0,0,0,-60,-23,0,20,0,4]],[[],
  [-4000,-4800,-6080,0,590,3200,1300,160,-510,0,-180,0,-18],
  [0,-1200,-1420,-368,1100,590,140,-106,0,-90,0,-12],[400,640,256,-400,-320,0,42,0,30,0,6],
  [0,0,0,0,-20,-16,0,10,0,4]],[[2000,2400,3040,0,-295,-1600,-650,-80,255,0,90,0,9],
  [0,-1200,-1420,-368,1100,590,140,-106,0,-90,0,-12],
  [-800,-1280,-512,800,640,120,-38,0,-100,0,-20],[0,0,0,0,20,16,0,-10,0,-4],[0,0,0,0,0,0,0,0,1]],
  [[0,1200,1420,368,-1100,-590,-140,106,0,90,0,12],[400,640,256,-400,-320,0,42,0,30,0,6],
  [0,0,0,0,20,16,0,-10,0,-4],[0,0,0,0,0,0,0,0,-2]],[[0,0,0,0,0,-60,-23,0,20,0,4],
  [0,0,0,0,-20,-16,0,10,0,4],[0,0,0,0,0,0,0,0,1]]]
def sr33_Z_01 : sr33_HP3 :=
  [[[],[0,-520,-248,400,10,-600,64,0,100,0,-10],[0,0,-400,-150,120,260,0,-60,0,-24],
  [0,0,0,120,46,0,-40,0,-8]],[[0,520,248,-400,-10,600,-64,0,-100,0,10],
  [160,128,800,60,-720,-508,0,260,0,32],[0,-200,-160,-160,88,0,60,0,-12],[0,0,40,32,0,-20,0,-8]],
  [[-160,-128,-400,90,600,248,0,-200,0,-8],[0,400,320,-120,-370,0,50,0,42],[0,0,-80,-64,0,50,0,8],
  [0,0,0,0,0,0,-2]],[[0,-200,-160,160,236,0,-70,0,-22],[0,0,40,32,0,-40,0,8],[0,0,0,0,0,0,4]],
  [[0,0,0,0,0,10,0,-8],[0,0,0,0,0,0,-2]]]
def sr33_Z_02 : sr33_HP3 :=
  [[[16,200,40,-120,-31,0,10,0,1],[-100,-40,180,62,0,-30,0,-4],[0,-60,-23,0,20,0,4]],
  [[100,40,-180,-62,0,30,0,4],[0,160,70,0,-50,0,-10],[-20,-16,0,10,0,4]],[[0,-100,-47,0,30,0,6],
  [40,32,0,-20,0,-8],[0,0,0,0,1]],[[-20,-16,0,10,0,4],[0,0,0,0,-2]],[[0,0,0,0,1]]]
def sr33_Z_10 : sr33_HP3 :=
  [[[],[0,520,248,-400,-10,600,-64,0,-100,0,10],[-160,-128,-400,90,600,248,0,-200,0,-8],
  [0,-200,-160,160,236,0,-70,0,-22],[0,0,0,0,0,10,0,-8]],[[0,-520,-248,400,10,-600,64,0,100,0,-10],
  [160,128,800,60,-720,-508,0,260,0,32],[0,400,320,-120,-370,0,50,0,42],[0,0,40,32,0,-40,0,8],
  [0,0,0,0,0,0,-2]],[[0,0,-400,-150,120,260,0,-60,0,-24],[0,-200,-160,-160,88,0,60,0,-12],
  [0,0,-80,-64,0,50,0,8],[0,0,0,0,0,0,4]],[[0,0,0,120,46,0,-40,0,-8],[0,0,40,32,0,-20,0,-8],
  [0,0,0,0,0,0,-2]]]
def sr33_Z_11 : sr33_HP3 :=
  [[[-32,-400,-80,240,62,0,-20,0,-2],[],[0,0,84,0,-100,0,44],[0,0,0,-20,0,16]],[[],
  [0,0,-168,0,200,0,-88],[0,0,0,20,0,-16],[0,0,0,0,4]],[[0,0,84,0,-100,0,44],[0,0,0,20,0,-16],
  [0,0,0,0,-8]],[[0,0,0,-20,0,16],[0,0,0,0,4]]]
def sr33_Z_12 : sr33_HP3 :=
  [[[],[8,0,-30,0,10],[0,10,0,-8]],[[-8,0,30,0,-10],[0,-20,0,16],[0,0,-2]],[[0,10,0,-8],[0,0,4]],
  [[0,0,-2]]]
def sr33_Z_20 : sr33_HP3 :=
  [[[16,200,40,-120,-31,0,10,0,1],[100,40,-180,-62,0,30,0,4],[0,-100,-47,0,30,0,6],
  [-20,-16,0,10,0,4],[0,0,0,0,1]],[[-100,-40,180,62,0,-30,0,-4],[0,160,70,0,-50,0,-10],
  [40,32,0,-20,0,-8],[0,0,0,0,-2]],[[0,-60,-23,0,20,0,4],[-20,-16,0,10,0,4],[0,0,0,0,1]]]
def sr33_Z_21 : sr33_HP3 :=
  [[[],[-8,0,30,0,-10],[0,10,0,-8],[0,0,-2]],[[8,0,-30,0,10],[0,-20,0,16],[0,0,4]],[[0,10,0,-8],
  [0,0,-2]]]
def sr33_Z_22 : sr33_HP3 := [[[],[],[1]],[[],[-2]],[[1]]]
def sr33_pZ4 : sr33_HP5 := [[sr33_Z_00, sr33_Z_01, sr33_Z_02], [sr33_Z_10, sr33_Z_11, sr33_Z_12],
  [sr33_Z_20, sr33_Z_21, sr33_Z_22]]
def sr33_W_00 : sr33_HP3 :=
  [[[200,320,128,-400,-320,80,264,0,-80,0,8],[80,64,-300,-320,100,396,0,-160,0,20],
  [0,-100,-80,80,164,0,-100,0,16],[0,0,20,16,0,-20,0,4]],[[80,64,-300,-320,100,396,0,-160,0,20],
  [16,-200,-280,120,561,0,-310,0,49],[-50,-60,90,213,0,-185,0,38],[0,20,20,0,-35,0,9]],
  [[0,-100,-80,80,164,0,-100,0,16],[-50,-60,90,213,0,-185,0,38],[0,60,73,0,-100,0,28],
  [10,8,0,-15,0,6]],[[0,0,20,16,0,-20,0,4],[0,20,20,0,-35,0,9],[10,8,0,-15,0,6],[0,0,0,0,1]]]
def sr33_W_01 : sr33_HP3 :=
  [[[],[],[-10,-8,0,10,0,-2]],[[],[],[-4,0,15,0,-5]],[[],[],[0,5,0,-4]],[[],[],[0,0,-1]]]
def sr33_W_10 : sr33_HP3 := [[],[],[[-10,-8,0,10,0,-2],[-4,0,15,0,-5],[0,5,0,-4],[0,0,-1]]]
def sr33_W_11 : sr33_HP3 := [[],[],[[],[],[1]]]
def sr33_pW3 : sr33_HP5 := [[sr33_W_00, sr33_W_01], [sr33_W_10, sr33_W_11]]
def sr33_B_00 : sr33_HP3 :=
  [[[2272,3200,3360,2640,448,2000,240,-80,17],[800,1680,1980,448,2500,360,-140,34],
  [0,0,96,800,120,-60,17]],[[800,1680,1980,448,2500,360,-140,34],[560,1320,384,2800,520,-240,68],
  [0,64,800,160,-100,34]],[[0,0,96,800,120,-60,17],[0,64,800,160,-100,34],[16,200,40,-40,17]]]
def sr33_B_01 : sr33_HP3 :=
  [[[-500,-192,-600,-80,-180,-48],[-32,-200,-40,-120,-40]],[[-64,-400,-80,-240,-80],
  [-100,-40,-140,-64]],[[0,0,-80,-32],[0,-40,-24]]]
def sr33_B_10 : sr33_HP3 :=
  [[[-500,-192,-600,-80,-180,-48],[-64,-400,-80,-240,-80],[0,0,-80,-32]],[[-32,-200,-40,-120,-40],
  [-100,-40,-140,-64],[0,-40,-24]]]
def sr33_B_11 : sr33_HP3 := [[[40,80,0,0,10],[20,0,0,10]],[[20,0,0,10],[0,0,10]]]
def sr33_B_22 : sr33_HP3 := [[[1]]]
def sr33_pB33 : sr33_HP5 := [[sr33_B_00, sr33_B_01], [sr33_B_10, sr33_B_11], [[], [], sr33_B_22]]
def sr33_QX_00 : sr33_HP3 :=
  [[[],[800,560,-400,-16720,-33950,-5580,40910,12595,-11650,-8025,1410,603,0,425,0,-74],
  [-1800,-2560,-17424,-26800,-11840,39540,20591,-9200,-13880,980,477,0,1310,0,-238],
  [160,-4872,-8650,-9780,7080,9813,3600,-5670,-1570,-1478,0,1635,0,-262],
  [0,-800,-4640,-4800,81,6400,1840,-2000,-2340,0,1000,0,-84],
  [0,-1400,-2250,-904,2650,1815,-730,-1209,0,235,0,42],
  [-200,-320,-128,400,320,-60,-181,0,-30,0,34],[0,0,0,0,10,8,0,-15,0,6]],
  [[-800,-560,400,16720,33950,5580,-40910,-12595,11650,8025,-1410,-603,0,-425,0,74],
  [1800,2880,13952,24800,10280,-35000,-15494,9800,8780,-2160,802,0,-1000,0,152],
  [-160,872,2450,6580,3800,-797,-6000,-4370,50,4294,0,-755,0,-10],
  [0,-800,3760,10200,5142,-9400,-8270,1120,4101,0,-10,0,-229],
  [0,1800,3550,1688,-3650,-3105,290,1353,0,305,0,-194],[200,320,128,-400,-320,-100,61,0,160,0,-56],
  [0,0,0,0,-30,-24,0,25,0,-2],[0,0,0,0,0,0,0,0,1]],
  [[0,-320,3472,2000,1560,-4540,-5097,-600,5100,1180,-1279,0,-310,0,86],
  [160,6128,8200,4480,-12310,-9032,2300,9265,1130,-2288,0,-835,0,246],
  [1000,2800,2600,-4360,-4871,600,4510,640,-528,0,-860,0,234],
  [0,600,290,-152,-1100,-255,520,718,0,-400,0,64],[200,320,128,-400,-320,220,293,0,-70,0,-22],
  [0,0,0,0,30,24,0,-5,0,-14],[0,0,0,0,0,0,0,0,-2]],
  [[-160,-2128,-2000,-1280,1430,16,100,775,390,-528,0,-45,0,26],
  [-1000,-1200,-1720,-1040,-352,2400,1920,240,-1233,0,-130,0,79],
  [0,-1000,-1590,-632,2100,1545,-80,-862,0,-140,0,88],[-200,-320,-128,400,320,-60,-173,0,-60,0,44],
  [0,0,0,0,-10,-8,0,-5,0,10],[0,0,0,0,0,0,0,0,1]]]
def sr33_QX_01 : sr33_HP3 :=
  [[[320,4256,4000,-2080,-6540,-1232,3400,940,-460,-308,0,20,0,4],
  [-872,-400,280,-900,3064,700,-5410,-240,4030,0,-1270,0,146],
  [400,1200,360,1776,-200,-5740,-220,5752,0,-2240,0,308],
  [200,860,488,-200,-590,640,1162,0,-920,0,160],[-240,-192,0,660,480,-500,0,140,0,-80],
  [0,-100,-80,40,-44,0,170,0,-90],[0,0,-20,-16,0,40,0,-20]],
  [[1000,2000,-440,-6060,-4352,4900,6820,-960,-4632,0,1340,0,-136],
  [-400,-1760,-1660,-1232,2000,4230,-140,-3952,0,1350,0,-164],
  [-200,-340,160,-200,-1560,-40,1930,0,-940,0,170],[80,64,200,-760,-20,1472,0,-1180,0,348],
  [0,300,240,120,48,0,-360,0,156],[0,0,60,48,0,-60,0,12],[0,0,0,0,0,0,-4]],
  [[0,400,-700,-816,1000,2140,-600,-2148,0,960,0,-136],
  [-200,-840,-744,900,2310,-680,-2926,0,1660,0,-288],[80,64,-300,60,-180,-482,0,570,0,-172],
  [0,-300,-240,-120,236,0,-60,0,16],[0,0,-60,-48,0,0,0,36],[0,0,0,0,0,0,8]],
  [[200,320,128,-100,-80,-160,-228,0,220,0,-40],[80,64,100,40,-280,-490,0,470,0,-96],
  [0,100,80,-40,-240,0,250,0,-82],[0,0,20,16,0,20,0,-28],[0,0,0,0,0,0,-4]]]
def sr33_QX_02 : sr33_HP3 :=
  [[[],[-160,-128,600,640,-200,-792,0,320,0,-40],[-64,-200,320,160,-732,0,400,0,-68],
  [50,60,-70,-197,0,165,0,-34],[0,20,117,0,-130,0,54],[10,8,0,-35,0,22]],
  [[160,128,-600,-640,200,792,0,-320,0,40],[32,0,-240,-80,466,0,-220,0,34],
  [50,60,-70,-197,0,165,0,-34],[0,-80,-274,0,330,0,-126],[-10,-8,0,35,0,-22],[0,0,0,0,5]],
  [[0,-200,-160,160,328,0,-200,0,32],[-100,-120,100,362,0,-290,0,60],[0,20,117,0,-130,0,54],
  [-10,-8,0,35,0,-22],[0,0,0,0,-10]],[[0,0,40,32,0,-40,0,8],[0,40,40,0,-70,0,18],[10,8,0,-35,0,22],
  [0,0,0,0,5]]]
def sr33_QX_03 : sr33_HP3 :=
  [[[],[],[],[8,0,-30,0,10],[0,10,0,-8]],[[],[],[-8,0,30,0,-10],[0,-20,0,16],[0,0,-2]],[[],[],
  [0,10,0,-8],[0,0,4]],[[],[],[0,0,-2]]]
def sr33_QX_10 : sr33_HP3 :=
  [[[-320,-4256,-4000,2080,6540,1232,-3400,-940,460,308,0,-20,0,-4],
  [-2000,-2400,2960,6120,1792,-4600,-1880,640,784,0,-40,0,-16],
  [0,2000,2540,752,-2600,-1420,280,692,0,0,0,-24],[400,640,256,-600,-480,0,200,0,40,0,-16],
  [0,0,0,0,-20,-16,0,20,0,-4]],[[1872,800,-2800,840,-504,-1000,470,560,-182,0,-30,0,6],
  [0,-2880,40,-576,-1400,940,1480,-424,0,-140,0,24],
  [-800,-760,-360,-400,710,1320,-278,0,-240,0,36],[-160,-128,0,240,520,20,0,-180,0,24],
  [0,0,0,80,56,0,-50,0,6]],[[0,1040,-580,96,1200,-150,-800,80,0,70,0,-8],
  [400,120,72,600,-310,-1080,140,0,180,0,-22],[160,128,0,-240,-500,-4,0,160,0,-20],
  [0,0,0,-80,-56,0,50,0,-6]]]
def sr33_QX_11 : sr33_HP3 :=
  [[[],[],[16,200,40,-120,-31,0,10,0,1],[100,40,-180,-62,0,30,0,4],[0,-100,-47,0,30,0,6],
  [-20,-16,0,10,0,4],[0,0,0,0,1]],[[],[32,400,80,-240,-62,0,20,0,2],[],[0,120,46,0,-40,0,-8],
  [40,32,0,-20,0,-8],[0,0,0,0,-2]],[[-16,-200,-40,120,31,0,-10,0,-1],[-100,-40,180,62,0,-30,0,-4],
  [0,-20,1,0,10,0,2],[-20,-16,0,10,0,4],[0,0,0,0,1]]]
def sr33_QX_12 : sr33_HP3 :=
  [[[],[],[],[-8,0,30,0,-10],[0,10,0,-8],[0,0,-2]],[[],[],[8,0,-30,0,10],[0,-20,0,16],[0,0,4]],[[],
  [],[0,10,0,-8],[0,0,-2]]]
def sr33_QX_13 : sr33_HP3 := [[[],[],[],[],[1]],[[],[],[],[-2]],[[],[],[1]]]
def sr33_QY_00 : sr33_HP3 :=
  [[[],[-800,-560,400,16720,33950,5580,-40910,-12595,11650,8025,-1410,-603,0,-425,0,74],
  [0,-320,3472,2000,1560,-4540,-5097,-600,5100,1180,-1279,0,-310,0,86],
  [-160,-2128,-2000,-1280,1430,16,100,775,390,-528,0,-45,0,26]],
  [[800,560,-400,-16720,-33950,-5580,40910,12595,-11650,-8025,1410,603,0,425,0,-74],
  [1800,2880,13952,24800,10280,-35000,-15494,9800,8780,-2160,802,0,-1000,0,152],
  [160,6128,8200,4480,-12310,-9032,2300,9265,1130,-2288,0,-835,0,246],
  [-1000,-1200,-1720,-1040,-352,2400,1920,240,-1233,0,-130,0,79]],
  [[-1800,-2560,-17424,-26800,-11840,39540,20591,-9200,-13880,980,477,0,1310,0,-238],
  [-160,872,2450,6580,3800,-797,-6000,-4370,50,4294,0,-755,0,-10],
  [1000,2800,2600,-4360,-4871,600,4510,640,-528,0,-860,0,234],
  [0,-1000,-1590,-632,2100,1545,-80,-862,0,-140,0,88]],
  [[160,-4872,-8650,-9780,7080,9813,3600,-5670,-1570,-1478,0,1635,0,-262],
  [0,-800,3760,10200,5142,-9400,-8270,1120,4101,0,-10,0,-229],
  [0,600,290,-152,-1100,-255,520,718,0,-400,0,64],[-200,-320,-128,400,320,-60,-173,0,-60,0,44]],
  [[0,-800,-4640,-4800,81,6400,1840,-2000,-2340,0,1000,0,-84],
  [0,1800,3550,1688,-3650,-3105,290,1353,0,305,0,-194],[200,320,128,-400,-320,220,293,0,-70,0,-22],
  [0,0,0,0,-10,-8,0,-5,0,10]],[[0,-1400,-2250,-904,2650,1815,-730,-1209,0,235,0,42],
  [200,320,128,-400,-320,-100,61,0,160,0,-56],[0,0,0,0,30,24,0,-5,0,-14],[0,0,0,0,0,0,0,0,1]],
  [[-200,-320,-128,400,320,-60,-181,0,-30,0,34],[0,0,0,0,-30,-24,0,25,0,-2],[0,0,0,0,0,0,0,0,-2]],
  [[0,0,0,0,10,8,0,-15,0,6],[0,0,0,0,0,0,0,0,1]]]
def sr33_QY_01 : sr33_HP3 :=
  [[[-320,-4256,-4000,2080,6540,1232,-3400,-940,460,308,0,-20,0,-4],
  [1872,800,-2800,840,-504,-1000,470,560,-182,0,-30,0,6],
  [0,1040,-580,96,1200,-150,-800,80,0,70,0,-8]],
  [[-2000,-2400,2960,6120,1792,-4600,-1880,640,784,0,-40,0,-16],
  [0,-2880,40,-576,-1400,940,1480,-424,0,-140,0,24],[400,120,72,600,-310,-1080,140,0,180,0,-22]],
  [[0,2000,2540,752,-2600,-1420,280,692,0,0,0,-24],[-800,-760,-360,-400,710,1320,-278,0,-240,0,36],
  [160,128,0,-240,-500,-4,0,160,0,-20]],[[400,640,256,-600,-480,0,200,0,40,0,-16],
  [-160,-128,0,240,520,20,0,-180,0,24],[0,0,0,-80,-56,0,50,0,-6]],[[0,0,0,0,-20,-16,0,20,0,-4],
  [0,0,0,80,56,0,-50,0,6]]]
def sr33_QY_10 : sr33_HP3 :=
  [[[320,4256,4000,-2080,-6540,-1232,3400,940,-460,-308,0,20,0,4],
  [1000,2000,-440,-6060,-4352,4900,6820,-960,-4632,0,1340,0,-136],
  [0,400,-700,-816,1000,2140,-600,-2148,0,960,0,-136],
  [200,320,128,-100,-80,-160,-228,0,220,0,-40]],
  [[-872,-400,280,-900,3064,700,-5410,-240,4030,0,-1270,0,146],
  [-400,-1760,-1660,-1232,2000,4230,-140,-3952,0,1350,0,-164],
  [-200,-840,-744,900,2310,-680,-2926,0,1660,0,-288],[80,64,100,40,-280,-490,0,470,0,-96]],
  [[400,1200,360,1776,-200,-5740,-220,5752,0,-2240,0,308],
  [-200,-340,160,-200,-1560,-40,1930,0,-940,0,170],[80,64,-300,60,-180,-482,0,570,0,-172],
  [0,100,80,-40,-240,0,250,0,-82]],[[200,860,488,-200,-590,640,1162,0,-920,0,160],
  [80,64,200,-760,-20,1472,0,-1180,0,348],[0,-300,-240,-120,236,0,-60,0,16],
  [0,0,20,16,0,20,0,-28]],[[-240,-192,0,660,480,-500,0,140,0,-80],[0,300,240,120,48,0,-360,0,156],
  [0,0,-60,-48,0,0,0,36],[0,0,0,0,0,0,-4]],[[0,-100,-80,40,-44,0,170,0,-90],[0,0,60,48,0,-60,0,12],
  [0,0,0,0,0,0,8]],[[0,0,-20,-16,0,40,0,-20],[0,0,0,0,0,0,-4]]]
def sr33_QY_11 : sr33_HP3 :=
  [[[],[],[-16,-200,-40,120,31,0,-10,0,-1]],[[],[32,400,80,-240,-62,0,20,0,2],
  [-100,-40,180,62,0,-30,0,-4]],[[16,200,40,-120,-31,0,10,0,1],[],[0,-20,1,0,10,0,2]],
  [[100,40,-180,-62,0,30,0,4],[0,120,46,0,-40,0,-8],[-20,-16,0,10,0,4]],[[0,-100,-47,0,30,0,6],
  [40,32,0,-20,0,-8],[0,0,0,0,1]],[[-20,-16,0,10,0,4],[0,0,0,0,-2]],[[0,0,0,0,1]]]
def sr33_QY_20 : sr33_HP3 :=
  [[[],[160,128,-600,-640,200,792,0,-320,0,40],[0,-200,-160,160,328,0,-200,0,32],
  [0,0,40,32,0,-40,0,8]],[[-160,-128,600,640,-200,-792,0,320,0,-40],
  [32,0,-240,-80,466,0,-220,0,34],[-100,-120,100,362,0,-290,0,60],[0,40,40,0,-70,0,18]],
  [[-64,-200,320,160,-732,0,400,0,-68],[50,60,-70,-197,0,165,0,-34],[0,20,117,0,-130,0,54],
  [10,8,0,-35,0,22]],[[50,60,-70,-197,0,165,0,-34],[0,-80,-274,0,330,0,-126],[-10,-8,0,35,0,-22],
  [0,0,0,0,5]],[[0,20,117,0,-130,0,54],[-10,-8,0,35,0,-22],[0,0,0,0,-10]],[[10,8,0,-35,0,22],
  [0,0,0,0,5]]]
def sr33_QY_21 : sr33_HP3 :=
  [[],[],[[],[8,0,-30,0,10],[0,10,0,-8]],[[-8,0,30,0,-10],[0,-20,0,16],[0,0,-2]],[[0,10,0,-8],
  [0,0,4]],[[0,0,-2]]]
def sr33_QY_30 : sr33_HP3 :=
  [[],[],[[],[-8,0,30,0,-10],[0,10,0,-8],[0,0,-2]],[[8,0,-30,0,10],[0,-20,0,16],[0,0,4]],
  [[0,10,0,-8],[0,0,-2]]]
def sr33_QY_31 : sr33_HP3 := [[],[],[[],[],[1]],[[],[-2]],[[1]]]

def sr33_pFr1 : sr33_HP5 := [[sr33_Fr3]]
def sr33_pLam : sr33_HP5 := [[sr33_Lam3]]
def sr33_pH1 : sr33_HP5 := [[[[],[[1]]]]]
def sr33_pH2 : sr33_HP5 := [[[[[],[1]]]]]
def sr33_pHdiff : sr33_HP5 := [[[[[],[-1]],[[1]]]]]
def sr33_pU1 : sr33_HP5 := [[[[[0,1]],[[1]]]]]
def sr33_pU2 : sr33_HP5 := [[[[[0,1],[1]]]]]
def sr33_pE1 : sr33_HP5 := [[[[[0,4],[1]],[[1]]]]]
def sr33_pE2 : sr33_HP5 := [[[[[0,0,6],[0,3]],[[0,3],[1]]]]]
def sr33_pC3n : sr33_HP5 := [[[[[],[0,0,-1]],[[0,0,1]]],[[[1]]]],[[[[-1]]]]]
def sr33_pC2n : sr33_HP5 := [[[[[],[0,5,0,-1]],[[0,-5,0,1]]],[[[0,-3]],[[-1]]]],[[[[0,3],[1]]]]]
def sr33_pC1n : sr33_HP5 := [[[[[],[-4,0,5]],[[4,0,-5]]],[[[0,0,3]],[[0,2]]]],[[[[0,0,-3],[0,-2]]]]]
def sr33_pT1 : sr33_HP5 :=
  [[[[],[[0,0,0,0,-25,0,11],[],[0,0,0,0,-1]],[[0,0,0,-5,0,4],[0,0,0,0,1]]],[[],[[],[0,0,1]],
  [[0,0,-1]]]],[[[],[[],[0,0,-1]]]]]
def sr33_pT2 : sr33_HP5 :=
  [[[[[],[],[0,0,0,5,0,-4]],[[0,0,21]]],[[],[[0,5,0,-4]]]],[[[[],[],[0,0,1]],[[0,5,0,-4]]],[[],
  [[1]]]]]
def sr33_pT3 : sr33_HP5 :=
  [[[[[],[0,0,-21,0,25,0,-11]]],[[[],[0,-5,0,4]]]],[[[[],[0,-5,0,4]]],[[[],[-1]]]]]
def sr33_pT4 : sr33_HP5 := [[[],[[[-4,0,15,0,-5]]]],[[[[4,0,-15,0,5]]]]]
def sr33_pG1x : sr33_HP5 := [[[[[4,0,-15,0,5]],[[0,-15,0,10]],[[-5,0,10]],[[0,5]],[[1]]]]]
def sr33_pG1y : sr33_HP5 := [[[[[4,0,-15,0,5],[0,-15,0,10],[-5,0,10],[0,5],[1]]]]]
def sr33_pB1sq : sr33_HP5 := [[[[[0,-10,0,6]],[[-5,0,9]],[[0,5]],[[1]]]],[[[[1]]]]]
def sr33_pD1sq : sr33_HP5 := [[[[[0,-10,0,6],[-5,0,9],[0,5],[1]]],[[[1]]]]]
def sr33_pX0 : sr33_HP5 := [[[[[1]]]]]
def sr33_pX1 : sr33_HP5 := [[[[[0,2]],[[1]]]]]
def sr33_pX2 : sr33_HP5 := [[[[[0,0,1]],[[0,1]]]]]
def sr33_pX3 : sr33_HP5 := [[],[[[[1]]]]]
def sr33_pY0 : sr33_HP5 := [[[[[1]]]]]
def sr33_pY1 : sr33_HP5 := [[[[[0,2],[1]]]]]
def sr33_pY2 : sr33_HP5 := [[[[[0,0,1],[0,1]]]]]
def sr33_pY3 : sr33_HP5 := [[[],[[[1]]]]]

def sr33_pZ0_expr : sr33_HP5 := sr33_Mul5 sr33_pC3n sr33_pC3n
def sr33_pDcl_expr : sr33_HP5 := sr33_Mul5 sr33_pFr1 (sr33_Mul5 sr33_pHdiff sr33_pHdiff)
def sr33_pWu_expr : sr33_HP5 :=
  sr33_Add5 (sr33_Add5 sr33_pT1 sr33_pT2) (sr33_Add5 sr33_pT3 sr33_pT4)
def sr33_pRest_expr : sr33_HP5 :=
  sr33_Add5
    (sr33_Add5
      (sr33_Add5 (sr33_Scale5 (-1) (sr33_Mul5 (sr33_Mul5 sr33_pE1 sr33_pE2) sr33_pZ0_expr))
                 (sr33_Scale5 (-1) (sr33_Mul5 sr33_pE1 (sr33_Mul5 sr33_pC2n sr33_pC2n))))
      (sr33_Add5 (sr33_Scale5 (-5) (sr33_Mul5 sr33_pE1 sr33_pZ0_expr))
                 (sr33_Scale5 4 (sr33_Mul5 sr33_pE2 sr33_pDcl_expr))))
    (sr33_Add5
      (sr33_Add5 (sr33_Scale5 (-4) (sr33_Mul5 sr33_pE2 (sr33_Mul5 sr33_pC2n sr33_pC3n)))
                 (sr33_Scale5 20 sr33_pDcl_expr))
      (sr33_Add5 (sr33_Scale5 2 (sr33_Mul5 sr33_pC1n sr33_pC2n))
                 (sr33_Scale5 (-10) (sr33_Mul5 sr33_pC2n sr33_pC3n))))
def sr33_pZ4_expr : sr33_HP5 :=
  sr33_Add5 (sr33_Mul5 sr33_pWu_expr sr33_pWu_expr) (sr33_Scale5 4 (sr33_Mul5 sr33_pFr1
  sr33_pRest_expr))

def sr33_pA1 : sr33_HP5 := sr33_Add5 sr33_pG1x (sr33_Scale5 (-1) (sr33_Mul5 sr33_pB1sq sr33_pH1))
def sr33_pA2 : sr33_HP5 := sr33_Add5 sr33_pG1y (sr33_Scale5 (-1) (sr33_Mul5 sr33_pD1sq sr33_pH2))
def sr33_pW3_expr : sr33_HP5 :=
  let u12 := sr33_Add5 sr33_pU1 sr33_pU2
  let u1m2 := sr33_Mul5 sr33_pU1 sr33_pU2
  let h1sq := sr33_Mul5 sr33_pH1 sr33_pH1
  let h2sq := sr33_Mul5 sr33_pH2 sr33_pH2
  let inner := sr33_Add5 (sr33_Add5 (sr33_Scale5 4 sr33_pFr1)
    (sr33_Add5 (sr33_Scale5 2 (sr33_Mul5 sr33_pA1 sr33_pH1)) (sr33_Scale5 2 (sr33_Mul5 sr33_pA2
      sr33_pH2))))
    (sr33_Add5 (sr33_Mul5 sr33_pB1sq h1sq) (sr33_Mul5 sr33_pD1sq h2sq))
  let term1 := sr33_Add5 (sr33_Scale5 2 (sr33_Mul5 sr33_pFr1 inner))
    (sr33_Mul5 (sr33_Mul5 sr33_pA1 sr33_pA2) (sr33_Mul5 sr33_pH1 sr33_pH2))
  let polyU :=
      sr33_Add5 (sr33_Add5 (sr33_Mul5 u12 u12) (sr33_Scale5 (-1) u1m2)) (sr33_Scale5 (-5) sr33_pX0)
  let term2 := sr33_Scale5 (-2) (sr33_Mul5 (sr33_Mul5 u12 polyU) sr33_pDcl_expr)
  sr33_Add5 term1 term2

def sr33_pLam_expr : sr33_HP5 := sr33_pDcl_expr

def sr33_pQuartic (k0 k1 k2 k3 : sr33_HP5) : sr33_HP5 :=
  let k0_2 := sr33_Mul5 k0 k0; let k0_3 := sr33_Mul5 k0_2 k0; let k0_4 := sr33_Mul5 k0_2 k0_2
  let k1_2 := sr33_Mul5 k1 k1; let k1_3 := sr33_Mul5 k1_2 k1
  let k2_2 := sr33_Mul5 k2 k2; let k2_3 := sr33_Mul5 k2_2 k2; let k2_4 := sr33_Mul5 k2_2 k2_2
  let k3_2 := sr33_Mul5 k3 k3
  sr33_Add5
    (sr33_Add5
      (sr33_Add5 (sr33_Scale5 16 k0_4) (sr33_Scale5 100 (sr33_Mul5 k0_3 k1)))
      (sr33_Add5 (sr33_Scale5 40 (sr33_Mul5 k0_3 k2)) (sr33_Scale5 (-20) (sr33_Mul5 k0_3 k3))))
    (sr33_Add5
      (sr33_Add5
        (sr33_Add5 (sr33_Scale5 20 (sr33_Mul5 (sr33_Mul5 k0_2 k1) k2)) (sr33_Scale5 (-8) (sr33_Mul5
          (sr33_Mul5 k0_2 k1) k3)))
        (sr33_Add5 (sr33_Scale5 33 (sr33_Mul5 k0_2 k2_2)) (sr33_Scale5 (-20) (sr33_Mul5 k0 k1_3))))
      (sr33_Add5
        (sr33_Add5 (sr33_Scale5 (-16) (sr33_Mul5 (sr33_Mul5 k0 k1_2) k2)) (sr33_Scale5 10 (sr33_Mul5
          (sr33_Mul5 (sr33_Mul5 k0 k1) k2) k3)))
        (sr33_Add5
          (sr33_Add5 (sr33_Scale5 10 (sr33_Mul5 k0 k2_3)) (sr33_Scale5 (-4) (sr33_Mul5 (sr33_Mul5 k0
            k2) k3_2)))
          (sr33_Add5 (sr33_Mul5 k1_2 k3_2) (sr33_Add5 (sr33_Scale5 (-2) (sr33_Mul5 (sr33_Mul5 k1
            k2_2) k3)) k2_4)))))

def sr33_pB33_expr : sr33_HP5 :=
  sr33_Add5 (sr33_Add5 (sr33_Add5 (sr33_Add5 (sr33_Add5 (sr33_Add5 (sr33_Add5 (sr33_Add5 (sr33_Add5
  (sr33_Add5 (sr33_Add5 (sr33_Add5 (sr33_Add5 (sr33_Add5 (sr33_Add5 (sr33_Add5 (sr33_Add5 (sr33_Add5
  (sr33_Add5 (sr33_Add5 (sr33_Add5 (sr33_Add5 (sr33_Add5 (sr33_Add5 (sr33_Add5 (sr33_Add5 (sr33_Add5
  (sr33_Add5 ((sr33_Scale5 (2272) (sr33_Mul5 (sr33_Mul5 sr33_pX0 sr33_pX0) (sr33_Mul5 sr33_pY0
  sr33_pY0)))) (sr33_Scale5 (800) (sr33_Add5 (sr33_Mul5 (sr33_Mul5 sr33_pX0 sr33_pX0) (sr33_Mul5
  sr33_pY0 sr33_pY1)) (sr33_Mul5 (sr33_Mul5 sr33_pX0 sr33_pX1) (sr33_Mul5 sr33_pY0 sr33_pY0)))))
  (sr33_Scale5 (560) (sr33_Add5 (sr33_Mul5 (sr33_Mul5 sr33_pX0 sr33_pX0) (sr33_Mul5 sr33_pY0
  sr33_pY2)) (sr33_Mul5 (sr33_Mul5 sr33_pX0 sr33_pX2) (sr33_Mul5 sr33_pY0 sr33_pY0))))) (sr33_Scale5
  (-500) (sr33_Add5 (sr33_Mul5 (sr33_Mul5 sr33_pX0 sr33_pX0) (sr33_Mul5 sr33_pY0 sr33_pY3))
  (sr33_Mul5 (sr33_Mul5 sr33_pX0 sr33_pX3) (sr33_Mul5 sr33_pY0 sr33_pY0))))) (sr33_Scale5 (-32)
  (sr33_Add5 (sr33_Mul5 (sr33_Mul5 sr33_pX0 sr33_pX0) (sr33_Mul5 sr33_pY1 sr33_pY3)) (sr33_Mul5
  (sr33_Mul5 sr33_pX1 sr33_pX3) (sr33_Mul5 sr33_pY0 sr33_pY0))))) (sr33_Scale5 (32) (sr33_Add5
  (sr33_Mul5 (sr33_Mul5 sr33_pX0 sr33_pX0) (sr33_Mul5 sr33_pY2 sr33_pY2)) (sr33_Mul5 (sr33_Mul5
  sr33_pX2 sr33_pX2) (sr33_Mul5 sr33_pY0 sr33_pY0))))) (sr33_Scale5 (560) (sr33_Mul5 (sr33_Mul5
  sr33_pX0 sr33_pX1) (sr33_Mul5 sr33_pY0 sr33_pY1)))) (sr33_Scale5 (660) (sr33_Add5 (sr33_Mul5
  (sr33_Mul5 sr33_pX0 sr33_pX1) (sr33_Mul5 sr33_pY0 sr33_pY2)) (sr33_Mul5 (sr33_Mul5 sr33_pX0
  sr33_pX2) (sr33_Mul5 sr33_pY0 sr33_pY1))))) (sr33_Scale5 (-64) (sr33_Add5 (sr33_Mul5 (sr33_Mul5
  sr33_pX0 sr33_pX1) (sr33_Mul5 sr33_pY0 sr33_pY3)) (sr33_Mul5 (sr33_Mul5 sr33_pX0 sr33_pX3)
  (sr33_Mul5 sr33_pY0 sr33_pY1))))) (sr33_Scale5 (-100) (sr33_Add5 (sr33_Mul5 (sr33_Mul5 sr33_pX0
  sr33_pX1) (sr33_Mul5 sr33_pY1 sr33_pY3)) (sr33_Mul5 (sr33_Mul5 sr33_pX1 sr33_pX3) (sr33_Mul5
  sr33_pY0 sr33_pY1))))) (sr33_Scale5 (100) (sr33_Add5 (sr33_Mul5 (sr33_Mul5 sr33_pX0 sr33_pX1)
  (sr33_Mul5 sr33_pY2 sr33_pY2)) (sr33_Mul5 (sr33_Mul5 sr33_pX2 sr33_pX2) (sr33_Mul5 sr33_pY0
  sr33_pY1))))) (sr33_Scale5 (128) (sr33_Mul5 (sr33_Mul5 sr33_pX0 sr33_pX2) (sr33_Mul5 sr33_pY0
  sr33_pY2)))) (sr33_Scale5 (-200) (sr33_Add5 (sr33_Mul5 (sr33_Mul5 sr33_pX0 sr33_pX2) (sr33_Mul5
  sr33_pY0 sr33_pY3)) (sr33_Mul5 (sr33_Mul5 sr33_pX0 sr33_pX3) (sr33_Mul5 sr33_pY0 sr33_pY2)))))
  (sr33_Scale5 (-40) (sr33_Add5 (sr33_Mul5 (sr33_Mul5 sr33_pX0 sr33_pX2) (sr33_Mul5 sr33_pY1
  sr33_pY3)) (sr33_Mul5 (sr33_Mul5 sr33_pX1 sr33_pX3) (sr33_Mul5 sr33_pY0 sr33_pY2))))) (sr33_Scale5
  (40) (sr33_Add5 (sr33_Mul5 (sr33_Mul5 sr33_pX0 sr33_pX2) (sr33_Mul5 sr33_pY2 sr33_pY2)) (sr33_Mul5
  (sr33_Mul5 sr33_pX2 sr33_pX2) (sr33_Mul5 sr33_pY0 sr33_pY2))))) (sr33_Scale5 (40) (sr33_Mul5
  (sr33_Mul5 sr33_pX0 sr33_pX3) (sr33_Mul5 sr33_pY0 sr33_pY3)))) (sr33_Scale5 (20) (sr33_Add5
  (sr33_Mul5 (sr33_Mul5 sr33_pX0 sr33_pX3) (sr33_Mul5 sr33_pY1 sr33_pY3)) (sr33_Mul5 (sr33_Mul5
  sr33_pX1 sr33_pX3) (sr33_Mul5 sr33_pY0 sr33_pY3))))) (sr33_Scale5 (-20) (sr33_Add5 (sr33_Mul5
  (sr33_Mul5 sr33_pX0 sr33_pX3) (sr33_Mul5 sr33_pY2 sr33_pY2)) (sr33_Mul5 (sr33_Mul5 sr33_pX2
  sr33_pX2) (sr33_Mul5 sr33_pY0 sr33_pY3))))) (sr33_Scale5 (16) (sr33_Mul5 (sr33_Mul5 sr33_pX1
  sr33_pX1) (sr33_Mul5 sr33_pY1 sr33_pY1)))) (sr33_Scale5 (100) (sr33_Add5 (sr33_Mul5 (sr33_Mul5
  sr33_pX1 sr33_pX1) (sr33_Mul5 sr33_pY1 sr33_pY2)) (sr33_Mul5 (sr33_Mul5 sr33_pX1 sr33_pX2)
  (sr33_Mul5 sr33_pY1 sr33_pY1))))) (sr33_Scale5 (-20) (sr33_Add5 (sr33_Mul5 (sr33_Mul5 sr33_pX1
  sr33_pX1) (sr33_Mul5 sr33_pY2 sr33_pY3)) (sr33_Mul5 (sr33_Mul5 sr33_pX2 sr33_pX3) (sr33_Mul5
  sr33_pY1 sr33_pY1))))) (sr33_Scale5 (40) (sr33_Mul5 (sr33_Mul5 sr33_pX1 sr33_pX2) (sr33_Mul5
  sr33_pY1 sr33_pY2)))) (sr33_Scale5 (-20) (sr33_Add5 (sr33_Mul5 (sr33_Mul5 sr33_pX1 sr33_pX2)
  (sr33_Mul5 sr33_pY1 sr33_pY3)) (sr33_Mul5 (sr33_Mul5 sr33_pX1 sr33_pX3) (sr33_Mul5 sr33_pY1
  sr33_pY2))))) (sr33_Scale5 (-20) (sr33_Add5 (sr33_Mul5 (sr33_Mul5 sr33_pX1 sr33_pX2) (sr33_Mul5
  sr33_pY2 sr33_pY2)) (sr33_Mul5 (sr33_Mul5 sr33_pX2 sr33_pX2) (sr33_Mul5 sr33_pY1 sr33_pY2)))))
  (sr33_Scale5 (-16) (sr33_Add5 (sr33_Mul5 (sr33_Mul5 sr33_pX1 sr33_pX2) (sr33_Mul5 sr33_pY2
  sr33_pY3)) (sr33_Mul5 (sr33_Mul5 sr33_pX2 sr33_pX3) (sr33_Mul5 sr33_pY1 sr33_pY2))))) (sr33_Scale5
  (-8) (sr33_Add5 (sr33_Mul5 (sr33_Mul5 sr33_pX1 sr33_pX3) (sr33_Mul5 sr33_pY2 sr33_pY2)) (sr33_Mul5
  (sr33_Mul5 sr33_pX2 sr33_pX2) (sr33_Mul5 sr33_pY1 sr33_pY3))))) (sr33_Scale5 (17) (sr33_Mul5
  (sr33_Mul5 sr33_pX2 sr33_pX2) (sr33_Mul5 sr33_pY2 sr33_pY2)))) (sr33_Scale5 (10) (sr33_Mul5
  (sr33_Mul5 sr33_pX2 sr33_pX3) (sr33_Mul5 sr33_pY2 sr33_pY3)))) (sr33_Mul5 (sr33_Mul5 sr33_pX3
  sr33_pX3) (sr33_Mul5 sr33_pY3 sr33_pY3))

set_option maxHeartbeats 2000000 in
-- Ported proof from LEMMA proof graph.
theorem j45_sr2_row4_33 (r h₁ h₂ x₄ y₄ : ℚ)
    (hKx : rkummerQuarticR45 (j45Sr2X r h₁ x₄) = 0)
    (hKy : rkummerQuarticR45 (j45Sr2X r h₂ y₄) = 0) :
    2 * j45Sr2ZVecC r h₁ h₂ x₄ y₄ 3 * j45Sr2WPoly r h₁ h₂ x₄ y₄ 3 =
      40 * j45Sr2Fr r * (100 * j45Sr2Fr r * (h₁ - h₂) ^ 2) *
        rkummerBiquad45 3 3 (j45Sr2X r h₁ x₄) (j45Sr2X r h₂ y₄) := by
  have lEv_add : ∀ {α : Type} (evS : α → ℚ) (addS : α → α → α),
      (∀ a b, evS (addS a b) = evS a + evS b) →
      ∀ (x : ℚ) (p q : List α), sr33_lEv evS x (sr33_lAdd addS p q) =
        sr33_lEv evS x p + sr33_lEv evS x q := by
    intro α evS addS hadd x p
    induction p with
    | nil => intro q; simp [sr33_lAdd, sr33_lEv]
    | cons a as ih =>
      intro q; cases q with
      | nil => simp [sr33_lAdd, sr33_lEv]
      | cons b bs => simp [sr33_lAdd, sr33_lEv, hadd, ih]; ring
  have lEv_scale : ∀ {α : Type} (evS : α → ℚ) (scS : ℤ → α → α),
      (∀ c a, evS (scS c a) = (c : ℚ) * evS a) →
      ∀ (x : ℚ) (c : ℤ) (p : List α), sr33_lEv evS x (sr33_lScale scS c p) =
        (c : ℚ) * sr33_lEv evS x p := by
    intro α evS scS hsc x c p
    induction p with
    | nil => simp [sr33_lScale, sr33_lEv]
    | cons a as ih =>
      simp only [sr33_lScale] at ih ⊢
      simp only [List.map_cons, sr33_lEv, hsc, ih]; ring
  have lEv_map_mul : ∀ {α : Type} (evS : List α → ℚ) (mulS : List α → List α → List α),
      (∀ a b, evS (mulS a b) = evS a * evS b) →
      ∀ (x : ℚ) (a : List α) (q : List (List α)),
        sr33_lEv evS x (q.map (mulS a)) = evS a * sr33_lEv evS x q := by
    intro α evS mulS hmul x a q
    induction q with
    | nil => simp [sr33_lEv]
    | cons b bs ih => simp [sr33_lEv, hmul, ih]; ring
  have lEv_mulL : ∀ {α : Type} (evS : List α → ℚ) (addS mulS : List α → List α → List α),
      evS [] = 0 →
      (∀ a b, evS (addS a b) = evS a + evS b) →
      (∀ a b, evS (mulS a b) = evS a * evS b) →
      ∀ (x : ℚ) (p q : List (List α)),
        sr33_lEv evS x (sr33_lMulL addS mulS p q) = sr33_lEv evS x p * sr33_lEv evS x q := by
    intro α evS addS mulS h0 hadd hmul x p
    induction p with
    | nil => intro q; simp [sr33_lMulL, sr33_lEv]
    | cons a as ih =>
      intro q; cases q with
      | nil => cases as <;> simp [sr33_lMulL, sr33_lEv]
      | cons b bs =>
        cases as with
        | nil =>
          cases a with
          | nil => simp [sr33_lMulL, sr33_lEv, h0]
          | cons c cs => simp [sr33_lMulL, sr33_lEv, lEv_map_mul evS mulS hmul, hmul]; ring
        | cons a2 as2 =>
          cases a with
          | nil =>
            simp only [sr33_lMulL, sr33_lEv, h0, zero_add]
            rw [ih (b :: bs)]; simp [sr33_lEv]; ring
          | cons c cs =>
            simp only [sr33_lMulL]
            rw [lEv_add evS addS hadd, lEv_map_mul evS mulS hmul]
            simp only [sr33_lEv, h0, zero_add, ih (b :: bs)]
            ring
  have lEv_zero : ∀ {α : Type} (evS : α → ℚ) (zS : α → Bool),
      (∀ a, zS a = true → evS a = 0) →
      ∀ (x : ℚ) (p : List α), p.all zS = true → sr33_lEv evS x p = 0 := by
    intro α evS zS hz x p
    induction p with
    | nil => intro _; simp [sr33_lEv]
    | cons a as ih =>
      intro h; simp only [List.all_cons, Bool.and_eq_true] at h
      simp [sr33_lEv, hz a h.1, ih h.2]
  have hEv1_cons : ∀ c cs, sr33_Ev1 r (c :: cs) = (c : ℚ) + r * sr33_Ev1 r cs := fun _ _ => rfl
  have hEv1_nil : sr33_Ev1 r [] = 0 := rfl
  have ev1_add : ∀ p q, sr33_Ev1 r (sr33_Add1 p q) = sr33_Ev1 r p + sr33_Ev1 r q := by
    intro p
    induction p with
    | nil => intro q; simp [sr33_Add1, sr33_Ev1]
    | cons a as ih =>
      intro q; cases q with
      | nil => simp [sr33_Add1, sr33_Ev1]
      | cons b bs =>
        dsimp only [sr33_Add1]
        split
        · rw [hEv1_cons _ (sr33_Add1 as bs), hEv1_cons _ as, hEv1_cons _ bs, ih]; push_cast; ring
        · split
          · rw [hEv1_cons _ (sr33_Add1 as bs), hEv1_cons _ as, hEv1_cons _ bs, ih]; push_cast; ring
          · rw [hEv1_cons _ (sr33_Add1 as bs), hEv1_cons _ as, hEv1_cons _ bs, ih]; push_cast; ring
  have ev1_scale : ∀ c p, sr33_Ev1 r (sr33_Scale1 c p) = (c : ℚ) * sr33_Ev1 r p := by
    intro c p
    induction p with
    | nil => simp [sr33_Scale1, sr33_Ev1]
    | cons a as ih =>
      dsimp only [sr33_Scale1]
      split
      · rw [hEv1_cons _ (sr33_Scale1 c as), hEv1_cons _ as, ih]; push_cast; ring
      · rw [hEv1_cons _ (sr33_Scale1 c as), hEv1_cons _ as, ih]; push_cast; ring
  have ev1_mul : ∀ p q, sr33_Ev1 r (sr33_Mul1 p q) = sr33_Ev1 r p * sr33_Ev1 r q := by
    intro p
    induction p with
    | nil => intro q; simp [sr33_Mul1, sr33_Ev1]
    | cons a as ih =>
      intro q; cases q with
      | nil => cases as <;> simp [sr33_Mul1, sr33_Ev1]
      | cons b bs =>
        cases as with
        | nil =>
          dsimp only [sr33_Mul1]
          split
          · rw [hEv1_nil, hEv1_cons _ [], hEv1_nil]; push_cast; ring
          · rw [ev1_scale, hEv1_cons _ [], hEv1_nil]; ring
        | cons a2 as2 =>
          dsimp only [sr33_Mul1]
          split
          · rw [hEv1_cons 0, ih, hEv1_cons _ (a2 :: as2)]; push_cast; ring
          · rw [ev1_add, ev1_scale, hEv1_cons 0, ih, hEv1_cons _ (a2 :: as2)]; push_cast; ring
  have ev1_zero : ∀ p, sr33_Zero1 p = true → sr33_Ev1 r p = 0 := by
    intro p
    induction p with
    | nil => intro _; simp [sr33_Ev1]
    | cons a as ih =>
      intro h
      dsimp only [sr33_Zero1] at h
      split at h
      · rw [hEv1_cons _ as, ih h]; push_cast; ring
      · exact False.elim (Bool.false_ne_true h)
  have ev2_add_u : ∀ h₂' p q, sr33_Ev2 r h₂' (sr33_Add2 p q) = sr33_Ev2 r h₂' p +
      sr33_Ev2 r h₂' q :=
    fun h₂' => lEv_add (sr33_Ev1 r) sr33_Add1 ev1_add h₂'
  have ev2_scale_u : ∀ h₂' c p, sr33_Ev2 r h₂' (sr33_Scale2 c p) = (c : ℚ) * sr33_Ev2 r h₂' p :=
    fun h₂' => lEv_scale (sr33_Ev1 r) sr33_Scale1 ev1_scale h₂'
  have ev2_mul_u : ∀ h₂' p q, sr33_Ev2 r h₂' (sr33_Mul2 p q) = sr33_Ev2 r h₂' p *
      sr33_Ev2 r h₂' q :=
    fun h₂' => lEv_mulL (sr33_Ev1 r) sr33_Add1 sr33_Mul1 rfl ev1_add ev1_mul h₂'
  have ev2_zero_u : ∀ h₂' p, sr33_Zero2 p = true → sr33_Ev2 r h₂' p = 0 :=
    fun h₂' => lEv_zero (sr33_Ev1 r) sr33_Zero1 ev1_zero h₂'
  have ev3_add_u : ∀ h₁' h₂' p q, sr33_Ev3 r h₁' h₂' (sr33_Add3 p q) =
      sr33_Ev3 r h₁' h₂' p + sr33_Ev3 r h₁' h₂' q :=
    fun h₁' h₂' => lEv_add (sr33_Ev2 r h₂') sr33_Add2 (ev2_add_u h₂') h₁'
  have ev3_scale_u : ∀ h₁' h₂' c p, sr33_Ev3 r h₁' h₂' (sr33_Scale3 c p) =
      (c : ℚ) * sr33_Ev3 r h₁' h₂' p :=
    fun h₁' h₂' => lEv_scale (sr33_Ev2 r h₂') sr33_Scale2 (ev2_scale_u h₂') h₁'
  have ev3_mul_u : ∀ h₁' h₂' p q, sr33_Ev3 r h₁' h₂' (sr33_Mul3 p q) =
      sr33_Ev3 r h₁' h₂' p * sr33_Ev3 r h₁' h₂' q :=
    fun h₁' h₂' => lEv_mulL (sr33_Ev2 r h₂') sr33_Add2 sr33_Mul2 rfl (ev2_add_u h₂') (ev2_mul_u h₂')
      h₁'
  have ev3_zero_u : ∀ h₁' h₂' p, sr33_Zero3 p = true → sr33_Ev3 r h₁' h₂' p = 0 :=
    fun h₁' h₂' => lEv_zero (sr33_Ev2 r h₂') sr33_Zero2 (ev2_zero_u h₂') h₁'
  have ev4_add := lEv_add (sr33_Ev3 r h₁ h₂) sr33_Add3 (ev3_add_u h₁ h₂) y₄
  have ev4_scale := lEv_scale (sr33_Ev3 r h₁ h₂) sr33_Scale3 (ev3_scale_u h₁ h₂) y₄
  have ev4_mul :=
      lEv_mulL (sr33_Ev3 r h₁ h₂) sr33_Add3 sr33_Mul3 rfl (ev3_add_u h₁ h₂) (ev3_mul_u h₁ h₂) y₄
  have ev4_zero := lEv_zero (sr33_Ev3 r h₁ h₂) sr33_Zero3 (ev3_zero_u h₁ h₂) y₄
  have ev5_add : ∀ p q, sr33_Ev5 r h₁ h₂ x₄ y₄ (sr33_Add5 p q) = sr33_Ev5 r h₁ h₂ x₄ y₄ p +
      sr33_Ev5 r h₁ h₂ x₄ y₄ q :=
    lEv_add (sr33_Ev4 r h₁ h₂ y₄) sr33_Add4 ev4_add x₄
  have ev5_scale : ∀ c p, sr33_Ev5 r h₁ h₂ x₄ y₄ (sr33_Scale5 c p) =
      (c : ℚ) * sr33_Ev5 r h₁ h₂ x₄ y₄ p :=
    lEv_scale (sr33_Ev4 r h₁ h₂ y₄) sr33_Scale4 ev4_scale x₄
  have ev5_mul : ∀ p q, sr33_Ev5 r h₁ h₂ x₄ y₄ (sr33_Mul5 p q) = sr33_Ev5 r h₁ h₂ x₄ y₄ p *
      sr33_Ev5 r h₁ h₂ x₄ y₄ q :=
    lEv_mulL (sr33_Ev4 r h₁ h₂ y₄) sr33_Add4 sr33_Mul4 rfl ev4_add ev4_mul x₄
  have ev5_zero : ∀ p, sr33_Zero5 p = true → sr33_Ev5 r h₁ h₂ x₄ y₄ p = 0 :=
    lEv_zero (sr33_Ev4 r h₁ h₂ y₄) sr33_Zero4 ev4_zero x₄
  have ev5_eq_of_zero : ∀ p q, sr33_Zero5 (sr33_Add5 p (sr33_Scale5 (-1) q)) = true →
      sr33_Ev5 r h₁ h₂ x₄ y₄ p = sr33_Ev5 r h₁ h₂ x₄ y₄ q := by
    intro p q h
    have h0 := ev5_zero _ h
    simp only [ev5_add, ev5_scale, Int.cast_neg, Int.cast_one] at h0
    linarith only [h0]
  have ev3_consCol_nil : ∀ m : sr33_HP3, sr33_Ev3 r h₁ h₂ (m.map ([] :: ·)) =
      h₂ * sr33_Ev3 r h₁ h₂ m := by
    intro m
    induction m with
    | nil => simp [sr33_Ev3, sr33_lEv]
    | cons hd tl ih =>
      simp only [List.map_cons, sr33_Ev3, sr33_Ev2, sr33_lEv, sr33_Ev1] at ih ⊢
      rw [ih]; ring
  have ev3_consCol : ∀ (row : sr33_HP2) (m : sr33_HP3),
      sr33_Ev3 r h₁ h₂ (sr33_ConsCol row m) = sr33_Ev2 r h₁ row + h₂ * sr33_Ev3 r h₁ h₂ m := by
    intro row
    induction row with
    | nil =>
      intro m
      simp only [sr33_ConsCol, sr33_Ev2, sr33_lEv, zero_add]
      exact ev3_consCol_nil m
    | cons a as ih =>
      intro m
      cases m with
      | nil =>
        simp only [sr33_ConsCol, sr33_Ev3, sr33_Ev2, sr33_lEv] at ih ⊢
        rw [ih []]; simp [sr33_lEv]
      | cons hd tl =>
        simp only [sr33_ConsCol, sr33_Ev3, sr33_Ev2, sr33_lEv] at ih ⊢
        rw [ih tl]; ring
  have ev3_swap : ∀ p : sr33_HP3, sr33_Ev3 r h₁ h₂ (sr33_Swap3 p) = sr33_Ev3 r h₂ h₁ p := by
    intro p
    induction p with
    | nil => rfl
    | cons row rs ih =>
      simp only [sr33_Swap3]
      rw [ev3_consCol, ih]
      rfl
  have ev3_swap_eq : ∀ p q : sr33_HP3,
      sr33_Zero3 (sr33_Add3 (sr33_Swap3 p) (sr33_Scale3 (-1) q)) = true →
      sr33_Ev3 r h₂ h₁ p = sr33_Ev3 r h₁ h₂ q := by
    intro p q hc
    have he := ev3_zero_u h₁ h₂ _ hc
    simp only [ev3_add_u, ev3_scale_u, ev3_swap, Int.cast_neg, Int.cast_one] at he
    linarith only [he]
  set f_r : ℚ := r ^ 5 - 5 * r ^ 3 + 4 * r + 5
  have hFr1 : sr33_Ev5 r h₁ h₂ x₄ y₄ sr33_pFr1 = f_r := by
    simp only [sr33_pFr1, sr33_Fr3, sr33_Ev5, sr33_Ev4, sr33_Ev3, sr33_Ev2, sr33_lEv, sr33_Ev1, f_r]
    push_cast; ring
  have hFr : j45Sr2Fr r = 5 * f_r := rfl
  have hH1 : sr33_Ev5 r h₁ h₂ x₄ y₄ sr33_pH1 = h₁ := by
    simp only [sr33_pH1, sr33_Ev5, sr33_Ev4, sr33_Ev3, sr33_Ev2, sr33_lEv,
        sr33_Ev1]; push_cast; ring
  have hH2 : sr33_Ev5 r h₁ h₂ x₄ y₄ sr33_pH2 = h₂ := by
    simp only [sr33_pH2, sr33_Ev5, sr33_Ev4, sr33_Ev3, sr33_Ev2, sr33_lEv,
        sr33_Ev1]; push_cast; ring
  have hHdiff : sr33_Ev5 r h₁ h₂ x₄ y₄ sr33_pHdiff = h₁ - h₂ := by
    simp only [sr33_pHdiff, sr33_Ev5, sr33_Ev4, sr33_Ev3, sr33_Ev2, sr33_lEv,
        sr33_Ev1]; push_cast; ring
  have hU1 : sr33_Ev5 r h₁ h₂ x₄ y₄ sr33_pU1 = r + h₁ := by
    simp only [sr33_pU1, sr33_Ev5, sr33_Ev4, sr33_Ev3, sr33_Ev2, sr33_lEv,
        sr33_Ev1]; push_cast; ring
  have hU2 : sr33_Ev5 r h₁ h₂ x₄ y₄ sr33_pU2 = r + h₂ := by
    simp only [sr33_pU2, sr33_Ev5, sr33_Ev4, sr33_Ev3, sr33_Ev2, sr33_lEv,
        sr33_Ev1]; push_cast; ring
  have hE1 : sr33_Ev5 r h₁ h₂ x₄ y₄ sr33_pE1 = 2 * r + (r + h₁) + (r + h₂) := by
    simp only [sr33_pE1, sr33_Ev5, sr33_Ev4, sr33_Ev3, sr33_Ev2, sr33_lEv,
        sr33_Ev1]; push_cast; ring
  have hE2 : sr33_Ev5 r h₁ h₂ x₄ y₄ sr33_pE2 = r ^ 2 + 2 * r * ((r + h₁) + (r + h₂)) + (r +
      h₁) * (r + h₂) := by
    simp only [sr33_pE2, sr33_Ev5, sr33_Ev4, sr33_Ev3, sr33_Ev2, sr33_lEv,
        sr33_Ev1]; push_cast; ring
  have hC3n : j45Sr2C3 r h₁ h₂ x₄ y₄ = 5 * sr33_Ev5 r h₁ h₂ x₄ y₄ sr33_pC3n := by
    simp only [j45Sr2C3, sr33_pC3n, sr33_Ev5, sr33_Ev4, sr33_Ev3, sr33_Ev2, sr33_lEv,
        sr33_Ev1]; push_cast; ring
  have hC2n : j45Sr2C2 r h₁ h₂ x₄ y₄ = 5 * sr33_Ev5 r h₁ h₂ x₄ y₄ sr33_pC2n := by
    simp only [j45Sr2C2, sr33_pC2n, sr33_Ev5, sr33_Ev4, sr33_Ev3, sr33_Ev2, sr33_lEv,
        sr33_Ev1]; push_cast; ring
  have hC1n : j45Sr2C1 r h₁ h₂ x₄ y₄ = 5 * sr33_Ev5 r h₁ h₂ x₄ y₄ sr33_pC1n := by
    simp only [j45Sr2C1, sr33_pC1n, sr33_Ev5, sr33_Ev4, sr33_Ev3, sr33_Ev2, sr33_lEv,
        sr33_Ev1]; push_cast; ring
  have hWu_expr : j45Sr2Wu r h₁ h₂ x₄ y₄ = 25 * sr33_Ev5 r h₁ h₂ x₄ y₄ sr33_pWu_expr := by
    have ht1 : 5 * sr33_Ev5 r h₁ h₂ x₄ y₄ sr33_pT1 =
        5 * h₁ ^ 2 * h₂ * r ^ 4 + 20 * h₁ ^ 2 * r ^ 5 - 25 * h₁ ^ 2 * r ^ 3 -
          5 * h₁ ^ 2 * r ^ 2 * y₄ -
        5 * h₁ * h₂ ^ 2 * r ^ 4 - 5 * h₁ * h₂ * r ^ 2 * x₄ + 5 * h₁ * h₂ * r ^ 2 * y₄ +
          55 * h₁ * r ^ 6 - 125 * h₁ * r ^ 4 := by
      simp only [sr33_pT1, sr33_Ev5, sr33_Ev4, sr33_Ev3, sr33_Ev2, sr33_lEv,
          sr33_Ev1]; push_cast; ring
    have ht2 : 5 * sr33_Ev5 r h₁ h₂ x₄ y₄ sr33_pT2 =
        -20 * h₁ * r ^ 3 * x₄ - 20 * h₁ * r ^ 3 * y₄ + 105 * h₁ * r ^ 2 + 25 * h₁ * r * x₄ +
        25 * h₁ * r * y₄ + 5 * h₁ * x₄ * y₄ - 20 * h₂ ^ 2 * r ^ 5 + 25 * h₂ ^ 2 * r ^ 3 +
          5 * h₂ ^ 2 * r ^ 2 * x₄ := by
      simp only [sr33_pT2, sr33_Ev5, sr33_Ev4, sr33_Ev3, sr33_Ev2, sr33_lEv,
          sr33_Ev1]; push_cast; ring
    have ht3 : 5 * sr33_Ev5 r h₁ h₂ x₄ y₄ sr33_pT3 =
        -55 * h₂ * r ^ 6 + 125 * h₂ * r ^ 4 + 20 * h₂ * r ^ 3 * x₄ + 20 * h₂ * r ^ 3 * y₄ -
        105 * h₂ * r ^ 2 - 25 * h₂ * r * x₄ - 25 * h₂ * r * y₄ - 5 * h₂ * x₄ * y₄ := by
      simp only [sr33_pT3, sr33_Ev5, sr33_Ev4, sr33_Ev3, sr33_Ev2, sr33_lEv,
          sr33_Ev1]; push_cast; ring
    have ht4 : 5 * sr33_Ev5 r h₁ h₂ x₄ y₄ sr33_pT4 =
        25 * r ^ 4 * x₄ - 25 * r ^ 4 * y₄ - 75 * r ^ 2 * x₄ + 75 * r ^ 2 * y₄ +
          20 * x₄ - 20 * y₄ := by
      simp only [sr33_pT4, sr33_Ev5, sr33_Ev4, sr33_Ev3, sr33_Ev2, sr33_lEv,
          sr33_Ev1]; push_cast; ring
    simp only [j45Sr2Wu, sr33_pWu_expr, ev5_add]
    linarith
  have hG1x : j45Sr2G1 r h₁ = 5 * sr33_Ev5 r h₁ h₂ x₄ y₄ sr33_pG1x := by
    simp only [j45Sr2G1, sr33_pG1x, sr33_Ev5, sr33_Ev4, sr33_Ev3, sr33_Ev2, sr33_lEv,
        sr33_Ev1]; push_cast; ring
  have hG1y : j45Sr2G1 r h₂ = 5 * sr33_Ev5 r h₁ h₂ x₄ y₄ sr33_pG1y := by
    simp only [j45Sr2G1, sr33_pG1y, sr33_Ev5, sr33_Ev4, sr33_Ev3, sr33_Ev2, sr33_lEv,
        sr33_Ev1]; push_cast; ring
  have hB1sq : 5 * (x₄ + (r + (r + h₁)) * ((r + (r + h₁)) ^ 2 - r * (r + h₁) - 5)) =
      5 * sr33_Ev5 r h₁ h₂ x₄ y₄ sr33_pB1sq := by
    simp only [sr33_pB1sq, sr33_Ev5, sr33_Ev4, sr33_Ev3, sr33_Ev2, sr33_lEv,
        sr33_Ev1]; push_cast; ring
  have hD1sq : 5 * (y₄ + (r + (r + h₂)) * ((r + (r + h₂)) ^ 2 - r * (r + h₂) - 5)) =
      5 * sr33_Ev5 r h₁ h₂ x₄ y₄ sr33_pD1sq := by
    simp only [sr33_pD1sq, sr33_Ev5, sr33_Ev4, sr33_Ev3, sr33_Ev2, sr33_lEv,
        sr33_Ev1]; push_cast; ring
  have hX0 : j45Sr2X r h₁ x₄ 0 = sr33_Ev5 r h₁ h₂ x₄ y₄ sr33_pX0 := by
    simp only [j45Sr2X, sr33_pX0, sr33_Ev5, sr33_Ev4, sr33_Ev3, sr33_Ev2, sr33_lEv, sr33_Ev1,
        Matrix.cons_val_zero]; push_cast; ring
  have hX1 : j45Sr2X r h₁ x₄ 1 = sr33_Ev5 r h₁ h₂ x₄ y₄ sr33_pX1 := by
    simp only [j45Sr2X, sr33_pX1, sr33_Ev5, sr33_Ev4, sr33_Ev3, sr33_Ev2, sr33_lEv, sr33_Ev1,
        Matrix.cons_val_one, Matrix.cons_val_zero]; push_cast; ring
  have hX2 : j45Sr2X r h₁ x₄ 2 = sr33_Ev5 r h₁ h₂ x₄ y₄ sr33_pX2 := by
    simp only [j45Sr2X, sr33_pX2, sr33_Ev5, sr33_Ev4, sr33_Ev3, sr33_Ev2, sr33_lEv, sr33_Ev1,
        Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]; push_cast; ring
  have hX3 : j45Sr2X r h₁ x₄ 3 = sr33_Ev5 r h₁ h₂ x₄ y₄ sr33_pX3 := by
    simp only [j45Sr2X, sr33_pX3, sr33_Ev5, sr33_Ev4, sr33_Ev3, sr33_Ev2, sr33_lEv, sr33_Ev1,
        Matrix.cons_val_three, Matrix.tail_cons, Matrix.head_cons]; push_cast; ring
  have hY0 : j45Sr2X r h₂ y₄ 0 = sr33_Ev5 r h₁ h₂ x₄ y₄ sr33_pY0 := by
    simp only [j45Sr2X, sr33_pY0, sr33_Ev5, sr33_Ev4, sr33_Ev3, sr33_Ev2, sr33_lEv, sr33_Ev1,
        Matrix.cons_val_zero]; push_cast; ring
  have hY1 : j45Sr2X r h₂ y₄ 1 = sr33_Ev5 r h₁ h₂ x₄ y₄ sr33_pY1 := by
    simp only [j45Sr2X, sr33_pY1, sr33_Ev5, sr33_Ev4, sr33_Ev3, sr33_Ev2, sr33_lEv, sr33_Ev1,
        Matrix.cons_val_one, Matrix.cons_val_zero]; push_cast; ring
  have hY2 : j45Sr2X r h₂ y₄ 2 = sr33_Ev5 r h₁ h₂ x₄ y₄ sr33_pY2 := by
    simp only [j45Sr2X, sr33_pY2, sr33_Ev5, sr33_Ev4, sr33_Ev3, sr33_Ev2, sr33_lEv, sr33_Ev1,
        Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]; push_cast; ring
  have hY3 : j45Sr2X r h₂ y₄ 3 = sr33_Ev5 r h₁ h₂ x₄ y₄ sr33_pY3 := by
    simp only [j45Sr2X, sr33_pY3, sr33_Ev5, sr33_Ev4, sr33_Ev3, sr33_Ev2, sr33_lEv, sr33_Ev1,
        Matrix.cons_val_three, Matrix.tail_cons, Matrix.head_cons]; push_cast; ring
  have hDcl : sr33_Ev5 r h₁ h₂ x₄ y₄ sr33_pDcl_expr = f_r * (h₁ - h₂) ^ 2 := by
    simp only [sr33_pDcl_expr, ev5_mul, hFr1, hHdiff]; ring
  have hZ4_expr : j45Sr2ZVecC r h₁ h₂ x₄ y₄ 3 = 625 * sr33_Ev5 r h₁ h₂ x₄ y₄ sr33_pZ4_expr := by
    have hRest : (-((2 * r + (r + h₁) + (r + h₂)) * (r ^ 2 + 2 * r * ((r + h₁) + (r + h₂)) + (r +
        h₁) * (r + h₂))) * (j45Sr2C3 r h₁ h₂ x₄ y₄) ^ 2 -
        (2 * r + (r + h₁) + (r + h₂)) * (j45Sr2C2 r h₁ h₂ x₄ y₄) ^ 2 -
        5 * (2 * r + (r + h₁) + (r + h₂)) * (j45Sr2C3 r h₁ h₂ x₄ y₄) ^ 2 +
        5 * (r ^ 2 + 2 * r * ((r + h₁) + (r + h₂)) + (r + h₁) * (r +
          h₂)) * (4 * j45Sr2Fr r * (h₁ - h₂) ^ 2) -
        4 * (r ^ 2 + 2 * r * ((r + h₁) + (r + h₂)) + (r + h₁) * (r +
          h₂)) * j45Sr2C2 r h₁ h₂ x₄ y₄ * j45Sr2C3 r h₁ h₂ x₄ y₄ +
        25 * (4 * j45Sr2Fr r * (h₁ - h₂) ^ 2) +
        2 * j45Sr2C1 r h₁ h₂ x₄ y₄ * j45Sr2C2 r h₁ h₂ x₄ y₄ -
        10 * j45Sr2C2 r h₁ h₂ x₄ y₄ * j45Sr2C3 r h₁ h₂ x₄ y₄) =
        25 * sr33_Ev5 r h₁ h₂ x₄ y₄ sr33_pRest_expr := by
      simp only [sr33_pRest_expr, sr33_pZ0_expr, ev5_add, ev5_scale, ev5_mul]
      rw [hDcl, hC3n, hC2n, hC1n, hE1, hE2, hFr]; push_cast; ring
    simp only [j45Sr2ZVecC, sr33_pZ4_expr, ev5_add, ev5_scale, ev5_mul, Matrix.cons_val_three,
        Matrix.tail_cons, Matrix.head_cons]
    have h20 : 20 * j45Sr2Fr r = 100 * f_r := by rw [hFr]; ring
    rw [hWu_expr, hFr1]
    push_cast
    linear_combination (20 * j45Sr2Fr r) * hRest + (25 * sr33_Ev5 r h₁ h₂ x₄ y₄ sr33_pRest_expr) *
      h20
  have hW3_expr : j45Sr2WPoly r h₁ h₂ x₄ y₄ 3 = 10 * sr33_Ev5 r h₁ h₂ x₄ y₄ sr33_pW3_expr := by
    simp only [j45Sr2WPoly, sr33_pW3_expr, sr33_pA1, sr33_pA2, ev5_add, ev5_scale, ev5_mul,
        Matrix.cons_val_three, Matrix.tail_cons, Matrix.head_cons]
    rw [hFr, hFr1, hDcl, hG1x, hG1y, hB1sq, hD1sq, hH1, hH2, hU1, hU2, ← hX0]
    simp only [j45Sr2X, Matrix.cons_val_zero]; push_cast; ring
  have hLam_expr : 100 * j45Sr2Fr r * (h₁ - h₂) ^ 2 = 500 *
      sr33_Ev5 r h₁ h₂ x₄ y₄ sr33_pLam_expr := by
    dsimp only [sr33_pLam_expr]; rw [hDcl, hFr]; ring
  have hKx_expr : rkummerQuarticR45 (j45Sr2X r h₁ x₄) =
      sr33_Ev5 r h₁ h₂ x₄ y₄ (sr33_pQuartic sr33_pX0 sr33_pX1 sr33_pX2 sr33_pX3) := by
    simp only [rkummerQuarticR45, sr33_pQuartic, ev5_add, ev5_scale, ev5_mul]
    rw [hX0, hX1, hX2, hX3]; push_cast; ring
  have hKy_expr : rkummerQuarticR45 (j45Sr2X r h₂ y₄) =
      sr33_Ev5 r h₁ h₂ x₄ y₄ (sr33_pQuartic sr33_pY0 sr33_pY1 sr33_pY2 sr33_pY3) := by
    simp only [rkummerQuarticR45, sr33_pQuartic, ev5_add, ev5_scale, ev5_mul]
    rw [hY0, hY1, hY2, hY3]; push_cast; ring
  have hB33_expr : rkummerBiquad45 3 3 (j45Sr2X r h₁ x₄) (j45Sr2X r h₂ y₄) =
      sr33_Ev5 r h₁ h₂ x₄ y₄ sr33_pB33_expr := by
    simp only [rkummerBiquad45, rkummerB44_45, rkummerSymPair45, rkummerDiagPair45, sr33_pB33_expr,
        ev5_add, ev5_scale, ev5_mul]
    rw [hX0, hX1, hX2, hX3, hY0, hY1, hY2, hY3]; push_cast; ring
  have hZ4 : j45Sr2ZVecC r h₁ h₂ x₄ y₄ 3 = 625 * sr33_Ev5 r h₁ h₂ x₄ y₄ sr33_pZ4 := by
    rw [hZ4_expr, ev5_eq_of_zero sr33_pZ4_expr sr33_pZ4 rfl]
  have hW3 : j45Sr2WPoly r h₁ h₂ x₄ y₄ 3 = 10 * sr33_Ev5 r h₁ h₂ x₄ y₄ sr33_pW3 := by
    rw [hW3_expr, ev5_eq_of_zero sr33_pW3_expr sr33_pW3 rfl]
  have hLam : 100 * j45Sr2Fr r * (h₁ - h₂) ^ 2 = 500 * sr33_Ev5 r h₁ h₂ x₄ y₄ sr33_pLam := by
    rw [hLam_expr, ev5_eq_of_zero sr33_pLam_expr sr33_pLam rfl]
  have hB33 : rkummerBiquad45 3 3 (j45Sr2X r h₁ x₄) (j45Sr2X r h₂ y₄) =
      sr33_Ev5 r h₁ h₂ x₄ y₄ sr33_pB33 := by
    rw [hB33_expr, ev5_eq_of_zero sr33_pB33_expr sr33_pB33 rfl]
  have hKx_ev : sr33_Ev5 r h₁ h₂ x₄ y₄ sr33_pKx = 0 := by
    rw [← ev5_eq_of_zero (sr33_pQuartic sr33_pX0 sr33_pX1 sr33_pX2 sr33_pX3) sr33_pKx rfl,
        ← hKx_expr, hKx]
  have hKy_ev : sr33_Ev5 r h₁ h₂ x₄ y₄ sr33_pKy = 0 := by
    rw [← ev5_eq_of_zero (sr33_pQuartic sr33_pY0 sr33_pY1 sr33_pY2 sr33_pY3) sr33_pKy rfl,
        ← hKy_expr, hKy]
  have hEv3_nil : sr33_Ev3 r h₁ h₂ [] = 0 := rfl
  have hFD3 : sr33_Ev3 r h₁ h₂ sr33_FD3 = sr33_Ev3 r h₁ h₂ sr33_Fr3 * sr33_Ev3 r h₁ h₂ sr33_Lam3 :=
      by
    have hc : sr33_Zero3 (sr33_Add3 sr33_FD3 (sr33_Scale3 (-1) (sr33_Mul3 sr33_Fr3 sr33_Lam3))) =
        true := rfl
    have he := ev3_zero_u h₁ h₂ _ hc
    simp only [ev3_add_u, ev3_scale_u, ev3_mul_u, Int.cast_neg, Int.cast_one] at he
    linarith only [he]
  have hsw_FD3 : sr33_Ev3 r h₂ h₁ sr33_FD3 = sr33_Ev3 r h₁ h₂ sr33_FD3 :=
      ev3_swap_eq sr33_FD3 sr33_FD3 rfl
  have hsw_Z_00 : sr33_Ev3 r h₂ h₁ sr33_Z_00 = sr33_Ev3 r h₁ h₂ sr33_Z_00 :=
      ev3_swap_eq sr33_Z_00 sr33_Z_00 rfl
  have hsw_Z_01 : sr33_Ev3 r h₂ h₁ sr33_Z_01 = sr33_Ev3 r h₁ h₂ sr33_Z_10 :=
      ev3_swap_eq sr33_Z_01 sr33_Z_10 rfl
  have hsw_Z_02 : sr33_Ev3 r h₂ h₁ sr33_Z_02 = sr33_Ev3 r h₁ h₂ sr33_Z_20 :=
      ev3_swap_eq sr33_Z_02 sr33_Z_20 rfl
  have hsw_Z_10 : sr33_Ev3 r h₂ h₁ sr33_Z_10 = sr33_Ev3 r h₁ h₂ sr33_Z_01 :=
      ev3_swap_eq sr33_Z_10 sr33_Z_01 rfl
  have hsw_Z_11 : sr33_Ev3 r h₂ h₁ sr33_Z_11 = sr33_Ev3 r h₁ h₂ sr33_Z_11 :=
      ev3_swap_eq sr33_Z_11 sr33_Z_11 rfl
  have hsw_Z_12 : sr33_Ev3 r h₂ h₁ sr33_Z_12 = sr33_Ev3 r h₁ h₂ sr33_Z_21 :=
      ev3_swap_eq sr33_Z_12 sr33_Z_21 rfl
  have hsw_Z_20 : sr33_Ev3 r h₂ h₁ sr33_Z_20 = sr33_Ev3 r h₁ h₂ sr33_Z_02 :=
      ev3_swap_eq sr33_Z_20 sr33_Z_02 rfl
  have hsw_Z_21 : sr33_Ev3 r h₂ h₁ sr33_Z_21 = sr33_Ev3 r h₁ h₂ sr33_Z_12 :=
      ev3_swap_eq sr33_Z_21 sr33_Z_12 rfl
  have hsw_Z_22 : sr33_Ev3 r h₂ h₁ sr33_Z_22 = sr33_Ev3 r h₁ h₂ sr33_Z_22 :=
      ev3_swap_eq sr33_Z_22 sr33_Z_22 rfl
  have hsw_W_00 : sr33_Ev3 r h₂ h₁ sr33_W_00 = sr33_Ev3 r h₁ h₂ sr33_W_00 :=
      ev3_swap_eq sr33_W_00 sr33_W_00 rfl
  have hsw_W_01 : sr33_Ev3 r h₂ h₁ sr33_W_01 = sr33_Ev3 r h₁ h₂ sr33_W_10 :=
      ev3_swap_eq sr33_W_01 sr33_W_10 rfl
  have hsw_W_10 : sr33_Ev3 r h₂ h₁ sr33_W_10 = sr33_Ev3 r h₁ h₂ sr33_W_01 :=
      ev3_swap_eq sr33_W_10 sr33_W_01 rfl
  have hsw_W_11 : sr33_Ev3 r h₂ h₁ sr33_W_11 = sr33_Ev3 r h₁ h₂ sr33_W_11 :=
      ev3_swap_eq sr33_W_11 sr33_W_11 rfl
  have hsw_B_00 : sr33_Ev3 r h₂ h₁ sr33_B_00 = sr33_Ev3 r h₁ h₂ sr33_B_00 :=
      ev3_swap_eq sr33_B_00 sr33_B_00 rfl
  have hsw_B_01 : sr33_Ev3 r h₂ h₁ sr33_B_01 = sr33_Ev3 r h₁ h₂ sr33_B_10 :=
      ev3_swap_eq sr33_B_01 sr33_B_10 rfl
  have hsw_B_10 : sr33_Ev3 r h₂ h₁ sr33_B_10 = sr33_Ev3 r h₁ h₂ sr33_B_01 :=
      ev3_swap_eq sr33_B_10 sr33_B_01 rfl
  have hsw_B_11 : sr33_Ev3 r h₂ h₁ sr33_B_11 = sr33_Ev3 r h₁ h₂ sr33_B_11 :=
      ev3_swap_eq sr33_B_11 sr33_B_11 rfl
  have hsw_B_22 : sr33_Ev3 r h₂ h₁ sr33_B_22 = sr33_Ev3 r h₁ h₂ sr33_B_22 :=
      ev3_swap_eq sr33_B_22 sr33_B_22 rfl
  have hsw_KX_00 : sr33_Ev3 r h₂ h₁ sr33_KX_00 = sr33_Ev3 r h₁ h₂ sr33_KY_00 :=
      ev3_swap_eq sr33_KX_00 sr33_KY_00 rfl
  have hsw_KX_10 : sr33_Ev3 r h₂ h₁ sr33_KX_10 = sr33_Ev3 r h₁ h₂ sr33_KY_01 :=
      ev3_swap_eq sr33_KX_10 sr33_KY_01 rfl
  have hsw_KX_20 : sr33_Ev3 r h₂ h₁ sr33_KX_20 = sr33_Ev3 r h₁ h₂ sr33_KY_02 :=
      ev3_swap_eq sr33_KX_20 sr33_KY_02 rfl
  have hsw_KY_00 : sr33_Ev3 r h₂ h₁ sr33_KY_00 = sr33_Ev3 r h₁ h₂ sr33_KX_00 :=
      ev3_swap_eq sr33_KY_00 sr33_KX_00 rfl
  have hsw_KY_01 : sr33_Ev3 r h₂ h₁ sr33_KY_01 = sr33_Ev3 r h₁ h₂ sr33_KX_10 :=
      ev3_swap_eq sr33_KY_01 sr33_KX_10 rfl
  have hsw_KY_02 : sr33_Ev3 r h₂ h₁ sr33_KY_02 = sr33_Ev3 r h₁ h₂ sr33_KX_20 :=
      ev3_swap_eq sr33_KY_02 sr33_KX_20 rfl
  have hsw_QX_00 : sr33_Ev3 r h₂ h₁ sr33_QX_00 = sr33_Ev3 r h₁ h₂ sr33_QY_00 :=
      ev3_swap_eq sr33_QX_00 sr33_QY_00 rfl
  have hsw_QX_01 : sr33_Ev3 r h₂ h₁ sr33_QX_01 = sr33_Ev3 r h₁ h₂ sr33_QY_10 :=
      ev3_swap_eq sr33_QX_01 sr33_QY_10 rfl
  have hsw_QX_02 : sr33_Ev3 r h₂ h₁ sr33_QX_02 = sr33_Ev3 r h₁ h₂ sr33_QY_20 :=
      ev3_swap_eq sr33_QX_02 sr33_QY_20 rfl
  have hsw_QX_03 : sr33_Ev3 r h₂ h₁ sr33_QX_03 = sr33_Ev3 r h₁ h₂ sr33_QY_30 :=
      ev3_swap_eq sr33_QX_03 sr33_QY_30 rfl
  have hsw_QX_10 : sr33_Ev3 r h₂ h₁ sr33_QX_10 = sr33_Ev3 r h₁ h₂ sr33_QY_01 :=
      ev3_swap_eq sr33_QX_10 sr33_QY_01 rfl
  have hsw_QX_11 : sr33_Ev3 r h₂ h₁ sr33_QX_11 = sr33_Ev3 r h₁ h₂ sr33_QY_11 :=
      ev3_swap_eq sr33_QX_11 sr33_QY_11 rfl
  have hsw_QX_12 : sr33_Ev3 r h₂ h₁ sr33_QX_12 = sr33_Ev3 r h₁ h₂ sr33_QY_21 :=
      ev3_swap_eq sr33_QX_12 sr33_QY_21 rfl
  have hsw_QX_13 : sr33_Ev3 r h₂ h₁ sr33_QX_13 = sr33_Ev3 r h₁ h₂ sr33_QY_31 :=
      ev3_swap_eq sr33_QX_13 sr33_QY_31 rfl
  have hsw_QY_00 : sr33_Ev3 r h₂ h₁ sr33_QY_00 = sr33_Ev3 r h₁ h₂ sr33_QX_00 :=
      ev3_swap_eq sr33_QY_00 sr33_QX_00 rfl
  have hsw_QY_01 : sr33_Ev3 r h₂ h₁ sr33_QY_01 = sr33_Ev3 r h₁ h₂ sr33_QX_10 :=
      ev3_swap_eq sr33_QY_01 sr33_QX_10 rfl
  have hsw_QY_10 : sr33_Ev3 r h₂ h₁ sr33_QY_10 = sr33_Ev3 r h₁ h₂ sr33_QX_01 :=
      ev3_swap_eq sr33_QY_10 sr33_QX_01 rfl
  have hsw_QY_11 : sr33_Ev3 r h₂ h₁ sr33_QY_11 = sr33_Ev3 r h₁ h₂ sr33_QX_11 :=
      ev3_swap_eq sr33_QY_11 sr33_QX_11 rfl
  have hsw_QY_20 : sr33_Ev3 r h₂ h₁ sr33_QY_20 = sr33_Ev3 r h₁ h₂ sr33_QX_02 :=
      ev3_swap_eq sr33_QY_20 sr33_QX_02 rfl
  have hsw_QY_21 : sr33_Ev3 r h₂ h₁ sr33_QY_21 = sr33_Ev3 r h₁ h₂ sr33_QX_12 :=
      ev3_swap_eq sr33_QY_21 sr33_QX_12 rfl
  have hsw_QY_30 : sr33_Ev3 r h₂ h₁ sr33_QY_30 = sr33_Ev3 r h₁ h₂ sr33_QX_03 :=
      ev3_swap_eq sr33_QY_30 sr33_QX_03 rfl
  have hsw_QY_31 : sr33_Ev3 r h₂ h₁ sr33_QY_31 = sr33_Ev3 r h₁ h₂ sr33_QX_13 :=
      ev3_swap_eq sr33_QY_31 sr33_QX_13 rfl
  have hc_00 : sr33_Zero3 (sr33_Add3 (sr33_Add3 (sr33_Add3 (sr33_Scale3 (2) (sr33_Mul3 sr33_W_00
      sr33_Z_00)) (sr33_Scale3 (-16) (sr33_Mul3 sr33_FD3 sr33_B_00))) (sr33_Scale3 (-1) (sr33_Mul3
      sr33_KX_00 sr33_QX_00))) (sr33_Scale3 (-1) (sr33_Mul3 sr33_KY_00 sr33_QY_00))) = true := rfl
  have hs_00 : 2 * (sr33_Ev3 r h₁ h₂ sr33_W_00 * sr33_Ev3 r h₁ h₂ sr33_Z_00) +
      (-16) * (sr33_Ev3 r h₁ h₂ sr33_FD3 * sr33_Ev3 r h₁ h₂ sr33_B_00) +
      (-1) * (sr33_Ev3 r h₁ h₂ sr33_KX_00 * sr33_Ev3 r h₁ h₂ sr33_QX_00) +
      (-1) * (sr33_Ev3 r h₁ h₂ sr33_KY_00 * sr33_Ev3 r h₁ h₂ sr33_QY_00) = 0 := by
    have he := ev3_zero_u h₁ h₂ _ hc_00
    simp only [ev3_add_u, ev3_scale_u, ev3_mul_u, Int.cast_ofNat, Int.cast_neg, Int.cast_one] at he
    exact he
  have hc_01 : sr33_Zero3 (sr33_Add3 (sr33_Add3 (sr33_Add3 (sr33_Add3 (sr33_Add3 (sr33_Scale3 (2)
      (sr33_Mul3 sr33_W_01 sr33_Z_00)) (sr33_Scale3 (2) (sr33_Mul3 sr33_W_00 sr33_Z_01)))
      (sr33_Scale3 (-16) (sr33_Mul3 sr33_FD3 sr33_B_01))) (sr33_Scale3 (-1) (sr33_Mul3 sr33_KX_00
      sr33_QX_01))) (sr33_Scale3 (-1) (sr33_Mul3 sr33_KY_01 sr33_QY_00))) (sr33_Scale3 (-1)
      (sr33_Mul3 sr33_KY_00 sr33_QY_01))) = true := rfl
  have hs_01 : 2 * (sr33_Ev3 r h₁ h₂ sr33_W_01 * sr33_Ev3 r h₁ h₂ sr33_Z_00) +
      2 * (sr33_Ev3 r h₁ h₂ sr33_W_00 * sr33_Ev3 r h₁ h₂ sr33_Z_01) +
      (-16) * (sr33_Ev3 r h₁ h₂ sr33_FD3 * sr33_Ev3 r h₁ h₂ sr33_B_01) +
      (-1) * (sr33_Ev3 r h₁ h₂ sr33_KX_00 * sr33_Ev3 r h₁ h₂ sr33_QX_01) +
      (-1) * (sr33_Ev3 r h₁ h₂ sr33_KY_01 * sr33_Ev3 r h₁ h₂ sr33_QY_00) +
      (-1) * (sr33_Ev3 r h₁ h₂ sr33_KY_00 * sr33_Ev3 r h₁ h₂ sr33_QY_01) = 0 := by
    have he := ev3_zero_u h₁ h₂ _ hc_01
    simp only [ev3_add_u, ev3_scale_u, ev3_mul_u, Int.cast_ofNat, Int.cast_neg, Int.cast_one] at he
    exact he
  have hc_02 : sr33_Zero3 (sr33_Add3 (sr33_Add3 (sr33_Add3 (sr33_Add3 (sr33_Scale3 (2) (sr33_Mul3
      sr33_W_01 sr33_Z_01)) (sr33_Scale3 (2) (sr33_Mul3 sr33_W_00 sr33_Z_02))) (sr33_Scale3 (-1)
      (sr33_Mul3 sr33_KX_00 sr33_QX_02))) (sr33_Scale3 (-1) (sr33_Mul3 sr33_KY_02 sr33_QY_00)))
      (sr33_Scale3 (-1) (sr33_Mul3 sr33_KY_01 sr33_QY_01))) = true := rfl
  have hs_02 : 2 * (sr33_Ev3 r h₁ h₂ sr33_W_01 * sr33_Ev3 r h₁ h₂ sr33_Z_01) +
      2 * (sr33_Ev3 r h₁ h₂ sr33_W_00 * sr33_Ev3 r h₁ h₂ sr33_Z_02) +
      (-1) * (sr33_Ev3 r h₁ h₂ sr33_KX_00 * sr33_Ev3 r h₁ h₂ sr33_QX_02) +
      (-1) * (sr33_Ev3 r h₁ h₂ sr33_KY_02 * sr33_Ev3 r h₁ h₂ sr33_QY_00) +
      (-1) * (sr33_Ev3 r h₁ h₂ sr33_KY_01 * sr33_Ev3 r h₁ h₂ sr33_QY_01) = 0 := by
    have he := ev3_zero_u h₁ h₂ _ hc_02
    simp only [ev3_add_u, ev3_scale_u, ev3_mul_u, Int.cast_ofNat, Int.cast_neg, Int.cast_one] at he
    exact he
  have hc_03 : sr33_Zero3 (sr33_Add3 (sr33_Add3 (sr33_Scale3 (2) (sr33_Mul3 sr33_W_01 sr33_Z_02))
      (sr33_Scale3 (-1) (sr33_Mul3 sr33_KX_00 sr33_QX_03))) (sr33_Scale3 (-1) (sr33_Mul3 sr33_KY_02
      sr33_QY_01))) = true := rfl
  have hs_03 : 2 * (sr33_Ev3 r h₁ h₂ sr33_W_01 * sr33_Ev3 r h₁ h₂ sr33_Z_02) +
      (-1) * (sr33_Ev3 r h₁ h₂ sr33_KX_00 * sr33_Ev3 r h₁ h₂ sr33_QX_03) +
      (-1) * (sr33_Ev3 r h₁ h₂ sr33_KY_02 * sr33_Ev3 r h₁ h₂ sr33_QY_01) = 0 := by
    have he := ev3_zero_u h₁ h₂ _ hc_03
    simp only [ev3_add_u, ev3_scale_u, ev3_mul_u, Int.cast_ofNat, Int.cast_neg, Int.cast_one] at he
    exact he
  have hc_11 : sr33_Zero3 (sr33_Add3 (sr33_Add3 (sr33_Add3 (sr33_Add3 (sr33_Add3 (sr33_Add3
      (sr33_Add3 (sr33_Add3 (sr33_Scale3 (2) (sr33_Mul3 sr33_W_11 sr33_Z_00)) (sr33_Scale3 (2)
      (sr33_Mul3 sr33_W_10 sr33_Z_01))) (sr33_Scale3 (2) (sr33_Mul3 sr33_W_01 sr33_Z_10)))
      (sr33_Scale3 (2) (sr33_Mul3 sr33_W_00 sr33_Z_11))) (sr33_Scale3 (-16) (sr33_Mul3 sr33_FD3
      sr33_B_11))) (sr33_Scale3 (-1) (sr33_Mul3 sr33_KX_10 sr33_QX_01))) (sr33_Scale3 (-1)
      (sr33_Mul3 sr33_KX_00 sr33_QX_11))) (sr33_Scale3 (-1) (sr33_Mul3 sr33_KY_01 sr33_QY_10)))
      (sr33_Scale3 (-1) (sr33_Mul3 sr33_KY_00 sr33_QY_11))) = true := rfl
  have hs_11 : 2 * (sr33_Ev3 r h₁ h₂ sr33_W_11 * sr33_Ev3 r h₁ h₂ sr33_Z_00) +
      2 * (sr33_Ev3 r h₁ h₂ sr33_W_10 * sr33_Ev3 r h₁ h₂ sr33_Z_01) +
      2 * (sr33_Ev3 r h₁ h₂ sr33_W_01 * sr33_Ev3 r h₁ h₂ sr33_Z_10) +
      2 * (sr33_Ev3 r h₁ h₂ sr33_W_00 * sr33_Ev3 r h₁ h₂ sr33_Z_11) +
      (-16) * (sr33_Ev3 r h₁ h₂ sr33_FD3 * sr33_Ev3 r h₁ h₂ sr33_B_11) +
      (-1) * (sr33_Ev3 r h₁ h₂ sr33_KX_10 * sr33_Ev3 r h₁ h₂ sr33_QX_01) +
      (-1) * (sr33_Ev3 r h₁ h₂ sr33_KX_00 * sr33_Ev3 r h₁ h₂ sr33_QX_11) +
      (-1) * (sr33_Ev3 r h₁ h₂ sr33_KY_01 * sr33_Ev3 r h₁ h₂ sr33_QY_10) +
      (-1) * (sr33_Ev3 r h₁ h₂ sr33_KY_00 * sr33_Ev3 r h₁ h₂ sr33_QY_11) = 0 := by
    have he := ev3_zero_u h₁ h₂ _ hc_11
    simp only [ev3_add_u, ev3_scale_u, ev3_mul_u, Int.cast_ofNat, Int.cast_neg, Int.cast_one] at he
    exact he
  have hc_12 : sr33_Zero3 (sr33_Add3 (sr33_Add3 (sr33_Add3 (sr33_Add3 (sr33_Add3 (sr33_Add3
      (sr33_Add3 (sr33_Scale3 (2) (sr33_Mul3 sr33_W_11 sr33_Z_01)) (sr33_Scale3 (2) (sr33_Mul3
      sr33_W_10 sr33_Z_02))) (sr33_Scale3 (2) (sr33_Mul3 sr33_W_01 sr33_Z_11))) (sr33_Scale3 (2)
      (sr33_Mul3 sr33_W_00 sr33_Z_12))) (sr33_Scale3 (-1) (sr33_Mul3 sr33_KX_10 sr33_QX_02)))
      (sr33_Scale3 (-1) (sr33_Mul3 sr33_KX_00 sr33_QX_12))) (sr33_Scale3 (-1) (sr33_Mul3 sr33_KY_02
      sr33_QY_10))) (sr33_Scale3 (-1) (sr33_Mul3 sr33_KY_01 sr33_QY_11))) = true := rfl
  have hs_12 : 2 * (sr33_Ev3 r h₁ h₂ sr33_W_11 * sr33_Ev3 r h₁ h₂ sr33_Z_01) +
      2 * (sr33_Ev3 r h₁ h₂ sr33_W_10 * sr33_Ev3 r h₁ h₂ sr33_Z_02) +
      2 * (sr33_Ev3 r h₁ h₂ sr33_W_01 * sr33_Ev3 r h₁ h₂ sr33_Z_11) +
      2 * (sr33_Ev3 r h₁ h₂ sr33_W_00 * sr33_Ev3 r h₁ h₂ sr33_Z_12) +
      (-1) * (sr33_Ev3 r h₁ h₂ sr33_KX_10 * sr33_Ev3 r h₁ h₂ sr33_QX_02) +
      (-1) * (sr33_Ev3 r h₁ h₂ sr33_KX_00 * sr33_Ev3 r h₁ h₂ sr33_QX_12) +
      (-1) * (sr33_Ev3 r h₁ h₂ sr33_KY_02 * sr33_Ev3 r h₁ h₂ sr33_QY_10) +
      (-1) * (sr33_Ev3 r h₁ h₂ sr33_KY_01 * sr33_Ev3 r h₁ h₂ sr33_QY_11) = 0 := by
    have he := ev3_zero_u h₁ h₂ _ hc_12
    simp only [ev3_add_u, ev3_scale_u, ev3_mul_u, Int.cast_ofNat, Int.cast_neg, Int.cast_one] at he
    exact he
  have hc_13 : sr33_Zero3 (sr33_Add3 (sr33_Add3 (sr33_Add3 (sr33_Add3 (sr33_Scale3 (2) (sr33_Mul3
      sr33_W_11 sr33_Z_02)) (sr33_Scale3 (2) (sr33_Mul3 sr33_W_01 sr33_Z_12))) (sr33_Scale3 (-1)
      (sr33_Mul3 sr33_KX_10 sr33_QX_03))) (sr33_Scale3 (-1) (sr33_Mul3 sr33_KX_00 sr33_QX_13)))
      (sr33_Scale3 (-1) (sr33_Mul3 sr33_KY_02 sr33_QY_11))) = true := rfl
  have hs_13 : 2 * (sr33_Ev3 r h₁ h₂ sr33_W_11 * sr33_Ev3 r h₁ h₂ sr33_Z_02) +
      2 * (sr33_Ev3 r h₁ h₂ sr33_W_01 * sr33_Ev3 r h₁ h₂ sr33_Z_12) +
      (-1) * (sr33_Ev3 r h₁ h₂ sr33_KX_10 * sr33_Ev3 r h₁ h₂ sr33_QX_03) +
      (-1) * (sr33_Ev3 r h₁ h₂ sr33_KX_00 * sr33_Ev3 r h₁ h₂ sr33_QX_13) +
      (-1) * (sr33_Ev3 r h₁ h₂ sr33_KY_02 * sr33_Ev3 r h₁ h₂ sr33_QY_11) = 0 := by
    have he := ev3_zero_u h₁ h₂ _ hc_13
    simp only [ev3_add_u, ev3_scale_u, ev3_mul_u, Int.cast_ofNat, Int.cast_neg, Int.cast_one] at he
    exact he
  have hc_22 : sr33_Zero3 (sr33_Add3 (sr33_Add3 (sr33_Add3 (sr33_Add3 (sr33_Add3 (sr33_Add3
      (sr33_Add3 (sr33_Add3 (sr33_Scale3 (2) (sr33_Mul3 sr33_W_11 sr33_Z_11)) (sr33_Scale3 (2)
      (sr33_Mul3 sr33_W_10 sr33_Z_12))) (sr33_Scale3 (2) (sr33_Mul3 sr33_W_01 sr33_Z_21)))
      (sr33_Scale3 (2) (sr33_Mul3 sr33_W_00 sr33_Z_22))) (sr33_Scale3 (-16) (sr33_Mul3 sr33_FD3
      sr33_B_22))) (sr33_Scale3 (-1) (sr33_Mul3 sr33_KX_20 sr33_QX_02))) (sr33_Scale3 (-1)
      (sr33_Mul3 sr33_KX_10 sr33_QX_12))) (sr33_Scale3 (-1) (sr33_Mul3 sr33_KY_02 sr33_QY_20)))
      (sr33_Scale3 (-1) (sr33_Mul3 sr33_KY_01 sr33_QY_21))) = true := rfl
  have hs_22 : 2 * (sr33_Ev3 r h₁ h₂ sr33_W_11 * sr33_Ev3 r h₁ h₂ sr33_Z_11) +
      2 * (sr33_Ev3 r h₁ h₂ sr33_W_10 * sr33_Ev3 r h₁ h₂ sr33_Z_12) +
      2 * (sr33_Ev3 r h₁ h₂ sr33_W_01 * sr33_Ev3 r h₁ h₂ sr33_Z_21) +
      2 * (sr33_Ev3 r h₁ h₂ sr33_W_00 * sr33_Ev3 r h₁ h₂ sr33_Z_22) +
      (-16) * (sr33_Ev3 r h₁ h₂ sr33_FD3 * sr33_Ev3 r h₁ h₂ sr33_B_22) +
      (-1) * (sr33_Ev3 r h₁ h₂ sr33_KX_20 * sr33_Ev3 r h₁ h₂ sr33_QX_02) +
      (-1) * (sr33_Ev3 r h₁ h₂ sr33_KX_10 * sr33_Ev3 r h₁ h₂ sr33_QX_12) +
      (-1) * (sr33_Ev3 r h₁ h₂ sr33_KY_02 * sr33_Ev3 r h₁ h₂ sr33_QY_20) +
      (-1) * (sr33_Ev3 r h₁ h₂ sr33_KY_01 * sr33_Ev3 r h₁ h₂ sr33_QY_21) = 0 := by
    have he := ev3_zero_u h₁ h₂ _ hc_22
    simp only [ev3_add_u, ev3_scale_u, ev3_mul_u, Int.cast_ofNat, Int.cast_neg, Int.cast_one] at he
    exact he
  have hc_23 : sr33_Zero3 (sr33_Add3 (sr33_Add3 (sr33_Add3 (sr33_Add3 (sr33_Scale3 (2) (sr33_Mul3
      sr33_W_11 sr33_Z_12)) (sr33_Scale3 (2) (sr33_Mul3 sr33_W_01 sr33_Z_22))) (sr33_Scale3 (-1)
      (sr33_Mul3 sr33_KX_20 sr33_QX_03))) (sr33_Scale3 (-1) (sr33_Mul3 sr33_KX_10 sr33_QX_13)))
      (sr33_Scale3 (-1) (sr33_Mul3 sr33_KY_02 sr33_QY_21))) = true := rfl
  have hs_23 : 2 * (sr33_Ev3 r h₁ h₂ sr33_W_11 * sr33_Ev3 r h₁ h₂ sr33_Z_12) +
      2 * (sr33_Ev3 r h₁ h₂ sr33_W_01 * sr33_Ev3 r h₁ h₂ sr33_Z_22) +
      (-1) * (sr33_Ev3 r h₁ h₂ sr33_KX_20 * sr33_Ev3 r h₁ h₂ sr33_QX_03) +
      (-1) * (sr33_Ev3 r h₁ h₂ sr33_KX_10 * sr33_Ev3 r h₁ h₂ sr33_QX_13) +
      (-1) * (sr33_Ev3 r h₁ h₂ sr33_KY_02 * sr33_Ev3 r h₁ h₂ sr33_QY_21) = 0 := by
    have he := ev3_zero_u h₁ h₂ _ hc_23
    simp only [ev3_add_u, ev3_scale_u, ev3_mul_u, Int.cast_ofNat, Int.cast_neg, Int.cast_one] at he
    exact he
  have hc_33 : sr33_Zero3 (sr33_Add3 (sr33_Add3 (sr33_Scale3 (2) (sr33_Mul3 sr33_W_11 sr33_Z_22))
      (sr33_Scale3 (-1) (sr33_Mul3 sr33_KX_20 sr33_QX_13))) (sr33_Scale3 (-1) (sr33_Mul3 sr33_KY_02
      sr33_QY_31))) = true := rfl
  have hs_33 : 2 * (sr33_Ev3 r h₁ h₂ sr33_W_11 * sr33_Ev3 r h₁ h₂ sr33_Z_22) +
      (-1) * (sr33_Ev3 r h₁ h₂ sr33_KX_20 * sr33_Ev3 r h₁ h₂ sr33_QX_13) +
      (-1) * (sr33_Ev3 r h₁ h₂ sr33_KY_02 * sr33_Ev3 r h₁ h₂ sr33_QY_31) = 0 := by
    have he := ev3_zero_u h₁ h₂ _ hc_33
    simp only [ev3_add_u, ev3_scale_u, ev3_mul_u, Int.cast_ofNat, Int.cast_neg, Int.cast_one] at he
    exact he
  have hs_10 : 2 * (sr33_Ev3 r h₁ h₂ sr33_W_10 * sr33_Ev3 r h₁ h₂ sr33_Z_00) +
      2 * (sr33_Ev3 r h₁ h₂ sr33_W_00 * sr33_Ev3 r h₁ h₂ sr33_Z_10) +
      (-16) * (sr33_Ev3 r h₁ h₂ sr33_FD3 * sr33_Ev3 r h₁ h₂ sr33_B_10) +
      (-1) * (sr33_Ev3 r h₁ h₂ sr33_KX_10 * sr33_Ev3 r h₁ h₂ sr33_QX_00) +
      (-1) * (sr33_Ev3 r h₁ h₂ sr33_KX_00 * sr33_Ev3 r h₁ h₂ sr33_QX_10) +
      (-1) * (sr33_Ev3 r h₁ h₂ sr33_KY_00 * sr33_Ev3 r h₁ h₂ sr33_QY_10) = 0 := by
    have he := ev3_zero_u h₂ h₁ _ hc_01
    simp only [ev3_add_u, ev3_scale_u, ev3_mul_u, Int.cast_ofNat, Int.cast_neg, Int.cast_one,
        hsw_B_01, hsw_FD3, hsw_KX_00, hsw_KY_00, hsw_KY_01, hsw_QX_01, hsw_QY_00, hsw_QY_01,
        hsw_W_00, hsw_W_01, hsw_Z_00, hsw_Z_01] at he
    linarith only [he]
  have hs_20 : 2 * (sr33_Ev3 r h₁ h₂ sr33_W_10 * sr33_Ev3 r h₁ h₂ sr33_Z_10) +
      2 * (sr33_Ev3 r h₁ h₂ sr33_W_00 * sr33_Ev3 r h₁ h₂ sr33_Z_20) +
      (-1) * (sr33_Ev3 r h₁ h₂ sr33_KX_20 * sr33_Ev3 r h₁ h₂ sr33_QX_00) +
      (-1) * (sr33_Ev3 r h₁ h₂ sr33_KX_10 * sr33_Ev3 r h₁ h₂ sr33_QX_10) +
      (-1) * (sr33_Ev3 r h₁ h₂ sr33_KY_00 * sr33_Ev3 r h₁ h₂ sr33_QY_20) = 0 := by
    have he := ev3_zero_u h₂ h₁ _ hc_02
    simp only [ev3_add_u, ev3_scale_u, ev3_mul_u, Int.cast_ofNat, Int.cast_neg, Int.cast_one,
        hsw_KX_00, hsw_KY_01, hsw_KY_02, hsw_QX_02, hsw_QY_00, hsw_QY_01, hsw_W_00, hsw_W_01,
        hsw_Z_01, hsw_Z_02] at he
    linarith only [he]
  have hs_21 : 2 * (sr33_Ev3 r h₁ h₂ sr33_W_11 * sr33_Ev3 r h₁ h₂ sr33_Z_10) +
      2 * (sr33_Ev3 r h₁ h₂ sr33_W_10 * sr33_Ev3 r h₁ h₂ sr33_Z_11) +
      2 * (sr33_Ev3 r h₁ h₂ sr33_W_01 * sr33_Ev3 r h₁ h₂ sr33_Z_20) +
      2 * (sr33_Ev3 r h₁ h₂ sr33_W_00 * sr33_Ev3 r h₁ h₂ sr33_Z_21) +
      (-1) * (sr33_Ev3 r h₁ h₂ sr33_KX_20 * sr33_Ev3 r h₁ h₂ sr33_QX_01) +
      (-1) * (sr33_Ev3 r h₁ h₂ sr33_KX_10 * sr33_Ev3 r h₁ h₂ sr33_QX_11) +
      (-1) * (sr33_Ev3 r h₁ h₂ sr33_KY_01 * sr33_Ev3 r h₁ h₂ sr33_QY_20) +
      (-1) * (sr33_Ev3 r h₁ h₂ sr33_KY_00 * sr33_Ev3 r h₁ h₂ sr33_QY_21) = 0 := by
    have he := ev3_zero_u h₂ h₁ _ hc_12
    simp only [ev3_add_u, ev3_scale_u, ev3_mul_u, Int.cast_ofNat, Int.cast_neg, Int.cast_one,
        hsw_KX_00, hsw_KX_10, hsw_KY_01, hsw_KY_02, hsw_QX_02, hsw_QX_12, hsw_QY_10, hsw_QY_11,
        hsw_W_00, hsw_W_01, hsw_W_10, hsw_W_11, hsw_Z_01, hsw_Z_02, hsw_Z_11, hsw_Z_12] at he
    linarith only [he]
  have hs_30 : 2 * (sr33_Ev3 r h₁ h₂ sr33_W_10 * sr33_Ev3 r h₁ h₂ sr33_Z_20) +
      (-1) * (sr33_Ev3 r h₁ h₂ sr33_KX_20 * sr33_Ev3 r h₁ h₂ sr33_QX_10) +
      (-1) * (sr33_Ev3 r h₁ h₂ sr33_KY_00 * sr33_Ev3 r h₁ h₂ sr33_QY_30) = 0 := by
    have he := ev3_zero_u h₂ h₁ _ hc_03
    simp only [ev3_add_u, ev3_scale_u, ev3_mul_u, Int.cast_ofNat, Int.cast_neg, Int.cast_one,
        hsw_KX_00, hsw_KY_02, hsw_QX_03, hsw_QY_01, hsw_W_01, hsw_Z_02] at he
    linarith only [he]
  have hs_31 : 2 * (sr33_Ev3 r h₁ h₂ sr33_W_11 * sr33_Ev3 r h₁ h₂ sr33_Z_20) +
      2 * (sr33_Ev3 r h₁ h₂ sr33_W_10 * sr33_Ev3 r h₁ h₂ sr33_Z_21) +
      (-1) * (sr33_Ev3 r h₁ h₂ sr33_KX_20 * sr33_Ev3 r h₁ h₂ sr33_QX_11) +
      (-1) * (sr33_Ev3 r h₁ h₂ sr33_KY_01 * sr33_Ev3 r h₁ h₂ sr33_QY_30) +
      (-1) * (sr33_Ev3 r h₁ h₂ sr33_KY_00 * sr33_Ev3 r h₁ h₂ sr33_QY_31) = 0 := by
    have he := ev3_zero_u h₂ h₁ _ hc_13
    simp only [ev3_add_u, ev3_scale_u, ev3_mul_u, Int.cast_ofNat, Int.cast_neg, Int.cast_one,
        hsw_KX_00, hsw_KX_10, hsw_KY_02, hsw_QX_03, hsw_QX_13, hsw_QY_11, hsw_W_01, hsw_W_11,
        hsw_Z_02, hsw_Z_12] at he
    linarith only [he]
  have hs_32 : 2 * (sr33_Ev3 r h₁ h₂ sr33_W_11 * sr33_Ev3 r h₁ h₂ sr33_Z_21) +
      2 * (sr33_Ev3 r h₁ h₂ sr33_W_10 * sr33_Ev3 r h₁ h₂ sr33_Z_22) +
      (-1) * (sr33_Ev3 r h₁ h₂ sr33_KX_20 * sr33_Ev3 r h₁ h₂ sr33_QX_12) +
      (-1) * (sr33_Ev3 r h₁ h₂ sr33_KY_02 * sr33_Ev3 r h₁ h₂ sr33_QY_30) +
      (-1) * (sr33_Ev3 r h₁ h₂ sr33_KY_01 * sr33_Ev3 r h₁ h₂ sr33_QY_31) = 0 := by
    have he := ev3_zero_u h₂ h₁ _ hc_23
    simp only [ev3_add_u, ev3_scale_u, ev3_mul_u, Int.cast_ofNat, Int.cast_neg, Int.cast_one,
        hsw_KX_10, hsw_KX_20, hsw_KY_02, hsw_QX_03, hsw_QX_13, hsw_QY_21, hsw_W_01, hsw_W_11,
        hsw_Z_12, hsw_Z_22] at he
    linarith only [he]
  have hZ4_s : sr33_Ev5 r h₁ h₂ x₄ y₄ sr33_pZ4 = sr33_Ev3 r h₁ h₂ sr33_Z_00 +
      sr33_Ev3 r h₁ h₂ sr33_Z_01 * y₄ + sr33_Ev3 r h₁ h₂ sr33_Z_02 * y₄ ^ 2 +
      sr33_Ev3 r h₁ h₂ sr33_Z_10 * x₄ + sr33_Ev3 r h₁ h₂ sr33_Z_11 * x₄ * y₄ +
      sr33_Ev3 r h₁ h₂ sr33_Z_12 * x₄ * y₄ ^ 2 + sr33_Ev3 r h₁ h₂ sr33_Z_20 * x₄ ^ 2 +
      sr33_Ev3 r h₁ h₂ sr33_Z_21 * x₄ ^ 2 * y₄ + sr33_Ev3 r h₁ h₂ sr33_Z_22 * x₄ ^ 2 * y₄ ^ 2 := by
    dsimp only [sr33_pZ4, sr33_Ev5, sr33_Ev4, sr33_lEv]; ring
  have hW3_s : sr33_Ev5 r h₁ h₂ x₄ y₄ sr33_pW3 = sr33_Ev3 r h₁ h₂ sr33_W_00 +
      sr33_Ev3 r h₁ h₂ sr33_W_01 * y₄ + sr33_Ev3 r h₁ h₂ sr33_W_10 * x₄ +
      sr33_Ev3 r h₁ h₂ sr33_W_11 * x₄ * y₄ := by
    dsimp only [sr33_pW3, sr33_Ev5, sr33_Ev4, sr33_lEv]; ring
  have hB33_s : sr33_Ev5 r h₁ h₂ x₄ y₄ sr33_pB33 = sr33_Ev3 r h₁ h₂ sr33_B_00 +
      sr33_Ev3 r h₁ h₂ sr33_B_01 * y₄ + sr33_Ev3 r h₁ h₂ sr33_B_10 * x₄ +
      sr33_Ev3 r h₁ h₂ sr33_B_11 * x₄ * y₄ + sr33_Ev3 r h₁ h₂ sr33_B_22 * x₄ ^ 2 * y₄ ^ 2 := by
    dsimp only [sr33_pB33, sr33_Ev5, sr33_Ev4, sr33_lEv]; simp only [hEv3_nil]; ring
  have hKx_s : sr33_Ev5 r h₁ h₂ x₄ y₄ sr33_pKx = sr33_Ev3 r h₁ h₂ sr33_KX_00 +
      sr33_Ev3 r h₁ h₂ sr33_KX_10 * x₄ + sr33_Ev3 r h₁ h₂ sr33_KX_20 * x₄ ^ 2 := by
    dsimp only [sr33_pKx, sr33_Ev5, sr33_Ev4, sr33_lEv]; ring
  have hKy_s : sr33_Ev5 r h₁ h₂ x₄ y₄ sr33_pKy = sr33_Ev3 r h₁ h₂ sr33_KY_00 +
      sr33_Ev3 r h₁ h₂ sr33_KY_01 * y₄ + sr33_Ev3 r h₁ h₂ sr33_KY_02 * y₄ ^ 2 := by
    dsimp only [sr33_pKy, sr33_Ev5, sr33_Ev4, sr33_lEv]; ring
  have hFr_s : sr33_Ev5 r h₁ h₂ x₄ y₄ sr33_pFr1 = sr33_Ev3 r h₁ h₂ sr33_Fr3 := by
    dsimp only [sr33_pFr1, sr33_Ev5, sr33_Ev4, sr33_lEv]; ring
  have hLam_s : sr33_Ev5 r h₁ h₂ x₄ y₄ sr33_pLam = sr33_Ev3 r h₁ h₂ sr33_Lam3 := by
    dsimp only [sr33_pLam, sr33_Ev5, sr33_Ev4, sr33_lEv]; ring
  have hMain_ev :
      2 * sr33_Ev5 r h₁ h₂ x₄ y₄ sr33_pZ4 * sr33_Ev5 r h₁ h₂ x₄ y₄ sr33_pW3 -
      16 * (sr33_Ev5 r h₁ h₂ x₄ y₄ sr33_pFr1 * sr33_Ev5 r h₁ h₂ x₄ y₄ sr33_pLam) *
        sr33_Ev5 r h₁ h₂ x₄ y₄ sr33_pB33 -
      (sr33_Ev3 r h₁ h₂ sr33_QX_00 + sr33_Ev3 r h₁ h₂ sr33_QX_01 * y₄ +
        sr33_Ev3 r h₁ h₂ sr33_QX_02 * y₄ ^ 2 + sr33_Ev3 r h₁ h₂ sr33_QX_03 * y₄ ^ 3 +
        sr33_Ev3 r h₁ h₂ sr33_QX_10 * x₄ + sr33_Ev3 r h₁ h₂ sr33_QX_11 * x₄ * y₄ +
        sr33_Ev3 r h₁ h₂ sr33_QX_12 * x₄ * y₄ ^ 2 + sr33_Ev3 r h₁ h₂ sr33_QX_13 * x₄ * y₄ ^ 3) *
        sr33_Ev5 r h₁ h₂ x₄ y₄ sr33_pKx -
      (sr33_Ev3 r h₁ h₂ sr33_QY_00 + sr33_Ev3 r h₁ h₂ sr33_QY_01 * y₄ +
        sr33_Ev3 r h₁ h₂ sr33_QY_10 * x₄ + sr33_Ev3 r h₁ h₂ sr33_QY_11 * x₄ * y₄ +
        sr33_Ev3 r h₁ h₂ sr33_QY_20 * x₄ ^ 2 + sr33_Ev3 r h₁ h₂ sr33_QY_21 * x₄ ^ 2 * y₄ +
        sr33_Ev3 r h₁ h₂ sr33_QY_30 * x₄ ^ 3 + sr33_Ev3 r h₁ h₂ sr33_QY_31 * x₄ ^ 3 * y₄) *
        sr33_Ev5 r h₁ h₂ x₄ y₄ sr33_pKy = 0 := by
    rw [hZ4_s, hW3_s, hB33_s, hKx_s, hKy_s, hFr_s, hLam_s, ← hFD3]
    linear_combination hs_00 + y₄ * hs_01 + y₄ ^ 2 * hs_02 + y₄ ^ 3 * hs_03 + x₄ * hs_10 +
      x₄ * y₄ * hs_11 + x₄ * y₄ ^ 2 * hs_12 + x₄ * y₄ ^ 3 * hs_13 + x₄ ^ 2 * hs_20 +
      x₄ ^ 2 * y₄ * hs_21 + x₄ ^ 2 * y₄ ^ 2 * hs_22 + x₄ ^ 2 * y₄ ^ 3 * hs_23 + x₄ ^ 3 * hs_30 +
      x₄ ^ 3 * y₄ * hs_31 + x₄ ^ 3 * y₄ ^ 2 * hs_32 + x₄ ^ 3 * y₄ ^ 3 * hs_33
  rw [hKx_ev, hKy_ev, mul_zero, mul_zero, sub_zero, sub_zero] at hMain_ev
  rw [hZ4, hW3, hLam, hB33, hFr, ← hFr1]
  linear_combination 6250 * hMain_ev

end SingmastersConjecture
