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
public import SingmastersConjecture.FourFive.Jacobian.Kummer.CoprimeDeg2.Common
public import SingmastersConjecture.FourFive.Jacobian.Kummer.KronPoly

@[expose] public section

namespace SingmastersConjecture

open KronPoly

private def col4_twentyM4red : PQ3 :=
  [(0,[(0,[10240000,1638416,1024032,4096001,512033]),(16,[1638400,6144016,3379232,256048,5120001,
  2048017,1024258,409874,512259]),(32,[1024000,3379216,1536032,102448,512001,409858,256274]),(48,
  [256016,102432]),(1,[4096000,5120016,512032,819201,2048273,2560258,512274]),(17,[2048016,
  2048257,51217,512289,1536258,204803]),(33,[512000,512273,51233]),(2,[1024272,409888,2560257,
  1536273,204818,512003]),(18,[409872,256288,512257,204802]),(3,[512272,204817,512002])]),(16,[(0,
  [2048016,512258]),(1,[819216,205058]),(17,[1024272,256002]),(33,[204816,51458])]),(1,[(16,
  [2048000,819201,1024273,204833]),(2,[512256,205057,256017,51489])]),(17,[(0,[51232]),(16,
  [716816,153858]),(32,[51200]),(1,[51473]),(17,[51457]),(2,[153872,51202])])]
private def col4_fiveN4_1 : PQ3 :=
  [(0,[(0,[51472,10513,13089,13105,5155]),(16,[51456,10497,12817,7969,5139]),(32,[25601,10257]),
  (48,[5121]),(1,[10512,25632,5168,5410]),(17,[10496,12816,10272,5394]),(33,[13056,7952]),(49,
  [13056]),(18,[5393]),(34,[5377]),(19,[5136]),(35,[5120])]),(16,[(0,[10528,2578]),(16,[10512,
  2562])]),(1,[(16,[10512]),(32,[10496]),(2,[2576]),(18,[2560])])]
private def col4_fiveN4_2 : PQ3 :=
  [(0,[(0,[25632,5168,25874,15650,5140]),(16,[51472,10514,5124]),(32,[25600,15632,10242]),(48,
  [10240]),(1,[51456,10497,38417,7713,5395]),(17,[25601,15377,5379]),(33,[5121]),(2,[10496]),(18,
  [13056,5136,5378]),(34,[23296]),(20,[5120])]),(16,[(1,[10512,2562])]),(1,[(17,[10496]),(3,
  [2560])])]
private def col4_fiveN4_3 : PQ3 :=
  [(0,[(0,[25632,10288,51457,10498,13074,23330,5140]),(16,[51472,15648,5138]),(32,[25600]),(48,
  [5120]),(1,[10497,25617,5153]),(17,[38401,15377]),(33,[7681]),(2,[10272,5394]),(18,[25856,
  10512]),(34,[15616]),(3,[5393]),(19,[5377]),(4,[5136]),(20,[5120])]),(16,[(0,[10513,2563])]),(1,
  [(16,[10497]),(2,[2561])])]
private def col4_fiveN4_4 : PQ3 :=
  [(0,[(0,[102656,20737,76817,20513,25859,25875,5125]),(16,[51457,20753,5123]),(32,[5377]),(1,
  [20736,51472,5408,25602,5138]),(17,[76800,20752,15362]),(33,[20480]),(2,[25601,15377,5379]),(18,
  [5121]),(3,[25856,5136,5378]),(19,[25856]),(5,[5120])]),(16,[(0,[20752,5122])]),(1,[(16,
  [20736]),(2,[5120])])]
private def col4_qx14 : PQ3 :=
  [(0,[(0,[5120288,1024321]),(16,[10240016,8192017,5120033,3072049,5120002,2048291]),(32,[5120256,
  8192257,1024289,5120003,3072019,1024261]),(48,[5120257,1024273,1024003]),(1,[2048288,2560304,
  512320,5120017,2048050]),(17,[4096272,5120288,1024304,15360257,2048258,7680274,2560290,
  2048020]),(33,[6144000,7680016,1536032,5120258,4096274,1024004]),(2,[5120272,2560033,512305,
  2560258,1024291]),(18,[10240000,4096001,5120017,3072033,2048275]),(34,[2560001,512017,512259]),
  (3,[5120001,1024034]),(19,[2048256,2560272,512288,1024018]),(4,[2560256,512289])]),(16,[(0,
  [1024304]),(16,[3072032,1024274]),(32,[3072272,1024002]),(48,[1024000]),(1,[1536033]),(17,
  [1024273,512003]),(33,[512257]),(2,[1536288,512274]),(18,[2048016,1024258]),(34,[512256]),(3,
  [1024017]),(19,[512001]),(4,[512272])])]
private def col4_qx24 : PQ3 :=
  [(0,[(0,[2048304,2560320,512336,5120289]),(16,[2048288,2560304,512320,10240273,6144018,2560290,
  1536306,5120003]),(32,[10240016,12800032,2560048,15360001,2048002,2560018,1536290,1024276]),(48,
  [6144256,7680272,1536288,10240002,5120018,2048260]),(1,[1024033,3840049,768065,5120018]),(17,
  [20480016,6144273,4096049,5120258,1024259,1280019,768035]),(33,[20480256,11264257,16640273,
  7424289,2560003,6656019,512261]),(49,[7680257,1536273,1536003]),(2,[1024288,1280304,256320,
  1024274,1280290,256050,2560259]),(18,[15360257,5120274,4096290,1024020]),(34,[9216000,11520016,
  2304032,5120258,5632274,1024004]),(3,[5120272,2048017,2560033,512305,2560002,512291]),(19,
  [15360000,3072001,6400017,4352033,2048275]),(35,[2560001,512017,512259]),(4,[1024272,1280288,
  256304,2560001,1024034]),(20,[2048256,2560272,512288,1024018]),(5,[2560256,512289])]),(16,[(0,
  [512305]),(16,[512033,512275]),(32,[512017,512259]),(48,[512257]),(1,[512304,768034]),(17,
  [2560032,256004]),(33,[3584272,2304002]),(49,[1536000]),(2,[256033,256275]),(18,[2048273]),(34,
  [1280257]),(3,[1024288]),(19,[2560016,768258]),(35,[512256]),(4,[768017]),(20,[512001]),(5,
  [512272])])]
private def col4_qx34 : PQ3 :=
  [(0,[(0,[5120304,2048305,2560065,512337]),(16,[20480032,10240305,2048065,15360274,2048275,
  2560035,512307]),(32,[25600272,2048273,2560033,4608305,10240002,4096003,5120275,1024035]),(48,
  [10240000,4096001,5120017,3072033,2048275]),(1,[1024304,1280320,256336,5120033,3072034,3840306,
  768066]),(17,[7168032,8960048,1792064,5120017,3072018,3840034,1792306,10240003,1024004,1280276,
  256036]),(33,[3072272,3840288,768304,6144258,10240018,3584034,512276]),(49,[3072256,3840272,
  768288,1536018]),(2,[7680288,1024289,6400049,256321,2560018,1024275,1280035,256307]),(18,
  [15360016,6144273,12800289,512049,23040258,3072259,3840019,256035]),(34,[12800256,1024001,
  6400273,3840289,1024019]),(3,[2048288,2560304,512320,1024018,3840290,256050,2560259]),(19,
  [5120016,6400032,1280048,10240001,3072002,3840274,1280290]),(35,[1024000,1280016,256032,
  512274]),(4,[2560272,1024017,3840033,256049,5120002]),(20,[2560000,1024257,1280017,768033]),(5,
  [1024272,1280288,256304,2560257])]),(16,[(0,[2048320,512050]),(16,[6144048,4096290,512020]),(32,
  [6144288,4608018,1024260]),(48,[2048016,1024258]),(1,[2816049,768291]),(17,[768289,1792019,
  256261]),(33,[2816273,1536003]),(49,[768001]),(2,[3072304,256034,256020]),(18,[4096032,4608274,
  768004]),(34,[1024272,256258]),(3,[1536033,768275]),(19,[2304017,768259]),(35,[256257]),(4,
  [1024288,768018]),(20,[256002]),(5,[256273])])]
private def col4_qx4 : PQ3 :=
  [(0,[(0,[204800304,296960320,102400336,10240352,512000289,102400305,81920050,102400035]),(16,
  [2048000000,327680016,204800032,378880304,307200320,51200336,819200001,204800289,204800018,
  92160290,51200050,20480322,204800019]),(32,[327680000,1843200016,2242560032,819200048,92160064,
  1536000001,716800017,204800258,460800274,512000290,51200306,102400259,40960004,51200020,
  10240292]),(48,[204800256,133120272,102400032,30720048,204800001,471040002,358400018,10240034,
  102400260,20480276]),(64,[81920256,102400272,20480288,102400002,61440018,20480260]),(1,
  [102400033,424960049,128000065,10240081,512000018,102400034,81920291,102400276]),(17,[819200000,
  2048000016,204800032,163840001,409600273,491520033,588800049,56320065,512000258,102400274,
  102400259,5120019,76800291,10240051,102400260]),(33,[1024000256,819200016,921600257,793600273,
  435200289,133120049,614400258,235520003,384000019,15360035,51200261]),(49,[409600256,440320257,
  435200273,158720289,102400003,133120019,10240261]),(65,[153600257,30720273,30720003]),(2,
  [512000256,81920272,204800288,128000304,5120080,204800257,256000273,128000290,51200306,5120066,
  128000259,25600275,20480020,25600005]),(18,[81920256,614400272,1029120288,588800304,92160320,
  1536000257,819200273,102400002,158720274,128000290,20480050,256000003,51200020,5120036]),(34,
  [409600000,552960016,153600032,10240048,256000257,302080258,563200274,128000290,76800004,
  35840020]),(50,[266240000,332800016,66560032,179200258,168960274,35840004]),(3,[204800256,
  512000272,51200288,40960257,153600017,158720033,76800305,10240321,256000002,51200018,5120307]),
  (19,[768000000,409600272,256000001,524800017,448000033,35840305,358400002,128000275,25600291]),
  (35,[614400000,261120001,396800017,197120033,51200259,112640275,5120005]),(51,[128000001,
  25600017,25600259]),(4,[61440032,76800048,15360064,256000001,153600017,40960274,51200034,
  51200259]),(20,[102400256,230400272,153600288,25600304,51200001,20480258,128000018,76800034,
  10240276]),(36,[143360256,179200272,35840288,51200002,81920018,10240260]),(5,[128000256,
  51200016,20480273,76800289,51200258,5120035]),(21,[230400256,20480257,76800273,61440289,
  20480019]),(37,[25600257,5120273,5120003]),(6,[20480016,25600032,5120048,10240290]),(22,
  [20480000,25600016,5120032,10240274]),(7,[25600000,5120033])]),(16,[(0,[51200305,10240065]),(16,
  [409600016,51200033,51200305,102400258,51200275,20480035]),(32,[51200017,71680033,51200259,
  51200275,10240005]),(48,[51200257,30720273,10240003]),(1,[51200304,76800034,10240306]),(17,
  [163840016,153600032,30720304,40960258,35840034,25600004,10240276]),(33,[358400272,92160032,
  179200002,30720274,5120004]),(49,[51200000,51200272,35840002]),(65,[30720000]),(2,[102400272,
  25600033,25600049,25600002,25600275,5120291]),(18,[102400273,30720289,20480019,5120261]),(34,
  [25600257,15360017,20480259]),(50,[30720257]),(3,[40960272,76800288,10240048,10240002,20480290,
  5120020]),(19,[153600016,76800288,64000258,20480018]),(35,[25600256,81920016,28160258]),(51,
  [25600256]),(4,[51200017,5120033]),(20,[25600001,15360017,5120003]),(36,[25600001]),(5,
  [25600272,15360032,5120274]),(21,[35840272,5120002]),(37,[5120000]),(6,[5120273]),(22,
  [5120257]),(7,[5120016])]),(1,[(16,[102400289,20480305,20480035]),(32,[409600000,163840001,
  81920033,102400259,61440275,20480005]),(48,[102400257,20480273,20480003]),(17,[102400018,
  20480034,20480276]),(33,[102400002,20480018,20480260]),(2,[25600033,5120049,5120291]),(18,
  [204800256,81920257,51200273,51200289,25600003,35840019,5120261]),(34,[25600001,5120017,
  5120259]),(3,[25600274,5120290,5120020]),(19,[25600258,5120274,5120004]),(4,[25600000,10240001,
  12800017,7680033,5120275])]),(17,[(16,[20480032]),(32,[122880016,20480258]),(48,[20480000]),(17,
  [20480273]),(33,[20480257]),(2,[5120288]),(18,[51200272,15360002]),(34,[5120256]),(3,[5120017]),
  (19,[5120001]),(4,[5120016,2560258])])]

private def col4TwoW0 (a b c : PExpr) : PExpr :=
  -(5 * (a ^ 2 * c)) + 5 * (a * b ^ 2) - 25 * (a * b) + 20 * a + 20 * (b * c)

private def col4MidProg : PCheck :=
  let v (k : ℕ) := PExpr.var k
  let s1 := v 0; let t1 := v 1; let s2 := v 2; let t2 := v 3; let x4 := v 4; let y4 := v 5
  let al1 := s1 - t1; let al0 := t2 - s2
  let E1 := s1 + t1; let E2 := s2 + t2 + s1 * t1
  let bd := cd2BDataE x4 s1 s2; let dd := cd2BDataE y4 t1 t2
  let c3b1 := al0; let c3b0 := -al1
  let cu0b1 := al1 * s2; let cu0b0 := al1 * s1 + al0
  let c2b1 := cu0b1 - t1 * c3b1; let c2b0 := cu0b0 - t1 * c3b0
  let c1b1 := t2 * c3b1 - t1 * cu0b1; let c1b0 := t2 * c3b0 - t1 * cu0b0
  let c3d1 := -al0; let c3d0 := al1
  let cu0d1 := -(al1 * t2); let cu0d0 := -(al1 * t1 + al0)
  let c2d1 := cu0d1 - s1 * c3d1; let c2d0 := cu0d0 - s1 * c3d0
  let c1d1 := s2 * c3d1 - s1 * cu0d1; let c1d0 := s2 * c3d0 - s1 * cu0d0
  let lR := cd2Lit 0 cd2_pR; let lm1 := cd2Lit 0 cd2_twoM1
  let ln11 := cd2Lit 0 cd2_N1_1; let ln12 := cd2Lit 0 cd2_N1_2; let ln14 := cd2Lit 0 cd2_N1_4
  let twoWe := col4TwoW0 s1 s2 x4 + col4TwoW0 t1 t2 y4 + 100
  let wo1 := -(s2 + t2); let wo2 := -s1; let wo3 := -t1; let wo4 : PExpr := -2
  let k33 := -(E1 * E2 + 5 * E1); let k22 := -E1
  let kR := 5 * E2 + 25; let k23 := -(4 * E2 + 10)
  let twoRe := k33 * lm1 +
    k22 * (cd2TwoElimE bd c2b1 c2b0 c2b1 c2b0 + cd2TwoElimE dd c2d1 c2d0 c2d1 c2d0) +
    2 * (kR * lR ^ 2) +
    k23 * (cd2TwoElimE bd c2b1 c2b0 c3b1 c3b0 + cd2TwoElimE dd c2d1 c2d0 c3d1 c3d0) +
    2 * (cd2TwoElimE bd c1b1 c1b0 c2b1 c2b0 + cd2TwoElimE dd c1d1 c1d0 c2d1 c2d0)
  let ro (n1 a2 a3 a1 b2 b3 b1 : PExpr) : PExpr :=
    k33 * n1 + 2 * (k22 * (a2 * b2)) + k23 * (a2 * b3 + a3 * b2) + 2 * (a1 * b2 + a2 * b1)
  .eqC (E1 * (cd2TwoElimE bd c2b1 c2b0 c3b1 c3b0 + cd2TwoElimE dd c2d1 c2d0 c3d1 c3d0) +
        E2 * lm1 - (cd2TwoElimE bd c1b1 c1b0 c3b1 c3b0 + cd2TwoElimE dd c1d1 c1d0 c3d1 c3d0) +
        (cd2TwoElimE bd c2b1 c2b0 c2b1 c2b0 + cd2TwoElimE dd c2d1 c2d0 c2d1 c2d0))
       (lR * twoWe) <|
  .eqC (E1 * (c2b1 * c3d1 + c3b1 * c2d1) + E2 * ln11 - (c1b1 * c3d1 + c3b1 * c1d1) +
        2 * (c2b1 * c2d1)) (lR * wo1) <|
  .eqC (E1 * (c2b1 * c3d0 + c3b1 * c2d0) + E2 * ln12 - (c1b1 * c3d0 + c3b1 * c1d0) +
        2 * (c2b1 * c2d0)) (lR * wo2) <|
  .eqC (E1 * (c2b0 * c3d1 + c3b0 * c2d1) + E2 * ln12 - (c1b0 * c3d1 + c3b0 * c1d1) +
        2 * (c2b0 * c2d1)) (lR * wo3) <|
  .eqC (E1 * (c2b0 * c3d0 + c3b0 * c2d0) + E2 * ln14 - (c1b0 * c3d0 + c3b0 * c1d0) +
        2 * (c2b0 * c2d0)) (lR * wo4) <|
  .eqC (twoWe ^ 2 + cd2FelE bd dd (wo1, wo2, wo3, wo4) (wo1, wo2, wo3, wo4) + 10 * twoRe -
        25 * ((s1 ^ 2 - 4 * s2) * cd2Lit 0 cd2_pKx) -
        25 * ((t1 ^ 2 - 4 * t2) * cd2LitSw 0 cd2_pKx))
       (cd2Lit 0 col4_twentyM4red) <|
  .eqC (twoWe * wo1 + 5 * ro ln11 c2b1 c3b1 c1b1 c2d1 c3d1 c1d1) (cd2Lit 0 col4_fiveN4_1) <|
  .eqC (twoWe * wo2 + 5 * ro ln12 c2b1 c3b1 c1b1 c2d0 c3d0 c1d0) (cd2Lit 0 col4_fiveN4_2) <|
  .eqC (twoWe * wo3 + 5 * ro ln12 c2b0 c3b0 c1b0 c2d1 c3d1 c1d1) (cd2Lit 0 col4_fiveN4_3) <|
  .eqC (twoWe * wo4 + 5 * ro ln14 c2b0 c3b0 c1b0 c2d0 c3d0 c1d0) (cd2Lit 0 col4_fiveN4_4) .nil

private def col4Top3Prog : PCheck :=
  let v (k : ℕ) := PExpr.var k
  let s1 := v 0; let t1 := v 1; let s2 := v 2; let t2 := v 3; let x4 := v 4; let y4 := v 5
  let bd := cd2BDataE x4 s1 s2; let dd := cd2BDataE y4 t1 t2
  let X : Fin 4 → PExpr := ![1, s1, s2, x4]; let Y : Fin 4 → PExpr := ![1, t1, t2, y4]
  let kx := cd2Lit 0 cd2_pKx; let ky := cd2LitSw 0 cd2_pKx
  let r2 := cd2Lit 0 cd2_pR ^ 2; let m4 := cd2Lit 0 col4_twentyM4red
  let n1 := (2 * cd2Lit 0 cd2_N1_1, 2 * cd2Lit 0 cd2_N1_2,
             2 * cd2Lit 0 cd2_N1_2, 2 * cd2Lit 0 cd2_N1_4)
  let n2 := (2 * cd2Lit 0 cd2_N2_1, 2 * cd2Lit 0 cd2_N2_2,
             2 * cd2Lit 0 cd2_N2_2, 2 * cd2Lit 0 cd2_N2_4)
  let n3 := (2 * cd2Lit 0 cd2_N3_1, 2 * cd2Lit 0 cd2_N3_2,
             2 * cd2Lit 0 cd2_N3_3, 2 * cd2Lit 0 cd2_N3_4)
  let f4 := (cd2Lit 0 col4_fiveN4_1, cd2Lit 0 col4_fiveN4_2,
             cd2Lit 0 col4_fiveN4_3, cd2Lit 0 col4_fiveN4_4)
  .eqC (cd2Lit 0 cd2_twoM1 * m4)
       (cd2FelE bd dd n1 f4 + 1000 * (r2 * biquadE 0 3 X Y) +
        cd2Lit 0 col4_qx14 * kx + cd2LitSw 0 col4_qx14 * ky) <|
  .eqC (cd2Lit 0 cd2_twoM2 * m4)
       (cd2FelE bd dd n2 f4 + 1000 * (r2 * biquadE 1 3 X Y) +
        cd2Lit 0 col4_qx24 * kx + cd2LitSw 0 col4_qx24 * ky) <|
  .eqC (cd2Lit 0 cd2_twoM3 * m4)
       (cd2FelE bd dd n3 f4 + 1000 * (r2 * biquadE 2 3 X Y) +
        cd2Lit 0 col4_qx34 * kx + cd2LitSw 0 col4_qx34 * ky) .nil

private def col4_44Prog : PCheck :=
  let v (k : ℕ) := PExpr.var k
  let s1 := v 0; let t1 := v 1; let s2 := v 2; let t2 := v 3; let x4 := v 4; let y4 := v 5
  let bd := cd2BDataE x4 s1 s2; let dd := cd2BDataE y4 t1 t2
  let X : Fin 4 → PExpr := ![1, s1, s2, x4]; let Y : Fin 4 → PExpr := ![1, t1, t2, y4]
  let kx := cd2Lit 0 cd2_pKx; let ky := cd2LitSw 0 cd2_pKx
  let r2 := cd2Lit 0 cd2_pR ^ 2; let m4 := cd2Lit 0 col4_twentyM4red
  let f4 := (cd2Lit 0 col4_fiveN4_1, cd2Lit 0 col4_fiveN4_2,
             cd2Lit 0 col4_fiveN4_3, cd2Lit 0 col4_fiveN4_4)
  .eqC (m4 * m4)
       (4 * cd2FelE bd dd f4 f4 + 10000 * (r2 * biquadE 3 3 X Y) +
        cd2Lit 0 col4_qx4 * kx + cd2LitSw 0 col4_qx4 * ky) .nil

private theorem col4Mid_chk : checkPCheck 25 [8, 8, 5, 5, 2, 2] col4MidProg = true := by
  decide +kernel

private theorem col4Top3_chk : checkPCheck 36 [11, 11, 7, 7, 2, 2] col4Top3Prog = true := by
  decide +kernel

private theorem col4_44_chk : checkPCheck 44 [13, 13, 8, 8, 3, 3] col4_44Prog = true := by
  decide +kernel

set_option maxHeartbeats 2000000 in
-- Kronecker polynomial soundness instantiation for column-4 biquadratic identities
theorem j45_coprime_deg2_biquad_col4 (s₁ s₂ b₁ b₀ t₁ t₂ d₁ d₀ : ℚ)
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
    ∀ i : Fin 4,
      U4p i * U4m 3 + U4p 3 * U4m i = 50 * R ^ 2 * rkummerBiquad45 i 3 X Y := by
  dsimp only
  set x₄ : ℚ := (1 / 5 : ℚ) * b₁ ^ 2 - s₁ * (s₁ ^ 2 - s₂ - 5)
  set y₄ : ℚ := (1 / 5 : ℚ) * d₁ ^ 2 - t₁ * (t₁ ^ 2 - t₂ - 5)
  set R : ℚ := (s₁ - t₁) ^ 2 * s₂ + (s₁ - t₁) * (t₂ - s₂) * s₁ + (t₂ - s₂) ^ 2
  obtain ⟨hRl, hKx0, hKy0, ⟨hp0, hm0⟩, ⟨hp1, hm1⟩, ⟨hp2, hm2⟩⟩ :=
    cd2_base_identities s₁ s₂ b₁ b₀ t₁ t₂ d₁ d₀ hb1 hb0 hd1 hd0
  dsimp only at hRl hKx0 hKy0 hp0 hm0 hp1 hm1 hp2 hm2
  change evalPQ3R x₄ y₄ s₁ s₂ t₁ t₂ cd2_pR = R at hRl
  change evalPQ3R x₄ y₄ s₁ s₂ t₁ t₂ cd2_pKx = 0 at hKx0
  change evalPQ3R y₄ x₄ t₁ t₂ s₁ s₂ cd2_pKx = 0 at hKy0
  obtain ⟨hbd, _⟩ := cd2_bdata_eq s₁ s₂ b₁ b₀ hb1 hb0
  obtain ⟨hdd, _⟩ := cd2_bdata_eq t₁ t₂ d₁ d₀ hd1 hd0
  have hof : List.ofFn ![s₁, t₁, s₂, t₂, x₄, y₄] = [s₁, t₁, s₂, t₂, x₄, y₄] := rfl
  have hMid := checkPCheck_sound (R := ℚ) 25 [8, 8, 5, 5, 2, 2] rfl (by omega)
    col4MidProg col4Mid_chk ![s₁, t₁, s₂, t₂, x₄, y₄]
  have hTop := checkPCheck_sound (R := ℚ) 36 [11, 11, 7, 7, 2, 2] rfl (by omega)
    col4Top3Prog col4Top3_chk ![s₁, t₁, s₂, t₂, x₄, y₄]
  have h44 := checkPCheck_sound (R := ℚ) 44 [13, 13, 8, 8, 3, 3] rfl (by omega)
    col4_44Prog col4_44_chk ![s₁, t₁, s₂, t₂, x₄, y₄]
  rw [hof] at hMid hTop h44
  dsimp only [col4MidProg, col4Top3Prog, col4_44Prog, evalPCheckR] at hMid hTop h44
  rcases hMid with ⟨hWe, hWo1, hWo2, hWo3, hWo4, hM4, hFn1, hFn2, hFn3, hFn4, _⟩
  rcases hTop with ⟨hcol14, hcol24, hcol34, _⟩
  rcases h44 with ⟨hcol44, _⟩
  have hXeq : (fun i : Fin 4 =>
      evalR [s₁, t₁, s₂, t₂, x₄, y₄] ((![1, .var 0, .var 2, .var 4] : Fin 4 → PExpr) i)) =
      ![1, s₁, s₂, x₄] := by funext i; fin_cases i <;> simp
  have hYeq : (fun i : Fin 4 =>
      evalR [s₁, t₁, s₂, t₂, x₄, y₄] ((![1, .var 1, .var 3, .var 5] : Fin 4 → PExpr) i)) =
      ![1, t₁, t₂, y₄] := by funext i; fin_cases i <;> simp
  have hL : ∀ p : PQ3, evalR [s₁, t₁, s₂, t₂, x₄, y₄] (cd2Lit 0 p) =
      evalPQ3R x₄ y₄ s₁ s₂ t₁ t₂ p := fun _ => rfl
  have hLsw : ∀ p : PQ3, evalR [s₁, t₁, s₂, t₂, x₄, y₄] (cd2LitSw 0 p) =
      evalPQ3R y₄ x₄ t₁ t₂ s₁ s₂ p := fun _ => rfl
  have hbdE : (evalR [s₁, t₁, s₂, t₂, x₄, y₄] (cd2BDataE (.var 4) (.var 0) (.var 2)).1,
      evalR [s₁, t₁, s₂, t₂, x₄, y₄] (cd2BDataE (.var 4) (.var 0) (.var 2)).2.1,
      evalR [s₁, t₁, s₂, t₂, x₄, y₄] (cd2BDataE (.var 4) (.var 0) (.var 2)).2.2) =
      (b₁ ^ 2, 2 * b₁ * b₀, b₀ ^ 2) := by
    simpa only [cd2BDataE, cd2BDataR, evalR_add, evalR_sub, evalR_mul, evalR_neg, evalR_pow,
      evalR_var, evalR_ofNat, List.getD_cons_zero, List.getD_cons_succ, Nat.cast_ofNat] using hbd
  have hddE : (evalR [s₁, t₁, s₂, t₂, x₄, y₄] (cd2BDataE (.var 5) (.var 1) (.var 3)).1,
      evalR [s₁, t₁, s₂, t₂, x₄, y₄] (cd2BDataE (.var 5) (.var 1) (.var 3)).2.1,
      evalR [s₁, t₁, s₂, t₂, x₄, y₄] (cd2BDataE (.var 5) (.var 1) (.var 3)).2.2) =
      (d₁ ^ 2, 2 * d₁ * d₀, d₀ ^ 2) := by
    simpa only [cd2BDataE, cd2BDataR, evalR_add, evalR_sub, evalR_mul, evalR_neg, evalR_pow,
      evalR_var, evalR_ofNat, List.getD_cons_zero, List.getD_cons_succ, Nat.cast_ofNat] using hdd
  have hb1_e : evalR [s₁, t₁, s₂, t₂, x₄, y₄] (cd2BDataE (.var 4) (.var 0) (.var 2)).1 = b₁ ^ 2 :=
    congrArg Prod.fst hbdE
  have hb2_e : evalR [s₁, t₁, s₂, t₂, x₄, y₄] (cd2BDataE (.var 4) (.var 0) (.var 2)).2.1 =
      2 * b₁ * b₀ := congrArg (fun x => x.2.1) hbdE
  have hb3_e : evalR [s₁, t₁, s₂, t₂, x₄, y₄] (cd2BDataE (.var 4) (.var 0) (.var 2)).2.2 = b₀ ^ 2 :=
    congrArg (fun x => x.2.2) hbdE
  have hd1_e : evalR [s₁, t₁, s₂, t₂, x₄, y₄] (cd2BDataE (.var 5) (.var 1) (.var 3)).1 = d₁ ^ 2 :=
    congrArg Prod.fst hddE
  have hd2_e : evalR [s₁, t₁, s₂, t₂, x₄, y₄] (cd2BDataE (.var 5) (.var 1) (.var 3)).2.1 =
      2 * d₁ * d₀ := congrArg (fun x => x.2.1) hddE
  have hd3_e : evalR [s₁, t₁, s₂, t₂, x₄, y₄] (cd2BDataE (.var 5) (.var 1) (.var 3)).2.2 = d₀ ^ 2 :=
    congrArg (fun x => x.2.2) hddE
  have hTE_b : ∀ A1 A0 C1 C0 : PExpr,
      evalR [s₁, t₁, s₂, t₂, x₄, y₄]
        (cd2TwoElimE (cd2BDataE (.var 4) (.var 0) (.var 2)) A1 A0 C1 C0) =
      2 * (evalR [s₁, t₁, s₂, t₂, x₄, y₄] A1 * b₁ + evalR [s₁, t₁, s₂, t₂, x₄, y₄] A0 * b₀) *
          (evalR [s₁, t₁, s₂, t₂, x₄, y₄] C1 * b₁ + evalR [s₁, t₁, s₂, t₂, x₄, y₄] C0 * b₀) := by
    intro A1 A0 C1 C0
    simp only [cd2TwoElimE, evalR_add, evalR_mul, evalR_ofNat, hb1_e, hb2_e, hb3_e, Nat.cast_ofNat]
    ring
  have hTE_d : ∀ A1 A0 C1 C0 : PExpr,
      evalR [s₁, t₁, s₂, t₂, x₄, y₄]
        (cd2TwoElimE (cd2BDataE (.var 5) (.var 1) (.var 3)) A1 A0 C1 C0) =
      2 * (evalR [s₁, t₁, s₂, t₂, x₄, y₄] A1 * d₁ + evalR [s₁, t₁, s₂, t₂, x₄, y₄] A0 * d₀) *
          (evalR [s₁, t₁, s₂, t₂, x₄, y₄] C1 * d₁ + evalR [s₁, t₁, s₂, t₂, x₄, y₄] C0 * d₀) := by
    intro A1 A0 C1 C0
    simp only [cd2TwoElimE, evalR_add, evalR_mul, evalR_ofNat, hd1_e, hd2_e, hd3_e, Nat.cast_ofNat]
    ring
  simp only [evalR_add, evalR_sub, evalR_mul, evalR_neg, evalR_pow, evalR_var, evalR_ofNat,
    evalR_cd2FelE, hL, hLsw, hbdE, hddE, hTE_b, hTE_d, cd2_felR_eq, col4TwoW0,
    List.getD_cons_zero, List.getD_cons_succ, hRl, hKx0, hKy0, mul_zero, sub_zero,
    Nat.cast_ofNat] at hWe hWo1 hWo2 hWo3 hWo4 hM4 hFn1 hFn2 hFn3 hFn4
  simp only [evalR_add, evalR_mul, evalR_pow, evalR_ofNat, evalR_biquadE, evalR_cd2FelE,
    hXeq, hYeq, hL, hLsw, hbdE, hddE, cd2_felR_eq, hRl, hKx0, hKy0, mul_zero, add_zero,
    Nat.cast_ofNat] at hcol14 hcol24 hcol34 hcol44
  set al1 := s₁ - t₁; set al0 := t₂ - s₂
  set E1 := s₁ + t₁; set E2 := s₂ + t₂ + s₁ * t₁
  set c3b1 := al0; set c3b0 := -al1
  set c2b1 := al1 * s₂ - t₁ * al0; set c2b0 := al1 * s₁ + al0 - t₁ * (-al1)
  set c1b1 := t₂ * al0 - t₁ * (al1 * s₂); set c1b0 := t₂ * (-al1) - t₁ * (al1 * s₁ + al0)
  set c3d1 := -al0; set c3d0 := al1
  set c2d1 := -(al1 * t₂) - s₁ * (-al0); set c2d0 := -(al1 * t₁ + al0) - s₁ * al1
  set c1d1 := s₂ * (-al0) - s₁ * (-(al1 * t₂)); set c1d0 := s₂ * al1 - s₁ * (-(al1 * t₁ + al0))
  set C3b := c3b1 * b₁ + c3b0 * b₀
  set C2b := c2b1 * b₁ + c2b0 * b₀
  set C1b := c1b1 * b₁ + c1b0 * b₀
  set C3d := c3d1 * d₁ + c3d0 * d₀
  set C2d := c2d1 * d₁ + c2d0 * d₀
  set C1d := c1d1 * d₁ + c1d0 * d₀
  set twoM1 := evalPQ3R x₄ y₄ s₁ s₂ t₁ t₂ cd2_twoM1
  set twoM4 := evalPQ3R x₄ y₄ s₁ s₂ t₁ t₂ col4_twentyM4red
  set n11 := evalPQ3R x₄ y₄ s₁ s₂ t₁ t₂ cd2_N1_1
  set n12 := evalPQ3R x₄ y₄ s₁ s₂ t₁ t₂ cd2_N1_2
  set n14 := evalPQ3R x₄ y₄ s₁ s₂ t₁ t₂ cd2_N1_4
  set N1 := cd2Eval4 b₁ b₀ d₁ d₀ (n11, n12, n12, n14)
  set fn1 := evalPQ3R x₄ y₄ s₁ s₂ t₁ t₂ col4_fiveN4_1
  set fn2 := evalPQ3R x₄ y₄ s₁ s₂ t₁ t₂ col4_fiveN4_2
  set fn3 := evalPQ3R x₄ y₄ s₁ s₂ t₁ t₂ col4_fiveN4_3
  set fn4 := evalPQ3R x₄ y₄ s₁ s₂ t₁ t₂ col4_fiveN4_4
  set Fn := cd2Eval4 b₁ b₀ d₁ d₀ (fn1, fn2, fn3, fn4)
  set twoWe := (-(5 * (s₁ ^ 2 * x₄)) + 5 * (s₁ * s₂ ^ 2) - 25 * (s₁ * s₂) + 20 * s₁ +
      20 * (s₂ * x₄)) + (-(5 * (t₁ ^ 2 * y₄)) + 5 * (t₁ * t₂ ^ 2) - 25 * (t₁ * t₂) + 20 * t₁ +
      20 * (t₂ * y₄)) + 100
  set Wo := cd2Eval4 b₁ b₀ d₁ d₀ (-(s₂ + t₂), -s₁, -t₁, -2)
  have hm1_e : twoM1 = 2 * (C3b ^ 2 + C3d ^ 2) := by
    have hsum : twoM1 = j45CoprimeU4 s₁ s₂ b₁ b₀ t₁ t₂ d₁ d₀ 1 0 +
        j45CoprimeU4 s₁ s₂ b₁ b₀ t₁ t₂ d₁ d₀ (-1) 0 := by linarith
    rw [hsum]; simp only [j45CoprimeU4, Matrix.cons_val_zero]
    have h1 : b₁ * al0 - b₀ * al1 = C3b := by dsimp only [C3b, c3b1, c3b0]; ring
    have h2 : -d₁ * al0 + d₀ * al1 = C3d := by dsimp only [C3d, c3d1, c3d0]; ring
    change ((b₁ * al0 - b₀ * al1) + 1 * (-d₁ * al0 + d₀ * al1)) ^ 2 +
      ((b₁ * al0 - b₀ * al1) + (-1) * (-d₁ * al0 + d₀ * al1)) ^ 2 = _
    rw [h1, h2]; clear_value C3b C3d; ring
  have hn1_e : N1 = 2 * C3b * C3d := by
    have hdiff : 2 * N1 = j45CoprimeU4 s₁ s₂ b₁ b₀ t₁ t₂ d₁ d₀ 1 0 -
        j45CoprimeU4 s₁ s₂ b₁ b₀ t₁ t₂ d₁ d₀ (-1) 0 := by linarith
    have : 2 * N1 = 4 * C3b * C3d := by
      rw [hdiff]; simp only [j45CoprimeU4, Matrix.cons_val_zero]
      have h1 : b₁ * al0 - b₀ * al1 = C3b := by dsimp only [C3b, c3b1, c3b0]; ring
      have h2 : -d₁ * al0 + d₀ * al1 = C3d := by dsimp only [C3d, c3d1, c3d0]; ring
      change ((b₁ * al0 - b₀ * al1) + 1 * (-d₁ * al0 + d₀ * al1)) ^ 2 -
        ((b₁ * al0 - b₀ * al1) + (-1) * (-d₁ * al0 + d₀ * al1)) ^ 2 = _
      rw [h1, h2]; clear_value C3b C3d; ring
    linarith
  have hWe' : E1 * (2 * C2b * C3b + 2 * C2d * C3d) + E2 * twoM1 -
      (2 * C1b * C3b + 2 * C1d * C3d) + (2 * C2b * C2b + 2 * C2d * C2d) = R * twoWe := hWe
  have hWo1' : E1 * (c2b1 * c3d1 + c3b1 * c2d1) + E2 * n11 - (c1b1 * c3d1 + c3b1 * c1d1) +
      2 * (c2b1 * c2d1) = R * -(s₂ + t₂) := hWo1
  have hWo2' : E1 * (c2b1 * c3d0 + c3b1 * c2d0) + E2 * n12 - (c1b1 * c3d0 + c3b1 * c1d0) +
      2 * (c2b1 * c2d0) = R * -s₁ := hWo2
  have hWo3' : E1 * (c2b0 * c3d1 + c3b0 * c2d1) + E2 * n12 - (c1b0 * c3d1 + c3b0 * c1d1) +
      2 * (c2b0 * c2d1) = R * -t₁ := hWo3
  have hWo4' : E1 * (c2b0 * c3d0 + c3b0 * c2d0) + E2 * n14 - (c1b0 * c3d0 + c3b0 * c1d0) +
      2 * (c2b0 * c2d0) = R * -2 := hWo4
  set twoRe := -(E1 * E2 + 5 * E1) * twoM1 + (-E1) * (2 * (C2b ^ 2 + C2d ^ 2)) +
      2 * ((5 * E2 + 25) * R ^ 2) + (-(4 * E2 + 10)) * (2 * (C2b * C3b + C2d * C3d)) +
      2 * (2 * (C1b * C2b + C1d * C2d))
  set Ro := -(E1 * E2 + 5 * E1) * N1 + (-E1) * (2 * C2b * C2d) +
      (-(4 * E2 + 10)) * (C2b * C3d + C3b * C2d) + 2 * (C1b * C2d + C2b * C1d)
  have hM4' : twoWe ^ 2 + 4 * Wo * Wo + 10 * (-(E1 * E2 + 5 * E1) * twoM1 +
      -E1 * (2 * C2b * C2b + 2 * C2d * C2d) + 2 * ((5 * E2 + 25) * R ^ 2) +
      -(4 * E2 + 10) * (2 * C2b * C3b + 2 * C2d * C3d) +
      2 * (2 * C1b * C2b + 2 * C1d * C2d)) = twoM4 := hM4
  have hFn1' : twoWe * -(s₂ + t₂) + 5 * (-(E1 * E2 + 5 * E1) * n11 + 2 * (-E1 * (c2b1 * c2d1)) +
      -(4 * E2 + 10) * (c2b1 * c3d1 + c3b1 * c2d1) + 2 * (c1b1 * c2d1 + c2b1 * c1d1)) = fn1 := hFn1
  have hFn2' : twoWe * -s₁ + 5 * (-(E1 * E2 + 5 * E1) * n12 + 2 * (-E1 * (c2b1 * c2d0)) +
      -(4 * E2 + 10) * (c2b1 * c3d0 + c3b1 * c2d0) + 2 * (c1b1 * c2d0 + c2b1 * c1d0)) = fn2 := hFn2
  have hFn3' : twoWe * -t₁ + 5 * (-(E1 * E2 + 5 * E1) * n12 + 2 * (-E1 * (c2b0 * c2d1)) +
      -(4 * E2 + 10) * (c2b0 * c3d1 + c3b0 * c2d1) + 2 * (c1b0 * c2d1 + c2b0 * c1d1)) = fn3 := hFn3
  have hFn4' : twoWe * -2 + 5 * (-(E1 * E2 + 5 * E1) * n14 + 2 * (-E1 * (c2b0 * c2d0)) +
      -(4 * E2 + 10) * (c2b0 * c3d0 + c3b0 * c2d0) + 2 * (c1b0 * c2d0 + c2b0 * c1d0)) = fn4 := hFn4
  have hC3b_d : C3b = c3b1 * b₁ + c3b0 * b₀ := rfl
  have hC2b_d : C2b = c2b1 * b₁ + c2b0 * b₀ := rfl
  have hC1b_d : C1b = c1b1 * b₁ + c1b0 * b₀ := rfl
  have hC3d_d : C3d = c3d1 * d₁ + c3d0 * d₀ := rfl
  have hC2d_d : C2d = c2d1 * d₁ + c2d0 * d₀ := rfl
  have hC1d_d : C1d = c1d1 * d₁ + c1d0 * d₀ := rfl
  have hN1_d : N1 = n11 * (b₁ * d₁) + n12 * (b₁ * d₀) + n12 * (b₀ * d₁) + n14 * (b₀ * d₀) := rfl
  have hFn_d : Fn = fn1 * (b₁ * d₁) + fn2 * (b₁ * d₀) + fn3 * (b₀ * d₁) + fn4 * (b₀ * d₀) := rfl
  have hWo_d : Wo = -(s₂ + t₂) * (b₁ * d₁) + -s₁ * (b₁ * d₀) + -t₁ * (b₀ * d₁) + -2 * (b₀ * d₀) :=
    rfl
  have htwoRe_d : twoRe = -(E1 * E2 + 5 * E1) * twoM1 + (-E1) * (2 * (C2b ^ 2 + C2d ^ 2)) +
      2 * ((5 * E2 + 25) * R ^ 2) + (-(4 * E2 + 10)) * (2 * (C2b * C3b + C2d * C3d)) +
      2 * (2 * (C1b * C2b + C1d * C2d)) := rfl
  have hRo_d : Ro = -(E1 * E2 + 5 * E1) * N1 + (-E1) * (2 * C2b * C2d) +
      (-(4 * E2 + 10)) * (C2b * C3d + C3b * C2d) + 2 * (C1b * C2d + C2b * C1d) := rfl
  have hC3_eps : ∀ eps : ℚ, b₁ * al0 - b₀ * al1 + eps * (-d₁ * al0 + d₀ * al1) = C3b + eps * C3d :=
    fun eps => by dsimp only [C3b, C3d, c3b1, c3b0, c3d1, c3d0]; ring
  have hC2_eps : ∀ eps : ℚ,
      (b₁ * al1 * s₂ + b₀ * (al1 * s₁ + al0) - t₁ * (b₁ * al0 - b₀ * al1)) +
      eps * (-d₁ * al1 * t₂ - d₀ * (al1 * t₁ + al0) - s₁ * (-d₁ * al0 + d₀ * al1)) =
      C2b + eps * C2d := fun eps => by dsimp only [C2b, C2d, c2b1, c2b0, c2d1, c2d0]; ring
  have hC1_eps : ∀ eps : ℚ,
      (t₂ * (b₁ * al0 - b₀ * al1) - t₁ * (b₁ * al1 * s₂ + b₀ * (al1 * s₁ + al0))) +
      eps * (s₂ * (-d₁ * al0 + d₀ * al1) - s₁ * (-d₁ * al1 * t₂ - d₀ * (al1 * t₁ + al0))) =
      C1b + eps * C1d := fun eps => by dsimp only [C1b, C1d, c1b1, c1b0, c1d1, c1d0]; ring
  have hWe_eq : 2 * E1 * (C2b * C3b + C2d * C3d) + E2 * twoM1 -
      2 * (C1b * C3b + C1d * C3d) + 2 * (C2b ^ 2 + C2d ^ 2) = R * twoWe := by
    clear_value E1 E2 C3b C2b C1b C3d C2d C1d twoM1 R twoWe; linear_combination hWe'
  have hWo_eq : E1 * (C2b * C3d + C3b * C2d) + E2 * N1 -
      (C1b * C3d + C3b * C1d) + 2 * C2b * C2d = R * Wo := by
    clear_value c3b1 c3b0 c2b1 c2b0 c1b1 c1b0 c3d1 c3d0 c2d1 c2d0 c1d1 c1d0
      C3b C2b C1b C3d C2d C1d E1 E2 n11 n12 n14 N1 R Wo
    rw [hC3b_d, hC2b_d, hC1b_d, hC3d_d, hC2d_d, hC1d_d, hN1_d, hWo_d]
    linear_combination b₁ * d₁ * hWo1' + b₁ * d₀ * hWo2' + b₀ * d₁ * hWo3' + b₀ * d₀ * hWo4'
  have hM4_eq : twoM4 = twoWe ^ 2 + 4 * Wo ^ 2 + 10 * twoRe := by
    clear_value E1 E2 C3b C2b C1b C3d C2d C1d twoM1 twoM4 twoWe Wo twoRe R
    rw [htwoRe_d]; linear_combination -hM4'
  have hFn_eq : Fn = twoWe * Wo + 5 * Ro := by
    clear_value c3b1 c3b0 c2b1 c2b0 c1b1 c1b0 c3d1 c3d0 c2d1 c2d0 c1d1 c1d0
      C3b C2b C1b C3d C2d C1d E1 E2 n11 n12 n14 N1 fn1 fn2 fn3 fn4 Fn twoWe Wo Ro
    rw [hFn_d, hWo_d, hRo_d, hC3b_d, hC2b_d, hC1b_d, hC3d_d, hC2d_d, hC1d_d, hN1_d]
    linear_combination -b₁ * d₁ * hFn1' - b₁ * d₀ * hFn2' - b₀ * d₁ * hFn3' - b₀ * d₀ * hFn4'
  have hU3 : ∀ eps : ℚ, eps ^ 2 = 1 →
      20 * j45CoprimeU4 s₁ s₂ b₁ b₀ t₁ t₂ d₁ d₀ eps 3 = twoM4 + 4 * eps * Fn := by
    intro eps heps
    simp only [j45CoprimeU4, Matrix.cons_val_three, Matrix.tail_cons, Matrix.head_cons]
    change 20 * ((E1 * _ * _ + E2 * _ ^ 2 - _ * _ + _ ^ 2) ^ 2 / (5 * R ^ 2) +
      (-E1 * E2 * _ ^ 2 - E1 * _ ^ 2 - 5 * E1 * _ ^ 2 + 5 * E2 * R ^ 2 - 4 * E2 * _ * _ +
        25 * R ^ 2 + 2 * _ * _ - 10 * _ * _)) = _
    rw [hC3_eps eps, hC2_eps eps, hC1_eps eps]
    clear_value al1 al0 E1 E2 C3b C2b C1b C3d C2d C1d twoM1 twoM4 N1 Fn twoWe Wo twoRe Ro R
    have hW_eps : 2 * (E1 * (C2b + eps * C2d) * (C3b + eps * C3d) + E2 * (C3b + eps * C3d) ^ 2 -
        (C1b + eps * C1d) * (C3b + eps * C3d) + (C2b + eps * C2d) ^ 2) =
        R * (twoWe + 2 * eps * Wo) := by
      linear_combination hWe_eq + 2 * eps * hWo_eq - E2 * hm1_e - 2 * eps * E2 * hn1_e +
        (2 * E1 * C2d * C3d + 2 * E2 * C3d ^ 2 - 2 * C1d * C3d + 2 * C2d ^ 2) * heps
    have hW_div : (E1 * (C2b + eps * C2d) * (C3b + eps * C3d) + E2 * (C3b + eps * C3d) ^ 2 -
        (C1b + eps * C1d) * (C3b + eps * C3d) + (C2b + eps * C2d) ^ 2) ^ 2 / (5 * R ^ 2) =
        (twoWe + 2 * eps * Wo) ^ 2 / 20 := by
      field_simp [hR]
      linear_combination 5 * (2 * (E1 * (C2b + eps * C2d) * (C3b + eps * C3d) +
        E2 * (C3b + eps * C3d) ^ 2 - (C1b + eps * C1d) * (C3b + eps * C3d) +
        (C2b + eps * C2d) ^ 2) + R * (twoWe + 2 * eps * Wo)) * hW_eps
    rw [hW_div, hM4_eq, hFn_eq, htwoRe_d, hRo_d]
    linear_combination (-20 * (E1 * E2 + 5 * E1) * C3d ^ 2 - 20 * E1 * C2d ^ 2 -
      80 * E2 * C2d * C3d + 40 * C1d * C2d - 200 * C2d * C3d + 4 * Wo ^ 2) * heps -
      10 * (-(E1 * E2 + 5 * E1)) * hm1_e - 20 * eps * (-(E1 * E2 + 5 * E1)) * hn1_e
  have hUp3 : 20 * j45CoprimeU4 s₁ s₂ b₁ b₀ t₁ t₂ d₁ d₀ 1 3 = twoM4 + 4 * Fn := by
    simpa using hU3 1 (by norm_num)
  have hUm3 : 20 * j45CoprimeU4 s₁ s₂ b₁ b₀ t₁ t₂ d₁ d₀ (-1) 3 = twoM4 - 4 * Fn := by
    have := hU3 (-1) (by norm_num); linarith
  have hfin_off : ∀ (bm upi umi up3 um3 tm tm4 nn fn : ℚ),
      2 * upi = tm + 2 * nn → 2 * umi = tm - 2 * nn →
      20 * up3 = tm4 + 4 * fn → 20 * um3 = tm4 - 4 * fn →
      tm * tm4 = 4 * (2 * nn) * fn + 1000 * (R ^ 2 * bm) →
      upi * um3 + up3 * umi = 50 * R ^ 2 * bm := by
    intro bm upi umi up3 um3 tm tm4 nn fn h1 h2 h3 h4 h5
    linear_combination (1 / 2 : ℚ) * um3 * h1 + (1 / 2 : ℚ) * up3 * h2 +
      ((tm + 2 * nn) / 40) * h4 + ((tm - 2 * nn) / 40) * h3 + (1 / 20 : ℚ) * h5
  have hfin_diag : ∀ (bm up3 um3 tm4 fn : ℚ),
      20 * up3 = tm4 + 4 * fn → 20 * um3 = tm4 - 4 * fn →
      tm4 * tm4 = 4 * (4 * fn * fn) + 10000 * (R ^ 2 * bm) →
      up3 * um3 + up3 * um3 = 50 * R ^ 2 * bm := by
    intro bm up3 um3 tm4 fn h3 h4 h5
    linear_combination (1 / 10 : ℚ) * um3 * h3 + ((tm4 + 4 * fn) / 200) * h4 + (1 / 200 : ℚ) * h5
  have hev2 : ∀ a b c d : ℚ, cd2Eval4 b₁ b₀ d₁ d₀ (2 * a, 2 * b, 2 * c, 2 * d) =
      2 * cd2Eval4 b₁ b₀ d₁ d₀ (a, b, c, d) := fun a b c d => by simp only [cd2Eval4]; ring
  simp only [hev2] at hcol14 hcol24 hcol34
  intro i; fin_cases i
  · exact hfin_off _ _ _ _ _ _ _ _ _ hp0 hm0 hUp3 hUm3 hcol14
  · exact hfin_off _ _ _ _ _ _ _ _ _ hp1 hm1 hUp3 hUm3 hcol24
  · exact hfin_off _ _ _ _ _ _ _ _ _ hp2 hm2 hUp3 hUm3 hcol34
  · exact hfin_diag _ _ _ _ _ hUp3 hUm3 hcol44

end SingmastersConjecture
