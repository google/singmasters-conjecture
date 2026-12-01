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
public import SingmastersConjecture.FourFive.Jacobian.Kummer.KronPoly

@[expose] public section

namespace SingmastersConjecture

open KronPoly

private def srRow4_qx03 : PQ3 :=
  [(0,[(1,[51456,20737,112642,48131,36101,2055]),(2,[30977,12034,10244,2054]),(16,[51200,20481,
  112898,48387,35845,2311]),(17,[163841,79874,82180]),(18,[10496,8449,5123,2053]),(32,[133377,
  68354,71684,2310]),(33,[51200,40961,36099,2309]),(34,[516]),(48,[41216,33025,30723]),(49,
  [1284]),(64,[516])]),(1,[(0,[10496,8449,10243,2309]),(16,[4352,15362,5380]),(32,[5121,4355]),
  (48,[1282])]),(16,[(0,[10240,8193,10499,2053]),(1,[4096,15618,5124]),(2,[5121,4355]),(17,[20737,
  16387]),(18,[1282]),(32,[10241,8451]),(33,[3074]),(48,[1282])]),(17,[(32,[1024])]),(32,[(2,
  [512]),(17,[2304]),(32,[512])])]

private def srRow4_qx13 : PQ3 :=
  [(0,[(1,[40962,143363,71940,30726,12552]),(2,[51456,20737,10242,8451,25605,2311]),(3,[30977,
  12034,10244,2054]),(16,[41218,143619,71684,30982,12296]),(17,[102400,81921,163842,73987,20485,
  33031]),(18,[71681,10754,10244,12550]),(19,[10496,8449,5123,2053]),(32,[51456,61697,174338,
  81923,46341,34823]),(33,[10241,3586,10244,20742]),(34,[20480,16385,11525]),(35,[516]),(48,
  [51457,2818,30980,30726]),(49,[10496,8449,5123]),(50,[2820]),(64,[10499,9221]),(65,[1540]),(80,
  [516])]),(1,[(0,[20737,16642,20484,4358]),(1,[10240,8193,10499,2053]),(16,[10496,16641,40963,
  12549]),(17,[4096,15618,5124]),(32,[4352,25602,13572]),(33,[5377,4099]),(48,[5121,6403]),(49,
  [1026]),(64,[1282])]),(16,[(0,[20481,16386,20740,4102]),(1,[10240,16385,41219,12293]),(2,[4096,
  5378,3332]),(3,[5121,4355]),(16,[10496,8449,10243,2309]),(17,[4352,25858,27652]),(18,[15617,
  10243]),(19,[1282]),(32,[20482,16644]),(33,[6147]),(34,[4098]),(48,[10241,10499]),(49,[2306]),
  (64,[1282])]),(17,[(32,[2049]),(33,[1280]),(48,[1024])]),(32,[(2,[1025]),(3,[512]),(17,[4353]),
  (18,[1792]),(32,[1025]),(33,[512]),(48,[512])])]

private def srRow4_qx23 : PQ3 :=
  [(0,[(1,[81920,65537,256258,266499,133124,285701,97543,6153]),(2,[16384,51201,61698,139780,
  77062,13320]),(3,[10498,4611,10501,6151]),(16,[82176,65793,256002,266243,133380,285957,97287,
  6409]),(17,[205057,164098,163843,284676,123142]),(18,[41217,61442,188931,148741,22535]),(19,
  [20737,514,20740,13318]),(32,[16640,153601,225282,164099,424708,199686,13576]),(33,[41218,37635,
  46085,18695]),(34,[102401,81922,82180,4614]),(35,[10499,8709]),(48,[40961,10498,156419,112645,
  10503]),(49,[143617,98050,102404,12550]),(50,[20480,16385,10499,6917]),(51,[1540]),(64,[61441,
  15362,5894]),(65,[41216,33025,30723,1541]),(66,[2308]),(80,[20480,16385,10499,3845]),(81,
  [1540]),(96,[1284])]),(1,[(0,[10498,8451,10245,2311]),(1,[10241,8194,10500,2054]),(2,[10496,
  8449,10243,2309]),(16,[10497,12546,25604,7430]),(17,[10240,12289,25859,7173]),(18,[4352,15362,
  5380]),(32,[4353,20483,9477]),(33,[4096,20738,9220]),(34,[5121,4355]),(48,[5122,5380]),(49,
  [5377,5123]),(50,[1282]),(64,[1283]),(65,[1026])]),(16,[(0,[10242,8195,10501,2055]),(1,[10241,
  12290,25860,7174]),(2,[20736,12545,10243,3333]),(3,[5122,4356]),(16,[10497,8450,10244,2310]),
  (17,[30720,20481,36099,17413]),(18,[4352,6148]),(19,[5121,5379]),(32,[10496,8449,20483,10501]),
  (33,[4352,15362,2308]),(34,[5377,8195]),(35,[2306]),(48,[8192,20738,1028]),(49,[10241,10499]),
  (50,[3074]),(64,[10497,7171]),(65,[3330]),(80,[2050])]),(17,[(32,[1026]),(33,[1281]),(34,
  [1024]),(48,[1025]),(49,[1280])]),(32,[(2,[514]),(3,[513]),(17,[2306]),(18,[1793]),(19,[512]),
  (32,[514]),(33,[513]),(34,[1280]),(48,[513]),(49,[1536]),(64,[1280])])]

private def srRow4_qx33 : PQ3 :=
  [(0,[(1,[409856,286977,204802,8560643,17382404,2856965,20946182,6448903,5964808,4108809,722186,
  309003,217869,37903]),(2,[164097,1777666,1024003,798724,2324741,2609926,307463,2611208,604169,
  655114,158988,44046]),(3,[82176,1089793,1024258,655619,732164,8197,51206,396807,199688,270601,
  23307,13325]),(16,[409600,286721,205058,8560899,17382660,2857221,20945926,6448647,5965064,
  4109065,721930,308747,217613,38159]),(17,[921600,1474561,7143426,12697603,5263364,17920261,
  7933190,5017607,4495368,1106185,410634,512268,77838]),(18,[81920,3137537,4198402,2293763,
  6302980,4624645,1177606,4743687,578568,1171721,427787,125965]),(19,[512256,614657,880898,532739,
  180484,1228805,983046,122887,631560,66826,40460]),(32,[921856,1310977,8921346,13721859,6062340,
  20244485,10542598,4710663,7106824,501769,244234,670732,122126]),(33,[82176,446465,1254402,
  3368963,1945604,408325,3072262,2237703,25608,2198537,386827,5389]),(34,[512000,1433601,1331202,
  2232579,2494212,307205,2309126,327687,270600,440586,119820]),(35,[512257,814338,323843,1075204,
  791045,41222,441607,71945,45067]),(48,[81920,2494721,4429058,5007619,3624964,5024261,1843206,
  2903303,804104,757001,837131,134413]),(49,[409857,1925122,5222403,2632708,4813061,4234502,
  573447,2099720,5386,117516]),(50,[307201,148482,78083,563460,130821,266246,367623,205065,
  32779]),(51,[102656,164097,65794,204803,163844,30981,88838,30984,22538]),(64,[409857,2375938,
  2457859,41476,3276805,942086,1024263,1198344,512010,43276]),(65,[921601,1817602,864259,1869060,
  1590021,148486,692743,156169,99595]),(66,[102400,163841,65538,205059,164100,112645,150022,36104,
  11530]),(67,[5380,4357,2823,5129]),(80,[717057,1152258,463107,1356804,929285,374022,619271,
  120329,21515]),(81,[102400,163841,65538,205059,164100,51461,31238,81928,28938]),(82,[15364,
  12293,2823,7433]),(83,[520]),(96,[102656,164097,65794,204803,163844,30981,92934,15624,17418]),
  (97,[15620,12549,12807,1289]),(98,[1288]),(112,[5124,4101,7943,3081]),(113,[520])]),(1,[(0,
  [164096,2179329,2048258,1064963,3348484,630789,1741062,481543,235528,157705,10507,2317]),(1,
  [958464,409601,1433858,430083,258308,512261,240646,286727,93448,15626,3084]),(2,[532481,297218,
  49155,614404,77061,409862,40967,35849,4363]),(16,[1024256,1229057,1515522,3133443,917508,
  2355461,962822,327687,401416,20746,8460]),(17,[1474817,20482,295171,717060,481285,757766,217351,
  71945,12299]),(18,[204800,61441,36866,307203,158980,553221,71686,92168,11530]),(32,[1024001,
  1300482,385027,1331460,727301,143366,354311,12555]),(33,[409856,389377,184578,205059,363524,
  675845,142598,123144,18442]),(34,[81920,65537,123139,256260,2309,81927,10505]),(48,[204800,
  327681,131074,307459,246020,102406,20488,8458]),(49,[82176,65793,122883,266244,10245,92423,
  12297]),(50,[41219,28932,25606,3336]),(64,[10500,8453,10247,2313]),(65,[40963,28676,25862,
  3080])]),(16,[(0,[163840,2179073,2048002,1065219,3348740,631045,1740806,481287,235784,157961,
  10251,2061]),(1,[512000,1024001,225538,3102979,2228484,2508805,3491846,491783,2371848,686090,
  69900]),(2,[204801,358658,418051,512004,1095685,307462,1100039,491529,69899]),(3,[102400,163841,
  65538,51459,41220,82181,116998,112648,20746]),(16,[446720,205057,143362,461059,1568772,358405,
  2770182,123143,2063368,650506,74764]),(17,[205056,901377,850178,631043,1024004,2165765,71942,
  2023687,691209,84235]),(18,[102656,430337,381186,460803,1182724,348421,1498374,849928,147722]),
  (19,[40960,32769,51202,20483,143620,251141,240647,49417]),(32,[204800,614401,184322,909315,
  102660,2939141,112902,2945031,1147145,157707]),(33,[102656,174337,81922,102659,798980,20741,
  988166,481544,87050]),(34,[40960,32769,153858,30723,92420,247045,291847,88329]),(35,[51201,
  40962,20739,123140,128006,42248]),(48,[102400,440321,249858,102659,302340,327685,594950,471304,
  81930]),(49,[40960,32769,102402,389379,10500,753669,604423,178185]),(50,[153857,123138,61699,
  120836,30982,8200]),(51,[10242,8195,10245,14599]),(64,[123136,98561,337923,245764,256261,71687,
  41225]),(65,[153601,122882,61443,24580,184582,79880]),(66,[30978,24835,18439]),(67,[2310]),(80,
  [51457,41218,20483,22788,87046,46344]),(81,[30722,24579,30981,6151]),(82,[4102]),(96,[10498,
  8451,20485,10503]),(97,[2310])]),(17,[(2,[8448,102657,20738,61443,15876,5382,776]),(17,[16384,
  204801,40962,123139,32004,10246,1032]),(18,[51456,20737,92162,31747,15621,2311]),(32,[8192,
  102401,20482,61699,16132,5126,520]),(34,[10497,514,5124,1030]),(48,[51200,20481,92418,32003,
  15365,2055]),(49,[61441,23554,20740,4358]),(50,[10496,8449,5123,2053]),(64,[51457,24322,15364,
  3078]),(65,[20480,16385,10499,4357]),(66,[516]),(80,[10496,8449,5123,2053]),(81,[1284]),(96,
  [516])]),(32,[(1,[81920,65537,307458,327939,102404,405509,164103,20489]),(2,[102657,82178,81923,
  167940,102662,16392]),(3,[20482,16387,20741,4103]),(16,[82176,65793,307202,327683,102660,405765,
  163847,20745]),(17,[16384,123138,41219,238596,112902,17416]),(18,[51456,61697,51202,185347,
  148741,30727]),(19,[20481,20482,36100,9222]),(32,[33024,102657,163842,81923,375044,204806,
  35080]),(33,[25600,30721,36098,101123,84485,17671]),(34,[10241,59906,66820,27654]),(35,[5120,
  4097,18179,11269]),(48,[25600,30721,36098,101123,84485,17671]),(49,[41217,140546,168964,64774]),
  (50,[5376,4353,17923,11525]),(51,[2564]),(64,[10241,59906,66820,27654]),(65,[5376,4353,17923,
  11525]),(66,[5380]),(80,[5120,4097,18179,11269]),(81,[2564])]),(33,[(33,[4096,15618,5124]),(34,
  [5121,4355]),(48,[4352,15362,5380]),(49,[10497,8195]),(50,[1282]),(64,[5121,4355]),(65,[2050]),
  (80,[1282])]),(48,[(33,[4352,15362,5380]),(34,[5121,4355]),(35,[1282]),(48,[4096,15618,5124]),
  (49,[10497,8195]),(50,[2050]),(64,[5121,4355]),(65,[1282])]),(49,[(34,[512]),(49,[1280]),(64,
  [512])])]

/-- Shared `PCheck` prefix binding `(fr, dcl, z0, z1, z2, z4, w0, w1, w2, w3, kx, ky)`
    on top of initial variables `[r, h1, h2, x4, y4]`. -/
private def srRow4WithDefs (body : PCheck) : PCheck :=
  let v (k : ℕ) := PExpr.var k
  -- depth 0: [r, h1, h2, x4, y4]
  let fr0 := v 0 ^ 5 - 5 * v 0 ^ 3 + 4 * v 0 + 5
  .letC fr0 <| -- 0:fr, 1:r, 2:h1, 3:h2, 4:x4, 5:y4
  let dcl1 := v 0 * (v 2 - v 3) ^ 2
  .letC dcl1 <| -- 0:dcl, 1:fr, 2:r, 3:h1, 4:h2, 5:x4, 6:y4
  let c3 := v 3 * v 2 ^ 2 - v 4 * v 2 ^ 2 - v 5 + v 6
  let z0 := c3 ^ 2
  .letC z0 <| -- 0:z0, 1:dcl, 2:fr, 3:r, 4:h1, 5:h2, 6:x4, 7:y4
  let c3 := v 4 * v 3 ^ 2 - v 5 * v 3 ^ 2 - v 6 + v 7
  let c2 := v 4 * v 3 ^ 3 - 5 * v 4 * v 3 - v 4 * v 7 - v 5 * v 3 ^ 3 + 5 * v 5 * v 3 +
    v 5 * v 6 + 3 * v 3 * v 6 - 3 * v 3 * v 7
  let e1 := 4 * v 3 + v 4 + v 5
  let z1 := 4 * v 1 - 2 * c3 * c2 - e1 * v 0
  .letC z1 <| -- 0:z1, 1:z0, 2:dcl, 3:fr, 4:r, 5:h1, 6:h2, 7:x4, 8:y4
  let c3 := v 5 * v 4 ^ 2 - v 6 * v 4 ^ 2 - v 7 + v 8
  let c2 := v 5 * v 4 ^ 3 - 5 * v 5 * v 4 - v 5 * v 8 - v 6 * v 4 ^ 3 + 5 * v 6 * v 4 +
    v 6 * v 7 + 3 * v 4 * v 7 - 3 * v 4 * v 8
  let c1 := (-5) * v 5 * v 4 ^ 2 + 2 * v 5 * v 4 * v 8 + 4 * v 5 + 5 * v 6 * v 4 ^ 2 -
    2 * v 6 * v 4 * v 7 - 4 * v 6 - 3 * v 4 ^ 2 * v 7 + 3 * v 4 ^ 2 * v 8
  let e1 := 4 * v 4 + v 5 + v 6
  let e2 := 6 * v 4 ^ 2 + 3 * v 4 * (v 5 + v 6) + v 5 * v 6
  let z2 := c2 ^ 2 + 2 * c3 * c1 - e1 * v 0 - e2 * v 1
  .letC z2 <| -- 0:z2, 1:z1, 2:z0, 3:dcl, 4:fr, 5:r, 6:h1, 7:h2, 8:x4, 9:y4
  let r := v 5; let h1 := v 6; let h2 := v 7; let x4 := v 8; let y4 := v 9
  let c3 := h1 * r ^ 2 - h2 * r ^ 2 - x4 + y4
  let c2 := h1 * r ^ 3 - 5 * h1 * r - h1 * y4 - h2 * r ^ 3 + 5 * h2 * r +
    h2 * x4 + 3 * r * x4 - 3 * r * y4
  let c1 := (-5) * h1 * r ^ 2 + 2 * h1 * r * y4 + 4 * h1 + 5 * h2 * r ^ 2 -
    2 * h2 * r * x4 - 4 * h2 - 3 * r ^ 2 * x4 + 3 * r ^ 2 * y4
  let e1 := 4 * r + h1 + h2
  let e2 := 6 * r ^ 2 + 3 * r * (h1 + h2) + h1 * h2
  let wu :=
    h1 ^ 2 * h2 * r ^ 4 + 4 * h1 ^ 2 * r ^ 5 - 5 * h1 ^ 2 * r ^ 3 - h1 ^ 2 * r ^ 2 * y4 -
    h1 * h2 ^ 2 * r ^ 4 - h1 * h2 * r ^ 2 * x4 + h1 * h2 * r ^ 2 * y4 + 11 * h1 * r ^ 6 -
    25 * h1 * r ^ 4 - 4 * h1 * r ^ 3 * x4 - 4 * h1 * r ^ 3 * y4 + 21 * h1 * r ^ 2 +
    5 * h1 * r * x4 + 5 * h1 * r * y4 + h1 * x4 * y4 - 4 * h2 ^ 2 * r ^ 5 + 5 * h2 ^ 2 * r ^ 3 +
    h2 ^ 2 * r ^ 2 * x4 - 11 * h2 * r ^ 6 + 25 * h2 * r ^ 4 + 4 * h2 * r ^ 3 * x4 +
    4 * h2 * r ^ 3 * y4 - 21 * h2 * r ^ 2 - 5 * h2 * r * x4 - 5 * h2 * r * y4 - h2 * x4 * y4 +
    5 * r ^ 4 * x4 - 5 * r ^ 4 * y4 - 15 * r ^ 2 * x4 + 15 * r ^ 2 * y4 + 4 * x4 - 4 * y4
  let rest := (-e1) * e2 * v 2 - e1 * c2 ^ 2 - 5 * e1 * v 2 + 4 * e2 * v 3 -
    4 * e2 * c2 * c3 + 20 * v 3 + 2 * c1 * c2 - 10 * c2 * c3
  let z4 := wu ^ 2 + 4 * v 4 * rest
  .letC z4 <| -- 0:z4, 1:z2, 2:z1, 3:z0, 4:dcl, 5:fr, 6:r, 7:h1, 8:h2, 9:x4, 10:y4
  let w0 := (v 7 - v 8) ^ 2
  .letC w0 <| -- 0:w0, 1:z4, 2:z2, 3:z1, 4:z0, 5:dcl, 6:fr, 7:r, 8:h1, 9:h2, 10:x4, 11:y4
  let w1 := v 0 * (2 * v 7 + v 8 + v 9)
  .letC w1 <| -- 0:w1, 1:w0, ..., 8:r, 9:h1, 10:h2, 11:x4, 12:y4
  let w2 := v 1 * ((v 8 + v 9) * (v 8 + v 10))
  .letC w2 <| -- 0:w2, 1:w1, 2:w0, ..., 7:dcl, 8:fr, 9:r, 10:h1, 11:h2, 12:x4, 13:y4
  let r := v 9; let h1 := v 10; let h2 := v 11; let x4 := v 12; let y4 := v 13
  let u1 := r + h1; let u2 := r + h2
  let g1x := h1 ^ 4 + 5 * r * h1 ^ 3 + (10 * r ^ 2 - 5) * h1 ^ 2 + (10 * r ^ 3 - 15 * r) * h1 +
    (5 * r ^ 4 - 15 * r ^ 2 + 4)
  let g1y := h2 ^ 4 + 5 * r * h2 ^ 3 + (10 * r ^ 2 - 5) * h2 ^ 2 + (10 * r ^ 3 - 15 * r) * h2 +
    (5 * r ^ 4 - 15 * r ^ 2 + 4)
  let b1sq := x4 + (r + u1) * ((r + u1) ^ 2 - r * u1 - 5)
  let d1sq := y4 + (r + u2) * ((r + u2) ^ 2 - r * u2 - 5)
  let a1 := g1x - b1sq * h1; let a2 := g1y - d1sq * h2
  let w3 := 2 * v 8 * (4 * v 8 + 2 * a1 * h1 + 2 * a2 * h2 + b1sq * h1 ^ 2 + d1sq * h2 ^ 2) +
    a1 * a2 * h1 * h2 - 2 * (u1 + u2) * ((u1 + u2) ^ 2 - u1 * u2 - 5) * v 7
  .letC w3 <| -- 0:w3..9:fr, 10:r, 11:h1, 12:h2, 13:x4, 14:y4
  let kx := quarticE ![1, 2 * v 10 + v 11, v 10 * (v 10 + v 11), v 13]
  .letC kx <| -- 0:kx, 1:w3, ..., 11:r, 12:h1, 13:h2, 14:x4, 15:y4
  let ky := quarticE ![1, 2 * v 11 + v 13, v 11 * (v 11 + v 13), v 15]
  .letC ky body
  -- inside body: 0:ky, 1:kx, 2:w3, 3:w2, 4:w1, 5:w0, 6:z4, 7:z2, 8:z1, 9:z0, 10:dcl, 11:fr,
  --              12:r, 13:h1, 14:h2, 15:x4, 16:y4

private def srRow4BodyTop3 : PCheck :=
  let v (k : ℕ) := PExpr.var k
  let X : Fin 4 → PExpr := ![1, 2 * v 12 + v 13, v 12 * (v 12 + v 13), v 15]
  let Y : Fin 4 → PExpr := ![1, 2 * v 12 + v 14, v 12 * (v 12 + v 14), v 16]
  let qx (p : PQ3) := PExpr.pq3 15 16 13 14 12 99 p
  let qy (p : PQ3) := PExpr.pq3 16 15 14 13 12 99 p
  .eqC (2 * v 9 * v 2 + v 6 * v 5)
       (8 * v 10 * biquadE 0 3 X Y + qx srRow4_qx03 * v 1 + qy srRow4_qx03 * v 0) <|
  .eqC (2 * v 8 * v 2 + v 6 * v 4)
       (8 * v 10 * biquadE 1 3 X Y + qx srRow4_qx13 * v 1 + qy srRow4_qx13 * v 0) <|
  .eqC (2 * v 7 * v 2 + v 6 * v 3)
       (8 * v 10 * biquadE 2 3 X Y + qx srRow4_qx23 * v 1 + qy srRow4_qx23 * v 0) .nil

private def srRow4Body33 : PCheck :=
  let v (k : ℕ) := PExpr.var k
  let X : Fin 4 → PExpr := ![1, 2 * v 12 + v 13, v 12 * (v 12 + v 13), v 15]
  let Y : Fin 4 → PExpr := ![1, 2 * v 12 + v 14, v 12 * (v 12 + v 14), v 16]
  let qx (p : PQ3) := PExpr.pq3 15 16 13 14 12 99 p
  let qy (p : PQ3) := PExpr.pq3 16 15 14 13 12 99 p
  .eqC (2 * v 6 * v 2)
       (16 * v 11 * v 10 * biquadE 3 3 X Y + qx srRow4_qx33 * v 1 + qy srRow4_qx33 * v 0) .nil

private theorem srRow4_chkTop3 :
    checkPCheck 31 [17, 9, 9, 3, 3] (srRow4WithDefs srRow4BodyTop3) = true := by
  decide +kernel

private theorem srRow4_chk33 :
    checkPCheck 39 [23, 9, 9, 3, 3] (srRow4WithDefs srRow4Body33) = true := by
  decide +kernel

set_option maxHeartbeats 2000000 in
-- Kronecker polynomial soundness instantiation for the 4 row-4 biquadratic identities
theorem j45_shared_root_deg2_case2b_row4_poly (r h₁ h₂ x₄ y₄ : ℚ) :
    let Fr : ℚ := j45Sr2Fr r
    let zc : Fin 4 → ℚ := j45Sr2ZVecC r h₁ h₂ x₄ y₄
    let wp : Fin 4 → ℚ := j45Sr2WPoly r h₁ h₂ x₄ y₄
    let lam_E1 : ℚ := 100 * Fr * (h₁ - h₂) ^ 2
    let X : Fin 4 → ℚ := j45Sr2X r h₁ x₄
    let Y : Fin 4 → ℚ := j45Sr2X r h₂ y₄
    rkummerQuarticR45 X = 0 → rkummerQuarticR45 Y = 0 →
    (20 * Fr * zc 0 * wp 3 + zc 3 * wp 0 = 40 * Fr * lam_E1 * rkummerBiquad45 0 3 X Y) ∧
    (20 * Fr * zc 1 * wp 3 + zc 3 * wp 1 = 40 * Fr * lam_E1 * rkummerBiquad45 1 3 X Y) ∧
    (20 * Fr * zc 2 * wp 3 + zc 3 * wp 2 = 40 * Fr * lam_E1 * rkummerBiquad45 2 3 X Y) ∧
    (2 * zc 3 * wp 3 = 40 * Fr * lam_E1 * rkummerBiquad45 3 3 X Y) := by
  dsimp only
  intro hKx hKy
  have hof : List.ofFn ![r, h₁, h₂, x₄, y₄] = [r, h₁, h₂, x₄, y₄] := rfl
  have hT := checkPCheck_sound (R := ℚ) 31 [17, 9, 9, 3, 3] rfl (by omega)
    (srRow4WithDefs srRow4BodyTop3) srRow4_chkTop3 ![r, h₁, h₂, x₄, y₄]
  have h3 := checkPCheck_sound (R := ℚ) 39 [23, 9, 9, 3, 3] rfl (by omega)
    (srRow4WithDefs srRow4Body33) srRow4_chk33 ![r, h₁, h₂, x₄, y₄]
  rw [hof] at hT h3
  set f_r : ℚ := r ^ 5 - 5 * r ^ 3 + 4 * r + 5
  set dcl : ℚ := f_r * (h₁ - h₂) ^ 2
  set c3 : ℚ := h₁ * r ^ 2 - h₂ * r ^ 2 - x₄ + y₄
  set c2 : ℚ := h₁ * r ^ 3 - 5 * h₁ * r - h₁ * y₄ - h₂ * r ^ 3 + 5 * h₂ * r +
    h₂ * x₄ + 3 * r * x₄ - 3 * r * y₄
  set c1 : ℚ := (-5) * h₁ * r ^ 2 + 2 * h₁ * r * y₄ + 4 * h₁ + 5 * h₂ * r ^ 2 -
    2 * h₂ * r * x₄ - 4 * h₂ - 3 * r ^ 2 * x₄ + 3 * r ^ 2 * y₄
  set e1 : ℚ := 4 * r + h₁ + h₂
  set e2 : ℚ := 6 * r ^ 2 + 3 * r * (h₁ + h₂) + h₁ * h₂
  set z0 : ℚ := c3 ^ 2
  set z1 : ℚ := 4 * dcl - 2 * c3 * c2 - e1 * z0
  set z2 : ℚ := c2 ^ 2 + 2 * c3 * c1 - e1 * z1 - e2 * z0
  set wu : ℚ :=
    h₁ ^ 2 * h₂ * r ^ 4 + 4 * h₁ ^ 2 * r ^ 5 - 5 * h₁ ^ 2 * r ^ 3 - h₁ ^ 2 * r ^ 2 * y₄ -
    h₁ * h₂ ^ 2 * r ^ 4 - h₁ * h₂ * r ^ 2 * x₄ + h₁ * h₂ * r ^ 2 * y₄ + 11 * h₁ * r ^ 6 -
    25 * h₁ * r ^ 4 - 4 * h₁ * r ^ 3 * x₄ - 4 * h₁ * r ^ 3 * y₄ + 21 * h₁ * r ^ 2 +
    5 * h₁ * r * x₄ + 5 * h₁ * r * y₄ + h₁ * x₄ * y₄ - 4 * h₂ ^ 2 * r ^ 5 + 5 * h₂ ^ 2 * r ^ 3 +
    h₂ ^ 2 * r ^ 2 * x₄ - 11 * h₂ * r ^ 6 + 25 * h₂ * r ^ 4 + 4 * h₂ * r ^ 3 * x₄ +
    4 * h₂ * r ^ 3 * y₄ - 21 * h₂ * r ^ 2 - 5 * h₂ * r * x₄ - 5 * h₂ * r * y₄ - h₂ * x₄ * y₄ +
    5 * r ^ 4 * x₄ - 5 * r ^ 4 * y₄ - 15 * r ^ 2 * x₄ + 15 * r ^ 2 * y₄ + 4 * x₄ - 4 * y₄
  set rest : ℚ := (-e1) * e2 * z0 - e1 * c2 ^ 2 - 5 * e1 * z0 + 4 * e2 * dcl -
    4 * e2 * c2 * c3 + 20 * dcl + 2 * c1 * c2 - 10 * c2 * c3
  set z4 : ℚ := wu ^ 2 + 4 * f_r * rest
  set w0 : ℚ := (h₁ - h₂) ^ 2
  set w1 : ℚ := w0 * (2 * r + h₁ + h₂)
  set w2 : ℚ := w0 * ((r + h₁) * (r + h₂))
  set u1 : ℚ := r + h₁; set u2 : ℚ := r + h₂
  set g1x : ℚ := h₁ ^ 4 + 5 * r * h₁ ^ 3 + (10 * r ^ 2 - 5) * h₁ ^ 2 + (10 * r ^ 3 - 15 * r) * h₁ +
    (5 * r ^ 4 - 15 * r ^ 2 + 4)
  set g1y : ℚ := h₂ ^ 4 + 5 * r * h₂ ^ 3 + (10 * r ^ 2 - 5) * h₂ ^ 2 + (10 * r ^ 3 - 15 * r) * h₂ +
    (5 * r ^ 4 - 15 * r ^ 2 + 4)
  set b1sq : ℚ := x₄ + (r + u1) * ((r + u1) ^ 2 - r * u1 - 5)
  set d1sq : ℚ := y₄ + (r + u2) * ((r + u2) ^ 2 - r * u2 - 5)
  set a1 : ℚ := g1x - b1sq * h₁; set a2 : ℚ := g1y - d1sq * h₂
  set w3 : ℚ := 2 * f_r * (4 * f_r + 2 * a1 * h₁ + 2 * a2 * h₂ + b1sq * h₁ ^ 2 + d1sq * h₂ ^ 2) +
    a1 * a2 * h₁ * h₂ - 2 * (u1 + u2) * ((u1 + u2) ^ 2 - u1 * u2 - 5) * dcl
  have hvec : ∀ (env : List ℚ) (ir ih ix : ℕ) (r' h' x' : ℚ),
      env.getD ir 0 = r' → env.getD ih 0 = h' → env.getD ix 0 = x' →
      (fun i : Fin 4 =>
        evalR env ((![1, 2 * .var ir + .var ih, .var ir * (.var ir + .var ih), .var ix] :
          Fin 4 → PExpr) i)) = j45Sr2X r' h' x' := by
    intro env ir ih ix r' h' x' hr hh hx
    funext i; fin_cases i
    · exact evalR_ofNat _ 1 |>.trans Nat.cast_one
    · change evalR env (2 * .var ir + .var ih) = 2 * r' + h'
      simp only [evalR_add, evalR_mul, evalR_var, evalR_ofNat, Nat.cast_ofNat, hr, hh]
    · change evalR env (.var ir * (.var ir + .var ih)) = r' * (r' + h')
      simp only [evalR_add, evalR_mul, evalR_var, hr, hh]
    · change evalR env (.var ix) = x'; simp only [evalR_var, hx]
  have hinst : ∀ {body : PCheck},
      evalPCheckR [r, h₁, h₂, x₄, y₄] (srRow4WithDefs body) →
      evalPCheckR [0, 0, w3, w2, w1, w0, z4, z2, z1, z0, dcl, f_r, r, h₁, h₂, x₄, y₄] body := by
    intro body h
    dsimp only [srRow4WithDefs, evalPCheckR] at h
    refine h f_r ?_ dcl ?_ z0 ?_ z1 ?_ z2 ?_ z4 ?_ w0 ?_ w1 ?_ w2 ?_ w3 ?_ 0 ?_ 0 ?_
    · simp only [evalR_add, evalR_sub, evalR_mul, evalR_pow, evalR_var, evalR_ofNat,
        List.getD_cons_zero, Nat.cast_ofNat, f_r]
    · simp only [evalR_sub, evalR_mul, evalR_pow, evalR_var,
        List.getD_cons_zero, List.getD_cons_succ, dcl]
    · simp only [evalR_add, evalR_sub, evalR_mul, evalR_pow, evalR_var,
        List.getD_cons_zero, List.getD_cons_succ, z0, c3]
    · simp only [evalR_add, evalR_sub, evalR_mul, evalR_pow, evalR_var, evalR_ofNat,
        List.getD_cons_zero, List.getD_cons_succ, Nat.cast_ofNat, z1, c3, c2, e1]
    · simp only [evalR_add, evalR_sub, evalR_mul, evalR_neg, evalR_pow, evalR_var, evalR_ofNat,
        List.getD_cons_zero, List.getD_cons_succ, Nat.cast_ofNat, z2, c3, c2, c1, e1, e2]
    · simp only [evalR_add, evalR_sub, evalR_mul, evalR_neg, evalR_pow, evalR_var, evalR_ofNat,
        List.getD_cons_zero, List.getD_cons_succ, Nat.cast_ofNat, z4, wu, rest, c3, c2, c1, e1, e2]
    · simp only [evalR_sub, evalR_pow, evalR_var, List.getD_cons_zero, List.getD_cons_succ, w0]
    · simp only [evalR_add, evalR_mul, evalR_var, evalR_ofNat,
        List.getD_cons_zero, List.getD_cons_succ, Nat.cast_ofNat, w1]
    · simp only [evalR_add, evalR_mul, evalR_var, List.getD_cons_zero, List.getD_cons_succ, w2]
    · simp only [evalR_add, evalR_sub, evalR_mul, evalR_pow, evalR_var, evalR_ofNat,
        List.getD_cons_zero, List.getD_cons_succ, Nat.cast_ofNat, w3, a1, a2, g1x, g1y, b1sq,
        d1sq, u1, u2]
    · rw [evalR_quarticE, hvec _ 10 11 13 r h₁ x₄ rfl rfl rfl, hKx]
    · rw [evalR_quarticE, hvec _ 11 13 15 r h₂ y₄ rfl rfl rfl, hKy]
  have hT' := hinst hT
  have h3' := hinst h3
  dsimp only [srRow4BodyTop3, evalPCheckR] at hT'
  dsimp only [srRow4Body33, evalPCheckR] at h3'
  rcases hT' with ⟨heq03, heq13, heq23, _⟩
  rcases h3' with ⟨heq33, _⟩
  have hXeq := hvec [0, 0, w3, w2, w1, w0, z4, z2, z1, z0, dcl, f_r, r, h₁, h₂, x₄, y₄]
    12 13 15 r h₁ x₄ rfl rfl rfl
  have hYeq := hvec [0, 0, w3, w2, w1, w0, z4, z2, z1, z0, dcl, f_r, r, h₁, h₂, x₄, y₄]
    12 14 16 r h₂ y₄ rfl rfl rfl
  simp only [evalR_add, evalR_mul, evalR_var, evalR_ofNat, evalR_biquadE,
    List.getD_cons_zero, List.getD_cons_succ, hXeq, hYeq, mul_zero, add_zero, Nat.cast_ofNat]
    at heq03 heq13 heq23 heq33
  have hZ0 : j45Sr2ZVecC r h₁ h₂ x₄ y₄ 0 = 25 * z0 := by
    have hc3 : j45Sr2C3 r h₁ h₂ x₄ y₄ = 5 * c3 := rfl
    have hz0 : z0 = c3 ^ 2 := rfl
    clear_value c3 z0
    simp only [j45Sr2ZVecC, Matrix.cons_val_zero, hc3, hz0]; ring
  have hZ1 : j45Sr2ZVecC r h₁ h₂ x₄ y₄ 1 = 25 * z1 := by
    have hc3 : j45Sr2C3 r h₁ h₂ x₄ y₄ = 5 * c3 := rfl
    have hc2 : j45Sr2C2 r h₁ h₂ x₄ y₄ = 5 * c2 := rfl
    have hfr : j45Sr2Fr r = 5 * f_r := rfl
    have he1 : 2 * r + (r + h₁) + (r + h₂) = e1 := by dsimp only [e1]; ring
    have hdcl : f_r * (h₁ - h₂) ^ 2 = dcl := rfl
    have hz0 : z0 = c3 ^ 2 := rfl
    have hz1 : z1 = 4 * dcl - 2 * c3 * c2 - e1 * z0 := rfl
    clear_value f_r dcl c3 c2 e1 z0 z1
    simp only [j45Sr2ZVecC, Matrix.cons_val_one, Matrix.cons_val_zero, hc3, hc2, hfr, he1, hz1, hz0]
    linear_combination 100 * hdcl
  have hZ2 : j45Sr2ZVecC r h₁ h₂ x₄ y₄ 2 = 25 * z2 := by
    have hc3 : j45Sr2C3 r h₁ h₂ x₄ y₄ = 5 * c3 := rfl
    have hc2 : j45Sr2C2 r h₁ h₂ x₄ y₄ = 5 * c2 := rfl
    have hc1 : j45Sr2C1 r h₁ h₂ x₄ y₄ = 5 * c1 := rfl
    have hfr : j45Sr2Fr r = 5 * f_r := rfl
    have he1 : 2 * r + (r + h₁) + (r + h₂) = e1 := by dsimp only [e1]; ring
    have he2 : r ^ 2 + 2 * r * (r + h₁ + (r + h₂)) + (r + h₁) * (r + h₂) = e2 := by
      dsimp only [e2]; ring
    have hdcl : f_r * (h₁ - h₂) ^ 2 = dcl := rfl
    have hz0 : z0 = c3 ^ 2 := rfl
    have hz1 : z1 = 4 * dcl - 2 * c3 * c2 - e1 * z0 := rfl
    have hz2 : z2 = c2 ^ 2 + 2 * c3 * c1 - e1 * z1 - e2 * z0 := rfl
    clear_value f_r dcl c3 c2 c1 e1 e2 z0 z1 z2
    simp only [j45Sr2ZVecC, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
      hc3, hc2, hc1, hfr, he1, he2, hz2, hz1, hz0]
    linear_combination -100 * e1 * hdcl
  have hZ3 : j45Sr2ZVecC r h₁ h₂ x₄ y₄ 3 = 625 * z4 := by
    have hc3 : j45Sr2C3 r h₁ h₂ x₄ y₄ = 5 * c3 := rfl
    have hc2 : j45Sr2C2 r h₁ h₂ x₄ y₄ = 5 * c2 := rfl
    have hc1 : j45Sr2C1 r h₁ h₂ x₄ y₄ = 5 * c1 := rfl
    have hfr : j45Sr2Fr r = 5 * f_r := rfl
    have he1 : 2 * r + (r + h₁) + (r + h₂) = e1 := by dsimp only [e1]; ring
    have he2 : r ^ 2 + 2 * r * (r + h₁ + (r + h₂)) + (r + h₁) * (r + h₂) = e2 := by
      dsimp only [e2]; ring
    have hdcl : f_r * (h₁ - h₂) ^ 2 = dcl := rfl
    have hWu : j45Sr2Wu r h₁ h₂ x₄ y₄ = 25 * wu := by simp only [j45Sr2Wu, wu]; ring
    have hz0 : z0 = c3 ^ 2 := rfl
    have hrest : rest = (-e1) * e2 * z0 - e1 * c2 ^ 2 - 5 * e1 * z0 + 4 * e2 * dcl -
        4 * e2 * c2 * c3 + 20 * dcl + 2 * c1 * c2 - 10 * c2 * c3 := rfl
    have hz4 : z4 = wu ^ 2 + 4 * f_r * rest := rfl
    clear_value f_r dcl c3 c2 c1 e1 e2 z0 wu rest z4
    simp only [j45Sr2ZVecC, Matrix.cons_val_three, Matrix.tail_cons, Matrix.head_cons,
      hc3, hc2, hc1, hfr, he1, he2, hWu, hz4, hrest, hz0]
    linear_combination (10000 * e2 * f_r + 50000 * f_r) * hdcl
  have hW0 : j45Sr2WPoly r h₁ h₂ x₄ y₄ 0 = 20 * f_r * w0 := by
    have hfr : j45Sr2Fr r = 5 * f_r := rfl
    have hw0 : w0 = (h₁ - h₂) ^ 2 := rfl
    clear_value f_r w0
    simp only [j45Sr2WPoly, Matrix.cons_val_zero, hfr, hw0]; ring
  have hW1 : j45Sr2WPoly r h₁ h₂ x₄ y₄ 1 = 20 * f_r * w1 := by
    have hfr : j45Sr2Fr r = 5 * f_r := rfl
    have hw0 : w0 = (h₁ - h₂) ^ 2 := rfl
    have hw1 : w1 = w0 * (2 * r + h₁ + h₂) := rfl
    clear_value f_r w0 w1
    simp only [j45Sr2WPoly, Matrix.cons_val_one, Matrix.cons_val_zero, hfr, hw1, hw0]; ring
  have hW2 : j45Sr2WPoly r h₁ h₂ x₄ y₄ 2 = 20 * f_r * w2 := by
    have hfr : j45Sr2Fr r = 5 * f_r := rfl
    have hw0 : w0 = (h₁ - h₂) ^ 2 := rfl
    have hw2 : w2 = w0 * ((r + h₁) * (r + h₂)) := rfl
    clear_value f_r w0 w2
    simp only [j45Sr2WPoly, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, hfr, hw2, hw0]
    ring
  have hW3 : j45Sr2WPoly r h₁ h₂ x₄ y₄ 3 = 10 * w3 := by
    have hfr : j45Sr2Fr r = 5 * f_r := rfl
    have hg1x : j45Sr2G1 r h₁ = 5 * g1x := rfl
    have hg1y : j45Sr2G1 r h₂ = 5 * g1y := rfl
    have hb : 5 * (x₄ + (r + u1) * ((r + u1) ^ 2 - r * u1 - 5)) = 5 * b1sq := rfl
    have hd : 5 * (y₄ + (r + u2) * ((r + u2) ^ 2 - r * u2 - 5)) = 5 * d1sq := rfl
    have hdcl : f_r * (h₁ - h₂) ^ 2 = dcl := rfl
    have ha1 : a1 = g1x - b1sq * h₁ := rfl
    have ha2 : a2 = g1y - d1sq * h₂ := rfl
    have hu1 : r + h₁ = u1 := rfl
    have hu2 : r + h₂ = u2 := rfl
    have hw3 : w3 = 2 * f_r * (4 * f_r + 2 * a1 * h₁ + 2 * a2 * h₂ + b1sq * h₁ ^ 2 +
        d1sq * h₂ ^ 2) + a1 * a2 * h₁ * h₂ -
        2 * (u1 + u2) * ((u1 + u2) ^ 2 - u1 * u2 - 5) * dcl := rfl
    clear_value f_r dcl g1x g1y b1sq d1sq a1 a2 u1 u2 w3
    simp only [j45Sr2WPoly, Matrix.cons_val_three, Matrix.tail_cons, Matrix.head_cons,
      hfr, hg1x, hg1y, hu1, hu2, hb, hd, hw3, ha1, ha2]
    linear_combination -20 * (u1 + u2) * ((u1 + u2) ^ 2 - u1 * u2 - 5) * hdcl
  have hLam : 100 * j45Sr2Fr r * w0 = 500 * dcl := by
    have hfr : j45Sr2Fr r = 5 * f_r := rfl
    have hw0 : w0 = (h₁ - h₂) ^ 2 := rfl
    have hdcl : f_r * (h₁ - h₂) ^ 2 = dcl := rfl
    clear_value f_r dcl w0
    rw [hfr, hw0]; linear_combination 500 * hdcl
  have hFr : j45Sr2Fr r = 5 * f_r := rfl
  clear_value f_r dcl z0 z1 z2 z4 w0 w1 w2 w3
  rw [hZ0, hZ1, hZ2, hZ3, hW0, hW1, hW2, hW3, hLam, hFr]
  exact ⟨by linear_combination 12500 * f_r * heq03,
         by linear_combination 12500 * f_r * heq13,
         by linear_combination 12500 * f_r * heq23,
         by linear_combination 6250 * heq33⟩

end SingmastersConjecture
