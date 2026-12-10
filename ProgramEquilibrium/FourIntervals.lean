module

public import ProgramEquilibrium.CachedReplay
import all Init.Data.Array.Basic

/-! # Finite witnesses for the seven four-player price intervals

The arrays list the four integer residuals at each pure routing, in lexicographic
order of the row choices. Each tree specifies two endpoints of a row and gives
separators for its terminal cells. The kernel checks the starting residuals against
the first-hit systems and checks every leaf inequality after integer midpoint replay.
The last two upper bounds have shorter proofs from source cuts.
-/

@[expose] public section
namespace ProgramEquilibrium.FourCensus

set_option maxHeartbeats 3000000
set_option maxRecDepth 16384
set_option Elab.async false

private def w1ff (idx : ℕ) : V → ℕ := (#[
  ![1, 0, 0, 0],
  ![0, 1, 0, 0],
  ![0, 0, 1, 0],
  ![0, 0, 0, 1],
  ![68778125, 68778125, 22116031, 50549594],
  ![1106624371, 1041369379, 572460473, 908148902],
  ![37826253, 33351877, 39924995, 48806250],
  ![1990758631534, 1292263305966, 1006527003125, 1613481637500],
  ![1956331730, 2051322497, 2474673898, 3070862500],
  ![9902714843750, 18937710047873, 6986575124002, 16972265012500],
  ![1493391056, 1485641232, 1482613957, 2089806880],
  ![252420608231, 89653212144, 130612930000, 221403484000],
  ![31812260979, 36630192146, 0, 41767787500],
  ![4438039504, 5312012048, 5653407573, 7649044000],
  ![6346940848, 7706606027, 0, 9471200000],
  ![54471, 0, 0, 83632],
  ![367555066353, 260947140625, 309517133647, 473293168750],
  ![275615447017, 364708752983, 205119984375, 385098156250],
  ![1292263305966, 1990758631534, 1006527003125, 1613481637500],
  ![21734434378694, 11373309615625, 14043285458806, 17874581537500],
  ![1485641232, 1493391056, 1482613957, 2089806880],
  ![3188848150, 1516333097, 0, 2733108128],
  ![89653212144, 252420608231, 130612930000, 221403484000],
  ![5312012048, 4438039504, 5653407573, 7649044000],
  ![48995089081, 16549976544, 0, 53365400000],
  ![1545354996, 4513923129, 0, 5402200000],
  ![13742768760121, 9300376069318, 6118544369034, 15214676456250],
  ![810483035831, 1605943133647, 1151946964897, 1567542868750],
  ![1471618815625, 2869938949787, 1779601862713, 3530926331250],
  ![140003125, 109513169, 157861831, 178956250],
  ![209874391, 191976887, 227733097, 276568750],
  ![510109495028, 5219050058461, 1992256874698, 5616706505824]])[idx]!
private def t1ff : Cert :=
  .split 2 1 3
    (.split 2 0 3
      (.leaf (w1ff 4))
      (.split 2 0 1
        (.leaf (w1ff 5))
        (.split 1 2 3
          (.leaf (w1ff 6))
          (.split 1 0 3
            (.split 0 2 3
              (.split 0 1 3
                (.leaf (w1ff 1))
                (.split 0 1 2
                  (.leaf (w1ff 1))
                  (.split 1 0 2
                    (.split 2 0 3
                      (.leaf (w1ff 7))
                      (.split 2 0 1
                        (.leaf (w1ff 7))
                        (.split 1 2 3
                          (.leaf (w1ff 8))
                          (.split 0 1 3
                            (.leaf (w1ff 9))
                            (.split 0 1 2
                              (.leaf (w1ff 9))
                              (.split 1 0 2
                                (.split 2 0 3
                                  (.split 1 2 3
                                    (.split 0 1 3
                                      (.split 1 0 3
                                        (.split 2 1 3
                                          (.split 2 0 3
                                            (.split 1 2 3
                                              (.split 0 2 3
                                                (.split 0 1 3
                                                  (.split 1 0 3
                                                    (.split 2 1 3
                                                      (.split 2 0 3
                                                        (.split 1 2 3
                                                          (.split 0 2 3
                                                            (.split 0 1 3
                                                              (.leaf (w1ff 10))
                                                              (.leaf (w1ff 11)))
                                                            (.leaf (w1ff 11)))
                                                          (.leaf (w1ff 12)))
                                                        (.leaf (w1ff 13)))
                                                      (.leaf (w1ff 13)))
                                                    (.leaf (w1ff 14)))
                                                  (.leaf (w1ff 15)))
                                                (.leaf (w1ff 11)))
                                              (.leaf (w1ff 12)))
                                            (.leaf (w1ff 13)))
                                          (.leaf (w1ff 8)))
                                        (.leaf (w1ff 3)))
                                      (.leaf (w1ff 3)))
                                    (.leaf (w1ff 3)))
                                  (.leaf (w1ff 3)))
                                (.leaf (w1ff 8))))))))
                    (.leaf (w1ff 6)))))
              (.leaf (w1ff 16)))
            (.leaf (w1ff 17))))))
    (.split 2 0 3
      (.split 1 2 3
        (.split 1 0 3
          (.leaf (w1ff 0))
          (.split 1 0 2
            (.leaf (w1ff 7))
            (.split 0 2 3
              (.leaf (w1ff 2))
              (.split 0 1 3
                (.split 2 0 1
                  (.split 0 1 2
                    (.split 2 1 3
                      (.leaf (w1ff 18))
                      (.split 1 0 3
                        (.leaf (w1ff 19))
                        (.split 1 0 2
                          (.leaf (w1ff 19))
                          (.split 0 2 3
                            (.leaf (w1ff 8))
                            (.split 2 0 1
                              (.split 0 1 2
                                (.split 2 1 3
                                  (.split 1 0 3
                                    (.split 0 2 3
                                      (.split 2 0 3
                                        (.split 0 1 3
                                          (.split 2 1 3
                                            (.split 1 2 3
                                              (.split 1 0 3
                                                (.split 0 2 3
                                                  (.split 2 0 3
                                                    (.split 0 1 3
                                                      (.split 2 1 3
                                                        (.split 1 2 3
                                                          (.split 1 0 3
                                                            (.split 0 2 3
                                                              (.leaf (w1ff 20))
                                                              (.leaf (w1ff 21)))
                                                            (.leaf (w1ff 22)))
                                                          (.leaf (w1ff 9)))
                                                        (.leaf (w1ff 23)))
                                                      (.leaf (w1ff 24)))
                                                    (.leaf (w1ff 23)))
                                                  (.leaf (w1ff 12)))
                                                (.leaf (w1ff 25)))
                                              (.leaf (w1ff 9)))
                                            (.leaf (w1ff 23)))
                                          (.leaf (w1ff 3)))
                                        (.leaf (w1ff 3)))
                                      (.leaf (w1ff 3)))
                                    (.leaf (w1ff 3)))
                                  (.leaf (w1ff 3)))
                                (.leaf (w1ff 8)))
                              (.leaf (w1ff 17)))))))
                    (.leaf (w1ff 8)))
                  (.leaf (w1ff 18)))
                (.leaf (w1ff 26))))))
        (.split 1 0 3
          (.leaf (w1ff 5))
          (.split 1 0 2
            (.leaf (w1ff 5))
            (.split 0 2 3
              (.leaf (w1ff 27))
              (.leaf (w1ff 28))))))
      (.split 2 0 1
        (.leaf (w1ff 29))
        (.split 1 2 3
          (.leaf (w1ff 30))
          (.split 1 0 3
            (.split 0 2 3
              (.split 0 1 3
                (.leaf (w1ff 18))
                (.leaf (w1ff 13)))
              (.leaf (w1ff 6)))
            (.leaf (w1ff 31))))))
private def cs1ff : Choices := ![[1, 2, 3], [0, 2, 3], [0, 1, 3], [3]]
private def data1ff : Array Residuals := #[
  ⟨11456, 5206, -10158, -10158⟩,
  ⟨5206, 11456, -10158, -10158⟩,
  ⟨-1044, -1044, -10158, -783⟩,
  ⟨5206, 5206, 5206, -11851⟩,
  ⟨-10158, 11456, 5206, -10158⟩,
  ⟨-13544, -1044, 5206, 8331⟩,
  ⟨-1044, 5206, -13544, 8331⟩,
  ⟨-13544, 11456, -13544, 11456⟩,
  ⟨-13544, -1044, -13544, 17706⟩,
  ⟨11456, -10158, 5206, -10158⟩,
  ⟨5206, 5206, 5206, -11851⟩,
  ⟨-1044, -13544, 5206, 8331⟩,
  ⟨5206, -10158, 11456, -10158⟩,
  ⟨-10158, 5206, 11456, -10158⟩,
  ⟨-13544, -13544, 11456, 11456⟩,
  ⟨-1044, -10158, -1044, -783⟩,
  ⟨-13544, 5206, -1044, 8331⟩,
  ⟨-13544, -13544, -1044, 17706⟩,
  ⟨11456, -13544, -13544, 11456⟩,
  ⟨5206, -1044, -13544, 8331⟩,
  ⟨-1044, -13544, -13544, 17706⟩,
  ⟨5206, -13544, -1044, 8331⟩,
  ⟨-10158, -1044, -1044, -783⟩,
  ⟨-13544, -13544, -1044, 17706⟩,
  ⟨-1044, -13544, -13544, 17706⟩,
  ⟨-13544, -1044, -13544, 17706⟩,
  ⟨-13544, -13544, -13544, 23956⟩]

private theorem positive1ff : positiveCorners cs1ff (rootMenu 0x1ff) := by decide +kernel
private theorem initial1ff : Matches cs1ff (rootMenu 0x1ff) (1693/3125) 25000 (table cs1ff data1ff) := by
  apply matches_of_check
  decide +kernel
private theorem layout1ff : validLayout cs1ff data1ff.size := by decide +kernel
private theorem replay1ff : t1ff.cached cs1ff data1ff := by decide +kernel

private theorem up1ff : price 0x1ff ≤ ((1693/3125 : ℚ) : ℝ) :=
  price_upper_of_check 0x1ff cs1ff (1693/3125) t1ff (by decide +kernel) (by decide +kernel)
    positive1ff (Cert.check_of_replay t1ff (scale := 25000) (by norm_num) initial1ff
      (Cert.replay_of_cached t1ff layout1ff (fun _ _ _ ↦ rfl) replay1ff))

private def w27f (idx : ℕ) : V → ℕ := (#[
  ![1, 0, 0, 0],
  ![0, 1, 0, 0],
  ![0, 0, 1, 0],
  ![0, 0, 0, 1],
  ![0, 68045910684, 129765278632, 129770483013]])[idx]!
private def t27f : Cert :=
  .leaf (w27f 4)
private def cs27f : Choices := ![[1, 2, 3], [0, 2, 3], [0], [0]]
private def data27f : Array Residuals := #[
  ⟨733416, 333416, -349938, -349938⟩,
  ⟨533416, 333416, 233416, -408261⟩,
  ⟨533416, 333416, -408261, 233416⟩,
  ⟨733416, -349938, 333416, -349938⟩,
  ⟨533416, -349938, 533416, -349938⟩,
  ⟨533416, -349938, 233416, -49938⟩,
  ⟨733416, -349938, -349938, 333416⟩,
  ⟨533416, -349938, -49938, 233416⟩,
  ⟨533416, -349938, -349938, 533416⟩]

private theorem positive27f : positiveCorners cs27f (rootMenu 0x27f) := by decide +kernel
private theorem initial27f : Matches cs27f (rootMenu 0x27f) (58323/100000) 800000 (table cs27f data27f) := by
  apply matches_of_check
  decide +kernel
private theorem layout27f : validLayout cs27f data27f.size := by decide +kernel
private theorem replay27f : t27f.cached cs27f data27f := by decide +kernel

private theorem up27f : price 0x27f ≤ ((58323/100000 : ℚ) : ℝ) :=
  price_upper_of_check 0x27f cs27f (58323/100000) t27f (by decide +kernel) (by decide +kernel)
    positive27f (Cert.check_of_replay t27f (scale := 800000) (by norm_num) initial27f
      (Cert.replay_of_cached t27f layout27f (fun _ _ _ ↦ rfl) replay27f))

private def w2df (idx : ℕ) : V → ℕ := (#[
  ![1, 0, 0, 0],
  ![0, 1, 0, 0],
  ![0, 0, 1, 0],
  ![0, 0, 0, 1],
  ![0, 60473065663, 61948684337, 127159200000],
  ![0, 11166995571, 16776504429, 25951700000],
  ![0, 0, 75835, 299328],
  ![0, 312484221528, 602528475599, 958263183104],
  ![0, 2484507132, 3666222641, 6030374928],
  ![0, 5725560015, 8475312280, 13934448012],
  ![0, 33178887852, 21905095949, 51207437544],
  ![0, 4067634193147, 655857303896, 5982026450688],
  ![0, 137258286695, 16066843648, 192143002112],
  ![0, 193982677055, 130765987161, 318605866836],
  ![0, 337424051457, 334350026173, 575355337896],
  ![0, 308505398603, 820187016131, 1218213388424],
  ![0, 44504193590241, 74918921724384, 118449060384896],
  ![0, 5275269121546192, 9028263067515165, 14156670734579712],
  ![0, 3709254628798624, 6367457488022303, 9954730968059904],
  ![0, 13204047637303, 7466024813999, 17873612665728],
  ![0, 4940521972976, 7381082881961, 11815679087616],
  ![0, 718905783240, 1094776679009, 1676009760000],
  ![0, 81756147200168, 144881081242273, 224856849861888],
  ![0, 215500600046144, 363739179757809, 567044195067904],
  ![0, 287676399332577, 318717362375520, 789869055273568],
  ![0, 7216616694712, 12579500053259, 19152560749312],
  ![0, 3829257172248, 6378388301883, 9591829987328],
  ![0, 89560122168, 141075794805, 192033796024],
  ![0, 36476896187, 89799816313, 118380600000],
  ![0, 478412287505, 382761299467, 625198837896],
  ![0, 1368999842174169, 797669701775424, 2153660205328384],
  ![0, 3124442259934553, 1888948719565632, 4954570144158720],
  ![0, 3162220917631499, 1829048124785344, 4948573692770304],
  ![0, 14267451271061, 7112129690796, 21721357249536],
  ![0, 1304325427392587, 775697928033472, 2045999905585152],
  ![0, 333463531, 0, 832206272],
  ![0, 3175261902754, 1810755796051, 4911641991360],
  ![0, 344661216772, 148219478123, 427189927520],
  ![0, 426877085991, 182113745127, 596369674736],
  ![0, 44119391054, 32627538551, 65731556316],
  ![0, 292120176056, 65020974995, 332841037896]])[idx]!
private def t2df : Cert :=
  .split 2 0 1
    (.split 1 0 2
      (.split 0 2 3
        (.split 0 1 3
          (.split 2 0 1
            (.split 1 0 2
              (.split 0 2 3
                (.leaf (w2df 4))
                (.leaf (w2df 3)))
              (.split 0 2 3
                (.leaf (w2df 5))
                (.split 0 1 3
                  (.split 0 1 2
                    (.split 2 0 1
                      (.split 1 0 2
                        (.leaf (w2df 3))
                        (.split 0 2 3
                          (.split 0 1 3
                            (.split 2 0 1
                              (.leaf (w2df 6))
                              (.split 1 0 2
                                (.leaf (w2df 4))
                                (.leaf (w2df 7))))
                            (.leaf (w2df 3)))
                          (.leaf (w2df 3))))
                      (.split 1 0 2
                        (.leaf (w2df 4))
                        (.split 0 2 3
                          (.split 0 1 3
                            (.split 2 0 1
                              (.split 1 0 2
                                (.leaf (w2df 4))
                                (.split 0 2 3
                                  (.leaf (w2df 8))
                                  (.leaf (w2df 3))))
                              (.leaf (w2df 8)))
                            (.leaf (w2df 3)))
                          (.leaf (w2df 3)))))
                    (.leaf (w2df 9)))
                  (.leaf (w2df 3)))))
            (.split 1 0 2
              (.split 0 2 3
                (.split 0 1 3
                  (.leaf (w2df 10))
                  (.split 0 1 2
                    (.leaf (w2df 10))
                    (.split 2 0 1
                      (.leaf (w2df 4))
                      (.split 1 0 2
                        (.split 0 1 3
                          (.split 2 0 1
                            (.leaf (w2df 11))
                            (.leaf (w2df 12)))
                          (.leaf (w2df 3)))
                        (.split 0 1 3
                          (.split 2 0 1
                            (.leaf (w2df 4))
                            (.split 1 0 2
                              (.split 0 2 3
                                (.split 0 1 3
                                  (.leaf (w2df 13))
                                  (.leaf (w2df 3)))
                                (.leaf (w2df 3)))
                              (.leaf (w2df 5))))
                          (.leaf (w2df 3)))))))
                (.leaf (w2df 4)))
              (.leaf (w2df 14))))
          (.leaf (w2df 3)))
        (.leaf (w2df 3)))
      (.split 0 2 3
        (.split 0 1 3
          (.split 2 0 1
            (.split 1 0 2
              (.split 0 2 3
                (.leaf (w2df 2))
                (.split 0 1 3
                  (.split 0 1 2
                    (.split 2 0 1
                      (.leaf (w2df 15))
                      (.split 1 0 2
                        (.split 0 2 3
                          (.split 0 1 3
                            (.split 2 0 1
                              (.split 1 0 2
                                (.split 0 2 3
                                  (.split 0 1 3
                                    (.split 2 0 1
                                      (.split 1 0 2
                                        (.split 0 2 3
                                          (.leaf (w2df 2))
                                          (.split 0 1 2
                                            (.split 2 0 1
                                              (.split 1 0 2
                                                (.split 0 2 3
                                                  (.leaf (w2df 16))
                                                  (.leaf (w2df 3)))
                                                (.split 0 2 3
                                                  (.split 0 1 3
                                                    (.split 2 0 1
                                                      (.leaf (w2df 15))
                                                      (.split 1 0 2
                                                        (.leaf (w2df 17))
                                                        (.leaf (w2df 18))))
                                                    (.leaf (w2df 7)))
                                                  (.leaf (w2df 3))))
                                              (.split 1 0 2
                                                (.leaf (w2df 19))
                                                (.split 0 2 3
                                                  (.leaf (w2df 20))
                                                  (.leaf (w2df 4)))))
                                            (.leaf (w2df 21))))
                                        (.split 0 2 3
                                          (.leaf (w2df 2))
                                          (.split 0 1 2
                                            (.split 2 0 1
                                              (.leaf (w2df 22))
                                              (.leaf (w2df 23)))
                                            (.leaf (w2df 2)))))
                                      (.leaf (w2df 14)))
                                    (.leaf (w2df 24)))
                                  (.leaf (w2df 24)))
                                (.split 0 2 3
                                  (.leaf (w2df 25))
                                  (.leaf (w2df 7))))
                              (.leaf (w2df 14)))
                            (.leaf (w2df 4)))
                          (.leaf (w2df 3)))
                        (.leaf (w2df 26))))
                    (.leaf (w2df 27)))
                  (.leaf (w2df 4))))
              (.leaf (w2df 28)))
            (.leaf (w2df 29)))
          (.leaf (w2df 3)))
        (.leaf (w2df 3))))
    (.split 1 0 2
      (.split 0 2 3
        (.split 0 1 3
          (.split 2 0 1
            (.split 1 0 2
              (.split 0 2 3
                (.split 0 1 3
                  (.leaf (w2df 1))
                  (.split 0 1 2
                    (.leaf (w2df 1))
                    (.split 2 0 1
                      (.split 1 0 2
                        (.leaf (w2df 12))
                        (.split 0 1 3
                          (.split 2 0 1
                            (.split 1 0 2
                              (.split 0 2 3
                                (.split 0 1 3
                                  (.split 2 0 1
                                    (.split 1 0 2
                                      (.split 0 2 3
                                        (.split 0 1 3
                                          (.leaf (w2df 1))
                                          (.split 0 1 2
                                            (.leaf (w2df 19))
                                            (.split 2 0 1
                                              (.split 1 0 2
                                                (.split 0 1 3
                                                  (.leaf (w2df 30))
                                                  (.leaf (w2df 3)))
                                                (.leaf (w2df 31)))
                                              (.split 1 0 2
                                                (.split 0 1 3
                                                  (.split 2 0 1
                                                    (.leaf (w2df 32))
                                                    (.leaf (w2df 33)))
                                                  (.leaf (w2df 3)))
                                                (.split 0 1 3
                                                  (.leaf (w2df 34))
                                                  (.leaf (w2df 4)))))))
                                        (.leaf (w2df 35)))
                                      (.leaf (w2df 14)))
                                    (.split 1 0 2
                                      (.split 0 2 3
                                        (.split 0 1 3
                                          (.leaf (w2df 1))
                                          (.split 0 1 2
                                            (.leaf (w2df 1))
                                            (.split 2 0 1
                                              (.split 1 0 2
                                                (.leaf (w2df 33))
                                                (.leaf (w2df 36)))
                                              (.leaf (w2df 36)))))
                                        (.leaf (w2df 30)))
                                      (.leaf (w2df 10))))
                                  (.leaf (w2df 24)))
                                (.leaf (w2df 4)))
                              (.leaf (w2df 14)))
                            (.split 1 0 2
                              (.split 0 2 3
                                (.split 0 1 3
                                  (.leaf (w2df 37))
                                  (.leaf (w2df 30)))
                                (.leaf (w2df 4)))
                              (.leaf (w2df 10))))
                          (.leaf (w2df 3))))
                      (.split 1 0 2
                        (.leaf (w2df 12))
                        (.leaf (w2df 38))))))
                (.leaf (w2df 35)))
              (.leaf (w2df 39)))
            (.leaf (w2df 40)))
          (.leaf (w2df 3)))
        (.leaf (w2df 3)))
      (.leaf (w2df 29)))
private def cs2df : Choices := ![[1, 2, 3], [0, 2], [0, 1], [0]]
private def data2df : Array Residuals := #[
  ⟨758712, 358712, -330966, -330966⟩,
  ⟨558712, 558712, -330966, -330966⟩,
  ⟨558712, 358712, 258712, -386127⟩,
  ⟨-30966, 558712, 258712, -330966⟩,
  ⟨758712, -330966, 358712, -330966⟩,
  ⟨558712, 258712, 358712, -386127⟩,
  ⟨558712, -330966, 558712, -330966⟩,
  ⟨-30966, 258712, 558712, -330966⟩,
  ⟨758712, -330966, -330966, 358712⟩,
  ⟨558712, -30966, -330966, 258712⟩,
  ⟨558712, -330966, -30966, 258712⟩,
  ⟨-30966, -30966, -30966, -30966⟩]

private theorem positive2df : positiveCorners cs2df (rootMenu 0x2df) := by decide +kernel
private theorem initial2df : Matches cs2df (rootMenu 0x2df) (55161/100000) 800000 (table cs2df data2df) := by
  apply matches_of_check
  decide +kernel
private theorem layout2df : validLayout cs2df data2df.size := by decide +kernel
private theorem replay2df : t2df.cached cs2df data2df := by decide +kernel

private theorem up2df : price 0x2df ≤ ((55161/100000 : ℚ) : ℝ) :=
  price_upper_of_check 0x2df cs2df (55161/100000) t2df (by decide +kernel) (by decide +kernel)
    positive2df (Cert.check_of_replay t2df (scale := 800000) (by norm_num) initial2df
      (Cert.replay_of_cached t2df layout2df (fun _ _ _ ↦ rfl) replay2df))

private def w2fd (idx : ℕ) : V → ℕ := (#[
  ![1, 0, 0, 0],
  ![0, 1, 0, 0],
  ![0, 0, 1, 0],
  ![0, 0, 0, 1],
  ![1366666631680992, 91533818713051963, 401583798858154132, 319857013187654132],
  ![0, 72406953399, 576237285364, 583847000000],
  ![0, 4889256509, 14279180991, 16732200000],
  ![0, 3929378666341, 12655117800344, 11356785838336],
  ![0, 113379082019, 70430921638, 60280960624],
  ![0, 2403353657557, 7267702710680, 6548873892224],
  ![0, 7439855913751, 21498398917112, 19337467253888],
  ![0, 60082812593093, 51887372515168, 103128366690048],
  ![0, 2221389371293, 7223642897720, 6176373919168],
  ![0, 1275672079081, 3561575278752, 3172998789632],
  ![0, 12173312400271, 32595551286432, 29738091117056],
  ![0, 46769849314119, 121146659690176, 112604199111680],
  ![0, 4250704014751, 11036580037065, 10160597073440],
  ![0, 1028602700520609, 823038254247616, 1656352901068800],
  ![0, 365897005217, 1011368122720, 936324544000],
  ![0, 32295890138965, 84825103344828, 78175288847744],
  ![0, 555944018527, 1367874681716, 1274749756736],
  ![0, 713298327387, 1733884415008, 1634159092224],
  ![0, 299823937847, 621390264357, 607225456216],
  ![0, 2024254625305, 5340434398760, 4688169919168],
  ![0, 113856944287, 81507088228, 154277026440]])[idx]!
private def t2fd : Cert :=
  .split 2 0 1
    (.split 1 2 3
      (.leaf (w2fd 2))
      (.split 1 0 3
        (.split 0 1 3
          (.leaf (w2fd 4))
          (.leaf (w2fd 5)))
        (.leaf (w2fd 6))))
    (.split 1 2 3
      (.leaf (w2fd 2))
      (.split 1 0 3
        (.split 0 1 3
          (.split 1 0 2
            (.split 2 0 1
              (.split 1 2 3
                (.leaf (w2fd 2))
                (.split 0 1 3
                  (.leaf (w2fd 1))
                  (.split 1 0 2
                    (.split 2 0 1
                      (.leaf (w2fd 7))
                      (.split 1 2 3
                        (.split 0 1 3
                          (.leaf (w2fd 8))
                          (.split 1 0 3
                            (.split 2 0 1
                              (.leaf (w2fd 9))
                              (.split 1 2 3
                                (.leaf (w2fd 10))
                                (.split 0 1 3
                                  (.leaf (w2fd 10))
                                  (.leaf (w2fd 5)))))
                            (.leaf (w2fd 11))))
                        (.leaf (w2fd 11))))
                    (.leaf (w2fd 12)))))
              (.split 1 2 3
                (.leaf (w2fd 2))
                (.split 0 1 3
                  (.leaf (w2fd 1))
                  (.split 1 0 2
                    (.split 2 0 1
                      (.split 1 2 3
                        (.split 0 1 3
                          (.leaf (w2fd 1))
                          (.split 1 0 3
                            (.split 2 0 1
                              (.split 1 2 3
                                (.leaf (w2fd 13))
                                (.split 0 1 3
                                  (.split 1 0 2
                                    (.split 2 0 1
                                      (.split 1 2 3
                                        (.leaf (w2fd 14))
                                        (.leaf (w2fd 15)))
                                      (.split 1 2 3
                                        (.split 0 1 3
                                          (.leaf (w2fd 1))
                                          (.split 1 0 3
                                            (.split 2 0 1
                                              (.leaf (w2fd 16))
                                              (.leaf (w2fd 1)))
                                            (.leaf (w2fd 17))))
                                        (.leaf (w2fd 17))))
                                    (.leaf (w2fd 2)))
                                  (.split 1 0 2
                                    (.split 2 0 1
                                      (.leaf (w2fd 18))
                                      (.split 1 2 3
                                        (.leaf (w2fd 19))
                                        (.leaf (w2fd 11))))
                                    (.leaf (w2fd 7)))))
                              (.split 1 2 3
                                (.leaf (w2fd 20))
                                (.split 0 1 3
                                  (.leaf (w2fd 1))
                                  (.leaf (w2fd 21)))))
                            (.leaf (w2fd 11))))
                        (.leaf (w2fd 11)))
                      (.leaf (w2fd 22)))
                    (.leaf (w2fd 23))))))
            (.leaf (w2fd 2)))
          (.leaf (w2fd 5)))
        (.split 1 0 2
          (.split 0 1 3
            (.leaf (w2fd 24))
            (.leaf (w2fd 5)))
          (.leaf (w2fd 2)))))
private def cs2fd : Choices := ![[1, 3], [0, 2, 3], [0, 1], [0]]
private def data2fd : Array Residuals := #[
  ⟨730712, 330712, -351966, -351966⟩,
  ⟨530712, 530712, -351966, -351966⟩,
  ⟨530712, 330712, 230712, -410627⟩,
  ⟨-51966, 530712, 230712, -351966⟩,
  ⟨530712, 330712, -410627, 230712⟩,
  ⟨230712, 530712, -410627, 330712⟩,
  ⟨730712, -351966, -351966, 330712⟩,
  ⟨530712, -51966, -351966, 230712⟩,
  ⟨530712, -351966, -51966, 230712⟩,
  ⟨-51966, -51966, -51966, -51966⟩,
  ⟨530712, -351966, -351966, 530712⟩,
  ⟨230712, -51966, -351966, 530712⟩]

private theorem positive2fd : positiveCorners cs2fd (rootMenu 0x2fd) := by decide +kernel
private theorem initial2fd : Matches cs2fd (rootMenu 0x2fd) (58661/100000) 800000 (table cs2fd data2fd) := by
  apply matches_of_check
  decide +kernel
private theorem layout2fd : validLayout cs2fd data2fd.size := by decide +kernel
private theorem replay2fd : t2fd.cached cs2fd data2fd := by decide +kernel

private theorem up2fd : price 0x2fd ≤ ((58661/100000 : ℚ) : ℝ) :=
  price_upper_of_check 0x2fd cs2fd (58661/100000) t2fd (by decide +kernel) (by decide +kernel)
    positive2fd (Cert.check_of_replay t2fd (scale := 800000) (by norm_num) initial2fd
      (Cert.replay_of_cached t2fd layout2fd (fun _ _ _ ↦ rfl) replay2fd))

private def w36f (idx : ℕ) : V → ℕ := (#[
  ![1, 0, 0, 0],
  ![0, 1, 0, 0],
  ![0, 0, 1, 0],
  ![0, 0, 0, 1],
  ![0, 99292156917, 96198264888, 8627467556],
  ![0, 159965938296, 159964493610, 27434397881],
  ![0, 1117851, 1396608, 372617],
  ![0, 8157361704, 8155917018, 1398641491],
  ![0, 276459388307, 46197202108, 5653548946],
  ![0, 20039504370, 19947044466, 3420677767],
  ![0, 11067, 0, 8626],
  ![0, 62763, 0, 43699],
  ![0, 40465638786, 40637670210, 6948771935]])[idx]!
private def t36f : Cert :=
  .split 2 0 3
    (.split 1 0 3
      (.leaf (w36f 4))
      (.split 0 2 3
        (.leaf (w36f 4))
        (.split 0 1 3
          (.leaf (w36f 1))
          (.split 0 1 2
            (.leaf (w36f 1))
            (.leaf (w36f 5))))))
    (.split 1 0 3
      (.split 0 2 3
        (.leaf (w36f 6))
        (.split 0 1 3
          (.leaf (w36f 4))
          (.split 0 1 2
            (.leaf (w36f 7))
            (.leaf (w36f 2)))))
      (.split 0 2 3
        (.leaf (w36f 6))
        (.split 0 1 3
          (.leaf (w36f 8))
          (.split 0 1 2
            (.split 0 2 3
              (.leaf (w36f 5))
              (.split 2 0 3
                (.split 1 0 3
                  (.split 0 1 2
                    (.leaf (w36f 1))
                    (.split 2 0 3
                      (.leaf (w36f 1))
                      (.split 1 0 3
                        (.leaf (w36f 5))
                        (.split 0 1 3
                          (.leaf (w36f 1))
                          (.split 0 1 2
                            (.leaf (w36f 1))
                            (.split 2 0 3
                              (.split 1 0 3
                                (.split 0 1 3
                                  (.leaf (w36f 1))
                                  (.split 0 1 2
                                    (.leaf (w36f 1))
                                    (.split 2 0 3
                                      (.split 1 0 3
                                        (.leaf (w36f 9))
                                        (.leaf (w36f 10)))
                                      (.split 1 0 3
                                        (.leaf (w36f 5))
                                        (.leaf (w36f 10))))))
                                (.leaf (w36f 10)))
                              (.leaf (w36f 10))))))))
                  (.leaf (w36f 11)))
                (.split 1 0 3
                  (.leaf (w36f 5))
                  (.leaf (w36f 3)))))
            (.split 2 0 3
              (.split 1 0 3
                (.split 0 1 3
                  (.leaf (w36f 5))
                  (.split 0 1 2
                    (.split 0 2 3
                      (.leaf (w36f 2))
                      (.split 2 0 3
                        (.split 1 0 3
                          (.leaf (w36f 2))
                          (.leaf (w36f 5)))
                        (.split 1 0 3
                          (.leaf (w36f 2))
                          (.split 0 1 2
                            (.split 0 2 3
                              (.leaf (w36f 2))
                              (.split 2 0 3
                                (.split 1 0 3
                                  (.split 0 1 2
                                    (.split 0 2 3
                                      (.leaf (w36f 2))
                                      (.split 2 0 3
                                        (.split 1 0 3
                                          (.leaf (w36f 12))
                                          (.leaf (w36f 5)))
                                        (.leaf (w36f 6))))
                                    (.leaf (w36f 2)))
                                  (.leaf (w36f 5)))
                                (.leaf (w36f 6))))
                            (.leaf (w36f 2))))))
                    (.leaf (w36f 2))))
                (.leaf (w36f 5)))
              (.leaf (w36f 6)))))))
private def cs36f : Choices := ![[1, 2, 3], [0, 3], [0, 3], [0]]
private def data36f : Array Residuals := #[
  ⟨774152, 374152, -319386, -319386⟩,
  ⟨574152, 274152, -319386, -19386⟩,
  ⟨574152, 374152, -372617, 274152⟩,
  ⟨374152, 274152, -372617, 574152⟩,
  ⟨774152, -319386, 374152, -319386⟩,
  ⟨574152, -372617, 374152, 274152⟩,
  ⟨574152, -319386, 274152, -19386⟩,
  ⟨374152, -372617, 274152, 574152⟩,
  ⟨774152, -319386, -319386, 374152⟩,
  ⟨574152, -319386, -319386, 574152⟩,
  ⟨574152, -319386, -319386, 574152⟩,
  ⟨374152, -319386, -319386, 774152⟩]

private theorem positive36f : positiveCorners cs36f (rootMenu 0x36f) := by decide +kernel
private theorem initial36f : Matches cs36f (rootMenu 0x36f) (53231/100000) 800000 (table cs36f data36f) := by
  apply matches_of_check
  decide +kernel
private theorem layout36f : validLayout cs36f data36f.size := by decide +kernel
private theorem replay36f : t36f.cached cs36f data36f := by decide +kernel

private theorem up36f : price 0x36f ≤ ((53231/100000 : ℚ) : ℝ) :=
  price_upper_of_check 0x36f cs36f (53231/100000) t36f (by decide +kernel) (by decide +kernel)
    positive36f (Cert.check_of_replay t36f (scale := 800000) (by norm_num) initial36f
      (Cert.replay_of_cached t36f layout36f (fun _ _ _ ↦ rfl) replay36f))

/-- Certified two-sided bounds on the optimum over all real substochastic routings
on each of the seven tabulated graphs at budget one half. -/
theorem price_intervals : ∀ z ∈ cases, (z.lower : ℝ) ≤ price z.mask ∧ price z.mask ≤ (z.upper : ℝ) := by
  have upper : ∀ z ∈ cases, price z.mask ≤ (z.upper : ℝ) := by
    simp only [cases,List.forall_mem_cons,List.not_mem_nil,false_implies]
    exact ⟨up1ff,up27f,up2df,up2fd,up36f,by simpa using cut_price_uppers.1,by simpa using cut_price_uppers.2⟩
  exact fun z hz ↦ ⟨price_lowers z hz,upper z hz⟩

end ProgramEquilibrium.FourCensus
