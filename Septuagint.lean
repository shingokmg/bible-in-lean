/-
  Bible × Lean 試作4：七十人訳（LXX）の創世記5章・11章の数値とマソラ本文（MT）との差分
  出典：創世記5章・11章。LXXの数値は Brenton 版を主とし、写本で分かれる2箇所は
  両方の読みをパラメータ化して 2×2 の表として定理化した。
    - メトシェラの子の誕生時年齢：167歳（Brenton本文・バチカン系）／187歳（アレクサンドリア系）
    - ナホルの子の誕生時年齢：79歳（主たる読み）／179歳（Sixtine系の異読）
  方針：試作3と同じく解釈は入れず、本文の数値同士の整合と、MTとの差分だけを検証する。
  数え方の規約は試作3と同一：テラは11:26の数値70歳をそのまま取り、セムは洪水の2年後誕生。
  Mathlib不使用。全定理は rfl / decide でカーネル検証される。
-/

/-- 族長データ：子の誕生時の年齢、その後の年数、総寿命 -/
structure Patriarch where
  name : String
  ageAtHeir : Nat
  yearsAfter : Nat
  lifespan : Nat
  deriving Repr, DecidableEq

/-- 創世記5章（LXX）。メトシェラだけ写本で 167/802 と 187/782 に分かれるので引数化。
    それ以外は MT と同じ総寿命を保ちつつ、誕生時年齢に +100（ヤレドを除く）される。 -/
def gen5LXX (methBeget methAfter : Nat) : List Patriarch := [
  ⟨"Adam",       230, 700, 930⟩,
  ⟨"Seth",       205, 707, 912⟩,
  ⟨"Enos",       190, 715, 905⟩,
  ⟨"Cainan",     170, 740, 910⟩,
  ⟨"Mahalaleel", 165, 730, 895⟩,
  ⟨"Jared",      162, 800, 962⟩,
  ⟨"Enoch",      165, 200, 365⟩,
  ⟨"Methuselah", methBeget, methAfter, 969⟩,
  ⟨"Lamech",     188, 565, 753⟩,
]

/-- 定理1：5章の算術はどちらのメトシェラ読みでも全員について成立する -/
theorem gen5LXX_arithmetic_consistent_167 :
    (gen5LXX 167 802).all (fun p => p.ageAtHeir + p.yearsAfter == p.lifespan) = true := rfl

theorem gen5LXX_arithmetic_consistent_187 :
    (gen5LXX 187 782).all (fun p => p.ageAtHeir + p.yearsAfter == p.lifespan) = true := rfl

/-- 定理2：アダムからノア誕生まで。MTは1,056年。 -/
theorem years_to_noah_LXX_167 :
    ((gen5LXX 167 802).map (·.ageAtHeir)).sum = 1642 := rfl

theorem years_to_noah_LXX_187 :
    ((gen5LXX 187 782).map (·.ageAtHeir)).sum = 1662 := rfl

/-- 定理3：洪水はアダムから2,242年目（167読み）／2,262年目（187読み）。MTは1,656年。 -/
theorem flood_year_LXX_167 : 1642 + 600 = 2242 := rfl

theorem flood_year_LXX_187 : 1662 + 600 = 2262 := rfl

/-- メトシェラの誕生はアダムから1,287年目（両読み共通）。没年は1,287 + 969 = 2,256年。 -/
def methuselahBirthYearLXX : Nat := [230, 205, 190, 170, 165, 162, 165].sum

theorem methuselah_birth_year_LXX : methuselahBirthYearLXX = 1287 := rfl

/-- 定理4：167読みではメトシェラの没年は洪水の14年後。洪水に乗るはずの人が洪水後に死ぬ、
    七十人訳の年代学で最も有名な問題が、そのまま定理になる。 -/
theorem methuselah_dies_after_flood_167 :
    methuselahBirthYearLXX + 969 = 2242 + 14 := rfl

/-- 定理5：187読みでは逆に洪水の6年前に没し、問題は消える。
    写本の1字（167か187か）で結論が反転する、校合の問題そのもの。 -/
theorem methuselah_dies_before_flood_187 :
    methuselahBirthYearLXX + 969 + 6 = 2262 := rfl

/-- 定理6：総寿命はレメク以外 MT と完全一致する。変わるのはレメクだけ（MT 777 → LXX 753）。
    リストで示す：最後の要素だけが MT の [.., 777] と異なる。 -/
theorem gen5LXX_lifespans :
    ((gen5LXX 167 802).map (·.lifespan)) = [930, 912, 905, 910, 895, 962, 365, 969, 753] := rfl

theorem lamech_total_differs : (753 : Nat) ≠ 777 := by decide

/-- 創世記11章（LXX）。ナホルだけ写本で 79/129 と 179/125 に分かれるので引数化。
    カイナン（第二カイナン）がアルパクサデとシェラの間に入り、MTより1世代多い。 -/
def gen11LXX (nahorBeget nahorAfter : Nat) : List Patriarch := [
  ⟨"Shem",     100, 500, 600⟩,
  ⟨"Arphaxad", 135, 430, 565⟩,
  ⟨"Cainan",   130, 330, 460⟩,
  ⟨"Shelah",   130, 330, 460⟩,
  ⟨"Eber",     134, 370, 504⟩,
  ⟨"Peleg",    130, 209, 339⟩,
  ⟨"Reu",      132, 207, 339⟩,
  ⟨"Serug",    130, 200, 330⟩,
  ⟨"Nahor",    nahorBeget, nahorAfter, 208⟩,
]

/-- 定理7：11章の算術は79読みで全員について成立する。
    179読みではナホルの総寿命も 179+125=304 になるため、総寿命208を持つこのリストでは
    検証せず、179読みは合計の定理（定理9）でのみ扱う。写本の読みは「誕生時年齢＋その後
    の年数＋総寿命」の組で動く、という留保の表明でもある。 -/
theorem gen11LXX_arithmetic_consistent_79 :
    (gen11LXX 79 129).all (fun p => p.ageAtHeir + p.yearsAfter == p.lifespan) = true := rfl

/-- 定理8：カイナンがいるため11章の人数は MT の8人（セム〜ナホル、テラを除く）ではなく9人。 -/
theorem gen11LXX_has_cainan :
    (gen11LXX 79 129).any (fun p => p.name == "Cainan") = true
    ∧ (gen11LXX 79 129).length = 9 := ⟨rfl, rfl⟩

/-- 定理9：洪水からアブラハム誕生まで。MTは292年。
    セムは洪水の2年後に誕生し、そこからテラ70歳までを累積する（試作3と同一の規約）。 -/
theorem flood_to_abraham_LXX_79 :
    2 + [135, 130, 130, 134, 130, 132, 130, 79, 70].sum = 1072 := rfl

theorem flood_to_abraham_LXX_179 :
    2 + [135, 130, 130, 134, 130, 132, 130, 179, 70].sum = 1172 := rfl

/-- 定理10：アダムからアブラハム誕生までの 2×2 表（洪水年 × ナホル読み）。MTは1,948年。
    167読み＋79読み：3,314年／167読み＋179読み：3,414年
    187読み＋79読み：3,334年／187読み＋179読み：3,434年 -/
theorem adam_to_abraham_LXX_table :
    (2242 + 1072 = 3314) ∧ (2242 + 1172 = 3414)
    ∧ (2262 + 1072 = 3334) ∧ (2262 + 1172 = 3434) :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- 定理11：MTとの差分。洪水年は +586年（167読み）／+606年（187読み）。
    洪水→アブラハムは +780年（79読み）／+880年（179読み）。 -/
theorem diff_from_mt :
    (2242 - 1656 = 586) ∧ (2262 - 1656 = 606)
    ∧ (1072 - 292 = 780) ∧ (1172 - 292 = 880) :=
  ⟨rfl, rfl, rfl, rfl⟩
