/-
  Bible × Lean 試作3：創世記5章・11章の系図の「年齢の算術」検証
  出典：創世記5章、9:28-29、11:10-32（マソラ本文系の数値。七十人訳では数値が異なる箇所がある）
  方針：解釈は入れず、本文の数値同士が足し算として整合するかだけを検証する。
  Mathlib不使用。全定理は rfl / decide でカーネル検証される。
-/

/-- 族長データ：子の誕生時の年齢、その後の年数、総寿命 -/
structure Patriarch where
  name : String
  ageAtHeir : Nat
  yearsAfter : Nat
  lifespan : Nat
  deriving Repr, DecidableEq

/-- 創世記5章：アダム〜レメク（ノアは生まれ方・洪水の扱いが特殊なので別扱い） -/
def gen5 : List Patriarch := [
  ⟨"Adam",       130, 800, 930⟩,
  ⟨"Seth",       105, 807, 912⟩,
  ⟨"Enos",        90, 815, 905⟩,
  ⟨"Cainan",      70, 840, 910⟩,
  ⟨"Mahalaleel",  65, 830, 895⟩,
  ⟨"Jared",      162, 800, 962⟩,
  ⟨"Enoch",       65, 300, 365⟩,
  ⟨"Methuselah", 187, 782, 969⟩,
  ⟨"Lamech",     182, 595, 777⟩,
]

/-- 創世記11章：セム〜ナホル（テラは総寿命の扱いが別なので下で個別に扱う） -/
def gen11 : List Patriarch := [
  ⟨"Shem",     100, 500, 600⟩,
  ⟨"Arphaxad",  35, 403, 438⟩,
  ⟨"Shelah",    30, 403, 433⟩,
  ⟨"Eber",      34, 430, 464⟩,
  ⟨"Peleg",     30, 209, 239⟩,
  ⟨"Reu",       32, 207, 239⟩,
  ⟨"Serug",     30, 200, 230⟩,
  ⟨"Nahor",     29, 119, 148⟩,
]

/-- 定理1：5章の全員について「子の誕生時の年齢＋その後の年数＝総寿命」が成立する -/
theorem gen5_arithmetic_consistent :
    gen5.all (fun p => p.ageAtHeir + p.yearsAfter == p.lifespan) = true := rfl

/-- 定理2：11章でも同じ算術が全員について成立する -/
theorem gen11_arithmetic_consistent :
    gen11.all (fun p => p.ageAtHeir + p.yearsAfter == p.lifespan) = true := rfl

/-- 定理3：ノアは洪水の年に600歳、洪水後に350年生き、総寿命950歳（9:28-29） -/
theorem noah_arithmetic : 600 + 350 = 950 := rfl

/-- アダムからノア誕生までの累積年数：各族長の「子の誕生時の年齢」の合計 -/
def yearsToNoah : Nat := (gen5.map (·.ageAtHeir)).sum

/-- 定理4：アダムからノア誕生までは1,056年 -/
theorem years_to_noah : yearsToNoah = 1056 := rfl

/-- 定理5：洪水はアダムから1,656年目（ノア誕生1,056年＋ノア600歳） -/
theorem flood_year : yearsToNoah + 600 = 1656 := rfl

/-- 定理6：メトシェラの没年はちょうど洪水の年。
    誕生はアダムから687年目（エノク誕生までの累積）、寿命969歳 -/
theorem methuselah_death_year :
    [130, 105, 90, 70, 65, 162, 65].sum + 969 = 1656 := rfl

/-- 定理7：レメクは洪水の5年前に死んでいる。
    誕生はアダムから874年目、寿命777歳、没年1,651年＜洪水1,656年 -/
theorem lamech_dies_before_flood :
    [130, 105, 90, 70, 65, 162, 65, 187].sum + 777 = 1651 ∧ 1651 < 1656 := by
  exact ⟨rfl, by decide⟩

/-- 定理8：洪水からアブラハム誕生までは292年。
    アルパクサデは洪水の2年後に誕生し、そこからテラ70歳（11:26の数値をそのまま取る）までを累積 -/
theorem flood_to_abraham :
    2 + [35, 30, 34, 30, 32, 30, 29, 70].sum = 292 := rfl
