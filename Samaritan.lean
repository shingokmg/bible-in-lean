/-
  Bible × Lean 試作5：サマリア五書（SP）の創世記5章・11章の数値と三証言者比較
  出典：創世記5章・11章。SPの数値は以下の三証言者比較表で照合した（全出典で一致）。
    - The New Schaff-Herzog Encyclopedia of Religious Knowledge,
      "Time, Biblical Reckoning of" の比較表
      https://www.studylight.org/encyclopedias/eng/she/t/time-biblical-reckoning-of.html
    - Origins 誌の創世記5・11章年代系図の比較表（SPの5章表・洪水1307年）
      https://www.grisda.org/assets/public/publications/origins/07023.pdf
    - Wikipedia "Genealogies of Genesis" の比較表（Hooke の表に基づく）
      https://en.wikipedia.org/wiki/Genealogies_of_Genesis
  方針：試作3・4と同じく解釈は入れず、本文の数値同士の整合と、MT／LXXとの差分だけを検証する。
  数え方の規約は試作3・4と同一：テラは11:26の数値70歳をそのまま取り、セム（アルパクサデ）は
  洪水の2年後誕生として +2 する。このため洪水→アブラハムは、+2 を数えない表
  （Schaff-Herzog の SP 940年）より2年大きくなる。MT・LXXでも同じ2年の差が出る。
  Mathlib不使用。全定理は rfl / decide でカーネル検証される。
-/

/-- 族長データ：子の誕生時の年齢、その後の年数、総寿命 -/
structure Patriarch where
  name : String
  ageAtHeir : Nat
  yearsAfter : Nat
  lifespan : Nat
  deriving Repr, DecidableEq

/-- 創世記5章（SP）。アダム〜マハラレルとエノクは MT と完全一致し、
    変わるのはヤレド・メトシェラ・レメクの3人だけ（誕生時年齢も総寿命も短い）。 -/
def gen5SP : List Patriarch := [
  ⟨"Adam",       130, 800, 930⟩,
  ⟨"Seth",       105, 807, 912⟩,
  ⟨"Enos",        90, 815, 905⟩,
  ⟨"Cainan",      70, 840, 910⟩,
  ⟨"Mahalaleel",  65, 830, 895⟩,
  ⟨"Jared",       62, 785, 847⟩,
  ⟨"Enoch",       65, 300, 365⟩,
  ⟨"Methuselah",  67, 653, 720⟩,
  ⟨"Lamech",      53, 600, 653⟩,
]

/-- 定理1：5章の全員について「子の誕生時の年齢＋その後の年数＝総寿命」が成立する -/
theorem gen5SP_arithmetic_consistent :
    gen5SP.all (fun p => p.ageAtHeir + p.yearsAfter == p.lifespan) = true := rfl

/-- 定理2：総寿命が MT と異なるのはヤレド（962→847）・メトシェラ（969→720）・
    レメク（777→653）の3人だけ。リストで示す。 -/
theorem gen5SP_lifespans :
    (gen5SP.map (·.lifespan)) = [930, 912, 905, 910, 895, 847, 365, 720, 653] := rfl

/-- アダムからノア誕生までの累積年数：各族長の「子の誕生時の年齢」の合計 -/
def yearsToNoahSP : Nat := (gen5SP.map (·.ageAtHeir)).sum

/-- 定理3：アダムからノア誕生までは707年。MTは1,056年、LXXは1,642／1,662年。 -/
theorem years_to_noah_SP : yearsToNoahSP = 707 := rfl

/-- 定理4：洪水はアダムから1,307年目（ノア誕生707年＋ノア600歳）。
    MTは1,656年目、LXXは2,242／2,262年目で、三証言者の中で最も短い。 -/
theorem flood_year_SP : yearsToNoahSP + 600 = 1307 := rfl

/-- 定理5：ヤレド・メトシェラ・レメクの3人とも、没年がちょうど洪水の年（1,307年）に一致する。
    ヤレド誕生460年目＋847歳、メトシェラ誕生587年目＋720歳、レメク誕生654年目＋653歳。
    MTではメトシェラだけが洪水の年に没し、LXX（167読み）ではメトシェラが洪水の14年後まで
    生きてしまうのに対し、SPは3人全員を洪水の年にそろえている。 -/
theorem three_die_in_flood_year_SP :
    ([130, 105, 90, 70, 65].sum + 847 = 1307)
    ∧ ([130, 105, 90, 70, 65, 62, 65].sum + 720 = 1307)
    ∧ ([130, 105, 90, 70, 65, 62, 65, 67].sum + 653 = 1307) :=
  ⟨rfl, rfl, rfl⟩

/-- 定理6：5章の誰も洪水の年より後には死なない。
    誕生年（累積）と総寿命から没年を並べると全員1,307年以下で、
    ちょうど1,307年に当たるのは定理5の3人だけ。 -/
theorem no_death_after_flood_SP :
    ([0, 130, 235, 325, 395, 460, 522, 587, 654].zip
      (gen5SP.map (·.lifespan))).map (fun p => p.1 + p.2)
      = [930, 1042, 1140, 1235, 1290, 1307, 887, 1307, 1307]
    ∧ ([930, 1042, 1140, 1235, 1290, 1307, 887, 1307, 1307].all
        (fun y => y ≤ 1307)) = true :=
  ⟨rfl, rfl⟩

/-- 創世記11章（SP）。第二カイナンはおらず人数は MT と同じ8人（セム〜ナホル、テラを除く）。
    誕生時年齢は LXX と同じく MT より +100 され（ナホルは +50）、
    その分「その後の年数」が減って、総寿命はエベル（464→404）を除き MT と一致する。 -/
def gen11SP : List Patriarch := [
  ⟨"Shem",     100, 500, 600⟩,
  ⟨"Arphaxad", 135, 303, 438⟩,
  ⟨"Shelah",   130, 303, 433⟩,
  ⟨"Eber",     134, 270, 404⟩,
  ⟨"Peleg",    130, 109, 239⟩,
  ⟨"Reu",      132, 107, 239⟩,
  ⟨"Serug",    130, 100, 230⟩,
  ⟨"Nahor",     79,  69, 148⟩,
]

/-- 定理7：11章でも同じ算術が全員について成立する -/
theorem gen11SP_arithmetic_consistent :
    gen11SP.all (fun p => p.ageAtHeir + p.yearsAfter == p.lifespan) = true := rfl

/-- 定理8：第二カイナンはおらず、11章の人数は LXX の9人ではなく MT と同じ8人。 -/
theorem gen11SP_no_second_cainan :
    gen11SP.length = 8
    ∧ (gen11SP.filter (fun p => p.name == "Cainan")).length = 0 :=
  ⟨rfl, rfl⟩

/-- 定理9：洪水からアブラハム誕生までは942年。MTは292年、LXXは1,072／1,172年。
    アルパクサデは洪水の2年後に誕生し、そこからテラ70歳（11:26の数値をそのまま取る）までを累積。
    Schaff-Herzog の表では +2 を数えず940年とされる（規約の差で2年ずれる）。 -/
theorem flood_to_abraham_SP :
    2 + [135, 130, 134, 130, 132, 130, 79, 70].sum = 942 := rfl

/-- 定理10：テラの総寿命は MT／LXX の205歳ではなく145歳。
    テラ70歳でアブラハムが生まれたと取ると、テラの死時にアブラハムは75歳となり、
    ハラン出立の年齢75歳（12:4）とちょうど一致する。MTでは135歳となり一致しない。 -/
theorem terah_lifespan_SP : 145 - 70 = 75 ∧ 205 - 70 = 135 := ⟨rfl, rfl⟩

/-- 定理11：アダムからアブラハム誕生までは2,249年（洪水1,307年＋942年）。
    MTは1,948年、LXXは3,314〜3,434年（試作4の2×2表）。 -/
theorem adam_to_abraham_SP : 1307 + 942 = 2249 := rfl

/-- 定理12：三証言者の比較表を固定する。
    アダム→洪水：MT 1,656年／SP 1,307年／LXX 2,242年（167読み）・2,262年（187読み）
    洪水→アブラハム：MT 292年／SP 942年／LXX 1,072年（79読み）・1,172年（179読み）
    アダム→アブラハム：MT 1,948年／SP 2,249年／LXX 3,314〜3,434年 -/
theorem three_witnesses_table :
    (1656 + 292 = 1948) ∧ (1307 + 942 = 2249)
    ∧ (2242 + 1072 = 3314) ∧ (2262 + 1172 = 3434) :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- 定理13：SPとMTの差分。洪水年は349年短く、洪水→アブラハムは650年長く、
    合計では301年長い。5章を縮めて11章を伸ばす、SPの年代設計の向きが数値で見える。 -/
theorem diff_SP_from_mt :
    (1656 - 1307 = 349) ∧ (942 - 292 = 650) ∧ (2249 - 1948 = 301) :=
  ⟨rfl, rfl, rfl⟩
