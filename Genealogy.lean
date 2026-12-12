/-
  Bible × Lean 試作1：マタイによる福音書1章の系図の形式化
  出典：マタイ1:1-17（系図の人名と順序）
  方針：解釈は入れず「本文に書かれた親子関係と14代の数え方」だけを検証対象にする。
  Mathlib不使用（Leanコアのみ）なので、そのまま `lean Genealogy.lean` で検証できる。
-/

/-- マタイ1章の系図に登場する人物（登場順） -/
inductive Person where
  | abraham -- アブラハム
  | isaac -- イサク
  | jacob -- ヤコブ
  | judah -- ユダ
  | perez -- ペレツ
  | hezron -- ヘツロン
  | ram -- ラム
  | amminadab -- アミナダブ
  | nahshon -- ナフション
  | salmon -- サルモン
  | boaz -- ボアズ
  | obed -- オベド
  | jesse -- エッサイ
  | david -- ダビデ
  | solomon -- ソロモン
  | rehoboam -- レハブアム
  | abijah -- アビヤ
  | asa -- アサ
  | jehoshaphat -- ヨシャファト
  | joram -- ヨラム
  | uzziah -- ウジヤ
  | jotham -- ヨタム
  | ahaz -- アハズ
  | hezekiah -- ヒゼキヤ
  | manasseh -- マナセ
  | amon -- アモン
  | josiah -- ヨシヤ
  | jeconiah -- エコニヤ
  | shealtiel -- シャルティエル
  | zerubbabel -- ゼルバベル
  | abiud -- アビウド
  | eliakim -- エリアキム
  | azor -- アゾル
  | zadok -- ザドク
  | akim -- アキム
  | eliud -- エリウド
  | eleazar -- エレアザル
  | matthan -- マタン
  | jacob2 -- ヤコブ（ヨセフの父）
  | joseph -- ヨセフ
  | jesus -- イエス
  deriving DecidableEq, Repr

/-- 系図の登場順リスト。長さと切り分けは下の定理で検証する -/
def line : List Person := [.abraham, .isaac, .jacob, .judah, .perez, .hezron, .ram, .amminadab, .nahshon, .salmon, .boaz, .obed, .jesse, .david, .solomon, .rehoboam, .abijah, .asa, .jehoshaphat, .joram, .uzziah, .jotham, .ahaz, .hezekiah, .manasseh, .amon, .josiah, .jeconiah, .shealtiel, .zerubbabel, .abiud, .eliakim, .azor, .zadok, .akim, .eliud, .eleazar, .matthan, .jacob2, .joseph, .jesus]

/-- 登場順の世代番号（アブラハムを0とする） -/
def generation : Person → Nat
  | .abraham => 0
  | .isaac => 1
  | .jacob => 2
  | .judah => 3
  | .perez => 4
  | .hezron => 5
  | .ram => 6
  | .amminadab => 7
  | .nahshon => 8
  | .salmon => 9
  | .boaz => 10
  | .obed => 11
  | .jesse => 12
  | .david => 13
  | .solomon => 14
  | .rehoboam => 15
  | .abijah => 16
  | .asa => 17
  | .jehoshaphat => 18
  | .joram => 19
  | .uzziah => 20
  | .jotham => 21
  | .ahaz => 22
  | .hezekiah => 23
  | .manasseh => 24
  | .amon => 25
  | .josiah => 26
  | .jeconiah => 27
  | .shealtiel => 28
  | .zerubbabel => 29
  | .abiud => 30
  | .eliakim => 31
  | .azor => 32
  | .zadok => 33
  | .akim => 34
  | .eliud => 35
  | .eleazar => 36
  | .matthan => 37
  | .jacob2 => 38
  | .joseph => 39
  | .jesus => 40

/-- 直接の親子関係（系図で隣り合う組だけを公理として置く） -/
inductive DirectParent : Person → Person → Prop where
  | abraham_isaac : DirectParent .abraham .isaac
  | isaac_jacob : DirectParent .isaac .jacob
  | jacob_judah : DirectParent .jacob .judah
  | judah_perez : DirectParent .judah .perez
  | perez_hezron : DirectParent .perez .hezron
  | hezron_ram : DirectParent .hezron .ram
  | ram_amminadab : DirectParent .ram .amminadab
  | amminadab_nahshon : DirectParent .amminadab .nahshon
  | nahshon_salmon : DirectParent .nahshon .salmon
  | salmon_boaz : DirectParent .salmon .boaz
  | boaz_obed : DirectParent .boaz .obed
  | obed_jesse : DirectParent .obed .jesse
  | jesse_david : DirectParent .jesse .david
  | david_solomon : DirectParent .david .solomon
  | solomon_rehoboam : DirectParent .solomon .rehoboam
  | rehoboam_abijah : DirectParent .rehoboam .abijah
  | abijah_asa : DirectParent .abijah .asa
  | asa_jehoshaphat : DirectParent .asa .jehoshaphat
  | jehoshaphat_joram : DirectParent .jehoshaphat .joram
  | joram_uzziah : DirectParent .joram .uzziah
  | uzziah_jotham : DirectParent .uzziah .jotham
  | jotham_ahaz : DirectParent .jotham .ahaz
  | ahaz_hezekiah : DirectParent .ahaz .hezekiah
  | hezekiah_manasseh : DirectParent .hezekiah .manasseh
  | manasseh_amon : DirectParent .manasseh .amon
  | amon_josiah : DirectParent .amon .josiah
  | josiah_jeconiah : DirectParent .josiah .jeconiah
  | jeconiah_shealtiel : DirectParent .jeconiah .shealtiel
  | shealtiel_zerubbabel : DirectParent .shealtiel .zerubbabel
  | zerubbabel_abiud : DirectParent .zerubbabel .abiud
  | abiud_eliakim : DirectParent .abiud .eliakim
  | eliakim_azor : DirectParent .eliakim .azor
  | azor_zadok : DirectParent .azor .zadok
  | zadok_akim : DirectParent .zadok .akim
  | akim_eliud : DirectParent .akim .eliud
  | eliud_eleazar : DirectParent .eliud .eleazar
  | eleazar_matthan : DirectParent .eleazar .matthan
  | matthan_jacob2 : DirectParent .matthan .jacob2
  | jacob2_joseph : DirectParent .jacob2 .joseph
  | joseph_jesus : DirectParent .joseph .jesus

/-- 祖先関係＝親子関係の推移閉包 -/
inductive Ancestor : Person → Person → Prop where
  | step {a b : Person} : DirectParent a b → Ancestor a b
  | trans {a b c : Person} : Ancestor a b → Ancestor b c → Ancestor a c

/-- 直接の親子なら、世代番号は必ず増える -/
theorem gen_lt_of_direct {a b : Person} (h : DirectParent a b) :
    generation a < generation b := by
  cases h <;> decide

/-- 祖先なら、世代番号は必ず増える -/
theorem gen_lt_of_ancestor {a b : Person} (h : Ancestor a b) :
    generation a < generation b := by
  induction h with
  | step h => exact gen_lt_of_direct h
  | trans hab hbc ih1 ih2 => exact Nat.lt_trans ih1 ih2

/-- 定理1：アブラハムはダビデの祖先である（13ステップの連鎖） -/
theorem abraham_ancestor_david : Ancestor .abraham .david := by
  refine Ancestor.trans (Ancestor.step DirectParent.abraham_isaac) ?_
  refine Ancestor.trans (Ancestor.step DirectParent.isaac_jacob) ?_
  refine Ancestor.trans (Ancestor.step DirectParent.jacob_judah) ?_
  refine Ancestor.trans (Ancestor.step DirectParent.judah_perez) ?_
  refine Ancestor.trans (Ancestor.step DirectParent.perez_hezron) ?_
  refine Ancestor.trans (Ancestor.step DirectParent.hezron_ram) ?_
  refine Ancestor.trans (Ancestor.step DirectParent.ram_amminadab) ?_
  refine Ancestor.trans (Ancestor.step DirectParent.amminadab_nahshon) ?_
  refine Ancestor.trans (Ancestor.step DirectParent.nahshon_salmon) ?_
  refine Ancestor.trans (Ancestor.step DirectParent.salmon_boaz) ?_
  refine Ancestor.trans (Ancestor.step DirectParent.boaz_obed) ?_
  refine Ancestor.trans (Ancestor.step DirectParent.obed_jesse) ?_
  exact Ancestor.step DirectParent.jesse_david

/-- 定理2：ダビデはアブラハムの祖先ではない（世代番号の単調性から自動的に従う） -/
theorem david_not_ancestor_abraham : ¬ Ancestor .david .abraham := by
  intro h
  have hlt := gen_lt_of_ancestor h
  exact absurd hlt (by decide)

/-- 定理3：系図の distinct な人数は41人 -/
theorem line_length : line.length = 41 := rfl

/-- 定理4：マタイ1:17の「14代」は、区切り方を固定すると機械的に再現できる
    第1区間：アブラハム〜ダビデ = 14 -/
theorem seg1_length : (line.take 14).length = 14 := rfl

/-- 第2区間：ソロモン〜エコニヤ = 14（ダビデは含まない） -/
theorem seg2_length : ((line.drop 14).take 14).length = 14 := rfl

/-- 第3区間：エコニヤ〜イエス = 14（ここではエコニヤを含む） -/
theorem seg3_length : (line.drop 27).length = 14 := rfl

/-- 定理5：42という数え方と41という実人数の差は、ちょうどエコニヤの重複である
    第3区間の先頭はエコニヤであり、第2区間の末尾もエコニヤである -/
theorem seg3_head : (line.drop 27).head? = some .jeconiah := rfl
theorem seg2_last : ((line.drop 14).take 14).getLast? = some .jeconiah := rfl

