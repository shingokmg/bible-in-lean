/-
  Bible × Lean 試作2：マタイ1章とルカ3章の系図の比較
  出典：マタイ1:1-17、ルカ3:23-38（ルカはイエスから遡る順序を、比較のためアダム→イエスの順に並べ替えた）
  注意：ここでのリストは「名前の並び」であり、同名の別人（カイナン、ユダ、マタト等）は名前文字列としては同一。
        人物の同一性ではなく、本文の並びの一致／分岐を検証する。
  Mathlib不使用。全定理は rfl / decide でカーネル検証される。
-/

/-- マタイの系図（アブラハム→イエス、41名） -/
def mattLine : List String := ["Abraham", "Isaac", "Jacob", "Judah", "Perez", "Hezron", "Ram", "Amminadab", "Nahshon", "Salmon", "Boaz", "Obed", "Jesse", "David", "Solomon", "Rehoboam", "Abijah", "Asa", "Jehoshaphat", "Joram", "Uzziah", "Jotham", "Ahaz", "Hezekiah", "Manasseh", "Amon", "Josiah", "Jeconiah", "Shealtiel", "Zerubbabel", "Abiud", "Eliakim", "Azor", "Zadok", "Akim", "Eliud", "Eleazar", "Matthan", "Jacob", "Joseph", "Jesus"]

/-- ルカの系図（神→アダム→…→イエス、77名。ルカ本文の遡行順を反転したもの） -/
def lukeLine : List String := ["God", "Adam", "Seth", "Enos", "Cainan", "Mahalaleel", "Jared", "Enoch", "Methuselah", "Lamech", "Noah", "Shem", "Arphaxad", "Cainan", "Shelah", "Eber", "Peleg", "Reu", "Serug", "Nahor", "Terah", "Abraham", "Isaac", "Jacob", "Judah", "Perez", "Hezron", "Ram", "Amminadab", "Nahshon", "Salmon", "Boaz", "Obed", "Jesse", "David", "Nathan", "Mattatha", "Menna", "Melea", "Eliakim", "Jonam", "Joseph", "Judah", "Simeon", "Levi", "Matthat", "Jorim", "Eliezer", "Joshua", "Er", "Elmadam", "Cosam", "Addi", "Melchi", "Neri", "Shealtiel", "Zerubbabel", "Rhesa", "Joanan", "Joda", "Josech", "Semein", "Mattathias", "Maath", "Naggai", "Esli", "Nahum", "Amos", "Mattathias", "Joseph", "Jannai", "Melchi", "Levi", "Matthat", "Heli", "Joseph", "Jesus"]

/-- 定理1：人数。マタイ41名、ルカ77名（神を含む） -/
theorem matt_length : mattLine.length = 41 := rfl
theorem luke_length : lukeLine.length = 77 := rfl

/-- 定理2：一致区間。アブラハム〜ダビデの14名は、両系図で名前の並びが完全に一致する -/
theorem shared_abraham_to_david :
    (lukeLine.drop 21).take 14 = mattLine.take 14 := rfl

/-- 定理3：最初の分岐はダビデの子。マタイはソロモン、ルカはナタン -/
theorem matt_child_of_david : (mattLine.drop 14).head? = some "Solomon" := rfl
theorem luke_child_of_david : (lukeLine.drop 35).head? = some "Nathan" := rfl
theorem solomon_ne_nathan : ("Solomon" : String) ≠ "Nathan" := by decide

/-- 定理4：収束点。シャルティエル→ゼルバベルの並びは両系図に現れる -/
theorem matt_shealtiel_zerubbabel :
    (mattLine.drop 28).take 2 = ["Shealtiel", "Zerubbabel"] := rfl
theorem luke_shealtiel_zerubbabel :
    (lukeLine.drop 55).take 2 = ["Shealtiel", "Zerubbabel"] := rfl

/-- 定理5：ただしシャルティエルの父は異なる。マタイはエコニヤ、ルカはネリ -/
theorem matt_father_of_shealtiel : (mattLine.drop 27).head? = some "Jeconiah" := rfl
theorem luke_father_of_shealtiel : (lukeLine.drop 54).head? = some "Neri" := rfl

/-- 定理6：ゼルバベルの子も異なる。マタイはアビウド、ルカはレサ -/
theorem matt_child_of_zerubbabel : (mattLine.drop 30).head? = some "Abiud" := rfl
theorem luke_child_of_zerubbabel : (lukeLine.drop 57).head? = some "Rhesa" := rfl

/-- 定理7：ヨセフの父も異なる。マタイはヤコブ、ルカはヘリ -/
theorem matt_father_of_joseph : (mattLine.drop 38).head? = some "Jacob" := rfl
theorem luke_father_of_joseph : (lukeLine.drop 74).head? = some "Heli" := rfl
