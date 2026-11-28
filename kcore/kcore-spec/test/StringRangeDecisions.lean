import KcoreSpec.StringDomain

namespace KCore.KStr

example : substrString "abc".toList 2 1 = some [] := rfl
example : substrString "abc".toList 1 1 = some [] := rfl
example : substrString "abc".toList 0 5 = some "abc".toList := rfl
example : substrString "abc".toList 1 5 = some "bc".toList := rfl
example : substrString "abc".toList 4 5 = some [] := rfl
example : substrString "abc".toList (-1) 2 = some "ab".toList := rfl
example : substrString "abc".toList (-3) (-1) = some [] := rfl
example : substrString "abc".toList (-1) 5 = some "abc".toList := rfl
example : substr "abc".toList 2 1 = none := rfl
example : substr "abc".toList (-1) 2 = none := rfl
example : substr "abc".toList 0 5 = none := rfl

example : find "abc".toList "c".toList 5 = some (-1) := rfl
example : find "abc".toList "c".toList 3 = some (-1) := rfl
example : find "abc".toList [] 3 = some 3 := rfl
example : find [] [] 0 = some 0 := rfl
example (ch : Char) (t : List Char) : find [] (ch :: t) 0 = some (-1) := rfl
example : find "abc".toList "c".toList (-1) = none := rfl

example (s : List Char) (a b : Int) (h : b ≤ a) : substrString s a b = some [] := by
  simp [substrString, show b.toNat - a.toNat = 0 by omega]

example (s : List Char) (a b : Int) (ha : a < 0) :
    substrString s a b = some (s.take b.toNat) := by
  simp [substrString, show a.toNat = 0 by omega]

example (s : List Char) (a b : Int) (hb : (s.length : Int) < b) :
    substrString s a b = some (s.drop a.toNat) := by
  simp [substrString, List.take_of_length_le (show (s.drop a.toNat).length ≤ b.toNat - a.toNat by
    rw [List.length_drop]; omega)]

example (s n : List Char) (i : Int) (h : (s.length : Int) < i) :
    find s n i = some (-1) ∧ findChar s n i = some (-1) := by
  have hi : ¬ i < 0 := by omega
  have hpos : isPos s i = false := by simp [isPos]; omega
  simp [find, findChar, hpos, hi]

example (s : List Char) (c : Char) (t : List Char) : find s (c :: t) s.length = some (-1) := by
  have h : ((positions s).filter fun (p : Nat) => decide (s.length ≤ p) && occursAt (c :: t) s p) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro p hp
    have hp' := List.mem_range.mp hp
    by_cases he : p = s.length
    · simp [he, occursAt]
    · simp [show ¬ s.length ≤ p by omega]
  simp [find, isPos, h, firstOr]

example (s : List Char) (c : Char) (t : List Char) (i : Int) (h : (s.length : Int) ≤ i) :
    rfind s (c :: t) i = some (lastOr ((positions s).filter (occursAt (c :: t) s))) := by
  unfold rfind
  simp only [show ¬ i < 0 by omega, List.cons_ne_nil, ↓reduceIte]
  congr 2
  apply List.filter_congr
  intro p hp
  have := List.mem_range.mp hp
  simp [show (p : Int) ≤ i by omega]

-- Reverse search at or before the index.
example : rfind "abab".toList "ab".toList 5 = some 2 := rfl
example : rfind "abab".toList [] 4 = some 4 := rfl
example : rfind "abab".toList [] 8 = none := rfl
example : rfind "abab".toList ['c'] 5 = some (-1) := rfl
example : rfind "abab".toList ['a'] (-1) = none := rfl

example (s : List Char) (i : Int) (hi : 0 ≤ i) (hb : i < s.length) : rfind s [] i = some i := by
  simp [rfind, show ¬ i < 0 by omega, show i ≤ (s.length : Int) by omega]
example (s : List Char) : countAll s [] = none := rfl
example : replace "ab".toList [] ['x'] 0 = some "ab".toList := rfl
example : replace "ab".toList [] ['x'] 1 = some "xab".toList := rfl
-- Kills kk:t186-replace-empty-needle#equation.
example : replace "ab".toList [] ['x'] 2 = some "xaxb".toList := rfl
example : replace "ab".toList [] ['x'] 3 = none := rfl
example : replace "ab".toList [] ['x'] (-1) = none := rfl
example (s r : List Char) (k : Int) (hk : (s.length : Int) < k) :
    replace s [] r k = none := by simp [replace, hk]
example (s r : List Char) : replaceAll s [] r = none := rfl
example (r : List Char) : replaceFirst [] [] r = r := by simp [replaceFirst, firstAt, positions, occursAt]

end KCore.KStr
