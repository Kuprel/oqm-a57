import Witness.DigitPairs

/-!
# Splitting a word and locating the first one
-/
set_option autoImplicit false
namespace A57.Witness
open Word Finset
namespace Double
variable {n a j : ℕ}

def cut (e : n = a+j) : Word n ≃ Word j × Word a :=
  (Equiv.cast (congrArg Word e)).trans (together a j).symm

@[simp] theorem cut_zero (e : n = a+j) :
    cut e (zero n) = (zero j,zero a) := by
  subst n
  exact parts_zero a j

theorem cut_char (e : n = a+j) (x y : Word n) :
    char x y = char (cut e x).1 (cut e y).1 * char (cut e x).2 (cut e y).2 := by
  subst n
  change char x y = char (parts a j x).1 (parts a j y).1 * char (parts a j x).2 (parts a j y).2
  rw [← char_join,whole]

theorem cut_score (e : n = a+j) {x y u v : Word n} (hp : (cut e x).1 = (cut e u).1)
    (hs : score x y = score u v) :
    (cut e y).1 = (cut e v).1 ∧ score (cut e x).2 (cut e y).2 = score (cut e u).2 (cut e v).2 := by
  subst n
  change (parts a j x).1 = (parts a j u).1 at hp
  rw [← whole x,← whole y,← whole u,← whole v,hp] at hs
  exact score_prefix hs

theorem cut_complete (e : n = a+j) {x y u v : Word n} (hp : (cut e x).1 = (cut e u).1)
    (hs : score x y = score u v)
    (ht : score (cut e y).2 (cut e x).2 = score (cut e v).2 (cut e u).2) :
    x = u ∧ y = v := by
  obtain ⟨hq,hv⟩ := cut_score e hp hs
  obtain ⟨hx,hy⟩ := scores hv ht
  exact ⟨(cut e).injective (Prod.ext hp hx),(cut e).injective (Prod.ext hq hy)⟩

theorem cut_phase (e : n = a+j) {x y u v : Word n} (hp : (cut e x).1 = (cut e u).1)
    (hs : score x y = score u v) :
    char (cut e x).2 (cut e y).2 = char (cut e u).2 (cut e v).2 :=
  score_phase (cut_score e hp hs).2

def firstOne : {n : ℕ} → Word n → ℕ
  | _, nil => 0
  | _, bit true _ => 0
  | _, bit false x => firstOne x + 1

theorem first_le (x : Word n) : firstOne x ≤ n := by
  induction x with
  | nil => exact le_rfl
  | bit b x ih => cases b <;> simp [firstOne,ih]

theorem first_eq (x : Word n) : firstOne x = n ↔ x = zero n := by
  induction x with
  | nil => simp [firstOne,zero]
  | bit b x ih => cases b <;> simp [firstOne,zero,ih]

def lastUnit : (k : ℕ) → Word (k+1)
  | 0 => bit true nil
  | k+1 => bit false (lastUnit k)

theorem first_parts (x : Word (a+(j+1))) :
    firstOne x = j ↔ (parts a (j+1) x).1 = lastUnit j := by
  induction j with
  | zero =>
    cases x with
    | bit b x => cases b <;> simp [firstOne,parts,lastUnit]
  | succ j ih =>
    cases x with
    | bit b x => cases b <;> simp [firstOne,parts,lastUnit,ih]

abbrev after (i : Fin n) := n - (i.val + 1)

theorem split_eq (i : Fin n) : n = after i + (i.val + 1) := by unfold after; omega

def divide (i : Fin n) := cut (split_eq i)

theorem at_first (x : Word n) (i : Fin n) :
    firstOne x = i.val ↔ (divide i x).1 = lastUnit i.val := by
  have h {n j a : ℕ} (e : n = a+(j+1)) (x : Word n) :
      firstOne x = j ↔ (cut e x).1 = lastUnit j := by
    subst n
    exact first_parts x
  exact h (split_eq i) x

theorem first_exists {x : Word n} (h : x ≠ zero n) : ∃ i : Fin n, firstOne x = i.val :=
  ⟨⟨firstOne x,lt_of_le_of_ne (first_le x) (mt (first_eq x).mp h)⟩,rfl⟩

end Double
end A57.Witness
