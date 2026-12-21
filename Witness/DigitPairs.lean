import Witness.Cube

/-!
# Two signed integers from paired bits

The first digit in a word is the lowest digit in the sum. At each
position the sign records the dot product through that position.
-/
set_option autoImplicit false
namespace A57.Witness
open Word Finset
namespace Double
variable {n t : ℕ}

def score : {n : ℕ} → Word n → Word n → ℤ
  | _, nil, nil => 0
  | _, bit a u, bit b v => sign a b * ((if b then 1 else 0) + 2 * score u v)

theorem score_bound (u v : Word n) : |score u v| < (2:ℤ)^n := by
  induction u with
  | nil => cases v; decide
  | bit a u ih =>
    cases v with
    | bit b v =>
      have h := ih v
      rw [abs_lt] at h ⊢
      cases a <;> cases b <;> simp [score,sign,pow_succ] <;> omega

theorem score_cases (u v : Word n) :
    (score u v = 0 ∧ v = zero n ∧ char u v = 1) ∨
    (0 < score u v ∧ char u v = 1) ∨ (score u v < 0 ∧ char u v = -1) := by
  induction u with
  | nil => cases v; exact Or.inl ⟨rfl,rfl,rfl⟩
  | bit a u ih =>
    cases v with
    | bit b v =>
      rcases ih v with ⟨h,rfl,e⟩|⟨h,e⟩|⟨h,e⟩ <;>
        cases a <;> cases b <;> simp [score,sign,Word.zero,char,e] <;> omega

theorem score_phase {u v x y : Word n} (e : score u v = score x y) :
    char u v = char x y := by
  rcases score_cases u v with ⟨_,_,_⟩|⟨_,_⟩|⟨_,_⟩ <;>
    rcases score_cases x y with ⟨_,_,_⟩|⟨_,_⟩|⟨_,_⟩ <;> omega

theorem peel {a b c d : Bool} {u v x y : Word n}
    (e : score (bit a u) (bit b v) = score (bit c x) (bit d y)) : b = d := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp [score,sign] at * <;> omega

theorem peeled {a b : Bool} {u v x y : Word n}
    (e : score (bit a u) (bit b v) = score (bit a x) (bit b y)) :
    score u v = score x y := by
  cases a <;> cases b <;> simp [score,sign] at e <;> omega

theorem score_inj (u : Word n) : Function.Injective (score u) := by
  induction u with
  | nil => intro v w _; cases v; cases w; rfl
  | bit a u ih =>
    intro v w e
    cases v
    cases w
    obtain rfl := peel e
    rw [ih (peeled e)]

theorem scores {u v x y : Word n} (e : score u v = score x y)
    (f : score v u = score y x) : u = x ∧ v = y := by
  induction u with
  | nil => cases v; cases x; cases y; exact ⟨rfl,rfl⟩
  | bit a u ih =>
    cases v
    cases x
    cases y
    obtain rfl := peel e
    obtain rfl := peel f
    obtain ⟨rfl,rfl⟩ := ih (peeled e) (peeled f)
    exact ⟨rfl,rfl⟩

theorem score_prefix {p q r : Word t} {u v x y : Word n}
    (e : score (join p u) (join q v) = score (join p x) (join r y)) :
    q = r ∧ score u v = score x y := by
  induction p with
  | nil => cases q; cases r; exact ⟨rfl,e⟩
  | bit a p ih =>
    cases q
    cases r
    simp only [join] at e
    obtain rfl := peel e
    obtain ⟨rfl,h⟩ := ih (peeled e)
    exact ⟨rfl,h⟩

end Double
end A57.Witness
