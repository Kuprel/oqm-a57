import Witness.Signals

/-!
# Information in the two magnitudes

With just the second bit of the final pair, the unordered magnitudes
determine the XORs of the two bits in each ordinary pair. With both
bits, the initial bit and the order of the magnitudes, the entire
frequency is determined.
-/
set_option autoImplicit false
namespace A57.Witness.Signals
open Word
variable {n : ℕ}

def odd (x : ℤ × ℤ) := x.1 % 2 = 1 ∧ x.2 % 2 = 1

def related (x y : ℤ × ℤ) : Prop :=
  (x.1 = y.1 ∧ x.2 = y.2) ∨ (x.1 = -y.1 ∧ x.2 = -y.2) ∨
  (x.1 = y.2 ∧ x.2 = y.1) ∨ (x.1 = -y.2 ∧ x.2 = -y.1)

def ordered (x y : ℤ × ℤ) : Prop := x.1^2 = y.1^2 ∧ x.2^2 = y.2^2
def unordered (x y : ℤ × ℤ) : Prop := ordered x y ∨ ordered x y.swap

set_option maxHeartbeats 2500000 in
theorem back {x y : ℤ × ℤ} (hx : odd x) (hy : odd y) (a b c d : Bool)
    (h : related (advance false a b x.1 x.2) (advance false c d y.1 y.2)) :
    (a ^^ b) = (c ^^ d) ∧ related x y := by
  unfold odd at hx hy
  cases a <;> cases b <;> cases c <;> cases d <;>
    simp [related,advance,sign,pm,beta] at h ⊢ <;> omega

set_option maxHeartbeats 1400000 in
theorem last_back {x y : ℤ × ℤ} (hx : odd x) (hy : odd y) (a b c : Bool)
    (h : unordered (advance true a b x.1 x.2) (advance true c b y.1 y.2)) :
    related x y := by
  unfold odd at hx hy
  unfold related
  cases a <;> cases b <;> cases c <;>
    simp only [unordered,ordered,advance,Prod.fst_swap,Prod.snd_swap,sq_eq_sq_iff_eq_or_eq_neg] at h <;>
    simp [sign,pm,beta] at h <;> omega

theorem last_exact {x y : ℤ × ℤ} (hx : odd x) (hy : odd y) (a b : Bool)
    (h : ordered (advance true a b x.1 x.2) (advance true a b y.1 y.2)) :
    x = y := by
  unfold odd at hx hy
  apply Prod.ext
  all_goals
    cases a <;> cases b <;> simp only [ordered,advance,sq_eq_sq_iff_eq_or_eq_neg] at h <;>
      simp [sign,pm,beta] at h <;> omega

theorem exact_back {x y : ℤ × ℤ} (hx : odd x) (hy : odd y) (a b c d : Bool)
    (h : advance false a b x.1 x.2 = advance false c d y.1 y.2) :
    a = c ∧ b = d ∧ x = y := by
  unfold odd at hx hy
  rw [Prod.ext_iff (x := x) (y := y)]
  cases a <;> cases b <;> cases c <;> cases d <;>
    simp [advance,sign,pm,beta] at h ⊢ <;> omega

def tail : {n : ℕ} → Word (1+n) → Bool
  | 0, bit a nil => a
  | n+1, bit _ u => @tail n u

theorem first_step {u v : Word 3} (h : @tail 2 u = @tail 2 v)
    (he : (early 0).val u = (early 0).val v) : u = v := by
  have all : ∀ a b c d e : Bool, (early 0).val (bit a (bit b (bit0 e))) =
      (early 0).val (bit c (bit d (bit0 e))) → (a,b) = (c,d) := by decide +kernel
  cases u
  rename_i a u
  cases u
  rename_i b u
  cases u
  rename_i e u
  cases u
  cases v
  rename_i c v
  cases v
  rename_i d v
  cases v
  rename_i f v
  cases v
  change e = f at h
  subst f
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (all _ _ _ _ _ he)
  rfl

theorem early_exact (k : ℕ) {u v : Word (1+(2+2*k))}
    (h : @tail (2+2*k) u = @tail (2+2*k) v)
    (he : (early k).val u = (early k).val v) : u = v := by
  induction k with
  | zero => exact first_step h he
  | succ k ih =>
    change Word (1+(2+2*k)+2) at u v
    cases u
    rename_i a u
    cases u
    rename_i b u
    cases v
    rename_i c v
    cases v
    rename_i d v
    obtain ⟨rfl,rfl,e⟩ := exact_back (x := (early k).val u) (y := (early k).val v)
      (early_odd k _) (early_odd k _) a b c d he
    rw [ih h e]

abbrev length (k : ℕ) := 1+(2+2*(k+8))+2
def complete (k : ℕ) := (early (k+8)).step true

theorem at_origin (k : ℕ) : (complete k).val (zero _) = (1,3) := by
  change ((early (k+8)).step true).val (bit false (bit false (zero _))) = _
  rw [Pair.value,early_origin]
  decide

theorem bound (k : ℕ) : (complete k).Bound (2^(k+11)) := by
  rw [pow_succ]
  exact Pair.growth _ true (early_bound (k+8))

theorem complete_odd (k : ℕ) (u : Word (length k)) : odd ((complete k).val u) :=
  Pair.parity _ _ _

end A57.Witness.Signals
