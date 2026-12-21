import Witness.Words

/-!
# The binary displacement sets of Theorem H

A set with signs is specified by a function taking values in 0, 1 and -1.
Adding a bit puts the old set below a prefix of 00. Above a prefix
of 1 the new digit chooses between a bent sign and its negative.
All columns use exactly the same support.
-/
set_option autoImplicit false
namespace A57.Witness
namespace Tiles
open Word Finset
variable {n L b : ℕ}

def stack (f g : Word n → ℤ) : Word (n+1) → ℤ
  | bit false x => f x
  | bit true x => g x

def pad (f : Word n → ℤ) := stack f (fun _ => 0)

theorem stack_sum (f g : Word n → ℤ) (c : Bool) (u : Word n) :
    fourier (stack f g) (bit c u) = fourier f u + sign c true * fourier g u := by
  rw [Word.split]
  rfl

@[simp] theorem null_sum (u : Word n) : fourier (fun _ => 0) u = 0 := by
  simp [fourier]

@[simp] theorem pad_sum (f : Word n → ℤ) (c : Bool) (u : Word n) :
    fourier (pad f) (bit c u) = fourier f u := by
  simp [pad,stack_sum]

theorem pad_abs (f : Word n → ℤ) : (fun x => |pad f x|) = pad (fun x => |f x|) := by
  funext x
  cases x with
  | bit c x => cases c <;> simp [pad,stack]

theorem stack_abs (f g : Word n → ℤ) :
    (fun x => |stack f g x|) = stack (fun x => |f x|) (fun x => |g x|) := by
  funext x
  cases x with
  | bit c x => cases c <;> rfl

def bent : (m : ℕ) → Word (2*m) → ℤ
  | 0 => fun _ => 1
  | m+1 => stack (stack (bent m) (bent m)) (stack (bent m) (fun x => -bent m x))

theorem bent_abs (m : ℕ) (x : Word (2*m)) : |bent m x| = 1 := by
  induction m with
  | zero => simp [bent]
  | succ m ih =>
    change Word (2*m+1+1) at x
    cases x
    rename_i a x
    cases x
    rename_i b x
    cases a <;> cases b <;> simp [bent,stack,ih]

theorem bent_sum (m : ℕ) (u : Word (2*m)) :
    ∃ η : ℤ, (η = 1 ∨ η = -1) ∧ fourier (bent m) u = 2^m * η := by
  induction m with
  | zero =>
    refine ⟨1,Or.inl rfl,?_⟩
    cases u
    rw [fourier,sum_zero]
    decide
  | succ m ih =>
    change Word (2*m+1+1) at u
    cases u
    rename_i a u
    cases u
    rename_i b u
    obtain ⟨η,he,hs⟩ := ih u
    have neg : fourier (fun x => -bent m x) u = -fourier (bent m) u := by
      simp [fourier]
    refine ⟨sign a b * η,?_,?_⟩
    · cases a <;> cases b <;> rcases he with rfl|rfl <;> decide
    · cases a <;> cases b <;> simp [bent,stack_sum,neg,hs,sign,pow_succ] <;> ring

theorem flat_sum (m : ℕ) (u : Word (2*m)) :
    2^(2*m) ∣ fourier (fun x => |bent m x|) u := by
  have h : fourier (fun x => |bent m x|) u = if u = zero _ then 2^(2*m) else 0 := by
    simpa [fourier,bent_abs] using Word.orthogonal u (zero _)
  rw [h]
  split <;> simp

abbrev width (L b : ℕ) := 2*(L+b)+1
def mask (L : ℕ) : {b : ℕ} → Word b → Word (width L b) → ℤ
  | _, nil => pad (bent L)
  | b+1, bit c z => @stack (width L b+1) (pad (mask L z)) (if c then bent (L+b+1) else fun x => -bent (L+b+1) x)

theorem small (L : ℕ) (z : Word b) (x : Word (width L b)) :
    |mask L z x| = 0 ∨ |mask L z x| = 1 := by
  induction z with
  | nil =>
    change Word (2*L+1) at x
    cases x
    rename_i a x
    cases a <;> simp [mask,pad,stack,bent_abs]
  | @bit b c z ih =>
    change Word (width L b+1+1) at x
    cases x
    rename_i a x
    cases x
    rename_i d x
    cases a
    · cases d
      · exact ih x
      · exact Or.inl rfl
    · right
      cases c <;> simp [mask,stack,bent_abs]

theorem even_sum (hL : 1 ≤ L) (z : Word b) (u : Word (width L b)) :
    2^(L+1) ∣ fourier (fun x => |mask L z x|) u := by
  induction z with
  | nil =>
    change Word (2*L+1) at u
    cases u
    rename_i a u
    change _ ∣ fourier (fun x => |pad (bent L) x|) (bit a u)
    rw [pad_abs,pad_sum]
    exact dvd_trans (pow_dvd_pow _ (show L+1 ≤ 2*L by omega)) (flat_sum L u)
  | @bit b c z ih =>
    change Word (width L b+1+1) at u
    cases u
    rename_i a u
    cases u
    rename_i d u
    change _ ∣ fourier (fun x => |stack (pad (mask L z))
      (if c then bent (L+b+1) else fun x => -bent (L+b+1) x) x|) (bit a (bit d u))
    rw [stack_abs,stack_sum,pad_abs,pad_sum]
    refine dvd_add (ih u) (dvd_mul_of_dvd_right ?_ _)
    have h := dvd_trans (pow_dvd_pow _ (show L+1 ≤ 2*(L+b+1) by omega))
      (flat_sum (L+b+1) (bit d u))
    cases c <;> simpa using! h

def extend (A : Word b → ℤ) (s : ℤ) : Word (b+1) → ℤ
  | bit c z => A z + if c then 2*2^b*s else -(2*2^b*s)

structure Code (A : Word b → ℤ) : Prop where
  odd : ∀ x y, (A x + A y) % 4 = 2
  unique : Function.Injective A
  diameter : ∀ x y, A x - A y < 4*2^b

theorem next {A : Word b → ℤ} (h : Code A) {s : ℤ} (hs : s = 1 ∨ s = -1) :
    Code (extend A s) := by
  constructor
  · intro x y
    cases x with
    | bit a x =>
      cases y with
      | bit c y =>
        have := h.odd x y
        cases a <;> cases c <;> rcases hs with rfl|rfl <;> simp [extend] <;> omega
  · intro x y he
    cases x with
    | bit a x =>
      cases y with
      | bit c y =>
        have hf := h.diameter x y
        have hg := h.diameter y x
        have hh : a = c := by
          cases a <;> cases c <;> rcases hs with rfl|rfl <;> simp [extend] at he ⊢ <;> omega
        subst c
        simp only [extend,add_left_inj] at he
        rw [h.unique he]
  · intro x y
    cases x with
    | bit a x =>
      cases y with
      | bit c y =>
        have hf := h.diameter x y
        have hg := h.diameter y x
        cases a <;> cases c <;> rcases hs with rfl|rfl <;>
          simp [extend,pow_succ] <;> omega

/-- All possible column codes are decoded simultaneously, with common
signs at a given frequency. -/
theorem encode (L b : ℕ) (u : Word (width L b)) :
    ∃ A : Word b → ℤ, Code A ∧ ∀ z, fourier (mask L z) u = 2^L * A z := by
  induction b with
  | zero =>
    change Word (2*L+1) at u
    cases u
    rename_i a u
    obtain ⟨η,he,hs⟩ := bent_sum L u
    refine ⟨fun _ => η,⟨?_,?_,?_⟩,?_⟩
    · intro x y
      rcases he with rfl|rfl <;> decide
    · intro x y _
      cases x
      cases y
      rfl
    · intro x y
      simp
    · intro z
      cases z
      change fourier (pad (bent L)) (bit a u) = _
      rw [pad_sum,hs]
  | succ b ih =>
    change Word (width L b+1+1) at u
    cases u
    rename_i a u
    cases u
    rename_i d u
    obtain ⟨A,hA,ha⟩ := ih u
    obtain ⟨η,he,hs⟩ := bent_sum (L+b+1) (bit d u)
    have he' : sign a true * η = 1 ∨ sign a true * η = -1 := by
      cases a <;> rcases he with rfl|rfl <;> decide
    refine ⟨_,next hA he',?_⟩
    intro z
    cases z with
    | bit c z =>
      change fourier (stack (pad (mask L z))
        (if c then bent (L+b+1) else fun x => -bent (L+b+1) x)) (bit a (bit d u)) = _
      rw [stack_sum,pad_sum,ha]
      cases c
      · have hneg : fourier (fun x => -bent (L+b+1) x) (bit d u) =
            -(fourier (bent (L+b+1)) (bit d u)) := by simp [fourier,sum_neg_distrib]
        simp only [Bool.false_eq_true,↓reduceIte,extend]
        erw [hneg,hs,pow_add,pow_add,pow_one]
        ring
      · simp only [↓reduceIte,hs,extend,pow_add,pow_one]
        ring

end Tiles
end A57.Witness
