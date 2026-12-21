import Witness.Tiles
import Mathlib.Tactic.Linarith

/-!
# Recovering seven bits from one shift modulo 256

At stage i use a fresh pivot and an indicator on 2(i+1) of the
earlier coordinates. The transform on those coordinates is 2^i times
an odd number. The first pivot uses a singleton.
-/
set_option autoImplicit false
namespace A57.Witness
namespace Pivots
open Word Tiles Finset
variable {n i : ℕ}

def Binary (f : Word n → ℤ) : Prop := ∀ x, f x = 0 ∨ f x = 1

def Level (i : ℕ) (f : Word n → ℤ) : Prop :=
  Binary f ∧ ∀ u, ∃ t : ℤ, fourier f u = 2^i * (2*t+1)

def minus (i : ℕ) (x : Word (2*(i+1))) : ℤ := if bent (i+1) x = -1 then 1 else 0

theorem formula (i : ℕ) (u : Word (2*(i+1))) :
    2 * fourier (minus i) u =
      fourier (fun x => |bent (i+1) x|) u - fourier (bent (i+1)) u := by
  rw [fourier,fourier,fourier,mul_sum,← sum_sub_distrib]
  apply sum_congr rfl
  intro x _
  have h := bent_abs (i+1) x
  rw [h]
  rw [abs_eq (show (0 : ℤ) ≤ 1 by decide)] at h
  rcases h with h|h <;> simp [minus,h]
  ring

theorem minus_level (i : ℕ) : Level i (minus i) := by
  refine ⟨fun x => by unfold minus; split <;> simp,?_⟩
  intro u
  have h := formula i u
  obtain ⟨a,ha⟩ : (2:ℤ)^(i+2) ∣ fourier (fun x => |bent (i+1) x|) u :=
    dvd_trans (pow_dvd_pow _ (show i+2 ≤ 2*(i+1) by omega)) (flat_sum (i+1) u)
  obtain ⟨η,hη,hb⟩ := bent_sum (i+1) u
  rw [ha,hb] at h
  rcases hη with rfl|rfl
  · refine ⟨a-1,?_⟩
    rw [pow_succ,pow_succ] at h
    linarith
  · refine ⟨a,?_⟩
    rw [pow_succ,pow_succ] at h
    linarith

theorem available (h : 2*(i+1) ≤ n) : ∃ f : Word n → ℤ, Level i f := by
  induction n, h using Nat.le_induction with
  | base => exact ⟨_,minus_level i⟩
  | succ n _ ih =>
    obtain ⟨f,hf,hl⟩ := ih
    refine ⟨pad f,?_,?_⟩
    · intro x
      cases x with
      | bit a x => cases a; exact hf x; exact Or.inl rfl
    · intro u
      cases u with
      | bit a u => rw [pad_sum]; exact hl u

def first (x : Word 9) : ℤ := if x = bit true (zero 8) then 1 else 0

@[simp] theorem first_sum (v : Bool) (u : Word 8) :
    fourier first (bit v u) = sign v true := by
  have eq : char u (zero 8) = 1 := by rw [Word.symmetric,at_zero]
  simp [fourier,first,char,eq]

/-- The address occupies the leading bits. Its low bit is recoverable
even when all eight bits of the remaining word are unknown. -/
def low : {i : ℕ} → Word (9+i) → Bool
  | 0, bit a _ => a
  | i+1, bit _ u => @low i u

def rest : {i : ℕ} → Word (9+i) → Word 8
  | 0, bit _ u => u
  | i+1, bit _ u => @rest i u

structure Address (i : ℕ) (f : Word (9+i) → ℤ) : Prop where
  binary : Binary f
  avoids : f (zero _) = 0
  recover : ∀ u v, (2:ℤ)^(i+2) ∣ fourier f u - fourier f v →
    low u = low v ∧ (rest u = rest v → u = v)

theorem start : Address 0 first := by
  refine ⟨fun x => by unfold first; split <;> simp,by decide,?_⟩
  intro u v h
  cases u with
  | bit a u =>
    cases v with
    | bit b v =>
      rw [first_sum,first_sum] at h
      have e : a = b := by
        have all : ∀ x y : Bool, (4:ℤ) ∣ sign x true - sign y true → x = y := by decide
        exact all a b h
      subst b
      exact ⟨rfl,fun he => congrArg (bit a) he⟩

theorem next {f : Word (9+i) → ℤ} (hf : Address i f)
    {g : Word (9+i) → ℤ} (hg : Level (i+1) g) : Address (i+1) (stack f g) := by
  refine ⟨?_,hf.avoids,?_⟩
  · intro x
    cases x with
    | bit a x => cases a; exact hf.binary x; exact hg.1 x
  intro x y h
  cases x
  rename_i a x
  cases y
  rename_i b y
  rw [stack_sum,stack_sum] at h
  obtain ⟨r,hr⟩ := hg.2 x
  obtain ⟨s,hs⟩ := hg.2 y
  have lo : (2:ℤ)^(i+2) ∣ fourier f x - fourier f y := by
    have hd : (2:ℤ)^(i+2) ∣ sign a true * fourier g x - sign b true * fourier g y := by
      rw [hr,hs,pow_succ]
      cases a <;> cases b <;> simp [sign]
      · exact ⟨r-s,by ring⟩
      · exact ⟨r+s+1,by ring⟩
      · exact ⟨-r-s-1,by ring⟩
      · exact ⟨s-r,by ring⟩
    have hw : (2:ℤ)^(i+2) ∣
        fourier f x + sign a true * fourier g x - (fourier f y + sign b true * fourier g y) :=
      dvd_trans (pow_dvd_pow _ (show i+2 ≤ i+1+2 by omega)) h
    have hz := dvd_sub hw hd
    ring_nf at hz ⊢
    exact hz
  obtain ⟨h1,h2⟩ := hf.recover x y lo
  refine ⟨h1,fun he => ?_⟩
  obtain rfl := h2 he
  have e : a = b := by
    obtain ⟨w,hw⟩ := h
    rw [hr] at hw
    have hh : sign a true * (2*r+1) - sign b true * (2*r+1) = 4*w := by
      apply mul_left_cancel₀ (pow_ne_zero (i+1) (by decide : (2:ℤ) ≠ 0))
      rw [pow_add (2:ℤ) (i+1) 2] at hw
      linarith
    cases a <;> cases b <;> simp [sign] at hh ⊢ <;> omega
  rw [e]

theorem make (i : ℕ) (hi : i ≤ 6) : ∃ f, Address i f := by
  induction i with
  | zero => exact ⟨_,start⟩
  | succ i ih =>
    obtain ⟨f,hf⟩ := ih (by omega)
    obtain ⟨g,hg⟩ := available (show 2*(i+1+1) ≤ 9+i by omega)
    exact ⟨_,next hf hg⟩

end Pivots
end A57.Witness
