import A57.Spin.OrderTwo
import Witness.Bent

/-!
# Two complementary masks with a common product transform
-/
set_option autoImplicit false
noncomputable section
namespace A57.Spin
open Finset Matrix
open scoped Classical

open A57.Witness A57.Witness.Double A57.Witness.Word
variable {l n m d g a b : ℕ}

open Tiles

def Sparse (f : Word n → ℤ) (a : ℕ) :=
  (∀ x, |f x|=0 ∨ |f x|=1) ∧ (∀ u, |fourier f u|=2^a) ∧
    ∀ u, (2:ℤ)^(2*a) ∣ fourier (fun x => |f x|) u

def grow (f : Word n → ℤ) :=
  stack (stack f f) (stack f (fun x => -f x))

theorem grow_sum (f : Word n → ℤ) (x y : Bool) (u : Word n) :
    fourier (grow f) (bit x (bit y u)) = 2 * sign x y * fourier f u := by
  have h : fourier (fun x => -f x) u = -fourier f u := by simp [fourier]
  cases x <;> cases y <;> simp [grow,stack_sum,sign,h] <;> ring

theorem Sparse.grow {f : Word n → ℤ} (h : Sparse f a) :
    Sparse (Spin.grow f) (a+1) := by
  refine ⟨?_,?_,?_⟩
  · intro y
    cases y
    rename_i x u
    cases u with
    | bit y z =>
      cases x <;> cases y <;> simpa [Spin.grow,stack] using h.1 z
  · intro u
    cases u
    rename_i x u
    cases u
    rename_i y u
    rw [grow_sum,abs_mul,abs_mul,h.2.1,pow_succ']
    cases x <;> cases y <;> norm_num [sign]
  · intro u
    cases u
    rename_i x u
    cases u
    rename_i y u
    have hs : (fun z => |Spin.grow f z|) =
        stack (stack (fun z => |f z|) (fun z => |f z|))
          (stack (fun z => |f z|) (fun z => |f z|)) := by
      funext z
      cases z with
      | bit i z => cases z with
        | bit j z => cases i <;> cases j <;> simp [Spin.grow,stack]
    obtain ⟨v,hv⟩ := h.2.2 u
    rw [hs,stack_sum,stack_sum,hv]
    cases x <;> cases y <;> simp [sign,mul_add,pow_add]
    all_goals exact ⟨v,by ring⟩

theorem Sparse.pad {f : Word n → ℤ} (h : Sparse f a) : Sparse (Tiles.pad f) a := by
  refine ⟨?_,?_,?_⟩
  · intro x
    cases x with
    | bit i y =>
      cases i
      · exact h.1 y
      · exact Or.inl rfl
  · intro u
    cases u with
    | bit _ z => rw [pad_sum,h.2.1]
  · intro u
    cases u with
    | bit _ z => rw [pad_abs,pad_sum]; exact h.2.2 z

theorem sparse_bent (m : ℕ) : Sparse (bent m) m := by
  refine ⟨fun x => Or.inr (bent_abs _ _),?_,flat_sum m⟩
  intro u
  obtain ⟨η,hη,he⟩ := bent_sum m u
  rcases hη with h|h <;> simp [he,h]

def Together (d a b : ℕ) := ∃ f g : Word (2*d) → ℤ,
  Sparse f a ∧ Sparse g b ∧ ∀ u, fourier f u * fourier g u = fourier (bent d) u

theorem Together.swap (h : Together d a b) : Together d b a := by
  obtain ⟨f,g,hf,hg,he⟩ := h
  exact ⟨g,f,hg,hf,fun u => (mul_comm _ _).trans (he u)⟩

theorem Together.next (h : Together d a b) : Together (d+1) (a+1) b := by
  obtain ⟨f,g,hf,hg,he⟩ := h
  refine ⟨grow f,pad (pad g),hf.grow,hg.pad.pad,?_⟩
  intro u
  change Word (2*d+1+1) at u
  cases u
  rename_i x u
  cases u
  rename_i y u
  change fourier (grow f) _ * fourier (pad (pad g)) _ = fourier (grow (bent d)) _
  rw [grow_sum,grow_sum,pad_sum,pad_sum,mul_assoc,he]

theorem together_exists (hd : d=a+b) : Together d a b := by
  subst d
  induction b with
  | zero =>
    induction a with
    | zero =>
      refine ⟨bent 0,bent 0,sparse_bent 0,sparse_bent 0,fun u => ?_⟩
      cases u
      rw [fourier,Word.sum_zero]
      decide
    | succ a ih => exact ih.next
  | succ b ih => exact ih.swap.next.swap

end A57.Spin
end
