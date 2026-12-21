import A57.Peak.Profiles

/-!
# Consequences of a singleton state class
-/
set_option autoImplicit false
noncomputable section
namespace A57.Peak
open Finset Matrix
open scoped Classical

open A57.Order A57.Order.RootCode
variable {V : Type*} [Fintype V] [DecidableEq V] {C : RootCode V} {z : V → ℝ}
  (h : C.Keep z)

structure Hole (h : C.Keep z) where
  i : V
  hit : Hits h i
  j : V
  residual : j ∈ rest C i
  t : Level h
  single : size h t = 1

def weight (l : Level h) := size h l - 1

theorem weight_cast (l : Level h) : (weight h l:ℝ) = (size h l : ℝ) - 1 := by
  rw [weight,Nat.cast_sub (pos h l),Nat.cast_one]

variable {h}
namespace Hole
variable (H : Hole h)

def len := (rest C H.i).card

theorem len_pos : 0 < H.len := card_pos.mpr ⟨H.j,H.residual⟩

theorem equation (l : Level h) :
    (size h l:ℝ) * (H.len * C.frame (pick h l) H.j ^ 2) = weight h l := by
  rw [weight_cast]
  simpa only [picked,len] using mass h H.hit H.single H.residual (pick h l)

include H in
theorem inj : Function.Injective (size h) := by
  intro a b he
  have hw : weight h a = weight h b := by rw [weight,weight,he]
  have ha := H.equation a
  rw [he,hw,← H.equation b] at ha
  have hp : (size h b:ℝ) ≠ 0 := by exact_mod_cast (pos h b).ne'
  have hq : (H.len:ℝ) ≠ 0 := by exact_mod_cast H.len_pos.ne'
  have hab := mul_left_cancel₀ hq (mul_left_cancel₀ hp ha)
  have ht := change_level h H.j (pick h a) (pick h b)
  rw [hab,sub_self] at ht
  have hn := varies h (absent h H.hit H.single H.residual)
  have hd := sub_eq_zero.mp ((mul_eq_zero.mp ht.symm).resolve_right hn)
  have eq : index h (pick h a) = index h (pick h b) := by
    apply Subtype.ext
    change levels h _ = levels h _
    exact_mod_cast hd
  rwa [picked,picked] at eq

theorem unique (l : Level h) : size h l = 1 ↔ l = H.t := by
  rw [← H.single,H.inj.eq_iff]

theorem even (l : Level h) (hl : l ≠ H.t) : Even (size h l) := by
  by_contra hodd
  exact hl ((H.unique l).mp (singleton h H.hit l hodd))

theorem large (l : Level h) (hl : l ≠ H.t) : 1 < size h l :=
  lt_of_le_of_ne (pos h l) (Ne.symm ((H.unique l).not.mpr hl))

theorem seen (l : Level h) (hl : l ≠ H.t) : C.frame (pick h l) H.j ≠ 0 := by
  intro h0
  have he := H.equation l
  rw [weight_cast,h0,zero_pow (by decide : 2 ≠ 0),mul_zero,mul_zero,eq_comm,sub_eq_zero] at he
  exact hl ((H.unique l).mp (by exact_mod_cast he))

end Hole

end A57.Peak
end
