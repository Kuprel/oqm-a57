import Witness.Bent
import Witness.MarkedPairs

/-!
# Disjoint regions of the two-copy graph

An active region is a union of cylinders over the first word and
the two auxiliary bits. A sign on such a cylinder separates a single
possible position of the first nonzero frequency bit.
-/
set_option autoImplicit false
noncomputable section
namespace A57.Witness
open Word Finset
namespace Double

abbrev Region (a b : ℕ) := (Word a × Word b) × Aux
abbrev Core (r : ℕ) := Region r r
abbrev Site (r c : ℕ) := Core r × Word c

variable {r a b c j k : ℕ}

def frame (p : r = a+j) (q : r = b+k) :
    Core r ≃ (Word j × Word k) × Region a b where
  toFun x := (((cut p x.1.1).1,(cut q x.1.2).1),
    ((cut p x.1.1).2,(cut q x.1.2).2),x.2)
  invFun w := (((cut p).symm (w.1.1,w.2.1.1),(cut q).symm (w.1.2,w.2.1.2)),w.2.2)
  left_inv x := by simp
  right_inv w := by simp

theorem frame_phase (p : r = a+j) (q : r = b+k) (u x : Core r) :
    phase (frame p q u) (frame p q x) = phase u x := by
  simp only [phase_prod,phase_word,frame,Equiv.coe_fn_mk]
  rw [cut_char p u.1.1 x.1.1,cut_char q u.1.2 x.1.2]
  ring

def wrap (i : Fin r) (q : r = b+k) (z : Word k) (f : Region (after i) b → ℤ)
    (x : Core r) : ℤ :=
  let w := frame (split_eq i) q x
  (phase (lastUnit i) w.1.1 * pulse z w.1.2) * f w.2

theorem W_wrap (i : Fin r) (q : r = b+k) (z : Word k) (f : Region (after i) b → ℤ)
    (u : Core r) :
    W (wrap i q z f) u =
      if firstOne u.1.1 = i.val then
        2^(i.val+1) * char (cut q u.1.2).1 z * W f (frame (split_eq i) q u).2
      else 0 := by
  let h := fun p : Word (i.val+1) × Word k => phase (lastUnit i) p.1 * pulse z p.2
  let g := fun x : (Word (i.val+1) × Word k) × Region (after i) b => h x.1 * f x.2
  change W (fun x => g (frame (split_eq i) q x)) u = _
  rw [W_transport _ (frame_phase _ _) g]
  unfold g
  rw [W_prod h f]
  unfold h
  rw [W_prod,W_phase,W_pulse,phase_word]
  simp only [at_first u.1.1 i]
  change ((if (divide i u.1.1).1 = lastUnit i then (2:ℤ)^(i.val+1) else 0) * _ * _) = _
  split <;> simp [frame]

theorem wrap_ne {i : Fin r} {q : r = b+k} {z : Word k} {f : Region (after i) b → ℤ}
    {x : Core r} (h : wrap i q z f x ≠ 0) : (cut q x.1.2).1 = z := by
  by_contra hn
  simp [wrap,frame,pulse,hn] at h

theorem wrap_abs (i : Fin r) (q : r = b+k) (z : Word k) {f : Region (after i) b → ℤ}
    (hf : ∀ x, |f x| = 1) (x : Core r) :
    |wrap i q z f x| = pulse z (cut q x.1.2).1 := by
  simp only [wrap,abs_mul,phase_abs,one_mul,hf,mul_one]
  change |pulse z (cut q x.1.2).1| = _
  unfold pulse
  split <;> simp

def leading : (m : ℕ) → {n : ℕ} → Word n → Word m
  | 0, _, _ => nil
  | m+1, _, nil => zero (m+1)
  | m+1, _, bit b w => bit b (leading m w)

@[simp] theorem leading_join (p : Word k) (w : Word r) : leading k (join p w) = p := by
  induction p with
  | nil => rfl
  | bit b p ih => simp [join,leading,ih]

@[simp] theorem leading_twice (h : a ≤ k) (x : Word r) :
    leading a (leading k x) = leading a x := by
  induction a generalizing r k with
  | zero => rfl
  | succ a ih =>
    cases k with
    | zero => omega
    | succ k =>
      cases x with
      | nil =>
        have e (m n : ℕ) : leading m (zero n) = zero m := by
          induction m generalizing n with
          | zero => rfl
          | succ m hm => cases n <;> simp [zero,leading,hm]
        rw [leading,e,leading]
      | bit b x => simp only [leading,ih (Nat.le_of_succ_le_succ h)]

theorem head_cut {x : Word r} {q : r = a+k} {p : Word k} (h : (cut q x).1 = p) :
    leading k x = p := by
  subst r
  change (parts a k x).1 = p at h
  rw [← whole x,leading_join,h]

theorem front_one (hr : 0 < r) (x : Word r) :
    leading 1 x = bit (decide (firstOne x = 0)) nil := by
  cases x with
  | nil => exact False.elim (by omega)
  | bit b w => cases b <;> simp [leading,firstOne]

end Double
end A57.Witness
end
