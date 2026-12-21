import Witness.Locations
import Witness.LinearWalsh

/-!
# An extra pair of coordinates for the common diagonal shift
-/
set_option autoImplicit false
noncomputable section
namespace A57.Witness
open Word Finset JointLift
namespace Many
variable {r u g m n b t : ℕ}

variable {K : Type} [Fintype K] [DecidableEq K]

namespace Route
variable {G : Grid K} (R : Route G r b)

namespace Book
variable {R} (D : R.Book n)

open Signals

abbrev width (b : ℕ) := span b+2

def trace (j : Fin r) (c : R.Level j) (z : Word (width b+n)) : ℤ :=
  let p := parts (width b) n z
  if p.1 = D.addr ⟨j,c⟩ ∧ R.last j c ≠ G.unit (R.ix j) then
    tensor (portion (D.text j c)) p.2 else 0

omit [Fintype K] in
theorem at_most (j : Fin r) (c : R.Level j) (z : Word (width b+n)) :
    |D.trace j c z| = 0 ∨ |D.trace j c z| = 1 := by
  simp only [trace]
  split
  · generalize (parts (width b) n z).2 = x
    change Word (span b+2) at x
    cases x
    rename_i a x
    cases x
    rename_i d x
    rw [tensor,abs_mul,sign_abs,one_mul]
    rcases selected (D.text j c) x with h|h <;> simp [h,Tiles.bent_abs]
  · simp

omit [Fintype K] in
theorem away {j : Fin r} {c : R.Level j} {z : Word (width b+n)}
    (h : ¬D.pair j c (parts (width b) n z).1) : D.trace j c z = 0 :=
  if_neg h

omit [Fintype K] in
theorem flat (f : Word m → ℤ) (u : Word (m+2)) :
    4 ∣ fourier (fun x => |tensor f x|) u := by
  cases u
  rename_i a u
  cases u
  rename_i d u
  rw [Word.split,Word.split,Word.split]
  cases a <;> cases d <;> simp [tensor,sign]
  omega

omit [Fintype K] in
theorem unsigned (j : Fin r) (c : R.Level j) (u : Word (width b+n)) :
    4 ∣ fourier (fun z => |D.trace j c z|) u := by
  by_cases hc : R.last j c = G.unit (R.ix j)
  · simp [trace,hc]
  rw [Word.separate (D.addr ⟨j,c⟩) (fun z => |tensor (portion (D.text j c)) z|)
    (by
      intro a x
      by_cases he : a = D.addr ⟨j,c⟩ <;> simp [trace,hc,he])]
  exact dvd_mul_of_dvd_right (flat _ _) _

def datum (u : Word (width b+n)) (j : Fin r) (c : R.Level j) :=
  fourier (D.trace j c) u / 2

omit [Fintype K] in
theorem reading (j : Fin r) (c : R.Level j) (u : Word (width b+n)) :
    2 * D.datum u j c = fourier (D.trace j c) u ∧
    (R.last j c = G.unit (R.ix j) → D.datum u j c = 0) ∧
    (R.last j c ≠ G.unit (R.ix j) → |D.datum u j c| =
      |fourier (portion (D.text j c)) (parts (span b) 2 (parts (width b) n u).2).2|) := by
  by_cases hc : R.last j c = G.unit (R.ix j)
  · simp [datum,fourier,trace,hc]
  have ht := Word.separate (f := D.trace j c) (D.addr ⟨j,c⟩) (tensor (portion (D.text j c)))
    (by intro a x; simp [trace,hc]) u
  rw [datum,ht]
  generalize (parts (width b) n u).2 = y
  change Word (span b+2) at y
  cases y
  rename_i a y
  cases y
  rename_i d y
  rw [tensor_sum]
  have hs := char_sign (parts (width b) n u).1 (D.addr ⟨j,c⟩)
  have hd := sign_abs a d
  rw [abs_eq (by decide : (0:ℤ) ≤ 1)] at hd
  rcases hs with hs|hs <;> rcases hd with hd|hd <;>
    simp [hc,hd,hs,parts,abs_eq_max_neg] <;> omega

end Book

end Route

end Many
end A57.Witness
end
