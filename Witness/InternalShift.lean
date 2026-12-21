import Witness.Traces
import Witness.BinaryTiles

/-!
# Distinct internal shifts for all the coordinates in the first route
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

def extra (u : Word (width b+n)) (j : Fin r) :=
  ∑ c, fourier (fun z => |D.trace j c z|) u

def digit (u : Word (width b+n)) (j : Fin r) (c : R.Level j) :=
  D.datum u j c + if R.view j G.unit = c then D.extra u j / 2 else 0

omit [Fintype K] in
theorem extra_four (u : Word (width b+n)) (j : Fin r) : 4 ∣ D.extra u j :=
  dvd_sum (fun c _ => D.unsigned j c u)

omit [Fintype K] in
theorem readable_shift (u : Word (width b+n)) : R.Readable (D.digit u) := by
  apply D.readable (u := (parts (span b) 2 (parts (width b) n u).2).2)
  · intro j c hc
    have he : R.view j G.unit ≠ c := by rintro rfl; exact hc rfl
    rw [digit,if_neg he,add_zero]
    exact (D.reading j c u).2.2 hc
  · intro j c hc
    rw [digit,(D.reading j c u).2.1 hc]
    have := D.extra_four u j
    split <;> omega

def shift (u : Word (width b+n)) (i : G.Label) :=
  R.totalValue (D.digit u) (fun _ => 0) i

theorem divisible (u : Word (width b+n)) (i : G.Label) : 256 ∣ D.shift u i := by
  simp only [shift,totalValue,mul_zero,add_zero]
  exact dvd_sum fun j _ => dvd_mul_of_dvd_left (by exact_mod_cast R.multiple j) _

theorem distinguish (res : R.Reserve) (empty : R.root = ∅)
    (u : Word (width b+n)) {i k : G.Label} (he : D.shift u i = D.shift u k) :
    ∀ j, i (R.ix j) = k (R.ix j) := by
  apply R.extract res (D.readable_shift u) (fun _ => 0) _ he
  funext l
  have := l.property
  simp [empty] at this

def insideValue (i : G.Label) (j : Fin r) (z : Word (width b+n)) :=
  ∑ c : R.Level j, G.tileValue c (D.trace j c z) i

omit [Fintype K] in
theorem layer (i : G.Label) (j : Fin r) (u : Word (width b+n)) :
    fourier (D.insideValue i j) u = (R.size j:ℤ) * D.digit u j (R.view j i) := by
  unfold insideValue
  simp only [Grid.tileValue,W.sum,W.mul,W.add,W.test,sum_add_distrib,← mul_sum,
    sum_ite_eq',mem_univ,↓reduceIte]
  have hh : (R.size j:ℤ) = 2*((R.size j:ℤ)/2) := by have := R.multiple j; omega
  have he : 2*(D.extra u j/2) = D.extra u j := by have := D.extra_four u j; omega
  have hz := (D.reading j (R.view j i) u).1
  unfold digit
  by_cases hi : R.view j G.unit = R.view j i
  · simp only [← show R.size j = G.volume (R.dom j) from rfl,
      ← show R.view j i = G.cut (R.dom j) i from rfl,
      ← show R.view j G.unit = G.cut (R.dom j) G.unit from rfl,hi,↓reduceIte]
    change ((R.size j:ℤ)/2)*(fourier (D.trace j (R.view j i)) u + D.extra u j) = _
    rw [← hz]
    conv => lhs; arg 2; arg 2; rw [← he]
    conv => rhs; lhs; rw [hh]
    ring
  · simp only [← show R.size j = G.volume (R.dom j) from rfl,
      ← show R.view j i = G.cut (R.dom j) i from rfl,
      ← show R.view j G.unit = G.cut (R.dom j) G.unit from rfl,hi,↓reduceIte,
      sum_const_zero,add_zero,← hz]
    conv => rhs; lhs; rw [hh]
    ring

end Book

end Route

end Many
end A57.Witness
end
