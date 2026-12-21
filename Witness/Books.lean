import Witness.Routing
import Witness.Leading

/-!
# Common word length and distinct nonzero addresses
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

abbrev Tickets := Σ j, R.Level j

omit [Fintype K] in
theorem room (h : ∀ j, R.size j ≤ 2^n) : Fintype.card R.Tickets ≤ r*2^n := by
  unfold Tickets
  rw [Fintype.card_sigma]
  simpa using sum_le_sum (s := univ) (f := fun j => Fintype.card (R.Level j))
    (g := fun _ => 2^n) (fun j _ => by unfold Level; rw [G.node_size]; exact h j)

structure Book (n : ℕ) where
  addr : R.Tickets ↪ Word n
  nz : ∀ k, addr k ≠ zero n
  code : ∀ j, Fin (G.h (R.ix j)) ↪ Word b
  small : ∀ j z u, |fourier (portion (code j z)) u| ≤ 4*2^(R.bits j)

omit [Fintype K] in
theorem book (h : Fintype.card R.Tickets < 2^n) : Nonempty (R.Book n) := by
  let U := univ.erase (zero n)
  have hc : U.card = 2^n - 1 := by simp [U]
  obtain ⟨e⟩ : Nonempty (R.Tickets ↪ ↥U) :=
    Function.Embedding.nonempty_of_card_le (by rw [Fintype.card_coe,hc]; omega)
  choose f hf using fun j => wordbook (R.cap j) (R.enough j)
  exact ⟨e.trans (Function.Embedding.subtype (· ∈ U)),fun k => (mem_erase.mp (e k).property).1,f,hf⟩

namespace Book
variable {R} (D : R.Book n)

def text (j : Fin r) (c : R.Level j) : Word b := D.code j (R.last j c)

def Matches (F : ∀ j, R.Level j → ℤ) (u : Word (span b)) :=
  ∀ j c, R.last j c ≠ G.unit (R.ix j) → |F j c| = |fourier (portion (D.text j c)) u|

omit [Fintype K] in
theorem readable {F : ∀ j, R.Level j → ℤ} {u : Word (span b)} (h : D.Matches F u)
    (e : ∀ j c, R.last j c = G.unit (R.ix j) → 2 ∣ F j c) : R.Readable F := by
  refine ⟨e,?_,?_⟩
  · intro j c hc
    rw [← dvd_abs,h j c hc]
    exact ⟨odd_reading _ _,D.small j _ _⟩
  · intro j c d hc hd he
    rw [h j c hc,h j d hd] at he
    exact (D.code j).injective (decode _ he)

omit [Fintype K] in
theorem distinct {i j : Fin r} {c : R.Level i} {d : R.Level j}
    (he : D.addr ⟨i,c⟩ = D.addr ⟨j,d⟩) : i = j ∧ HEq c d := by
  exact Sigma.mk.inj (D.addr.injective he)

end Book

end Route

end Many
end A57.Witness
end
