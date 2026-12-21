import Witness.Capacity
import Witness.Channels
import Witness.Orders

/-!
# Using three short words per column
-/
set_option autoImplicit false
noncomputable section
namespace A57.Witness
open Word Finset
namespace JointLift
variable {n b l t : ℕ}

open Signals
variable {I : Type} [Fintype I] [DecidableEq I] {H : Hadamard I} {P : Pair n}

structure Packet (H : Hadamard I) (P : Pair n) (b : ℕ) where
  channels : Channels H P
  code : I → Word b
  identify : ∀ q i j, i ≠ H.unit → j ≠ H.unit → code i = code j →
    ordered (channels.values q i) (channels.values q j) → i = j

theorem addresses (H : Hadamard I) (h : Fintype.card I ≤ 2^n) :
    ∃ f : I ↪ Word n, ∀ j, j ≠ H.unit → f j ≠ zero n := by
  let U := univ.erase (zero n)
  have hr : Fintype.card I ≤ U.card + 1 := by
    rw [show U.card = 2^n - 1 by simp [U]]
    omega
  obtain ⟨D,_,_⟩ := Placement.exists_of_card H h U hr (by simp [U])
  exact ⟨D.addr,D.avoids⟩

theorem allocate (H : Hadamard I) (h : Fintype.card I ≤ 2^n) :
    Nonempty (Allocation H n) := by
  obtain ⟨f,hf⟩ := addresses H h
  have hcard : 1 < Fintype.card I := by rw [H.size]; have := H.positive; omega
  have : Nontrivial I := Fintype.one_lt_card_iff_nontrivial.mp hcard
  obtain ⟨i,hi⟩ := exists_ne H.unit
  exact ⟨⟨f,hf,i,hi⟩⟩

omit [DecidableEq I] in
theorem triple (h : Fintype.card I ≤ 2^(3*l)) :
    Nonempty (I ↪ Word l × Word l × Word l) := by
  apply Function.Embedding.nonempty_of_card_le
  simpa only [Fintype.card_prod,Word.card,show 3*l = l+(l+l) by omega,pow_add] using h

namespace Allocation
variable (D : Allocation H n)

def register (w : I → Word l) (i : I) := bit (decide (i ≠ D.spill)) (w i)

theorem last_word (w : I → Word l) {i j : I} (he : D.register w i = D.register w j) :
    (i = j) ∨ (i ≠ D.spill ∧ j ≠ D.spill ∧ w i = w j) := by
  have h := Word.bit.inj he
  by_cases hi : i = D.spill
  · by_cases hj : j = D.spill
    · exact Or.inl (hi.trans hj.symm)
    · simp [hi,hj] at h
  by_cases hj : j = D.spill
  · simp [hi,hj] at h
  exact Or.inr ⟨hi,hj,h.2⟩

theorem middle (w : I → Word l) {i j : I} (hi : i ≠ H.unit) (hj : j ≠ H.unit)
    (si : i ≠ D.spill) (sj : j ≠ D.spill) {f : Word (n+span l) → ℤ}
    (h : Fiber n (l+2) f) {q : Word (n+span l)}
    (he : |weight f (D.assign w) i q| = |weight f (D.assign w) j q|) : w i = w j := by
  rw [D.absolute w i hi si h,D.absolute w j hj sj h] at he
  exact decode _ he

end Allocation

theorem packet {K : ℤ} (hK : (H.q:ℤ) = 2*K) (even : 2 ∣ K)
    (h : Fintype.card I ≤ 2^n) (hc : Fintype.card I ≤ 2^(3*l)) (hn : 4 ≤ n)
    {P : Pair (n+span l)} (chain : Chain P)
    (small : ∀ q, 2*|(P.val q).1| < K ∧ 2*|(P.val q).2| < K) :
    Nonempty (Packet H P (l+1)) := by
  obtain ⟨D⟩ := allocate H h
  obtain ⟨w⟩ := triple hc
  let a := fun i => (w i).1
  let b := fun i => (w i).2.1
  let c := fun i => (w i).2.2
  obtain ⟨hs,ht⟩ := chain.fibers n (l+2) hn
  have hk : K ≤ 2^n := by
    have hi : (Fintype.card I:ℤ) ≤ 2^n := by exact_mod_cast h
    rw [H.size] at hi
    omega
  let R : Channels H P := {
    K := K
    size := hK
    even := even
    left := D.assign a
    right := D.assign b
    omitS := D.avoids_unit a
    omitT := D.avoids_unit b
    small := small
    capS := fun i q => D.capacity a h hs q (by
      rw [(P.sum q).1,abs_mul,show |(2:ℤ)| = 2 by decide]
      exact (small q).1.trans_le hk) i
    capT := fun i q => D.capacity b h ht q (by
      rw [(P.sum q).2,abs_mul,show |(2:ℤ)| = 2 by decide]
      exact (small q).2.trans_le hk) i }
  refine ⟨R,D.register c,?_⟩
  intro q i j hi hj he ho
  rcases D.last_word c he with eq|⟨si,sj,wr⟩
  · exact eq
  obtain ⟨hx,hy⟩ := R.recover ho
  have ha := D.middle a hi hj si sj hs hx
  have hb := D.middle b hi hj si sj ht hy
  exact w.injective (Prod.ext ha (Prod.ext hb wr))

end JointLift
end A57.Witness
end
