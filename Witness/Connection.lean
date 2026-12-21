import Witness.Links

/-!
# A signed connection whose spectral value identifies a route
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

omit [Fintype K] in
theorem pivot (h : R.root.Nonempty) :
    ∃ d : G.Label, G.cut R.root d ≠ G.cut R.root G.unit ∧ ∀ j, d (R.ix j) = G.unit (R.ix j) := by
  obtain ⟨k,hk⟩ := h
  have ht : 1 < G.h k := by have := G.multiple k; have := G.pos k; omega
  let _ : Nontrivial (Fin (G.h k)) := Fintype.one_lt_card_iff_nontrivial.mp (by simpa using ht)
  obtain ⟨a,ha⟩ := exists_ne (G.unit k)
  let d := Function.update G.unit k a
  refine ⟨d,?_,?_⟩
  · intro he
    have he' : d k = G.unit k := congrFun he ⟨k,hk⟩
    exact ha ((Function.update_self k a G.unit).symm.trans he')
  · intro j
    have hne : R.ix j ≠ k := by rintro e; exact R.fresh j (e.symm ▸ hk)
    exact Function.update_of_ne hne _ _

variable [Nonempty K]

theorem connect (D : R.Book n) (res : R.Reserve) (hr : R.root.Nonempty)
    (hb : 1 ≤ b) (hm : 12 ≤ n+span b)
    (low : 2^((n+span b)/2+4) ≤ G.volume R.root)
    (f s : Word (n+span b) → ℤ) (hf : ∀ z, |f z| = 1) (h : Fiber n (b+2) f)
    (ht : ∀ u, fourier f u = 2*s u) (hs : ∀ u, |s u| < 2^((n+span b)/2+1)) :
    ∃ L : Link G ((G.volume R.root:ℤ)/4) s, ∀ u x y,
      G.cut R.root x = G.cut R.root y → L.val u x = L.val u y →
      ∀ j, x (R.ix j) = y (R.ix j) := by
  obtain ⟨d,hd,hc⟩ := R.pivot hr
  let L : Link G ((G.volume R.root:ℤ)/4) s := {
    network := D.signed d f hf
    val := fun u => D.modified d f u (s u)
    transform := fun i u => D.transform d f u (s u) (ht u) i
    fixed := fun u => D.unchanged hd f u _
    residue := fun u => D.residue hr d f u _
    small := by
      intro u
      have hp : (2:ℤ)^((n+span b)/2+4) ≤ G.volume R.root := by exact_mod_cast low
      rw [show (n+span b)/2+4 = (n+span b)/2+1+3 by omega,pow_add] at hp
      norm_num at hp
      have := hs u
      omega
    bound := fun u => D.bounded hb hm d h u (hs u) }
  exact ⟨L,fun u _ _ he hx => D.recover res hr hc h u (s u) he hx⟩

end Route

end Many
end A57.Witness
end
