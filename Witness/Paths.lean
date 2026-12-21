import Witness.Connection
import Witness.PairCross
import Witness.InternalBand

/-!
# Three routes that together identify the full label
-/
set_option autoImplicit false
noncomputable section
namespace A57.Witness
open Word Finset JointLift
namespace Many
variable {r u g m n b t : ℕ}

variable {K : Type} [Fintype K] [DecidableEq K]

open Signals Seed

structure Paths (G : Grid K) (r b : ℕ) where
  E : Route G (2*r) b
  S : Route G r b
  T : Route G r b
  empty : E.root = ∅
  common : T.root = S.root
  nonempty : S.root.Nonempty
  shared : ∀ i ∈ S.root, ∃ j, E.ix j = i
  cover : ∀ i, (∃ j, E.ix j = i) ∨ (∃ j, S.ix j = i) ∨ (∃ j, T.ix j = i)
  first : E.Reserve
  second : S.Reserve
  third : T.Reserve

namespace Paths
variable {G : Grid K} (L : Paths G r b)

theorem read_root {x y : G.Label} (he : ∀ j, x (L.E.ix j) = y (L.E.ix j)) :
    G.cut L.S.root x = G.cut L.S.root y := by
  funext ⟨i,hi⟩
  obtain ⟨j,rfl⟩ := L.shared i hi
  exact he j

theorem equal {x y : G.Label} (he : ∀ j, x (L.E.ix j) = y (L.E.ix j))
    (hs : ∀ j, x (L.S.ix j) = y (L.S.ix j)) (ht : ∀ j, x (L.T.ix j) = y (L.T.ix j)) :
    x = y := by
  funext i
  rcases L.cover i with ⟨j,rfl⟩|⟨j,rfl⟩|⟨j,rfl⟩
  · exact he j
  · exact hs j
  · exact ht j

variable [Nonempty K]

def Resolves {P : Pair m} (A : Pairing G P) :=
  ∀ u x y, (∀ j, x (L.E.ix j) = y (L.E.ix j)) →
    ordered (A.values u x) (A.values u y) → x = y

theorem attach (DS : L.S.Book n) (DT : L.T.Book n)
    (hb : 1 ≤ b) (hn : 4 ≤ n) (hm : 12 ≤ n+span b)
    (low : 2^((n+span b)/2+4) ≤ G.volume L.S.root)
    {P : Pair (n+span b)} (h : Chain P) (hp : Normalized P) :
    ∃ A : Pairing G P, L.Resolves A := by
  obtain ⟨hs,ht⟩ := h.fibers n (b+2) hn
  obtain ⟨U,hU⟩ := L.S.connect DS L.second L.nonempty hb hm low
    P.S (fun u => (P.val u).1) (fun z => (P.sgn z).1) hs
      (fun u => (P.sum u).1) (fun u => (h.tight u).1)
  have hr : L.T.root.Nonempty := L.common.symm ▸ L.nonempty
  have hv := L.T.connect DT L.third hr hb hm (by rw [L.common]; exact low)
    P.T (fun u => (P.val u).2) (fun z => (P.sgn z).2) ht
      (fun u => (P.sum u).2) (fun u => (h.tight u).2)
  have ho : 2 ∣ (G.volume L.T.root:ℤ)/4 := by have := G.divides hr; omega
  rw [L.common] at hv
  obtain ⟨V,hV⟩ := hv
  refine ⟨⟨_,by rw [L.common] at ho; exact ho,U,V⟩,?_⟩
  intro u x y he hz
  have he' := L.read_root he
  apply L.equal he
  · exact hU _ _ _ he' (U.orient (hp.parity u).1 hz.1)
  · apply hV u x y he'
    exact V.orient (hp.parity u).2 hz.2

end Paths

end Many
end A57.Witness
end
