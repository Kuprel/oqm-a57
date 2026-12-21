import A57.Peak
import A57.Triple.Single

/-!
# The three-state case at odd order
-/
set_option autoImplicit false
noncomputable section
namespace A57.Triple
open Finset Matrix
open scoped Classical

open SpectralMixing A57.Order A57.Order.RootCode A57.Peak
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

structure Frame (G : SimpleGraph V) [DecidableRel G.Adj] where
  code : RootCode V
  z : V → ℝ
  h : code.Keep z
  graph : code.read z = G.adjMatrix ℝ
  conn : G.Connected
  rank : (timeAverage G).rank = 2
  odd : Odd (Fintype.card V)
  three : (univ.image (timeAverage G).row).card = 3

theorem frame (hc : G.Connected) (hr : (timeAverage G).rank = 2)
    (ho : Odd (Fintype.card V)) (hs : (univ.image (timeAverage G).row).card = 3) :
    Nonempty (Frame G) := by
  obtain ⟨p,hp⟩ := choose_code hc hr
  exact ⟨⟨Packet.code p,Packet.value p,Packet.keep p,hp,hc,hr,ho,hs⟩⟩

namespace Frame
variable (D : Frame G)

abbrev L := Level D.h
abbrev Q := D.code.frame

def modes : Modes (G.adjMatrix ℝ) :=
  ⟨D.z,D.Q,D.code.orthogonal,mul_eq_one_comm.mp D.code.orthogonal,
    D.graph.symm.trans (D.code.read_eq D.z)⟩

theorem count : Fintype.card D.L = 3 := by
  change Fintype.card ↥(allLevels D.h) = 3
  rw [Fintype.card_coe,← count_rows D.h D.graph,D.three]

theorem simple : Function.Injective D.z :=
  (interior_of_three D.h D.graph (by rw [D.three]; decide)).simple D.h

theorem eigen (i : V) : D.z i ∈ _root_.spectrum ℝ (G.adjMatrix ℝ) := by
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly,← Polynomial.mem_roots
    (G.adjMatrix ℝ).charpoly_monic.ne_zero,D.modes.roots_modes]
  exact Multiset.mem_map.mpr ⟨i,mem_univ _,rfl⟩

theorem bound (i : V) : (minpoly ℚ (D.z i)).natDegree ≤ 2 := by
  have he := odd_degree D.conn D.rank (by rw [D.three]; decide) D.odd (D.eigen i)
  rw [D.three] at he
  exact Nat.le_of_lt_succ he

theorem integral (i : V) : IsIntegral ℤ (D.z i) := by
  have he := D.eigen i
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly,← A57.Parity.adj_map G (algebraMap ℤ ℝ),
    charpoly_map,Polynomial.IsRoot.def,Polynomial.eval_map] at he
  exact ⟨_,(G.adjMatrix ℤ).charpoly_monic,(Polynomial.aeval_def _ _).trans he⟩

theorem odd_level : ∃ t : D.L, ¬Even (size D.h t) := by
  by_contra! hu
  apply Nat.not_even_iff_odd.mpr D.odd
  rw [← size_sum D.h]
  exact even_sum _ (fun t _ => hu t)

end Frame

theorem integer_of_rat {r : ℝ} (hi : IsIntegral ℤ r) (hr : rat r) : whole r := by
  obtain ⟨q,rfl⟩ := hr
  have he : IsIntegral ℤ (algebraMap ℚ ℝ q) := by simpa using hi
  obtain ⟨n,hn⟩ := IsIntegrallyClosed.isIntegral_iff.mp
    ((isIntegral_algebraMap_iff (algebraMap ℚ ℝ).injective).mp he)
  exact ⟨n,by rw [← hn]; simp⟩

end A57.Triple
end
