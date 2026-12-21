import A57.Spin.Rows

/-!
# Connectivity, regularity and attainment of the degree bound
-/
set_option autoImplicit false
noncomputable section
namespace A57.Spin
open Finset Matrix
open scoped Classical

open SpectralMixing A57.Witness
variable {l : ℕ} {X : Type} [Fintype X] [DecidableEq X]

namespace Layout
variable (L : Layout X l)

def constant : Prop := ∃ u f, L.panel u = Panel.flat f ∧ ∀ x y, L.basis.U x u = L.basis.U y u

variable [DecidableRel L.graph.Adj]

theorem nonzero (u : X) (f : Charges l) (hu : L.panel u = Panel.flat f)
    (t : Side l) (x : Spot X l) : L.data.Q x (u,t) ≠ 0 := by
  intro hz
  have he := L.squares x (u,t)
  simp [hu,Panel.slope,hz] at he
  exact L.basis.nonzero he.symm

theorem connected : L.graph.Connected := by
  obtain ⟨u,f,hu⟩ := L.trivial
  let t : Side l := (fun _ => false,false)
  let _ : Nonempty (Spot X l) := ⟨(u,t)⟩
  constructor
  intro x y
  by_contra hn
  have hz (k : ℕ) : (L.graph.adjMatrix ℝ ^ k) x y = 0 := by
    have : IsEmpty {p : L.graph.Walk x y | p.length = k} := ⟨fun p => hn ⟨p.val⟩⟩
    simp [count_walks]
  have hv := L.data.moments_zero L.simple (fun i => L.data.Q x i * L.data.Q y i)
    (by
      intro k
      rw [← hz k.val,L.data.power_entry]
      exact sum_congr rfl fun i _ => by ring)
  exact mul_ne_zero (L.nonzero u f hu t x) (L.nonzero u f hu t y) (hv (u,t))

theorem regular (hc : L.constant) (x y : Spot X l) : L.graph.degree x = L.graph.degree y := by
  obtain ⟨u,f,hu,he⟩ := hc
  let t : Side l := (fun _ => false,false)
  let w : Spot X l := (u,t)
  have ht (v : Side l) : uniform v t = 1 := by simp [t,uniform,wal,pm]
  have eq (z : Spot X l) : L.Q z w = L.Q x w := by
    simp only [Q,w,of_apply,hu,Panel.vector,ht,he z.1 x.1]
  have at_point (z : Spot X l) : (L.graph.degree z:ℝ) * L.Q x w = L.Q x w * L.energy w := by
    have hh := congrArg (fun M => M z w) L.eigen
    change (L.matrix * L.Q) z w = (L.Q * diagonal L.energy) z w at hh
    rw [L.adj,Matrix.mul_apply,Matrix.mul_diagonal] at hh
    simp_rw [eq] at hh
    rw [← SimpleGraph.adjMatrix_mulVec_const_apply,Matrix.mulVec,dotProduct]
    exact hh
  exact Nat.cast_injective (R := ℝ)
    (mul_right_cancel₀ (show L.Q x w ≠ 0 from L.nonzero u f hu t x)
      ((at_point x).trans (at_point y).symm))

theorem roots : (L.graph.adjMatrix ℝ).charpoly.roots.Nodup := by
  rw [L.data.roots_modes,Multiset.nodup_map_iff_inj_on Finset.univ.nodup]
  exact fun _ _ _ _ e => L.simple e

theorem full : ∃ r ∈ (L.graph.adjMatrix ℝ).charpoly.roots,
    (minpoly ℚ r).natDegree = 2^(l+1) := by
  obtain ⟨u,h,d,hu,hd⟩ := L.active
  let t : Side l := (fun _ => false,false)
  let r := L.data.energy (u,t)
  have hr : r ∈ (L.graph.adjMatrix ℝ).charpoly.roots := by
    rw [L.data.roots_modes]
    exact Multiset.mem_map.mpr ⟨(u,t),mem_univ _,rfl⟩
  refine ⟨r,hr,?_⟩
  change (minpoly ℚ (Panel.energy (L.offset u) (L.panel u) t)).natDegree = 2^(l+1)
  rw [hu]
  exact Panel.degree _ _ _ hd _

end Layout

end A57.Spin
end
