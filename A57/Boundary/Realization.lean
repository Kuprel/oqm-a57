import A57.Boundary.Shell

/-!
# From a full shell to a connected graph

Integrality comes from the extension. The trace and second moment
of the boundary force every entry of the shift to be zero or one,
with all diagonal entries zero. The common spectral coordinate
ensures connectivity regardless of the signs of the other coordinates.
-/
set_option autoImplicit false
noncomputable section
namespace A57.Boundary
open Matrix Finset A57.Order SpectralMixing SpectralMixing.Layers
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem trace_form {Q : Matrix V V ℝ} (hq : Qᵀ * Q = 1) (z : V → ℝ) :
    (form Q z).trace = ∑ i, z i := by
  change (Q * diagonal z * Qᵀ).trace = _
  rw [trace_mul_comm,← Matrix.mul_assoc,hq,one_mul,trace_diagonal]

theorem form_entry (Q : Matrix V V ℝ) (z : V → ℝ) (u v : V) :
    form Q z u v = Q.row u ⬝ᵥ (z * Q.row v) := by
  simp only [entry,dotProduct,Matrix.row,Pi.mul_apply,mul_assoc]

theorem total_moment (Q : Matrix V V ℝ) (z : V → ℝ) :
    (∑ v, Q.row v) ⬝ᵥ (z * (∑ v, Q.row v)) =
      ∑ u, ∑ v, form Q z u v := by
  simp only [sum_dotProduct,Finset.mul_sum,dotProduct_sum,form_entry]
  exact sum_comm

omit [DecidableEq V] in
/-- This identity needs only integral entries and two scalar constraints. -/
theorem force_binary {M : Matrix V V ℝ}
    (hi : ∀ u v, whole (M u v))
    (ht : M.trace = 0) (h : ∑ u, ∑ v, M u v = ∑ u, ∑ v, M u v ^ 2) :
    (∀ u v, M u v = 0 ∨ M u v = 1) ∧ ∀ u, M u u = 0 := by
  have le (u v : V) : M u v ≤ M u v ^ 2 := lower (hi u v)
  have e := (sum_eq_sum_iff_of_le (fun u (_ : u ∈ univ) =>
    sum_le_sum (fun v (_ : v ∈ univ) => le u v))).mp h
  have hb (u v : V) : M u v = 0 ∨ M u v = 1 := (equal_iff _).mp
    ((sum_eq_sum_iff_of_le (fun w (_ : w ∈ univ) => le u w)).mp (e u (mem_univ _))
      v (mem_univ _))
  have hp (u : V) (_ : u ∈ univ) : 0 ≤ M u u := by
    rcases hb u u with hu|hu <;> simp [hu]
  exact ⟨hb,fun u => (sum_eq_zero_iff_of_nonneg hp).mp ht u (mem_univ _)⟩

namespace Extension
variable {D : Data V} (E : Extension D) (e : V ≃ ↥E.shell)

def matrix : Matrix V V ℝ := form (E.frame e) D.z

theorem entry (u v : V) : E.matrix e u v = (e u).val ⬝ᵥ (D.z * (e v).val) :=
  form_entry _ _ _ _

theorem binary : (∀ u v, E.matrix e u v = 0 ∨ E.matrix e u v = 1) ∧
    ∀ u, E.matrix e u u = 0 := by
  apply force_binary
  · intro u v
    rw [E.entry]
    exact E.integral _ (e u).property.1 _ (E.stable _ (e v).property.1)
  · exact (trace_form (E.columns e) _).trans D.trace
  · unfold matrix
    rw [← metric_eq (E.columns e),← total_moment]
    change (∑ v, (e v).val) ⬝ᵥ (D.z * (∑ v, (e v).val)) = _
    rw [E.total e,D.second]

def graph : SimpleGraph V where
  Adj u v := E.matrix e u v = 1
  symm := by
    constructor
    intro u v h
    exact ((full_space (E.columns e)).symmetric (E.matrix e) ⟨D.z,rfl⟩).apply u v |>.trans h
  loopless := by
    constructor
    intro u
    rw [(E.binary e).2]
    exact zero_ne_one

theorem adjacency [DecidableRel (E.graph e).Adj] :
    E.matrix e = (E.graph e).adjMatrix ℝ := by
  ext u v
  rw [SimpleGraph.adjMatrix_apply]
  split
  · exact ‹(E.graph e).Adj u v›
  · exact ((E.binary e).1 u v).resolve_right ‹¬(E.graph e).Adj u v›

def modes [DecidableRel (E.graph e).Adj] : Modes ((E.graph e).adjMatrix ℝ) :=
  ⟨D.z,E.frame e,E.columns e,E.rows e,(E.adjacency e).symm⟩

theorem split [DecidableRel (E.graph e).Adj] : (E.modes e).Split := by
  intro i k hne he u
  exact (e u).property.2.2.2.split i k hne he

theorem connected : (E.graph e).Connected := by
  obtain ⟨i,ha,hb⟩ := D.common
  let _ : Nonempty V := ⟨i⟩
  let G := E.graph e
  let M := E.modes e
  have hv (u : V) : M.Q u i ≠ 0 := (e u).property.2.2.2.sees ha hb
  refine ⟨fun u v => ?_⟩
  obtain ⟨c,hc⟩ := (local_iff M).mpr (E.split e) v
    (form M.Q (Pi.single i 1)) ⟨_,rfl⟩
  by_contra hn
  apply mul_ne_zero (hv u) (hv v)
  rw [← atom,← hc,combine,Matrix.sum_apply]
  refine sum_eq_zero fun k _ => ?_
  have : IsEmpty {p : G.Walk u v | p.length = k} := ⟨fun p => hn ⟨p.val⟩⟩
  change ((c k) • (G.adjMatrix ℝ ^ k)) u v = 0
  simp [count_walks]

theorem rank [DecidableRel (E.graph e).Adj] : (timeAverage (E.graph e)).rank = 2 := by
  let _ := (E.connected e).nonempty
  let M := E.modes e
  have hs : M.Split := E.split e
  obtain ⟨u,hu⟩ := e.surjective E.left
  obtain ⟨v,hv⟩ := e.surjective E.right
  have ea (i : V) : M.Q u i = D.a i := by change (e u).val i = _; rw [hu]; rfl
  have eb (i : V) : M.Q v i = D.b i := by change (e v).val i = _; rw [hv]; rfl
  rw [timeAverage_eq,averageMixing,Modes.mixing_independent _ M]
  refine M.mixing_line.mpr ⟨u,v,?_,?_⟩
  · obtain ⟨i,hi⟩ := D.varies
    intro he
    exact hi (by rw [← ea,← eb]; exact (hs.row_eq _ _).mp he i)
  · intro w
    obtain ⟨t,_,_,_,h⟩ := (e w).property.2.2.2
    refine ⟨t,?_⟩
    rintro ⟨i,k⟩
    simp only [Matrix.row]
    by_cases he : i = k
    · rw [he,M.diag_entry,M.diag_entry,M.diag_entry,ea,eb]
      exact h k
    · rw [hs.off _ _ _ he,hs.off _ _ _ he,hs.off _ _ _ he]
      ring

end Extension
end A57.Boundary
end
