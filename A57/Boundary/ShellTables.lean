import A57.Boundary.Reconstruction

/-!
# A canonical integer table from the lattice

A successful extension has a spanning pair already. All other spanning
pairs are available on the same shell. Taking the first table in a fixed
ordering removes dependence on the original pair and the labelling.
-/
set_option autoImplicit false
noncomputable section
namespace A57.Boundary.Extension
open Matrix Finset SpectralMixing
open scoped Classical
variable {V : Type*} [Fintype V] {D : Data V}
  (E : Extension D)

def series (p : Bool → ↥E.shell) (x : ↥E.shell) (i : Times V) : ℝ :=
  (D.z ^ i.2.val * (p i.1).val) ⬝ᵥ x.val

def tables : Finset (Table V) :=
  let _ := Fintype.ofFinite ↥E.shell
  Views.tables E.series

def canonical : Table V := Views.least E.tables

variable [DecidableEq V] (e : V ≃ ↥E.shell)

theorem tables_eq : E.tables = Views.tables (Views.walks (E.matrix e)) := by
  let _ := Fintype.ofFinite ↥E.shell
  symm
  apply Views.change _ _ e
  intro p x
  funext i
  let R : Modes (E.matrix e) := ⟨D.z,E.frame e,E.columns e,E.rows e,rfl⟩
  rw [Views.walks,R.power_entry,series]
  simp only [R,frame,of_apply,dotProduct,Function.comp_apply,Pi.mul_apply,Pi.pow_apply]
  exact sum_congr rfl fun _ _ => by ring

theorem controls : Views.Spans (Views.walks (E.matrix e) (E.label e)) := by
  intro h
  obtain ⟨c,hc⟩ := D.spanning (∑ x, h x • (e x).val)
  refine ⟨c,fun x => ?_⟩
  have hm (i : Probe V) : Views.walks (E.matrix e) (E.label e) x (Views.now i) =
      D.probe i ⬝ᵥ (e x).val := (E.probe_entry e x i).symm
  simp only [hm,← smul_eq_mul,← smul_dotProduct,← sum_dotProduct,hc]
  simp [sum_dotProduct,smul_dotProduct,E.orthogonal,e.injective.eq_iff]

omit [DecidableEq V] in
theorem nonempty_tables (h : E.Full) : E.tables.Nonempty := by
  classical
  obtain ⟨e⟩ := E.full_iff.mp h
  rw [E.tables_eq e]
  exact ⟨_,Views.mem.mpr ⟨_,E.controls e,rfl⟩⟩

theorem canonical_mem [DecidableRel (E.graph e).Adj] :
    E.canonical ∈ Views.tables (Views.walks ((E.graph e).adjMatrix ℝ)) := by
  rw [← E.adjacency e,← E.tables_eq e]
  exact (Views.least_spec (E.nonempty_tables (E.full_iff.mpr ⟨e⟩))).1

theorem canonical_iff {F : Data V} (L : Extension F) (f : V ≃ ↥L.shell) :
    E.canonical = L.canonical ↔ Nonempty (E.graph e ≃g L.graph f) := by
  constructor
  · intro h
    exact Views.shared (E.canonical_mem e) (h.symm ▸ L.canonical_mem f)
  · rintro ⟨π⟩
    unfold canonical
    rw [E.tables_eq e,L.tables_eq f,E.adjacency e,L.adjacency f,Views.isomorphic π]

end A57.Boundary.Extension
end
