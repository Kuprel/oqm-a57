import A57.Boundary.Gluing
import A57.Boundary.Realization

/-!
# Rigidity after marking both endpoints

For fixed boundary data, two outputs with the same labelled matrix
and the same two marked labels agree on every vertex coordinate.
Consequently the lifted lattices and the residue subgroups agree.
-/
set_option autoImplicit false
noncomputable section
namespace A57.Boundary.Extension
open Matrix Finset A57.Order SpectralMixing SpectralMixing.Layers
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V] {D : Data V}
  (E F : Extension D) (e : V ≃ ↥E.shell) (f : V ≃ ↥F.shell)

def label (b : Bool) : V := e.symm (if b then E.right else E.left)

omit [DecidableEq V] in
theorem at_label (b : Bool) : (e (E.label e b)).val = D.mark b := by
  cases b <;> simp [label,left,right,Data.mark]

theorem probe_entry (v : V) (i : Probe V) :
    D.sample (e v).val i = (E.matrix e ^ i.2.val) (E.label e i.1) v := by
  let R : Modes (E.matrix e) :=
    ⟨D.z,E.frame e,E.columns e,E.rows e,rfl⟩
  rw [R.power_entry,Data.sample,Data.probe,← E.at_label e i.1]
  simp only [dotProduct,Pi.mul_apply,Pi.pow_apply,R,frame,of_apply]
  exact sum_congr rfl fun _ _ => by ring

theorem rigid (hm : E.matrix e = F.matrix f) (ha : E.label e = F.label f) :
    ∀ v, (e v).val = (f v).val := by
  intro v
  apply D.separates
  funext i
  rw [E.probe_entry e,F.probe_entry f,hm,ha]

theorem integer_span (x : V → ℝ) :
    x ∈ E.L ↔ ∀ v, whole ((e v).val ⬝ᵥ x) := by
  refine ⟨fun hx v => E.integral _ (e v).property.1 _ hx,fun h => ?_⟩
  unfold whole at h
  choose k hk using h
  have he : (∑ v, k v • (e v).val) = x := by
    simpa only [hk,Int.cast_smul_eq_zsmul] using E.expand e x
  rw [← he]
  exact E.L.sum_mem fun v _ => E.L.zsmul_mem (e v).property.1 (k v)

theorem unique_code (hm : E.matrix e = F.matrix f) (ha : E.label e = F.label f) :
    E.code = F.code := by
  have he : E.L = F.L := by
    apply AddSubgroup.ext
    intro x
    simp only [E.integer_span e,F.integer_span f,rigid E F e f hm ha]
  exact congrArg D.encode he

theorem unique_label (f : V ≃ ↥E.shell)
    (hm : E.matrix e = E.matrix f) (ha : E.label e = E.label f) : e = f :=
  Equiv.ext fun v => Subtype.ext (rigid E E e f hm ha v)

theorem matrix_relabel (π : Equiv.Perm V) (u v : V) :
    E.matrix (π.trans e) u v = E.matrix e (π u) (π v) := rfl

theorem graph_relabel (π : Equiv.Perm V) (u v : V) :
    (E.graph (π.trans e)).Adj u v ↔ (E.graph e).Adj (π u) (π v) := Iff.rfl

theorem marked_iso (π : E.graph e ≃g F.graph f)
    (ha : ∀ b, π (E.label e b) = F.label f b) :
    E.code = F.code ∧ ∀ v, (e v).val = (f (π v)).val := by
  let g := π.toEquiv.trans f
  have hl : E.label e = F.label g := by
    funext b
    apply π.injective
    rw [ha]
    exact (π.toEquiv.apply_symm_apply _).symm
  have he : E.matrix e = F.matrix g := by
    rw [E.adjacency e,F.adjacency g]
    ext u v
    have iff : (E.graph e).Adj u v ↔ (F.graph g).Adj u v := π.map_rel_iff.symm
    simp only [SimpleGraph.adjMatrix_apply,iff]
  exact ⟨unique_code E F e g he hl,rigid E F e g he hl⟩

theorem no_stabilizer (π : E.graph e ≃g E.graph e)
    (ha : ∀ b, π (E.label e b) = E.label e b) (v : V) : π v = v :=
  e.injective (Subtype.ext ((marked_iso E E e e π ha).2 v).symm)

end A57.Boundary.Extension
end
