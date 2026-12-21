import A57.Boundary.Recovery
import A57.Boundary.Fill
import A57.Boundary.Rigidity

/-!
# Classification by two marked vertices

First choose a bounded boundary record. Each surviving subgroup
of its finite pairing group has one output up to marked isomorphism.
The only remaining freedom is to label its full shell. All claims
about the rank below refer to the actual continuous-time walk.
-/
set_option autoImplicit false
noncomputable section
namespace A57.Boundary
open Matrix Finset SpectralMixing Filter Topology
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V]

namespace Data
variable (D : Data V)

def extension (H : ↥D.survivors) : Extension D :=
  D.glue H.val ((D.survives H.val).mp H.property).1

omit [DecidableEq V] in
theorem code (H : ↥D.survivors) : (D.extension H).code = H.val := D.encode_lift H.val

omit [DecidableEq V] in
theorem full (H : ↥D.survivors) : (D.extension H).Full := by
  rw [← Extension.survives,D.code]
  exact H.property

/-- With fixed spectral coordinates, two marked outputs are isomorphic
if and only if the selected subgroups are equal. -/
theorem marked_classes (H K : ↥D.survivors)
    (e : V ≃ ↥(D.extension H).shell) (f : V ≃ ↥(D.extension K).shell) :
    (∃ π : (D.extension H).graph e ≃g (D.extension K).graph f,
      ∀ b, π ((D.extension H).label e b) = (D.extension K).label f b) ↔ H = K := by
  constructor
  · rintro ⟨π,h⟩
    have eq := (Extension.marked_iso _ _ e f π h).1
    rw [D.code,D.code] at eq
    exact Subtype.ext eq
  · rintro rfl
    let π : (D.extension H).graph e ≃g (D.extension H).graph f := {
      toEquiv := e.trans f.symm
      map_rel_iff' := by
        intro u v
        change (D.extension H).matrix f (f.symm (e u)) (f.symm (e v)) = 1 ↔
          (D.extension H).matrix e u v = 1
        simp only [Extension.entry,Equiv.apply_symm_apply] }
    exact ⟨π,fun b => by simp [π,Extension.label]⟩

end Data

/-- The finite family of input records at a given order that give outputs. -/
def productive (V : Type*) [Fintype V] : Finset (Data V) :=
  (Data.list V).filter fun D => D.survivors.Nonempty

/-- A split basis together with its entire spectrum, with no choice of edges. -/
theorem bases (Q : Matrix V V ℝ) (z : V → ℝ) :
    (∃ D ∈ Data.list V, ∃ H : ↥D.survivors, ∃ e : V ≃ ↥(D.extension H).shell,
        (D.extension H).frame e = Q ∧ D.z = z) ↔
      ∃ (G : SimpleGraph V) (R : Modes (G.adjMatrix ℝ)), G.Connected ∧
        (timeAverage G).rank = 2 ∧ R.Split ∧ R.Q = Q ∧ R.energy = z := by
  constructor
  · rintro ⟨D,_,H,e,rfl,rfl⟩
    let E := D.extension H
    exact ⟨E.graph e,E.modes e,E.connected e,E.rank e,E.split e,rfl,rfl⟩
  · rintro ⟨G,R,hc,hr,hs,rfl,rfl⟩
    obtain ⟨D,E,e,he,hz⟩ := Recovery.recover R hc hr hs
    have full := E.full_iff.mpr ⟨e⟩
    let H : ↥D.survivors := ⟨E.code,E.survives.mpr full⟩
    have eq : D.extension H = E := E.inverse
    refine ⟨D,D.in_list.mpr (E.bounded e),H,?_⟩
    rw [eq]
    exact ⟨e,he,hz⟩

/-- Every output is already a graph. Conversely the two boundary
vertices can be recovered for every connected rank-two graph. -/
theorem matrices (M : Matrix V V ℝ) :
    (∃ D ∈ Data.list V, ∃ H : ↥D.survivors, ∃ e : V ≃ ↥(D.extension H).shell,
      (D.extension H).matrix e = M) ↔
    ∃ G : SimpleGraph V, G.adjMatrix ℝ = M ∧ G.Connected ∧
      ∃! B : Matrix V V ℝ, (∀ u v, Tendsto (fun T : ℝ =>
        (∫ t in 0..T, ‖NormedSpace.exp (((t : ℂ) * Complex.I) • G.adjMatrix ℂ) u v‖ ^ 2) / T)
        atTop (𝓝 (B u v))) ∧ B.rank = 2 := by
  simp only [← walk_rank_iff]
  constructor
  · rintro ⟨D,_,H,e,rfl⟩
    let E := D.extension H
    exact ⟨E.graph e,(E.adjacency e).symm,E.connected e,E.rank e⟩
  · rintro ⟨G,rfl,hc,hr⟩
    let _ := hc.nonempty
    have h := hr
    rw [timeAverage_eq] at h
    obtain ⟨R,hs,_⟩ := (modes (adjacency_hermitian G)).exists_split h
    obtain ⟨D,hD,H,e,he,hz⟩ := (bases R.Q R.energy).mpr ⟨G,R,hc,hr,hs,rfl,rfl⟩
    exact ⟨D,hD,H,e,by rw [Extension.matrix,he,hz]; exact R.decomp.symm⟩

/-- An arithmetic criterion on the order. Its evaluation does not
require labeling any shell or reading any adjacency entry. -/
theorem orders (V : Type*) [Fintype V] [DecidableEq V] :
    (productive V).Nonempty ↔
      ∃ G : SimpleGraph V, G.Connected ∧
        ∃! B : Matrix V V ℝ, (∀ u v, Tendsto (fun T : ℝ =>
          (∫ t in 0..T, ‖NormedSpace.exp (((t : ℂ) * Complex.I) • G.adjMatrix ℂ) u v‖ ^ 2) / T)
          atTop (𝓝 (B u v))) ∧ B.rank = 2 := by
  constructor
  · rintro ⟨D,h⟩
    obtain ⟨hD,H,hH⟩ := mem_filter.mp h
    let S : ↥D.survivors := ⟨H,hH⟩
    obtain ⟨e⟩ := (D.extension S).full_iff.mp (D.full S)
    obtain ⟨G,_,hg⟩ := (matrices _).mp ⟨D,hD,S,e,rfl⟩
    exact ⟨G,hg⟩
  · rintro ⟨G,hG⟩
    obtain ⟨D,hD,H,_⟩ := (matrices (G.adjMatrix ℝ)).mpr ⟨G,rfl,hG⟩
    exact ⟨D,mem_filter.mpr ⟨hD,H.val,H.property⟩⟩

end A57.Boundary
end
