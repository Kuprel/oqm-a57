import A57.Diagram

/-!
# Finite supply of pools and subgroup diagrams

The alphabet is chosen before the finite pairing and its subgroup.
The pool uses a subset of possible vectors, without a designated basis.
The nonvanishing condition on the coefficients removes exactly the
unproductive diagrams.
-/

set_option autoImplicit false
noncomputable section
namespace A57.Order
open Matrix Finset SpectralMixing
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V]

namespace RootCode

theorem signs_neg {x : ℝ} (hx : x ∈ signs V) : -x ∈ signs V := by
  obtain ⟨w,hw,hy⟩ := mem_biUnion.mp hx
  refine mem_biUnion.mpr ⟨w,hw,?_⟩
  simp only [mem_insert,mem_singleton] at hy ⊢
  rcases hy with rfl|rfl <;> simp

theorem ratios_neg {x : ℝ} (hx : x ∈ ratios V) : -x ∈ ratios V := by
  obtain ⟨a,ha,hb⟩ := mem_biUnion.mp hx
  obtain ⟨b,hit,rfl⟩ := mem_image.mp hb
  exact mem_biUnion.mpr ⟨-a,signs_neg ha,mem_image.mpr ⟨b,hit,neg_div _ _⟩⟩

end RootCode

namespace Pool

def Bounded (P : Pool V) : Prop :=
  (∀ i, P.p i ∈ RootCode.signs V) ∧ (∀ x ∈ P.X, ∀ i, x i ∈ RootCode.ratios V)

def candidates (V : Type*) [Fintype V] [DecidableEq V] : Set (Pool V) :=
  {P | P.Bounded ∧ P.Closed}

theorem finite_candidates (V : Type*) [Fintype V] [DecidableEq V] :
    (candidates V).Finite := by
  let vectors : Set (V → ℝ) := {x | ∀ i, x i ∈ RootCode.ratios V}
  have hv : vectors.Finite := Set.Finite.pi' (ι := V) (κ := fun _ => ℝ) (t := fun _ => (↑(RootCode.ratios V) : Set ℝ))
    (fun _ => (RootCode.ratios V).finite_toSet)
  let _ : Finite ↥(𝒫 vectors) := Set.finite_coe_iff.mpr hv.powerset
  let f : ↥(candidates V) → (V → ↥(RootCode.signs V)) × ↥(𝒫 vectors) :=
    fun P => (fun i => ⟨P.val.p i,P.property.1.1 i⟩,
      ⟨↑P.val.X,fun x hx => P.property.1.2 x hx⟩)
  apply Set.finite_coe_iff.mp
  apply Finite.of_injective f
  rintro ⟨P,hP⟩ ⟨Q,hQ⟩ h
  apply Subtype.ext
  have hp : P.p = Q.p := funext fun i =>
    congrArg Subtype.val (congrFun (congrArg Prod.fst h) i)
  have hx : P.X = Q.X := Finset.coe_injective (congrArg Subtype.val (congrArg Prod.snd h))
  cases P
  cases Q
  simp only at hp hx
  subst_vars
  rfl

end Pool

namespace Diagram
variable (E : Diagram V)

theorem bounds : E.P.Bounded ↔ E.code.Bounded := by
  refine ⟨fun h => ⟨h.1,fun u => h.2 _ (E.point_mem u)⟩, fun h => ⟨h.scale,?_⟩⟩
  intro x hx i
  obtain ⟨u,hu⟩ := E.full _ hx
  have e : (x i)^2 = (E.code.point u i)^2 := hu i
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp e with he|he
  · exact he.symm ▸ h.root u i
  · rw [he]
    exact RootCode.ratios_neg (h.root u i)

def parameters (V : Type*) [Fintype V] [DecidableEq V] : Set (Diagram V) :=
  {D | D.P.Bounded}

omit [DecidableEq V] in
theorem finite_diagrams (pools : Set (Pool V)) (hpools : pools.Finite) :
    {E : Diagram V | E.P ∈ pools}.Finite := by
  let _ : Finite ↥pools := Set.finite_coe_iff.mpr hpools
  let f : ↥{E : Diagram V | E.P ∈ pools} → (Σ P : ↥pools,
      AddSubgroup P.val.Group × V × V × V × (V → ↥P.val.X)) :=
    fun d => ⟨⟨d.val.P,d.property⟩,d.val.H,d.val.place,d.val.a,d.val.b,
      fun u => ⟨d.val.code.point u,d.val.point_mem u⟩⟩
  apply Set.finite_coe_iff.mp
  apply Finite.of_injective f
  rintro ⟨D,hD⟩ ⟨F,hF⟩ hf
  apply Subtype.ext
  have hP : D.P = F.P := congrArg Subtype.val (congrArg Sigma.fst hf)
  cases D with
  | mk P pc H hp i l hf' a b ht hv hw =>
    cases F with
    | mk Q qc K kp j r hr c d hu hu' hz =>
      simp only at hP
      subst Q
      simp only [f,Sigma.mk.injEq,heq_eq_eq,Prod.mk.injEq,funext_iff,Subtype.mk.injEq,
        code,true_and] at hf
      obtain ⟨rfl,rfl,rfl,rfl,he⟩ := hf
      have eq : l = r := Equiv.ext (fun u => Subtype.ext (funext (he u)))
      subst r
      rfl

theorem finite_parameters (V : Type*) [Fintype V] [DecidableEq V] :
    (parameters V).Finite :=
  (finite_diagrams (Pool.candidates V) (Pool.finite_candidates V)).subset
    (fun D h => ⟨h,D.closed⟩)

def catalogue (V : Type*) [Fintype V] [DecidableEq V] : Finset (Diagram V) :=
  (finite_parameters V).toFinset.filter fun D => D.code.Pass

theorem included : E ∈ catalogue V ↔ E.code.Pass := by
  rw [catalogue,mem_filter,Set.Finite.mem_toFinset]
  refine ⟨And.right, fun h => ⟨E.bounds.mpr ?_,h⟩⟩
  obtain ⟨z,hz⟩ := E.code.pass_iff.mp h
  exact RootCode.bounded hz

theorem catalogues (V : Type*) [Fintype V] [DecidableEq V] :
    (catalogue V).image code = RootCode.catalogue V := by
  ext C
  rw [mem_image,C.in_catalogue]
  constructor
  · rintro ⟨D,hD,rfl⟩
    exact D.code.pass_iff.mp (D.included.mp hD)
  · rintro ⟨z,hz⟩
    obtain ⟨i,hi⟩ := C.orient
    refine ⟨C.recover hz i hi,?_,C.recovered hz i hi⟩
    rw [included,C.recovered]
    exact C.pass_iff.mpr ⟨z,hz⟩

theorem frames (Q : Matrix V V ℝ) :
    (∃ E ∈ catalogue V, E.code.frame = Q) ↔
      ∃ (G : SimpleGraph V) (D : Modes (G.adjMatrix ℝ)),
        G.Connected ∧ (timeAverage G).rank = 2 ∧ D.Split ∧ D.Q = Q := by
  rw [← RootCode.catalogue_frames,← catalogues]
  simp [mem_image]

end Diagram
end A57.Order
end
