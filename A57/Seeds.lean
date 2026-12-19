import A57.Factorization
import A57.Packets

/-!
# Generating the entire pool from scalar data

A seed specifies rational levels and one endpoint ratio (or a symbol
for a missing endpoint) per field. There are at most n fields. The
fields themselves, all allowed unit vectors and the squared weights
are determined, up to ordering the embeddings. No subset of a space
of vectors has to be guessed.
-/
set_option autoImplicit false
noncomputable section
namespace A57.Order
open Matrix Finset SpectralMixing
open scoped Classical

variable (V : Type*) [Fintype V] [DecidableEq V]

def heights : Set ℚ := {q | 0 ≤ q ∧ q ≤ 1 ∧ (q:ℝ) ∈ Alphabet.levels V}

instance : Finite ↥(heights V) :=
  Finite.of_injective (fun q : ↥(heights V) => (⟨q.val,q.property.2.2⟩ : ↥(Alphabet.levels V)))
    (fun _ _ h => Subtype.ext (Rat.cast_injective (congrArg Subtype.val h)))

def slopes : Finset (Option ℝ) :=
  insert none ((RootCode.ratios V).image fun x => some (x^2))

structure Seed where
  size : Fin (Fintype.card V+1)
  t : V → ↥(heights V)
  r : Fin size.val → ↥(slopes V)

namespace Seed

instance : Finite (Seed V) := by
  let f : Seed V → (Σ d : Fin (Fintype.card V+1),
      (V → ↥(heights V)) × (Fin d.val → ↥(slopes V))) :=
    fun S => ⟨S.size,S.t,S.r⟩
  apply Finite.of_injective f
  rintro ⟨d,t,r⟩ ⟨d',t',r'⟩ h
  simp [f] at h
  obtain ⟨rfl,h⟩ := h
  cases eq_of_heq h
  rfl

variable {V}
variable (S : Seed V)

abbrev Index := Fin S.size.val

def magnitude (b : S.Index) (u : V) :=
  Real.sqrt (RootCode.radicand (S.r b).val (S.t u).val)

def factor (b : S.Index) : IntermediateField ℚ ℝ :=
  IntermediateField.adjoin ℚ (Set.range (S.magnitude b))

abbrev Ring := (b : S.Index) → S.factor b

def basic (u : V) : S.Ring :=
  fun b => ⟨S.magnitude b u,IntermediateField.subset_adjoin ℚ _ ⟨u,rfl⟩⟩

def signed (u : V) (s : S.Index → Bool) : S.Ring :=
  fun b => if s b then -S.basic u b else S.basic u b

abbrev Places := V ≃ (S.Ring →ₐ[ℚ] ℝ)

def roots (e : S.Places) : Finset (V → ℝ) :=
  (univ : Finset (V × (S.Index → Bool))).image fun ⟨u,s⟩ i => e i (S.signed u s)

def mass (e : S.Places) (i : V) : ℝ := ∑ u, (e i (S.basic u))^2

def scale (e : S.Places) (s : V → Bool) (i : V) : ℝ :=
  if s i then -Real.sqrt ((S.mass e i)⁻¹) else Real.sqrt ((S.mass e i)⁻¹)

theorem mem_roots (e : S.Places) (x : V → ℝ) :
    x ∈ S.roots e ↔ ∃ u s, ∀ i, e i (S.signed u s) = x i := by
  simp only [roots,mem_image,mem_univ,true_and,Prod.exists,funext_iff]

/-- The scalar data in an input are all taken from finite sets. Even before
checking the field degrees, an ordering of all places has finitely many choices. -/
instance places_finite : Finite S.Places := by
  rcases isEmpty_or_nonempty S.Places with h|h
  · exact Finite.of_injective (fun _ : S.Places => ()) (fun x => (h.false x).elim)
  · obtain ⟨e⟩ := h
    let _ : Finite (S.Ring →ₐ[ℚ] ℝ) := Finite.of_equiv V e
    unfold Places
    infer_instance

theorem squared (u : V) (s : S.Index → Bool) :
    S.signed u s ^ 2 = S.basic u ^ 2 := by
  funext b
  simp only [Pi.pow_apply,signed]
  split <;> simp

theorem signs (u : V) (x : S.Ring) :
    x^2 = S.basic u ^ 2 ↔ ∃ s, S.signed u s = x := by
  constructor
  · intro h
    refine ⟨fun b => decide (x b ≠ S.basic u b),?_⟩
    funext b
    have e : (x b)^2 = (S.basic u b)^2 := congrFun h b
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp e with eq|eq
    · simp [signed,eq]
    · by_cases ht : x b = S.basic u b
      · simp [signed,ht]
      · simp [signed,ht,eq.symm]
  · rintro ⟨s,rfl⟩
    exact S.squared _ _

/-- The labels have the prescribed profiles. The pool and scales are generated
by the formulas above, before choosing a self-perpendicular subgroup. -/
def Makes (E : Diagram V) : Prop :=
  Module.Finite ℚ S.Ring ∧ Module.finrank ℚ S.Ring = Fintype.card V ∧
  (S.t E.a).val = 0 ∧ (S.t E.b).val = 1 ∧
  ∃ (e : S.Places) (s : V → Bool), E.P.p = S.scale e s ∧ E.P.X = S.roots e ∧
    ∀ u i, (E.code.point u i)^2 = (e i (S.basic u))^2

theorem roots_bound (e : S.Places) :
    (S.roots e).card ≤ Fintype.card V * 2^S.size.val := by
  unfold roots
  apply Finset.card_image_le.trans
  simp [Index]

theorem degree_sum {E : Diagram V} (h : S.Makes E) :
    ∑ b : S.Index, Module.finrank ℚ (S.factor b) = Fintype.card V := by
  let _ := h.1
  have hf (b : S.Index) : Module.Finite ℚ (S.factor b) := by
    let f := Pi.evalAlgHom ℚ (fun i : S.Index => ↥(S.factor i)) b
    apply Module.Finite.of_surjective f.toLinearMap
    intro x
    refine ⟨Pi.single b x,?_⟩
    change (Pi.single b x : S.Ring) b = x
    simp
  let _ : ∀ b : S.Index, Module.Finite ℚ (S.factor b) := hf
  rw [← Module.finrank_pi_fintype]
  exact h.2.1

/-- A second diagram from the same scalar data can change the ordering of
places and signs but has the same pool and squared scale after reindexing. -/
theorem determines {E D : Diagram V} (hE : S.Makes E) (hD : S.Makes D) :
    ∃ π : Equiv.Perm V,
      (∀ i, (D.P.p (π i))^2 = (E.P.p i)^2) ∧
      (∀ x, x ∈ D.P.X ↔ x ∘ π ∈ E.P.X) ∧
      ∀ u i, (D.code.point u (π i))^2 = (E.code.point u i)^2 := by
  obtain ⟨_,_,_,_,e,s,hp,hx,he⟩ := hE
  obtain ⟨_,_,_,_,f,t,hq,hy,hf⟩ := hD
  let π := e.trans f.symm
  have hπ (i) : f (π i) = e i := f.apply_symm_apply _
  refine ⟨π,?_,?_,?_⟩
  · intro i
    have eq : S.mass f (π i) = S.mass e i := by simp [mass,hπ]
    rw [hp,hq,scale,scale,eq]
    split <;> split <;> simp
  · intro x
    rw [hx,hy,mem_roots,mem_roots]
    constructor
    · rintro ⟨u,a,ha⟩
      exact ⟨u,a,fun i => (congrArg (fun g => g (S.signed u a)) (hπ i)).symm.trans (ha (π i))⟩
    · rintro ⟨u,a,ha⟩
      refine ⟨u,a,fun j => ?_⟩
      obtain ⟨i,rfl⟩ := π.surjective j
      rw [hπ]
      exact ha i
  · intro u i
    rw [he,hf,hπ]

end Seed
end A57.Order
end
