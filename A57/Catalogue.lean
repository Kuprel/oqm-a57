import A57.Arithmetic

/-!
# Finite arithmetic catalogue

Bound the absolute data using the interpolation alphabet. Unit groups
are uniquely determined by their designated units. A nonzero coefficient
on the atoms selects the productive data before constructing any output.
This is a finite mathematical catalogue. The real-valued definitions are
noncomputable in Lean.
-/

set_option autoImplicit false
noncomputable section
namespace A57.Order
open Matrix Finset SpectralMixing SpectralMixing.Layers Filter Topology
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V]

namespace RootCode

def signs (V : Type*) [Fintype V] [DecidableEq V] : Finset ℝ :=
  (Alphabet.weights V).biUnion fun w => {Real.sqrt w, -Real.sqrt w}

def ratios (V : Type*) [Fintype V] [DecidableEq V] : Finset ℝ :=
  (signs V).biUnion fun x => (signs V).image fun y => x/y

theorem mem_signs {x : ℝ} (hx : x^2 ∈ Alphabet.weights V) : x ∈ signs V := by
  refine mem_biUnion.mpr ⟨x^2,hx,?_⟩
  rw [Real.sqrt_sq_eq_abs]
  rcases le_total 0 x with h|h
  · simp [abs_of_nonneg h]
  · simp [abs_of_nonpos h]

variable (C : RootCode V)
structure Bounded : Prop where
  scale : ∀ i, C.p i ∈ signs V
  root : ∀ u i, C.point u i ∈ ratios V

variable {C} {z : V → ℝ}

theorem bounded (h : C.Keep z) : C.Bounded := by
  obtain ⟨G,ha,_,_⟩ := C.sound h
  let D : Modes (G.adjMatrix ℝ) := ⟨z,C.frame,C.orthogonal,mul_eq_one_comm.mp C.orthogonal,
     ha.symm.trans (C.read_eq z)⟩
  have hs : D.Split := (collision_iff C.frame z).mp ((C.keep_iff z).mp h).2.2
  have hw (u i : V) : C.p i * C.point u i ∈ signs V :=
    mem_signs (Alphabet.square_mem G D hs u i)
  have hp (i : V) : C.p i ∈ signs V := by
    rcases C.pivot i with h|h
    · simpa [h] using hw C.a i
    · simpa [h.2] using hw C.b i
  exact ⟨hp,fun u i => mem_biUnion.mpr ⟨_,hw u i,
    mem_image.mpr ⟨_,hp i,mul_div_cancel_left₀ _ (C.nz i)⟩⟩⟩

theorem determined {D : RootCode V} (ha : C.a = D.a) (hb : C.b = D.b)
    (hp : C.p = D.p) (hx : C.point = D.point) : C = D := by
  have he : C.units = D.units := by
    apply AddSubgroup.ext
    intro y
    rw [C.dual,D.dual,hp,hx]
  cases C
  cases D
  simp only at ha hb hp hx he
  subst_vars
  rfl

/-- Parameters consist of arithmetic laws and bounded coordinate data. -/
def Parameters (V : Type*) [Fintype V] [DecidableEq V] : Set (RootCode V) :=
  {C | C.Arithmetic ∧ C.Bounded}

theorem finite (V : Type*) [Fintype V] [DecidableEq V] : (Parameters V).Finite := by
  let enc : ↥(Parameters V) → (V × V × (V → ↥(signs V)) × (V → V → ↥(ratios V))) :=
    fun c => (c.val.a,c.val.b,fun i => ⟨c.val.p i,c.property.2.scale i⟩,
      fun u i => ⟨c.val.point u i,c.property.2.root u i⟩)
  apply Set.finite_coe_iff.mp
  apply Finite.of_injective enc
  intro c d he
  simp only [enc,Prod.mk.injEq,funext_iff,Subtype.mk.injEq] at he
  exact Subtype.ext (determined he.1 he.2.1 (funext he.2.2.1)
    (funext fun u => funext (he.2.2.2 u)))

/-- The only inputs to the occurrence obstruction are the action lattice,
the mark, and which pairs of coordinates are simultaneously visible. -/
def Pass (C : RootCode V) : Prop :=
  C.data.Nonzero (difference (Matrix.of C.point))

theorem pass_iff (C : RootCode V) : C.Pass ↔ ∃ z, C.Keep z := by
  rw [Pass,Marked.reduction]
  constructor
  · rintro ⟨s,hs,he⟩
    refine ⟨_,⟨s,hs,rfl⟩,?_⟩
    exact (collision_iff _ _).mp ((separates _ s).mp he)
  · rintro ⟨z,⟨s,hs,rfl⟩,he⟩
    exact ⟨s,hs,(separates _ s).mpr ((collision_iff _ _).mpr he)⟩

theorem pass_frame (C : RootCode V) :
    C.Pass ↔ ∃ (G : SimpleGraph V) (D : Modes (G.adjMatrix ℝ)),
      G.Connected ∧ (timeAverage G).rank = 2 ∧ D.Split ∧ D.Q = C.frame := by
  rw [← occurrence C.frame C.orthogonal,C.pass_iff]
  constructor
  · rintro ⟨z,h⟩
    obtain ⟨hh,⟨s,hs,he⟩,hp⟩ := (C.keep_iff z).mp h
    exact ⟨hh,s,hs,by rw [he]; exact hp⟩
  · rintro ⟨hh,s,hs,hp⟩
    exact ⟨_,(C.keep_iff _).mpr ⟨hh,⟨s,hs,rfl⟩,hp⟩⟩

def catalogue (V : Type*) [Fintype V] [DecidableEq V] : Finset (RootCode V) :=
  (finite V).toFinset.filter Pass

theorem in_catalogue (C : RootCode V) :
    C ∈ catalogue V ↔ ∃ z, C.Keep z := by
  rw [catalogue,mem_filter,Set.Finite.mem_toFinset,C.pass_iff]
  constructor
  · exact And.right
  · rintro ⟨z,h⟩
    exact ⟨⟨arithmetic h,bounded h⟩,z,h⟩

theorem catalogue_frames (Q : Matrix V V ℝ) :
    (∃ C ∈ catalogue V, C.frame = Q) ↔
      ∃ (G : SimpleGraph V) (D : Modes (G.adjMatrix ℝ)),
        G.Connected ∧ (timeAverage G).rank = 2 ∧ D.Split ∧ D.Q = Q := by
  constructor
  · rintro ⟨C,h,rfl⟩
    exact C.pass_frame.mp (C.pass_iff.mpr (C.in_catalogue.mp h))
  · rintro ⟨G,D,hc,hr,hs,rfl⟩
    let _ := hc.nonempty
    have h := hr
    rw [timeAverage_eq,averageMixing,Modes.mixing_independent _ D] at h
    obtain ⟨a,b,i,lt,hl⟩ := D.endpoints hs h
    let f := fun u => (D.Q u i)^2
    let t := fun u => (f u - f a)/(f b - f a)
    have hd : 0 < f b - f a := sub_pos.mpr lt
    have hw := Alphabet.square_mem G D hs
    let P : Pattern V := {
      a := a
      b := b
      level := fun u => ⟨t u, Alphabet.level_mem (hw a i) (hw b i) (hw u i)⟩
      left := fun j => ⟨_,hw a j⟩
      right := fun j => ⟨_,hw b j⟩
      neg := fun u j => decide (D.Q u j < 0) }
    have hsq (u j : V) : P.weight u j = (D.Q u j)^2 := (hl u).2.2 j |>.symm
    have hq : P.frame = D.Q := by
      ext u j
      rw [Pattern.frame,of_apply,hsq,Real.sqrt_sq_eq_abs]
      change (if decide (D.Q u j < 0) then -|D.Q u j| else |D.Q u j|) = _
      by_cases e : D.Q u j < 0
      · simp [e,abs_of_neg e]
      · simp [e,abs_of_nonneg (not_lt.mp e)]
    have hp : P.Valid := by
      refine ⟨?_,?_,?_,⟨i,lt.ne⟩,?_,by rw [hq]; exact D.cols⟩
      · change t a = 0
        simp [t]
      · change t b = 1
        exact div_self hd.ne'
      · intro u
        exact ⟨div_nonneg (sub_nonneg.mpr (hl u).1) hd.le,
          (div_le_one hd).mpr (sub_le_sub_right (hl u).2.1 _)⟩
      · intro u j
        rw [hsq]
        exact sq_nonneg _
    obtain ⟨C,hC⟩ := roots_of_pattern hp (by rw [hq]; exact D.connected_column hc)
    refine ⟨C,C.in_catalogue.mpr (C.pass_iff.mp (C.pass_frame.mpr ?_)),hC.trans hq⟩
    exact ⟨G,D,hc,hr,hs,(hC.trans hq).symm⟩

def elements (C : RootCode V) : Finset (V → ℝ) := family C.orthogonal

theorem mem_elements (C : RootCode V) (x : V → ℝ) :
    x ∈ C.elements ↔ C.Keep x :=
  (mem_family C.orthogonal x).trans (C.keep_iff x).symm

def generate (V : Type*) [Fintype V] [DecidableEq V] : Finset (Matrix V V ℝ) :=
  (catalogue V).biUnion fun C => C.elements.image C.read

theorem generate_iff (M : Matrix V V ℝ) :
    M ∈ generate V ↔ ∃ (C : RootCode V) (z : V → ℝ), C.Keep z ∧ C.read z = M := by
  simp only [generate,mem_biUnion,mem_image,mem_elements]
  constructor
  · rintro ⟨C,_,z,h,he⟩
    exact ⟨C,z,h,he⟩
  · rintro ⟨C,z,h,he⟩
    exact ⟨C,C.in_catalogue.mpr ⟨z,h⟩,z,h,he⟩

theorem outputs (M : Matrix V V ℝ) :
    M ∈ generate V ↔ ∃ G : SimpleGraph V, G.adjMatrix ℝ = M ∧
      G.Connected ∧ (timeAverage G).rank = 2 := by
  rw [generate_iff,codes_outputs]

theorem walk (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.adjMatrix ℝ ∈ generate V ↔
      G.Connected ∧ ∃! M : Matrix V V ℝ, (∀ u v, Tendsto (fun T : ℝ =>
        (∫ t in 0..T, ‖NormedSpace.exp (((t : ℂ) * Complex.I) • G.adjMatrix ℂ) u v‖ ^ 2) / T)
        atTop (𝓝 (M u v))) ∧ M.rank = 2 := by
  rw [generate_iff,codes_walk]

end RootCode
end A57.Order
end
