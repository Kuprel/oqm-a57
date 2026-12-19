import A57.Seeds

/-!
# The field parameters of any occurring split basis

Index the factors by the distinct kernels of evaluation. At one real
place per factor record just the ratio of the endpoint squares, using
none for the factors missing at the first endpoint. All levels are in
the finite scalar alphabet. The product of the resulting radical fields
is the original rational algebra.
-/
set_option autoImplicit false
noncomputable section
namespace A57.Order.RootCode
open Matrix Finset SpectralMixing
open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V] {C : RootCode V}
  {z : V → ℝ} (h : C.Keep z)

theorem height_mem (u : V) : levels h u ∈ heights V := by
  obtain ⟨h₀,h₁,hu⟩ := levels_spec h u
  refine ⟨h₀,h₁,?_⟩
  obtain ⟨G,ha,_,_⟩ := C.sound h
  let D : Modes (G.adjMatrix ℝ) := ⟨z,C.frame,C.orthogonal,mul_eq_one_comm.mp C.orthogonal,
     ha.symm.trans (C.read_eq z)⟩
  have hs : D.Split := (collision_iff C.frame z).mp ((C.keep_iff z).mp h).2.2
  obtain ⟨i,hi⟩ := C.varies
  have he : (levels h u:ℝ) = ((D.Q u i)^2-(D.Q C.a i)^2) / ((D.Q C.b i)^2-(D.Q C.a i)^2) := by
    change _ = ((C.p i*C.point u i)^2-(C.p i*C.point C.a i)^2) /
      ((C.p i*C.point C.b i)^2-(C.p i*C.point C.a i)^2)
    rw [mul_pow,mul_pow,mul_pow,← mul_sub,← mul_sub]
    apply (eq_div_iff (mul_ne_zero (pow_ne_zero 2 (C.nz i)) (sub_ne_zero.mpr (Ne.symm hi)))).mpr
    rw [hu i]
    ring
  rw [he]
  exact Alphabet.level_mem (Alphabet.square_mem G D hs _ _) (Alphabet.square_mem G D hs _ _)
    (Alphabet.square_mem G D hs _ _)

include h in
theorem slope_mem (i : V) : C.ratio i ∈ slopes V := by
  rw [slopes,ratio]
  split
  · exact mem_insert_self _ _
  · exact mem_insert_of_mem (mem_image.mpr ⟨_,(bounded h).root C.b i,rfl⟩)

variable {d : ℕ} (g : Fin d ≃ C.Blocks)

include g in
theorem length_bound : d ≤ Fintype.card V := by
  let _ : Fintype C.Blocks := Fintype.ofFinite _
  have he : Fintype.card C.Blocks = d := (Fintype.card_congr g.symm).trans (Fintype.card_fin _)
  rw [← he]
  exact Fintype.card_le_of_surjective C.block fun b => ⟨_,C.block_out b⟩

def record : Seed V where
  size := ⟨d,Nat.lt_succ_of_le (length_bound g)⟩
  t := fun u => ⟨levels h u,height_mem h u⟩
  r := fun b => ⟨C.ratio (g b).out,slope_mem h _⟩

theorem recover_field (b : Fin d) :
    field h (g b).out = (record h g).factor b := radical_field h _

def fieldProjection : C.K →ₐ[ℚ] (record h g).Ring :=
  AlgHom.pi fun b => (IntermediateField.inclusion (recover_field h g b).le).comp
    (onto h (g b).out)

theorem at_factor (x : C.K) (b : Fin d) :
    (fieldProjection h g x b).val = x.val (g b).out := rfl

theorem fieldProjection_bijective : Function.Bijective (fieldProjection h g) := by
  constructor
  · intro x y he
    apply product_injective h
    funext b
    obtain ⟨i,rfl⟩ := g.surjective b
    have e := congrArg (fun v : (record h g).factor i => v.val) (congrFun he i)
    exact Subtype.ext e
  · intro y
    let real (j : Fin d) : ℝ := (y j).val
    have member (j : Fin d) : real j ∈ field h (g j).out :=
      (recover_field h g j).ge (y j).property
    let target : Products h := fun b => ⟨real (g.symm b),by
      have hb := member (g.symm b)
      rw [g.apply_symm_apply] at hb
      exact hb⟩
    obtain ⟨x,hx⟩ := product_surjective h target
    have hi (j : Fin d) : x.val (g j).out = real j := by
      have hh : x.val (g j).out = real (g.symm (g j)) :=
        congrArg (fun v : field h (g j).out => v.val) (congrFun hx (g j))
      rwa [g.symm_apply_apply] at hh
    exact ⟨x,funext fun j => Subtype.ext (hi j)⟩

def radicalEquiv : C.K ≃ₐ[ℚ] (record h g).Ring :=
  AlgEquiv.ofBijective _ (fieldProjection_bijective h g)

theorem degree_seed : Module.Finite ℚ (record h g).Ring ∧
    Module.finrank ℚ (record h g).Ring = Fintype.card V := by
  let _ := finite_K h
  let f := (radicalEquiv h g).toLinearEquiv
  exact ⟨Module.Finite.equiv f,f.finrank_eq.symm.trans (degree_K h)⟩

def realPlace (i : V) : (record h g).Ring →ₐ[ℚ] ℝ :=
  (C.eval i).comp (radicalEquiv h g).symm.toAlgHom

theorem realPlace_eval (i : V) (x : C.K) :
    realPlace h g i (radicalEquiv h g x) = x.val i := by
  change ((radicalEquiv h g).symm (radicalEquiv h g x)).val i = _
  rw [AlgEquiv.symm_apply_apply]

theorem realPlace_bijective : Function.Bijective (realPlace h g) := by
  have hj : Function.Injective (realPlace h g) := by
    intro i j he
    apply place_injective h
    ext x
    rw [place_apply,place_apply,← realPlace_eval h g i x,← realPlace_eval h g j x,he]
  obtain ⟨hf,hd⟩ := degree_seed h g
  apply (Nat.bijective_iff_injective_and_card (realPlace h g)).mpr
  refine ⟨hj,le_antisymm (Nat.card_le_card_of_injective _ hj) ?_⟩
  exact (card_algHom_le_finrank ℚ (record h g).Ring ℝ).trans_eq
    (hd.trans Nat.card_eq_fintype_card.symm)

def places : (record h g).Places :=
  Equiv.ofBijective _ (realPlace_bijective h g)

theorem places_apply (i : V) (x : C.K) :
    places h g i (radicalEquiv h g x) = x.val i := realPlace_eval h g i x

end A57.Order.RootCode
end
