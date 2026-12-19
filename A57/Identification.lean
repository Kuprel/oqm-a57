import A57.States

/-!
# Rational identification of the arithmetic data

The transport of split coordinates is equivalent to an isomorphism
of the rational algebras carrying the multiplier and a change by one
unit carrying both the weights and the oriented vertex roots.
-/
set_option autoImplicit false
noncomputable section
namespace A57.Order.RootCode
open Matrix Finset
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V] {C D : RootCode V}
  {z w : V → ℝ} (hz : C.Keep z) (hw : D.Keep w)
  {e π : Equiv.Perm V} {k : V → ℝ}

def Aligned (C D : RootCode V) (e π : Equiv.Perm V) (k : V → ℝ) : Prop :=
  ∀ i, (D.p (π i))^2 * (k i)^2 = (C.p i)^2 ∧
     ∀ u, D.point (e u) (π i) = k i * C.point u i

omit [DecidableEq V] in
theorem Aligned.matches (h : C.Aligned D e π k) (he : ∀ i, z i = w (π i)) :
    C.Matches D z w e := ⟨π,k,fun i => ⟨he i,h i⟩⟩

theorem Aligned.rational (h : C.Aligned D e π k) (he : ∀ i, z i = w (π i)) :
    z ∈ C.K ↔ w ∈ D.K := by
  have tr := C.transport_of_match D z w e (h.matches he)
  constructor
  · intro ha i j
    obtain ⟨u,rfl⟩ := e.surjective i
    obtain ⟨v,rfl⟩ := e.surjective j
    rw [← tr]
    exact ha u v
  · intro ha i j
    rw [tr]
    exact ha _ _

def Aligned.hom (h : C.Aligned D e π k) : C.K →ₐ[ℚ] D.K where
  toFun x := ⟨x.val ∘ π.symm,
    (h.rational (z := x.val) (w := x.val ∘ π.symm) (fun i => by simp)).mp x.property⟩
  map_add' _ _ := rfl
  map_zero' := rfl
  map_mul' _ _ := rfl
  map_one' := rfl
  commutes' _ := rfl

theorem Aligned.bijective (h : C.Aligned D e π k) : Function.Bijective h.hom := by
  constructor
  · intro x y he
    apply Subtype.ext
    funext i
    have eq : x.val (π.symm (π i)) = y.val (π.symm (π i)) :=
      congrArg (fun u : D.K => u.val (π i)) he
    simpa using eq
  · intro y
    have hy : y.val ∘ π ∈ C.K :=
      (h.rational (z := y.val ∘ π) (w := y.val) (fun i => rfl)).mpr y.property
    refine ⟨⟨_,hy⟩,Subtype.ext (funext fun i => ?_)⟩
    change y.val (π (π.symm i)) = y.val i
    rw [π.apply_symm_apply]

def Aligned.iso (h : C.Aligned D e π k) : C.K ≃ₐ[ℚ] D.K :=
  AlgEquiv.ofBijective h.hom h.bijective

theorem Aligned.apply (h : C.Aligned D e π k) (x : C.K) (i : V) :
    (h.iso x).val (π i) = x.val i := by
  change x.val (π.symm (π i)) = _
  rw [π.symm_apply_apply]

include hz hw in
theorem Aligned.unit_in_K (h : C.Aligned D e π k) : k ∘ π.symm ∈ D.K := by
  obtain ⟨a,ha⟩ := (arithmetic hz).one
  apply (mem_K hw).mpr
  refine ⟨a ∘ e.symm, fun j => ?_⟩
  obtain ⟨i,rfl⟩ := π.surjective j
  rw [← Equiv.sum_comp e]
  simp only [Function.comp_apply,Equiv.symm_apply_apply,(h i).2]
  have he : (1:ℝ) = ∑ u, (a u:ℝ)*C.point u i := ha i
  calc
    k i = k i * (∑ u, (a u:ℝ)*C.point u i) := by rw [← he,mul_one]
    _ = _ := by
      rw [Finset.mul_sum]
      exact sum_congr rfl fun _ _ => by ring

omit [DecidableEq V] in
theorem Aligned.nz (h : C.Aligned D e π k) (i : V) : k i ≠ 0 := by
  intro a
  have eq := (h i).1
  rw [a,zero_pow (by decide : 2 ≠ 0),mul_zero] at eq
  exact pow_ne_zero 2 (C.nz i) eq.symm

include hz hw in
theorem permutes (f : C.K ≃ₐ[ℚ] D.K) :
    ∃ π : Equiv.Perm V, ∀ (x : C.K) i, (f x).val (π i) = x.val i := by
  have ex (i : V) : ∃ j, D.place j = (C.place i).comp f.symm.toAlgHom :=
    (all_places hw).2 _
  choose p hp using ex
  have he (x : C.K) (i : V) : (f x).val (p i) = x.val i := by
    apply Complex.ofReal_injective
    change D.place (p i) (f x) = C.place i x
    rw [hp]
    change C.place i (f.symm (f x)) = _
    rw [f.symm_apply_apply]
  have hi : Function.Injective p := by
    intro i j hh
    apply place_injective hz
    ext x
    rw [place_apply,place_apply,← he x i,← he x j,hh]
  exact ⟨Equiv.ofBijective p
    ((Fintype.bijective_iff_injective_and_card p).mpr ⟨hi,rfl⟩),he⟩

def Identified (e : Equiv.Perm V) : Prop :=
  ∃ (f : C.K ≃ₐ[ℚ] D.K) (r : D.K), IsUnit r ∧
    f (energy hz) = energy hw ∧ weight hw * r^2 = f (weight hz) ∧
    ∀ u, qpoint hw (e u) = r * f (qpoint hz u)

theorem identification (e : Equiv.Perm V) :
    Identified hz hw e ↔ C.Matches D z w e := by
  constructor
  · rintro ⟨f,r,_,hen,hd,hp⟩
    obtain ⟨π,hπ⟩ := permutes hz hw f
    refine ⟨π,r.val ∘ π,fun i => ⟨?_,?_,?_⟩⟩
    · have he := hπ (energy hz) i
      rw [hen] at he
      exact he.symm
    · have he := hπ (weight hz) i
      rw [← hd] at he
      rw [sq (D.p (π i)),sq (C.p i)]
      exact he
    · intro u
      change (qpoint hw (e u)).val (π i) = _
      rw [hp]
      change r.val (π i) * (f (qpoint hz u)).val (π i) = _
      rw [hπ]
      rfl
  · rintro ⟨π,k,hn⟩
    have hm : C.Aligned D e π k := fun i => (hn i).2
    let r : D.K := ⟨k ∘ π.symm,hm.unit_in_K hz hw⟩
    have hr (i : V) : r.val (π i) = k i := by simp [r]
    refine ⟨hm.iso,r,?_,?_,?_,?_⟩
    · apply isUnit_iff_exists_inv.mpr
      refine ⟨⟨r.val⁻¹,pseudoinverse hw r.property⟩,Subtype.ext (funext fun i => ?_)⟩
      change k (π.symm i) * (k (π.symm i))⁻¹ = 1
      exact mul_inv_cancel₀ (hm.nz _)
    · apply Subtype.ext
      funext j
      obtain ⟨i,rfl⟩ := π.surjective j
      rw [hm.apply]
      exact (hn i).1
    · apply Subtype.ext
      funext j
      obtain ⟨i,rfl⟩ := π.surjective j
      rw [hm.apply]
      change D.p (π i)*D.p (π i)*(r.val (π i))^2 = C.p i*C.p i
      rw [hr,← sq,← sq]
      exact (hm i).1
    · intro u
      apply Subtype.ext
      funext j
      obtain ⟨i,rfl⟩ := π.surjective j
      change D.point (e u) (π i) = r.val (π i)*(hm.iso (qpoint hz u)).val (π i)
      rw [hr,hm.apply]
      exact (hm i).2 u

theorem field_iso_iff {G H : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (he : C.read z = G.adjMatrix ℝ) (hf : D.read w = H.adjMatrix ℝ) :
    (∃ e, Identified hz hw e) ↔ Nonempty (G ≃g H) := by
  simp only [identification]
  exact iso_iff hz hw he hf

end A57.Order.RootCode
end
