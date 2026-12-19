import A57.Identification

/-!
# Identifying whole families by a single change of arithmetic data

An identification of just one output fixes the change of coordinates
for every sum. The finite sets of all selected energies correspond, with
one common vertex map. For the family the energy equality can be dropped.
-/

set_option autoImplicit false
noncomputable section
namespace A57.Order.RootCode
open Matrix Finset
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V]
  {C D : RootCode V} {z w : V → ℝ}
  {e π : Equiv.Perm V} {k : V → ℝ}

omit [DecidableEq V] in
theorem Aligned.distinct (h : C.Aligned D e π k) (he : ∀ i, z i = w (π i)) :
    C.distinctValues z ↔ D.distinctValues w := by
  constructor
  · intro ha i j hn ht u
    obtain ⟨u,rfl⟩ := e.surjective u
    obtain ⟨i,rfl⟩ := π.surjective i
    obtain ⟨j,rfl⟩ := π.surjective j
    have hz : z i = z j := by rw [he i,he j,ht]
    rw [(h i).2,(h j).2,mul_mul_mul_comm,ha _ _ (mt (congrArg π) hn) hz u,mul_zero]
  · intro ha i j hn ht u
    rw [he i,he j] at ht
    have q := ha (π i) (π j) (fun a => hn (π.injective a)) ht (e u)
    rw [(h i).2,(h j).2,mul_mul_mul_comm] at q
    exact (mul_eq_zero.mp q).resolve_left (mul_ne_zero (h.nz i) (h.nz j))

theorem Aligned.selected (h : C.Aligned D e π k) (he : ∀ i, z i = w (π i)) :
    z ∈ C.selected ↔ w ∈ D.selected := by
  have tr := C.transport_of_match D z w e (h.matches he)
  rw [C.mem_selected,D.mem_selected,Keep,Keep,h.distinct he,C.data_eq,D.data_eq,
    clique_iff,clique_iff,← C.read_eq,← D.read_eq]
  apply and_congr_left'
  constructor
  · intro ha
    constructor
    · intro i
      obtain ⟨i,rfl⟩ := e.surjective i
      rw [← tr]
      exact ha.1 i
    · intro i j
      obtain ⟨i,rfl⟩ := e.surjective i
      obtain ⟨j,rfl⟩ := e.surjective j
      rw [← tr]
      exact ha.2 i j
  · intro ha
    exact ⟨fun i => by rw [tr]; exact ha.1 _,
      fun i j => by rw [tr]; exact ha.2 _ _⟩

def Family (C D : RootCode V) (e : Equiv.Perm V) : Prop :=
  (∀ x ∈ C.selected, ∃ y ∈ D.selected, C.Transports D x y e) ∧
  (∀ y ∈ D.selected, ∃ x ∈ C.selected, C.Transports D x y e)

theorem Aligned.family (h : C.Aligned D e π k) : C.Family D e := by
  constructor
  · intro x hx
    have he (i : V) : x i = (x ∘ π.symm) (π i) := by simp
    exact ⟨_,(h.selected he).mp hx,C.transport_of_match _ _ _ _ (h.matches he)⟩
  · intro y hy
    have he (i : V) : (y ∘ π) i = y (π i) := rfl
    exact ⟨_,(h.selected he).mpr hy,C.transport_of_match _ _ _ _ (h.matches he)⟩

theorem one_identifies (hz : C.Keep z) (hw : D.Keep w) (ht : C.Transports D z w e) :
    C.Family D e := by
  obtain ⟨π,k,h⟩ := match_of_transport hz hw ht
  exact Aligned.family (π := π) (k := k) fun i => (h i).2

variable (hz : C.Keep z) (hw : D.Keep w) (e : Equiv.Perm V)

def SameRoots : Prop :=
  ∃ (f : C.K ≃ₐ[ℚ] D.K) (r : D.K), IsUnit r ∧
    weight hw * r^2 = f (weight hz) ∧
    ∀ u, qpoint hw (e u) = r * f (qpoint hz u)

theorem family_iff : SameRoots hz hw e ↔ C.Family D e := by
  constructor
  · rintro ⟨f,r,_,hd,hp⟩
    obtain ⟨π,hπ⟩ := permutes hz hw f
    refine Aligned.family (π := π) (k := r.val ∘ π) ?_
    intro i
    constructor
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
  · intro hf
    obtain ⟨y,hy,ht⟩ := hf.1 z ((C.mem_selected z).mpr hz)
    have hh := (D.mem_selected y).mp hy
    obtain ⟨f,r,hr,_,hd,hp⟩ :=
      (identification hz hh e).mpr (match_of_transport hz hh ht)
    exact ⟨f,r,hr,hd,hp⟩

end A57.Order.RootCode
end
