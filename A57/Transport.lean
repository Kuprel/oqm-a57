import A57.Obstruction

/-!
# Isomorphisms and signs

On the split real algebra, transport is a permutation of the coordinates
followed by multiplication by a unit, with transport of the weights. For a
simple generator only signs remain in the automorphism group.
-/

set_option autoImplicit false
noncomputable section
namespace A57.Order.RootCode
open Finset Matrix SpectralMixing SpectralMixing.Layers
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V]
    (C D : RootCode V) (z w : V → ℝ) (e : Equiv.Perm V)

/-- An entirely internal comparison of the two sets of oriented units. -/
def Matches : Prop :=
  ∃ (π : Equiv.Perm V) (k : V → ℝ), ∀ i,
    z i = w (π i) ∧ (D.p (π i))^2 * (k i)^2 = (C.p i)^2 ∧
      ∀ u, D.point (e u) (π i) = k i * C.point u i

def Transports : Prop := ∀ u v, C.read z u v = D.read w (e u) (e v)

omit [DecidableEq V] in
theorem transport_of_match (hm : C.Matches D z w e) : C.Transports D z w e := by
  obtain ⟨π,k,h⟩ := hm
  intro u v
  simp only [read,of_apply,pairing,dotProduct,Pi.mul_apply]
  rw [← Equiv.sum_comp π (fun j =>
    D.p j * D.point (e u) j * (D.p j * (w j * D.point (e v) j)))]
  refine sum_congr rfl fun i _ => ?_
  obtain ⟨hw,hs,he⟩ := h i
  rw [he,he,hw]
  linear_combination -(C.point u i * C.point v i * w (π i)) * hs

theorem orthogonal_reindex :
    (C.frame.submatrix e id)ᵀ * C.frame.submatrix e id = 1 := by
  ext i j
  rw [Matrix.mul_apply]
  change (∑ u, C.frame (e u) i * C.frame (e u) j) = _
  rw [Equiv.sum_comp e (fun u => C.frame u i * C.frame u j)]
  exact congrArg (fun m : Matrix V V ℝ => m i j) C.orthogonal

theorem decomposition {A : Matrix V V ℝ} (ha : ∀ u v, A u v = C.read z (e u) (e v)) :
    A = C.frame.submatrix e id * diagonal z * (C.frame.submatrix e id)ᵀ := by
  ext u v
  rw [ha,C.read_eq,entry,Matrix.mul_apply]
  refine sum_congr rfl fun i _ => ?_
  rw [Matrix.mul_diagonal,transpose_apply]
  simp only [submatrix_apply,id_eq]

variable {C D z w e}

theorem match_of_transport (hz : C.Keep z) (hw : D.Keep w) (ht : C.Transports D z w e) :
    C.Matches D z w e := by
  let F : Modes (C.read z) := ⟨z,C.frame,C.orthogonal,mul_eq_one_comm.mp C.orthogonal,C.read_eq z⟩
  let R : Modes (C.read z) := ⟨w,D.frame.submatrix e id,D.orthogonal_reindex e,
    mul_eq_one_comm.mp (D.orthogonal_reindex e),D.decomposition w e ht⟩
  have hs : F.Split := (collision_iff C.frame z).mp ((C.keep_iff z).mp hz).2.2
  have hr : R.Split := fun i j hn he u =>
    (collision_iff D.frame w).mp ((D.keep_iff w).mp hw).2.2 i j hn he (e u)
  obtain ⟨π,hπ⟩ := hs.unique hr
  have match_one (i : V) : ∃ c : ℝ, (D.p (π i))^2*c^2 = (C.p i)^2 ∧
      ∀ u, D.point (e u) (π i) = c*C.point u i := by
    obtain ⟨v,hv⟩ : ∃ v, C.point v i = 1 := by
      rcases C.pivot i with h|h
      · exact ⟨C.a,h⟩
      · exact ⟨C.b,h.2⟩
    have eq (u : V) : C.p i * C.point u i * (C.p i*C.point v i) =
        D.p (π i) * D.point (e u) (π i) * (D.p (π i)*D.point (e v) (π i)) :=
      (hπ i).2 u v
    let c := D.point (e v) (π i)
    have hk : D.p (π i)^2*c^2 = C.p i^2 := by
      have h := eq v
      rw [hv,mul_one] at h
      rw [← mul_pow,sq,h.symm,sq]
    have hn : (D.p (π i))^2 * c ≠ 0 := by
      apply mul_ne_zero (pow_ne_zero _ (D.nz _))
      intro hh
      rw [hh,zero_pow (by decide : 2 ≠ 0),mul_zero] at hk
      exact pow_ne_zero 2 (C.nz _) hk.symm
    refine ⟨c,hk,fun u => mul_left_cancel₀ hn ?_⟩
    have h := eq u
    rw [hv,mul_one] at h
    unfold c at *
    linear_combination -h - (C.point u i)*hk
  choose k hk using match_one
  exact ⟨π,k,fun i => ⟨(hπ i).1,hk i⟩⟩

theorem matches_iff (hz : C.Keep z) (hw : D.Keep w) (e : Equiv.Perm V) :
    C.Matches D z w e ↔ C.Transports D z w e :=
  ⟨C.transport_of_match D z w e,match_of_transport hz hw⟩

theorem iso_iff (hz : C.Keep z) (hw : D.Keep w)
    {G H : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (hg : C.read z = G.adjMatrix ℝ) (hh : D.read w = H.adjMatrix ℝ) :
    (∃ e : Equiv.Perm V, C.Matches D z w e) ↔ Nonempty (G ≃g H) := by
  constructor
  · rintro ⟨e,hm⟩
    refine ⟨⟨e,?_⟩⟩
    intro u v
    have h := (matches_iff hz hw e).mp hm u v
    rw [hg,hh,SimpleGraph.adjMatrix_apply,SimpleGraph.adjMatrix_apply] at h
    change H.Adj (e u) (e v) ↔ G.Adj u v
    by_cases hu : G.Adj u v <;> by_cases hv : H.Adj (e u) (e v) <;> simp [hu,hv] at h ⊢
  · rintro ⟨f⟩
    refine ⟨f.toEquiv,(matches_iff hz hw _).mpr (fun u v => ?_)⟩
    rw [hg,hh]
    change G.adjMatrix ℝ u v = H.adjMatrix ℝ (f u) (f v)
    simp only [SimpleGraph.adjMatrix_apply,f.map_rel_iff]

def SignAction (C : RootCode V) (e : Equiv.Perm V) : Prop :=
  ∃ k : V → ℝ, ∀ i, (k i)^2 = 1 ∧ ∀ u, C.point (e u) i = k i*C.point u i

theorem automorphisms (hz : C.Keep z) (hinj : Function.Injective z) (e : Equiv.Perm V) :
    C.Transports C z z e ↔ C.SignAction e := by
  rw [← matches_iff hz hz]
  constructor
  · rintro ⟨π,k,h⟩
    have he : π = Equiv.refl _ := Equiv.ext fun i => (hinj (h i).1).symm
    subst π
    refine ⟨k,fun i => ⟨mul_left_cancel₀ (pow_ne_zero 2 (C.nz i)) ?_,(h i).2.2⟩⟩
    rw [mul_one]
    exact (h i).2.1
  · rintro ⟨k,h⟩
    refine ⟨Equiv.refl _,k,fun i => ⟨rfl,?_,(h i).2⟩⟩
    simp [(h i).1]

omit [DecidableEq V] in
theorem involution (h : C.SignAction e) (u : V) : e (e u) = u := by
  obtain ⟨k,hk⟩ := h
  apply C.distinct
  funext i
  rw [(hk i).2,(hk i).2,← mul_assoc,← sq,(hk i).1,one_mul]

omit [DecidableEq V] in
theorem commute {f : Equiv.Perm V} (he : C.SignAction e) (hf : C.SignAction f)
    (u : V) : e (f u) = f (e u) := by
  obtain ⟨k,hk⟩ := he
  obtain ⟨l,hl⟩ := hf
  apply C.distinct
  funext i
  rw [(hk i).2,(hl i).2,(hl i).2,(hk i).2,mul_left_comm]

end A57.Order.RootCode
end
