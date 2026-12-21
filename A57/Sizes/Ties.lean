import A57.Sizes.MixingRank

/-!
# The rank of the first matrix counts unequal mode pairs
-/
set_option autoImplicit false
noncomputable section
namespace A57.Sizes
open Finset Matrix
open scoped Classical

open A57.Hankel SpectralMixing Submodule Module
variable {V : Type*} [Fintype V] [DecidableEq V]
  {A : Matrix V V ℝ} (D : Modes A)

abbrev Ties := {p : V × V // D.energy p.1 = D.energy p.2}

def tied : (V × V → ℝ) →ₗ[ℝ] (Ties D → ℝ) where
  toFun f p := compress D f p.val
  map_add' x y := by funext p; rw [map_add]; rfl
  map_smul' r x := by funext p; rw [map_smul]; rfl

theorem tied_ker : LinearMap.ker (tied D) = LinearMap.ker (compress D) := by
  ext f
  simp only [LinearMap.mem_ker]
  constructor
  · intro h
    funext p
    by_cases e : D.energy p.1 = D.energy p.2
    · exact congrFun h ⟨p,e⟩
    · simp [compress,e]
  · intro h
    funext p
    exact congrFun h p.val

theorem onto : Function.Surjective (tied D) := by
  intro f
  let Z : Matrix V V ℝ := of fun i j =>
    if e : D.energy i = D.energy j then f ⟨(i,j),e⟩ else 0
  refine ⟨line V (push D.Q Z),?_⟩
  have he : push D.Qᵀ (push D.Q Z) = Z := by
    change D.Qᵀ * (D.Q * Z * D.Qᵀ) * D.Qᵀᵀ = _
    rw [transpose_transpose,← Matrix.mul_assoc,← Matrix.mul_assoc,D.cols,one_mul,
      Matrix.mul_assoc,D.cols,Matrix.mul_one]
  funext p
  obtain ⟨⟨i,j⟩,e⟩ := p
  dsimp at e
  simp [tied,compress,e,he,Z]

theorem ties_card :
    Fintype.card (Ties D) + (cross A).rank = Fintype.card V * Fintype.card V := by
  have h := (tied D).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (onto D),finrank_top,finrank_pi,
    tied_ker,compress_ker,← rank_eq_finrank_span_cols,finrank_pi,Fintype.card_prod] at h
  exact h

theorem tie_min :
    Fintype.card (Ties D) = Fintype.card V ↔ Function.Injective D.energy := by
  let g : V → Ties D := fun i => ⟨(i,i),rfl⟩
  have hi : Function.Injective g := fun _ _ h => congrArg (fun p : Ties D => p.val.1) h
  constructor
  · intro he i j hij
    obtain ⟨k,hk⟩ :=
      ((Fintype.bijective_iff_injective_and_card g).mpr ⟨hi,he.symm⟩).2 ⟨(i,j),hij⟩
    have ht : (k,k) = (i,j) := congrArg Subtype.val hk
    exact (congrArg Prod.fst ht).symm.trans (congrArg Prod.snd ht)
  · intro hinj
    have hs : Function.Surjective g := by
      rintro ⟨⟨i,j⟩,h⟩
      have e : i = j := hinj h
      subst j
      exact ⟨i,rfl⟩
    exact ((Fintype.bijective_iff_injective_and_card g).mp ⟨hi,hs⟩).2.symm

theorem cross_max (hA : A.IsHermitian) :
    (cross A).rank = Fintype.card V * (Fintype.card V - 1) ↔ A.charpoly.roots.Nodup := by
  rw [simple_roots hA,← tie_min, Nat.mul_sub_left_distrib, Nat.mul_one]
  have ht := ties_card (modes hA)
  have he : Fintype.card V ≤ Fintype.card V * Fintype.card V := by
    nlinarith [Nat.le_mul_self (Fintype.card V)]
  omega

end A57.Sizes
end
