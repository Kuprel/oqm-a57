import Witness.DoubleStates

/-!
# The number of double eigenvalues

Index a family of scalar blocks by an arbitrary second word, a nonzero
two-bit word and an arbitrary header. Their distinct roots each occur
exactly twice in the characteristic polynomial.
-/
set_option autoImplicit false
noncomputable section
namespace A57.Witness
open SpectralMixing Matrix Finset
namespace Double
variable {r c : ℕ}

abbrev Labels (r c : ℕ) := Word r × {t : Aux // t ≠ Word.zero _} × Word c

theorem label_count (r c : ℕ) : Fintype.card (Labels r c) = 3 * 2^(r+c) := by
  have h : Fintype.card {t : Aux // t ≠ Word.zero _} = 3 := by
    rw [Fintype.card_subtype_compl (fun t : Aux => t = Word.zero _)]
    simp [Aux]
  rw [Fintype.card_prod,Fintype.card_prod,h,Word.card,Word.card,pow_add]
  ring

def slot (v : Labels r c) : Site r c :=
  (((Word.zero r,v.1),v.2.1.val),v.2.2)

theorem slot_scalar (v : Labels r c) : scalar (slot v) := ⟨rfl,v.2.1.property⟩

theorem slot_inj : Function.Injective (slot (r := r) (c := c)) := by
  rintro ⟨u,⟨x,hx⟩,i⟩ ⟨v,⟨y,hy⟩,j⟩ h
  simpa [slot,and_assoc] using h

def copied (v : Labels r c) (i : Side) : Vertex r c := ((unpack r c).symm (slot v),i)

namespace Design
variable (B : Design r c) [DecidableRel B.graph.Adj]

def value (v : Labels r c) := B.data.energy (copied v 0)

theorem all_copies (v : Labels r c) (i : Side) : B.data.energy (copied v i) = B.value v := by
  have h (j : Side) : unpack r c (copied v j).1 = slot v := (unpack _ _).apply_symm_apply _
  rw [value,B.energy,B.energy,h,h,B.axesEnergy _ (slot_scalar _),B.axesEnergy _ (slot_scalar _)]

theorem different : Function.Injective B.value := by
  intro v w h
  exact slot_inj ((unpack r c).symm.injective (B.same_frequency h))

theorem twice (v : Labels r c) :
    (B.graph.adjMatrix ℝ).charpoly.rootMultiplicity (B.value v) = 2 := by
  classical
  rw [B.data.root_count]
  have he : (univ.filter (fun k => B.data.energy k = B.value v)) = univ.image (copied v) := by
    ext k
    simp only [mem_filter,mem_univ,true_and,mem_image]
    constructor
    · intro h
      exact ⟨k.2,Prod.ext (B.same_frequency (w := k) (z := copied v 0) h).symm rfl⟩
    · rintro ⟨i,rfl⟩
      exact B.all_copies v i
  have hi : Function.Injective (copied v) := fun _ _ h => congrArg Prod.snd h
  rw [he,card_image_of_injective _ hi,card_univ,Fintype.card_fin]

theorem double_roots :
    ∃ S : Finset ℝ, S.card = 3 * 2^(r+c) ∧ ∀ z ∈ S,
      (B.graph.adjMatrix ℝ).charpoly.rootMultiplicity z = 2 := by
  classical
  refine ⟨univ.image B.value,?_,?_⟩
  · rw [card_image_of_injective _ B.different,card_univ,label_count]
  · intro z hz
    obtain ⟨v,_,rfl⟩ := mem_image.mp hz
    exact B.twice v

theorem repeated : ¬(B.graph.adjMatrix ℝ).charpoly.roots.Nodup := by
  let v : Labels r c := (Word.zero _,⟨axis 0,axis_ne 0⟩,Word.zero _)
  rw [B.data.roots_modes,Multiset.nodup_map_iff_inj_on Finset.univ.nodup]
  intro hin
  have e : copied v 1 = copied v 0 :=
    hin _ (mem_univ (copied v 1)) _ (mem_univ (copied v 0)) (B.all_copies v 1)
  exact one_ne_zero (congrArg Prod.snd e : (1:Side) = 0)

end Design
end Double
end A57.Witness
end
