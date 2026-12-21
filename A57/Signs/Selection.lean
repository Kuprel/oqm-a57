import A57.Signs.Partners

/-!
# Selecting two balanced and orthogonal sign patterns

Remove the potential partner of the positive mode, then the chosen
noninteger eigenvalue and its partner. At least one further choice
remains. Orthogonality holds separately on each side.
-/
set_option autoImplicit false
noncomputable section
namespace A57.Signs
open Matrix Finset SpectralMixing A57.Order
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj] {D : Modes (G.adjMatrix ℝ)}

namespace Sides
variable (S : Sides D) {i j f : V}

theorem positive_amp (h : Positive D f) (b : Bool) : S.amp f b ≠ 0 :=
  (mul_ne_zero_iff.mp (h (S.rep b) (S.rep b)).ne').1

theorem positive_sign (h : Positive D f) (u : V) : S.sign f u = 1 := by
  refine (S.one f u).resolve_right fun he => ?_
  have hp : 0 < D.Q u f * S.amp f (S.side u) := h u _
  rw [S.entry u f,he] at hp
  push_cast at hp
  nlinarith [sq_nonneg (S.amp f (S.side u))]

theorem balanced (hp : Positive D f) (hi : ¬ whole (D.energy i))
    (hne : i ≠ f) (hn : D.energy i ≠ S.partner f) (b : Bool) :
    ∑ u, S.part i b u = 0 := by
  have he : D.energy i ≠ D.energy f := fun h => hne (unique S.split S.rank hi _ h)
  have h : S.part i b ⬝ᵥ S.part f b = 0 := by
    by_cases h : whole (D.energy f)
    · have ho : D.energy f ≠ S.partner i := fun e => S.other hi (e ▸ h)
      exact S.orthogonal hi he.symm ho b (S.positive_amp hp b)
    · rw [dotProduct_comm]
      exact S.orthogonal h he hn b (S.sees hi b)
  rw [← h,dotProduct]
  refine sum_congr rfl fun u _ => ?_
  by_cases e : S.side u = b <;> simp [part,e,S.positive_sign hp]

include S in
theorem avoid (s : Finset V) (hs : ∀ i ∈ s, ¬ whole (D.energy i)) (t : ℝ) :
    s.card ≤ (s.filter fun i => D.energy i ≠ t).card + 1 := by
  have h : (s.filter fun i => D.energy i = t).card ≤ 1 := by
    apply card_le_one.mpr
    intro i hi j hj
    exact unique S.split S.rank (hs i (mem_filter.mp hi).1) j
      ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm)
  have hh := card_filter_add_card_filter_not (s := s) (fun i => D.energy i = t)
  change _ + (s.filter fun i => D.energy i ≠ t).card = _ at hh
  omega

structure Patterns (S : Sides D) (i j : V) : Prop where
  first : ¬ whole (D.energy i)
  second : ¬ whole (D.energy j)
  left : ∀ b, ∑ u, S.part i b u = 0
  right : ∀ b, ∑ u, S.part j b u = 0
  both : ∀ b, S.part i b ⬝ᵥ S.part j b = 0

theorem patterns (hc : G.Connected) (hn : 11 ≤ Fintype.card V) :
    ∃ i j, S.Patterns i j := by
  obtain ⟨f,hf⟩ := D.connected_column hc
  let t := (irrational D f).filter fun u => D.energy u ≠ S.partner f
  have h₁ := S.many hn hf
  have h₂ : (irrational D f).card ≤ t.card+1 :=
    S.avoid _ (fun _ h => (mem_filter.mp h).2) _
  have he (i : V) (hi : i ∈ t) : ¬ whole (D.energy i) :=
    (mem_filter.mp (mem_filter.mp hi).1).2
  have hb (i : V) (hi : i ∈ t) : ∀ b, ∑ u, S.part i b u = 0 :=
    S.balanced hf (he i hi) (mem_erase.mp (mem_filter.mp (mem_filter.mp hi).1).1).1
      (mem_filter.mp hi).2
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < t.card by omega)
  have h₃ := S.avoid (t.erase i) (fun j hj => he j (mem_erase.mp hj).2) (S.partner i)
  rw [card_erase_of_mem hi] at h₃
  obtain ⟨j,hj⟩ := card_pos.mp
    (show 0 < ((t.erase i).filter fun j => D.energy j ≠ S.partner i).card by omega)
  obtain ⟨hj,ho⟩ := mem_filter.mp hj
  obtain ⟨hne,hj⟩ := mem_erase.mp hj
  have hn' : D.energy j ≠ D.energy i := fun h => hne (unique S.split S.rank (he j hj) i h)
  exact ⟨i,j,he i hi,he j hj,hb i hi,hb j hj,
    fun b => S.orthogonal (he i hi) hn' ho b (S.sees (he j hj) b)⟩

end Sides
end A57.Signs
end
