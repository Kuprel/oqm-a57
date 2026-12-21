import A57.Signs.Energy

/-!
# Two state classes and signs in a split eigenbasis

Choose one representative of each state. The entries within one class
are its amplitude times signs. An amplitude may vanish.
-/
set_option autoImplicit false
noncomputable section
namespace A57.Signs
open Matrix Finset SpectralMixing A57.Order
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj] {D : Modes (G.adjMatrix ℝ)}

structure Sides (D : Modes (G.adjMatrix ℝ)) where
  split : D.Split
  rank : D.mixing.rank = 2
  side : V → Bool
  rep : Bool → V
  chosen : ∀ b, side (rep b) = b
  same : ∀ u v, side u = side v ↔ D.mixing.row u = D.mixing.row v

theorem state_iff (hs : D.Split) (u v : V) :
    D.mixing.row u = D.mixing.row v ↔ ∀ i, D.Q u i ^ 2 = D.Q v i ^ 2 := by
  simpa [funext_iff,Matrix.row] using Boundary.feature_line D hs v v u 0

theorem sides [Nonempty V] (hs : D.Split) (hr : D.mixing.rank = 2)
    (h : (univ.image D.mixing.row).card ≤ 2) : Nonempty (Sides D) := by
  obtain ⟨x,y,hxy,_⟩ := D.mixing_line.mp hr
  have hn : D.mixing.row x ≠ D.mixing.row y :=
    fun e => hxy ((hs.row_eq x y).mpr ((state_iff hs x y).mp e))
  have sub : {D.mixing.row x,D.mixing.row y} ⊆ univ.image D.mixing.row := by
    intro z hz
    simp only [mem_insert,mem_singleton] at hz
    rcases hz with rfl|rfl <;> exact mem_image_of_mem _ (mem_univ _)
  have he := eq_of_subset_of_card_le sub (by simpa [hn] using h)
  have hr' (u : V) : D.mixing.row u = D.mixing.row x ∨ D.mixing.row u = D.mixing.row y := by
    have hu : D.mixing.row u ∈ univ.image D.mixing.row := mem_image_of_mem _ (mem_univ _)
    rw [← he] at hu
    simpa using hu
  let rep := fun b : Bool => if b then x else y
  let side := fun u => decide (D.mixing.row u = D.mixing.row x)
  have hc (u : V) : D.mixing.row u = D.mixing.row (rep (side u)) := by
    rcases hr' u with hu|hu <;> simp [rep,side,hu,hn.symm]
  refine ⟨⟨hs,hr,side,rep,?_,?_⟩⟩
  · intro b
    cases b <;> simp [side,rep,hn.symm]
  · intro u v
    exact ⟨fun e => by rw [hc u,hc v,e],fun e => by simp [side,e]⟩

namespace Sides
variable (S : Sides D)

def level (b : Bool) := univ.filter fun u => S.side u = b
def amp (i : V) (b : Bool) := D.Q (S.rep b) i
def sign (i u : V) : ℤ := if D.Q u i = S.amp i (S.side u) then 1 else -1
def part (i : V) (b : Bool) : V → ℝ := fun u => if S.side u = b then S.sign i u else 0

theorem mem (u : V) (b : Bool) : u ∈ S.level b ↔ S.side u = b := by simp [level]

theorem one (i u : V) : S.sign i u = 1 ∨ S.sign i u = -1 := by
  unfold sign
  split <;> simp

theorem sq (i u : V) : (S.sign i u : ℝ)^2 = 1 := by
  rcases S.one i u with h|h <;> simp [h]

theorem entry (u i : V) : D.Q u i = S.sign i u * S.amp i (S.side u) := by
  have e := (state_iff S.split u (S.rep (S.side u))).mp
    ((S.same _ _).mp (S.chosen _).symm) i
  change D.Q u i ^ 2 = S.amp i (S.side u) ^ 2 at e
  unfold sign
  split
  · next h => simpa using h
  · next h => simpa using (sq_eq_sq_iff_eq_or_eq_neg.mp e).resolve_left h

theorem eq_zero (u i : V) : D.Q u i = 0 ↔ S.amp i (S.side u) = 0 := by
  have e := S.entry u i
  rcases S.one i u with h|h <;> rw [e,h] <;> simp

theorem nonzero (i : V) : S.amp i false ≠ 0 ∨ S.amp i true ≠ 0 := by
  obtain ⟨u,hu⟩ := D.column_nonzero i
  replace hu := mt (S.eq_zero u i).mpr hu
  cases h : S.side u
  · exact Or.inl (h ▸ hu)
  · exact Or.inr (h ▸ hu)

theorem decompose (i u : V) :
    D.Q u i = S.amp i false * S.part i false u + S.amp i true * S.part i true u := by
  rw [S.entry]
  cases h : S.side u <;> simp [part,h,mul_comm]

end Sides
end A57.Signs
end
