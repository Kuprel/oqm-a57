import Witness.Fibers
import Witness.Unused

/-!
# Retaining both a short window and a long bent restriction
-/
set_option autoImplicit false
noncomputable section
namespace A57.Witness
open Word Finset
namespace JointLift
variable {n b l t : ℕ}

open Short Signals

theorem starts (n : ℕ) (h : 3 ≤ n) : ∃ P : Start n, Chain P.pair := by
  obtain ⟨k,rfl⟩ : ∃ k, n = 3+k := ⟨n-3,by omega⟩
  clear h
  induction k using Nat.twoStepInduction with
  | zero => exact ⟨singleStart,.base (by decide) singleStart.bounded⟩
  | one => exact ⟨doubleStart,.base (by decide) doubleStart.bounded⟩
  | more k ih _ =>
    obtain ⟨P,hp⟩ := ih
    exact ⟨P.skip,hp.step false⟩

theorem prepare (n t : ℕ) (hn : 4 ≤ n) :
    ∃ P, Start.Free n t P ∧ Chain P.window.final := by
  suffices ∃ P, Start.Free n t P ∧ Chain P.pair by
    obtain ⟨P,hp,h⟩ := this
    exact ⟨P,hp,(((h.step false).step false).step false).step true⟩
  induction t using Nat.twoStepInduction with
  | zero =>
    obtain ⟨P,hp⟩ := starts n (by omega)
    exact ⟨P,fun _ _ _ => rfl,hp⟩
  | one =>
    obtain ⟨m,rfl⟩ : ∃ m, n = m+1 := ⟨n-1,by omega⟩
    obtain ⟨P,hp⟩ := starts m (by omega)
    exact ⟨P.skip,fun _ _ _ => rfl,hp.step false⟩
  | more t ih _ =>
    obtain ⟨P,hf,hp⟩ := ih
    refine ⟨P.skip,?_,hp.step false⟩
    intro a b c
    simp only [Start.skip,parts,zero,hf a b c]

end JointLift
end A57.Witness
end
