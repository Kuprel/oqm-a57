import A57.Spin.Selectors
import A57.Spin.Labels

/-!
# From small Hadamard factors to connected regular graphs
-/
set_option autoImplicit false
noncomputable section
namespace A57.Spin
open Finset Matrix
open scoped Classical

open A57.Witness A57.Witness.Word A57.Witness.Double A57.Witness.Many
variable {t g l : ℕ}

namespace ArrayData
variable (A : ArrayData t g)

def caps (h : 3*markers l+2 ≤ 40*g) (j : Fin (markers l)) : Cap (40*g+1) j.val :=
  capOf (by omega)

variable [NeZero t] (hl : 40+2*t ≤ l) (h : 3*markers l+2 ≤ 40*g)

include hl h in
theorem supply : Nonempty (Carrier A.Labels l) := by
  obtain ⟨e,he⟩ := controls hl
  refine ⟨{
    axes := by omega
    basis := A.flat
    base := A.unit
    halfSize := A.halfSize
    room := A.room h
    ones := A.constant
    total := A.all_sum
    signal := fun j => A.signal A.table (e j)
    symmetric := fun j => A.reverse A.table (e j)
    signs := fun j => A.signs A.table (e j)
    response := fun j => A.value A.table (e j)
    acts := fun j => A.action A.table (e j)
    balanced := fun j => A.dark A.table (e j)
    present := fun j => A.nonzero A.table (e j)
    identify := ?_
    other := A.other
    selector := fun j => A.select (caps h j)
    reverse := fun j => A.symm_select (caps h j)
    binary := fun j => A.select_binary (caps h j)
    value := fun j u => fourier (caps h j).raw u.1
    action := fun j => A.select_action (caps h j)
    weight := fun j u => (caps h j).exactAt u.1
    bound := fun j u => (caps h j).bound u.1
  }⟩
  intro u v hv
  apply A.identify A.table
  intro i
  obtain ⟨j,rfl⟩ := he i
  exact hv j

include hl h in
theorem grows : Achieved (A.G.volume univ * 2^(40*g+markers l+l+2)) (2^(l+1)) := by
  obtain ⟨R⟩ := A.supply hl h
  have eq : 2^markers l * Fintype.card A.Labels * 2^(l+1) =
      A.G.volume univ * 2^(40*g+markers l+l+2) := by
    rw [Fintype.card_prod,Word.card,A.G.cardinal,
      show 40*g+markers l+l+2 = (40*g+1)+markers l+(l+1) by omega,
      pow_add _ (40*g+1+markers l),pow_add _ (40*g+1)]
    ring
  rw [← eq]
  exact R.gives

end ArrayData

end A57.Spin
end
