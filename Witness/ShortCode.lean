import Witness.Inner

/-!
# Decoding without a gap in the exponents

The four recorded pairs need not be consecutive. The exchange
calculation is the step which allows only four pairs to be used.
-/
set_option autoImplicit false
namespace A57.Witness.Short.Window
open Word Signals
variable {n : ℕ} (W : Window n 3)

def final : Pair (n+2) := W.pair.step true

theorem origin_final : W.final.val (zero _) = (1,3) := by
  simp only [final,zero,Pair.value,W.origin]
  decide

def edges := (W.view.prepend 4).carry inner

theorem value (p : Word 4) (a b : Bool) (u : Word n) :
    fourier W.edges (join p (bit a (bit b u))) =
      measure p a (W.anchor u) b (toggle b (W.key u)) (W.low u) := by
  rw [edges,Slice.transform]
  simp only [Slice.prepend,parts_join]
  rfl

theorem separate (p q : Word 4) (u v : Word (n+2))
    (hs : 256 ∣ fourier W.edges (join p u) - fourier W.edges (join q v))
    (hm : unordered (W.final.val u) (W.final.val v))
    (ho : p = q → ordered (W.final.val u) (W.final.val v)) :
    p = q ∧ u = v := by
  cases u
  rename_i a u
  cases u
  rename_i b u
  cases v
  rename_i d v
  cases v
  rename_i e v
  rw [W.value,W.value] at hs
  have l := lower p a (W.anchor u) b (toggle b (W.key u)) (W.low u)
  have r := lower q d (W.anchor v) e (toggle e (W.key v)) (W.low v)
  have hb : b = e := low_bit a (W.anchor u) b d (W.anchor v) e
    (toggle b (W.key u)) (toggle e (W.key v)) (by omega)
  subst e
  have hu : odd (W.pair.val u) := W.parity u
  have hv : odd (W.pair.val v) := W.parity v
  have hk := W.same u v (last_back hu hv a b d hm)
  rw [← hk] at r hs
  obtain ⟨rfl,hc⟩ := next_bits a (W.anchor u) b d (W.anchor v)
    (toggle b (W.key u)) (by omega)
  rw [← hc] at hs
  have eq (h : ordered (W.final.val (bit a (bit b u))) (W.final.val (bit a (bit b v)))) :
      u = v := W.exact u v hc (last_exact hu hv a b h)
  have ep : p = q := by
    refine recover_seed _ _ _ _ _ _ _ _ hs ?_ ?_
    · rcases hm with h|h
      · rw [eq h]
      · exact (invariant _ b _ _ (W.reflect u v _ hc (enter hu hv a b h))).1
    · rcases hm with h|h
      · rw [eq h,sub_self]; exact dvd_zero _
      · have hi := (invariant _ b _ _ (W.reflect u v _ hc (enter hu hv a b h))).2
        exact dvd_sub (corrected _ _ _ (fun he => (hi he).1))
          (corrected _ _ _ (fun he => (hi he).2))
  exact ⟨ep,by rw [eq (ho ep)]⟩

end A57.Witness.Short.Window
