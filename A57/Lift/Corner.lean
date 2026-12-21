import A57.Lift.Norm
import A57.Lift.Axis
import A57.Lift.Digits

/-!
# Eight classes, with at most one exception
-/
set_option autoImplicit false
noncomputable section
namespace A57.Lift
open Finset Matrix
open scoped Classical

open SpectralMixing IsLocalRing A57.Parity
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {R : ValuationSubring ℝ} {D : Modes (G.adjMatrix ℝ)}

variable [CharP (ResidueField R) 2] (T : Chart R D) {i j k l : V}

theorem pick [Nonempty V] {e i : V} (H : Grouped T e)
    (hr : D.mixing.rank = 2) (hs : Function.Injective D.energy)
    (ho : Odd (Fintype.card V)) (hn : 4 ≤ Fintype.card V) (hi : i ≠ e) :
    ∃ a b c : ℕ, a < 2 ∧ b < 2 ∧ c < 2 ∧
      ∀ r s : R, r^2 = 2 → s^2 = 3 → (2:R) ∣ T.value i - point a b c r s := by
  obtain ⟨d,⟨hz,hd⟩,hw⟩ := axis T hr hs
  obtain ⟨b,t,h⟩ := hd i
  obtain ⟨u,hu⟩ := T.unit i
  have h4 (v) : (4:R) ∣ T.q v i^2 - ((d u*d v:ℤ):R) :=
    identify (x := T.q.col i) hu hw (product4 ho hz h (H.mass hn hi)) v
  have he : T.value i = ∑ v ∈ G.neighborFinset u, T.q v i := by
    have h' := action T i u
    rw [hu,mul_one] at h'
    rw [← h',SimpleGraph.neighborFinset_eq_filter,sum_filter]
    refine sum_congr rfl fun v _ => ?_
    simp only [SimpleGraph.adjMatrix_apply,SimpleGraph.adj_comm (v := u),ite_mul,
      one_mul,zero_mul]
  rw [he]
  exact combine (x := T.q.col i) (d := fun v => d u*d v) h4 _

theorem common (hr : D.mixing.rank = 2) (hs : Function.Injective D.energy)
    (ho : Odd (Fintype.card V)) (hn : 4 ≤ Fintype.card V) :
    ∃ (e : V) (a b c : ℕ), a < 2 ∧ b < 2 ∧ c < 2 ∧ (2:R) ∣ T.value e ∧
      ∀ r s : R, r^2 = 2 → s^2 = 3 → ∀ j, j ≠ e →
        (2:R) ∣ T.value j - point a b c r s := by
  let _ := Fintype.one_lt_card_iff_nontrivial.mp (show 1 < Fintype.card V by omega)
  obtain ⟨e,H⟩ := cluster T hr ho hn
  obtain ⟨i,hi⟩ := exists_ne e
  obtain ⟨a,b,c,ha,hb,hc,he⟩ := pick T H hr hs ho hn hi
  refine ⟨e,a,b,c,ha,hb,hc,leftover T ho (fun u v h1 h2 => close T (H _ _ h1 h2)),
    fun r s hr' hs' j hj => ?_⟩
  simpa using dvd_add (close T (H _ _ hj hi)) (he r s hr' hs')

end A57.Lift
end
