import Witness.Books

/-!
# Parity and the correction at a designated earlier coordinate
-/
set_option autoImplicit false
noncomputable section
namespace A57.Witness
open Word Finset JointLift
namespace Many
variable {r u g m n b t : ℕ}

variable {K : Type} [Fintype K] [DecidableEq K]

namespace Route
variable {G : Grid K} (R : Route G r b)

omit [Fintype K] in
theorem even_rest (hr : R.root.Nonempty) (j : Fin r) :
    let a : ↥(R.dom j) := ⟨R.ix j,R.member j⟩
    2 ∣ Fintype.card ((k : {k : ↥(R.dom j) // k ≠ a}) → Fin (G.h k.val.val)) := by
  intro a
  obtain ⟨i,hi⟩ := hr
  let c : ↥(R.dom j) := ⟨i,R.root_sub j hi⟩
  have hc : c ≠ a := by
    intro e
    have he : i = R.ix j := congrArg Subtype.val e
    exact R.fresh j (he ▸ hi)
  simp only [Fintype.card_pi,Fintype.card_fin]
  refine dvd_trans (b := G.h i) ?_ (dvd_prod_of_mem
    (fun k : {k : ↥(R.dom j) // k ≠ a} => G.h k.val.val) (mem_univ ⟨c,hc⟩))
  exact dvd_trans (by decide : 2 ∣ 256) (G.multiple _)

omit [Fintype K] in
theorem even_total (hr : R.root.Nonempty) (j : Fin r) (X : R.Level j → ℤ)
    (h : ∀ c, 2 ∣ X c ↔ R.last j c = G.unit (R.ix j)) : 2 ∣ ∑ c, X c := by
  let a : ↥(R.dom j) := ⟨R.ix j,R.member j⟩
  let β := fun k : ↥(R.dom j) => Fin (G.h k.val)
  let B := (k : {k : ↥(R.dom j) // k ≠ a}) → β k.val
  let e := Equiv.piSplitAt a β
  have hb : (2:ℤ) ∣ Fintype.card B := by exact_mod_cast R.even_rest hr j
  rw [← Equiv.sum_comp e.symm X,Fintype.sum_prod_type]
  apply dvd_sum
  intro d _
  let f := fun z : B => X (e.symm (d,z))
  have hm (z : B) : 2 ∣ f z ↔ d = G.unit (R.ix j) := by
    rw [show f z = X (e.symm (d,z)) from rfl,h]
    have he : R.last j (e.symm (d,z)) = d := congrArg Prod.fst (e.apply_symm_apply _)
    rw [he]
  change 2 ∣ ∑ z, f z
  by_cases hd : d = G.unit (R.ix j)
  · exact dvd_sum (fun z _ => (hm z).mpr hd)
  have ht : 2 ∣ ∑ z, (f z - 1) := dvd_sum (fun z _ => by have := mt (hm z).mp hd; omega)
  rw [sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,mul_one] at ht
  omega

def adjust (d : G.Label) (X : ∀ j, R.Level j → ℤ) (j : Fin r) (c : R.Level j) :=
  X j c - if R.view j d = c then ∑ e, X j e else 0

omit [Fintype K] in
theorem adjust_read (hr : R.root.Nonempty) {d : G.Label} (hd : ∀ j, d (R.ix j) = G.unit (R.ix j))
    (D : R.Book n) {X : ∀ j, R.Level j → ℤ} {u : Word (span b)} (h : D.Matches X u)
    (hz : ∀ j c, R.last j c = G.unit (R.ix j) → X j c = 0) : R.Readable (R.adjust d X) := by
  have hx := D.readable h (fun j c hc => by simp [hz j c hc])
  refine D.readable (u := u) ?_ ?_
  · intro j c hc
    have hn : R.view j d ≠ c := by
      rintro rfl
      exact hc (hd j)
    simp [adjust,hn,h j c hc]
  · intro j c hc
    have he := R.even_total hr j (X j) (by
      intro a
      exact ⟨fun e => Classical.byContradiction fun h' => (hx.active j a h').1 e,hx.zero _ _⟩)
    rw [adjust,hz j c hc]
    split <;> omega

end Route

end Many
end A57.Witness
end
