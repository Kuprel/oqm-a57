import A57.Search.Bands
import A57.Packets

/-!
# Choosing an ordering for a true frame

Two endpoint rows bound every squared magnitude. Their total mass is
two, so there are enough columns with all squares at most 3/n to fill
the early slots. Their order is absorbed into the grid data.
-/

set_option autoImplicit false
noncomputable section
namespace A57.Search
open Finset Matrix
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
theorem arrange (p : V → Prop) [DecidablePred p] :
    ∃ e : Fin (Fintype.card V) ≃ V,
      ∀ i, i.val < Fintype.card {v // p v} → p (e i) := by
  let a := {v // p v}
  let b := {v // ¬ p v}
  have he : Fintype.card V = Fintype.card a + Fintype.card b := by
    rw [← Fintype.card_sum]
    exact Fintype.card_congr (Equiv.sumCompl p).symm
  let q := Equiv.sumCongr (Fintype.equivFin a).symm (Fintype.equivFin b).symm
  let e := (finCongr he).trans (finSumFinEquiv.symm.trans (q.trans (Equiv.sumCompl p)))
  refine ⟨e,fun i hi => ?_⟩
  let j : Fin (Fintype.card a) := ⟨i.val,hi⟩
  have hh : finCongr he i = Fin.castAdd (Fintype.card b) j := Fin.ext rfl
  simp only [e,Equiv.trans_apply,hh,finSumFinEquiv_symm_apply_castAdd]
  exact ((Fintype.equivFin a).symm j).property

omit [DecidableEq V] in
theorem arrange_small (f : V → ℝ) (hf : ∀ i, 0 ≤ f i) (hs : ∑ i, f i = 2)
    (hn : 2 ≤ Fintype.card V) :
    ∃ e : Fin (Fintype.card V) ≃ V,
      ∀ i, i.val < first V → (Fintype.card V:ℝ)*f (e i) ≤ 3 := by
  let p (i : V) := (Fintype.card V:ℝ)*f i ≤ 3
  obtain ⟨e,he⟩ := arrange p
  have hh : 3 * (Fintype.card {v // ¬p v}:ℝ) ≤ (Fintype.card V:ℝ)*2 := by
    calc
      _ = ∑ _i : {v // ¬p v}, (3:ℝ) := by simp [mul_comm]
      _ ≤ ∑ i : {v // ¬p v}, (Fintype.card V:ℝ)*f i.val :=
        sum_le_sum fun i _ => le_of_not_ge i.property
      _ ≤ ∑ i, (Fintype.card V:ℝ)*f i := by
        rw [← Fintype.sum_subtype_add_sum_subtype p]
        exact le_add_of_nonneg_left (sum_nonneg fun i _ => mul_nonneg (by positivity) (hf _))
      _ = _ := by rw [← Finset.mul_sum,hs]
  have hh' : 3 * Fintype.card {v // ¬p v} ≤ Fintype.card V*2 := by exact_mod_cast hh
  rw [Fintype.card_subtype_compl] at hh'
  refine ⟨e,fun i hi => he i ?_⟩
  unfold first at hi
  omega

structure Profile (V : Type*) [Fintype V] [DecidableEq V] where
  Q : Matrix V V ℝ
  cols : Qᵀ*Q = 1
  l : V
  r : V
  t : V → ℝ
  segment : ∀ v, 0 ≤ t v ∧ t v ≤ 1
  line : ∀ v i, (Q v i)^2 = (1-t v)*(Q l i)^2+t v*(Q r i)^2

namespace Profile
variable (P : Profile V)

theorem row_sum (u : V) : ∑ i, (P.Q u i)^2 = 1 := by
  have h := congrArg (fun A : Matrix V V ℝ => A u u) (mul_eq_one_comm.mp P.cols)
  simpa only [Matrix.mul_apply,transpose_apply,sq,Matrix.one_apply_eq] using h

theorem magnitude (u i : V) : |P.Q u i| ≤ 1 := by
  apply entry_one (v := P.Q u)
  simpa only [dotProduct,sq] using P.row_sum u

theorem bounds (u i : V) : (P.Q u i)^2 ≤ (P.Q P.l i)^2 + (P.Q P.r i)^2 := by
  rw [P.line u i]
  linarith [mul_nonneg (P.segment u).1 (sq_nonneg (P.Q P.l i)),
    mul_nonneg (sub_nonneg.mpr (P.segment u).2) (sq_nonneg (P.Q P.r i))]

theorem ordering (hn : 2 ≤ Fintype.card V) :
    ∃ e : Fin (Fintype.card V) ≃ V,
      ∀ i, i.val < first V → ∀ v, (Fintype.card V:ℝ)*(P.Q v (e i))^2 ≤ 3 := by
  obtain ⟨e,he⟩ := arrange_small
    (fun i => (P.Q P.l i)^2 + (P.Q P.r i)^2) (fun _ => by positivity)
    (by rw [sum_add_distrib,P.row_sum,P.row_sum]; norm_num) hn
  exact ⟨e,fun i hi v => (mul_le_mul_of_nonneg_left (P.bounds v _) (by positivity)).trans (he i hi)⟩

end Profile
end A57.Search
end
