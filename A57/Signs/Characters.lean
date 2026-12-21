import A57.Signs.Patterns

/-!
# Action of an automorphism on each column

An eigenvector transforms by a sign whenever its image has no
component in the other columns of the same energy. In particular this
applies to every noninteger mode, since all repeated roots are integers.
-/
set_option autoImplicit false
noncomputable section
namespace A57.Signs
open Matrix Finset SpectralMixing A57.Order
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj] {D : Modes (G.adjMatrix ℝ)}

def Acts (D : Modes (G.adjMatrix ℝ)) (e : symmetries G) (i : V) (s : ℝ) :=
  s^2 = 1 ∧ ∀ u, D.Q (e.val u) i = s * D.Q u i

theorem translated (D : Modes (G.adjMatrix ℝ)) (e : symmetries G) (i u : V) :
    ∑ v, G.adjMatrix ℝ v u * D.Q (e.val v) i = D.energy i * D.Q (e.val u) i := by
  rw [← eigen]
  refine Fintype.sum_equiv e.val _ _ fun v => ?_
  have h : G.Adj (e.val v) (e.val u) ↔ G.Adj v u := e.property v u
  simp only [SimpleGraph.adjMatrix_apply,h]

theorem different (e : symmetries G) {i j : V} (hne : D.energy i ≠ D.energy j) :
    (D.Qᵀ *ᵥ (fun u => D.Q (e.val u) i)) j = 0 := by
  let x := fun u => D.Q (e.val u) i
  change D.Q.col j ⬝ᵥ x = 0
  rw [dotProduct_comm]
  have h := multiply D x j
  have he (u : V) : ∑ v, G.adjMatrix ℝ v u * x v = D.energy i * x u := translated D e i u
  simp only [he,mul_assoc,← Finset.mul_sum] at h
  change D.energy i * (x ⬝ᵥ D.Q.col j) = D.energy j * (x ⬝ᵥ D.Q.col j) at h
  exact (mul_eq_zero.mp (by rw [sub_mul,h,sub_self] :
    (D.energy i-D.energy j)*(x ⬝ᵥ D.Q.col j) = 0)).resolve_left (sub_ne_zero.mpr hne)

theorem character (e : symmetries G) {i : V}
    (h : ∀ j, i ≠ j → D.energy i = D.energy j → ∀ u, D.Q (e.val u) i * D.Q u j = 0) :
    ∃ s, Acts D e i s := by
  let x := fun u => D.Q (e.val u) i
  let s := (D.Qᵀ *ᵥ x) i
  have hs : D.Qᵀ *ᵥ x = Pi.single i s := by
    funext j
    by_cases hj : j = i
    · simp [hj,s]
    rw [Pi.single_eq_of_ne hj]
    by_cases he : D.energy i = D.energy j
    · change D.Q.col j ⬝ᵥ x = 0
      rw [dotProduct_comm]
      exact sum_eq_zero fun u _ => h j (Ne.symm hj) he u
    · exact different e he
  have eq (u : V) : D.Q (e.val u) i = s * D.Q u i := by
    have hh := congrArg D.Q.mulVec hs
    rw [mulVec_mulVec,D.rows,one_mulVec,mulVec_single] at hh
    exact (show D.Q (e.val u) i = D.Q u i * s from congrFun hh u).trans (mul_comm _ _)
  refine ⟨s,?_,eq⟩
  have hn := (Equiv.sum_comp e.val (fun u => D.Q u i * D.Q u i)).trans (D.norm_sq i)
  calc
    s^2 = s^2 * (∑ u, D.Q u i * D.Q u i) := by rw [D.norm_sq,mul_one]
    _ = _ := by
      rw [Finset.mul_sum,← hn]
      exact sum_congr rfl fun u _ => by rw [eq]; ring

theorem character_simple (hs : D.Split) (hr : D.mixing.rank = 2)
    {i : V} (hi : ¬ whole (D.energy i)) (e : symmetries G) : ∃ s, Acts D e i s :=
  character e fun _ hne he => (hne (unique hs hr hi _ he)).elim

end A57.Signs
end
