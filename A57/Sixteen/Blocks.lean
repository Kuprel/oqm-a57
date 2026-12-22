import A57.Sixteen.Halves

/-!
# The block data of a plane

Within one class the adjacency acts on a sign part by an integer. With
equally large classes the two cross coefficients agree. A full family
of sign parts expands the adjacency inside one class.
-/
set_option autoImplicit false
noncomputable section
namespace A57.Signs.Sides
open Matrix Finset SpectralMixing A57.Order
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj] {D : Modes (G.adjMatrix ℝ)} (S : Sides D)

/-- The adjacency as an integer. -/
def link (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) : ℤ := if G.Adj u v then 1 else 0

omit [Fintype V] [DecidableEq V] in
theorem link_cases (u v : V) : link G u v = 0 ∨ link G u v = 1 := by
  unfold link
  split <;> simp

omit [Fintype V] [DecidableEq V] in
theorem link_self (u : V) : link G u u = 0 := by
  unfold link
  rw [if_neg G.irrefl]

omit [Fintype V] [DecidableEq V] in
theorem link_comm (u v : V) : link G u v = link G v u := by
  unfold link
  by_cases e : G.Adj u v
  · rw [if_pos e,if_pos e.symm]
  · rw [if_neg e,if_neg fun g : G.Adj v u => e g.symm]

omit [Fintype V] [DecidableEq V] in
theorem adj_symm (u v : V) : G.adjMatrix ℝ v u = G.adjMatrix ℝ u v := by
  by_cases e : G.Adj v u
  · simp [SimpleGraph.adjMatrix_apply,e,e.symm]
  · simp [SimpleGraph.adjMatrix_apply,e,show ¬ G.Adj u v from fun h => e h.symm]

omit [DecidableEq V] in
theorem transfer (x y : V → ℝ) :
    ∑ u, (∑ v, G.adjMatrix ℝ v u * x v) * y u =
      ∑ v, (∑ u, G.adjMatrix ℝ u v * y u) * x v := by
  simp only [Finset.sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun v _ => sum_congr rfl fun u _ => ?_
  rw [adj_symm u v]
  ring

theorem block_inside {i : V} (hi : ¬ whole (D.energy i)) {u : V} {b : Bool} (h : S.side u = b) :
    ∑ v, G.adjMatrix ℝ v u * S.part i b v = S.block i b b * S.part i b u := by
  rw [S.plane hi]
  cases b <;> simp [part,h]

theorem mixed {i : V} (hi : ¬ whole (D.energy i)) :
    (S.block i false true : ℝ) * (S.level false).card =
      S.block i true false * (S.level true).card := by
  have l : ∑ u, (∑ v, G.adjMatrix ℝ v u * S.part i true v) * S.part i false u =
      S.block i false true * (S.level false).card := by
    have e : ∀ u, (∑ v, G.adjMatrix ℝ v u * S.part i true v) * S.part i false u =
        S.block i false true * (S.part i false u * S.part i false u) := by
      intro u
      rw [S.plane hi]
      linear_combination (S.block i true true : ℝ) * S.part_cross i u
    rw [sum_congr rfl fun u _ => e u,← Finset.mul_sum]
    congr 1
    exact S.part_self i false
  have r : ∑ v, (∑ u, G.adjMatrix ℝ u v * S.part i false u) * S.part i true v =
      S.block i true false * (S.level true).card := by
    have e : ∀ v, (∑ u, G.adjMatrix ℝ u v * S.part i false u) * S.part i true v =
        S.block i true false * (S.part i true v * S.part i true v) := by
      intro v
      rw [S.plane hi]
      linear_combination (S.block i false false : ℝ) * S.part_cross i v
    rw [sum_congr rfl fun v _ => e v,← Finset.mul_sum]
    congr 1
    exact S.part_self i true
  exact l.symm.trans ((transfer (S.part i true) (S.part i false)).trans r)

theorem coeff_abs (i u : V) (b : Bool) :
    |S.coeff i u b| ≤ (((S.level b).erase u).card : ℤ) := by
  unfold coeff
  calc |∑ v, if G.Adj v u ∧ S.side v = b then S.sign i u * S.sign i v else 0|
      ≤ ∑ v, |if G.Adj v u ∧ S.side v = b then S.sign i u * S.sign i v else 0| :=
        abs_sum_le_sum_abs _ _
    _ ≤ ∑ v, (if v ∈ (S.level b).erase u then (1 : ℤ) else 0) := by
        refine sum_le_sum fun v _ => ?_
        by_cases h : G.Adj v u ∧ S.side v = b
        · have hv : v ∈ (S.level b).erase u :=
            mem_erase.mpr ⟨G.ne_of_adj h.1,(S.mem v b).mpr h.2⟩
          rw [if_pos h,if_pos hv]
          rcases S.one i u with a|a <;> rcases S.one i v with c|c <;> simp [a,c]
        · rw [if_neg h,abs_zero]
          split <;> simp
    _ = (((S.level b).erase u).card : ℤ) := by
        rw [sum_boole,filter_mem_eq_inter,univ_inter]

theorem same_plane (i j : V)
    (h0 : S.block j false false = S.block i false false)
    (h1 : S.block j true true = S.block i true true)
    (h2 : S.block j false true * S.block j true false =
      S.block i false true * S.block i true false) :
    D.energy j = D.energy i ∨ D.energy j = S.partner i := by
  have q := S.quadratic j
  have f := S.factor i (D.energy j)
  rw [h0,h1] at q
  have h2' : (S.block j false true : ℝ) * S.block j true false =
      S.block i false true * S.block i true false := by exact_mod_cast h2
  have hz : (D.energy j - D.energy i) * (D.energy j - S.partner i) = 0 := by
    rw [← f]
    linarith
  rcases mul_eq_zero.mp hz with h|h
  · exact Or.inl (sub_eq_zero.mp h)
  · exact Or.inr (sub_eq_zero.mp h)

variable (hw : ∀ i, ¬ whole (D.energy i))
include hw

theorem equal_cross (i : V) : S.block i false true = S.block i true false := by
  obtain ⟨_,ht,_⟩ := S.halves hw
  have h := S.mixed (hw i)
  rw [ht] at h
  have hp : ((S.level false).card : ℝ) ≠ 0 := by
    have hm : S.rep false ∈ S.level false := (S.mem _ _).mpr (S.chosen false)
    exact_mod_cast card_ne_zero.mpr ⟨_,hm⟩
  exact_mod_cast mul_right_cancel₀ hp h

theorem rows_real {b : Bool} {u w : V} (hu : S.side u = b) :
    ∑ i ∈ S.below, S.part i b u * S.part i b w =
      if w = u then ((S.level b).card : ℝ) else 0 := by
  by_cases h : w = u
  · rw [if_pos h,h]
    have e := S.gramRow_self S.below hu
    rw [S.below_card hw b] at e
    exact e
  · rw [if_neg h]
    exact S.family_complete (S.below_orthogonal hw b) (S.below_card hw b) hu h

theorem spectral_real {b : Bool} {u w : V} (hu : S.side u = b) (hv : S.side w = b) :
    ∑ i ∈ S.below, S.block i b b * (S.part i b u * S.part i b w) =
      (S.level b).card * G.adjMatrix ℝ w u := by
  have h : ∀ i ∈ S.below, (S.block i b b : ℝ) * (S.part i b u * S.part i b w) =
      ∑ v, G.adjMatrix ℝ v u * (S.part i b v * S.part i b w) := by
    intro i _
    rw [← mul_assoc,← S.block_inside (hw i) hu,Finset.sum_mul]
    exact sum_congr rfl fun v _ => by ring
  have r : ∀ v, ∑ i ∈ S.below, S.part i b v * S.part i b w =
      if v = w then ((S.level b).card : ℝ) else 0 := by
    intro v
    rw [← S.rows_real hw (u := w) (w := v) hv]
    exact sum_congr rfl fun i _ => mul_comm _ _
  rw [sum_congr rfl h,sum_comm]
  simp only [← Finset.mul_sum,r,mul_ite,mul_zero,sum_ite_eq',mem_univ,if_true]
  ring

theorem rows_int {b : Bool} {u w : V} (hu : S.side u = b) (hv : S.side w = b) :
    ∑ i ∈ S.below, S.sign i u * S.sign i w =
      if w = u then ((S.level b).card : ℤ) else 0 := by
  have h := S.rows_real hw (w := w) hu
  simp only [S.part_on _ hu,S.part_on _ hv] at h
  by_cases e : w = u
  · rw [if_pos e] at h ⊢
    exact_mod_cast h
  · rw [if_neg e] at h ⊢
    exact_mod_cast h

theorem spectral_int {b : Bool} {u w : V} (hu : S.side u = b) (hv : S.side w = b) :
    ∑ i ∈ S.below, S.block i b b * (S.sign i u * S.sign i w) =
      (S.level b).card * link G u w := by
  have h := S.spectral_real hw hu hv
  simp only [S.part_on _ hu,S.part_on _ hv,SimpleGraph.adjMatrix_apply] at h
  unfold link
  by_cases e : G.Adj u w
  · rw [if_pos e.symm] at h
    rw [if_pos e]
    exact_mod_cast h
  · rw [if_neg fun g : G.Adj w u => e g.symm] at h
    rw [if_neg e]
    exact_mod_cast h

end A57.Signs.Sides
end
