import A57.Search.Selection

/-!
# Robust pivots

In a sufficiently small near-zero combination, the last chosen row
cannot have a nonzero coefficient of magnitude at least a. Eliminating
that row and repeating proves rigidity for the entire block.
-/

set_option autoImplicit false
noncomputable section
namespace A57.Search
open Finset Matrix
open scoped Classical
variable {J V : Type*} [Fintype J] [Fintype V] [DecidableEq J] [DecidableEq V]
  {w : V → J → ℝ} {a ε : ℝ} {F : Finset (J → ℝ)} {U B : Finset V} {r : ℕ}

def Strong (w : V → J → ℝ) (a ε : ℝ) (B : Finset V) : Prop :=
  ∀ c : V → ℝ, (∀ v ∈ B, c v = 0 ∨ a ≤ |c v|) →
    (∀ i, |∑ v ∈ B, c v * w v i| ≤ 4*ε) → ∀ v ∈ B, c v = 0

omit [DecidableEq V] in
theorem Test.rem_bound (h : Test w a ε) (hon : ON F) (u : V) (i : J) :
    |rem F (w u) i| ≤ (Fintype.card V:ℝ) := by
  have hn : (1:ℝ) ≤ (Fintype.card V:ℝ) := by exact_mod_cast h.large
  have hu : w u ⬝ᵥ w u ≤ (Fintype.card J:ℝ) := by
    simpa only [dotProduct,nsmul_eq_mul,card_univ,mul_one] using
      sum_le_card_nsmul univ (fun j => w u j*w u j) 1
        (fun j _ => by rw [← sq,← sq_abs]; nlinarith [h.unit u j,abs_nonneg (w u j)])
  have hs := ((entry_sq _ i).trans (rem_le hon _)).trans (hu.trans (show
      (Fintype.card J:ℝ) ≤ (Fintype.card V:ℝ) by exact_mod_cast h.size))
  nlinarith [sq_abs (rem F (w u) i)]

omit [DecidableEq V] in
theorem Test.small_dot (h : Test w a ε) (hon : ON F) (u : V)
    {x : J → ℝ} (hx : ∀ i, |x i| ≤ 4*ε) :
    |x ⬝ᵥ rem F (w u)| ≤ (Fintype.card V:ℝ)*(4*ε*(Fintype.card V:ℝ)) := by
  apply (abs_sum_le_sum_abs _ _).trans
  apply le_trans (sum_le_card_nsmul _ _ (4*ε*(Fintype.card V:ℝ)) ?_)
  · rw [card_univ,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast h.size)
      (mul_nonneg (mul_nonneg (by norm_num) h.tolerance) (by positivity))
  · intro i _
    rw [abs_mul]
    exact mul_le_mul (hx i) (h.rem_bound hon u i) (abs_nonneg _)
      (mul_nonneg (by norm_num) h.tolerance)

theorem Test.step (h : Test w a ε) (hon : ON F)
    (hc : ∀ v ∈ B, caught F (w v)) (hb : Strong w a ε B) (u : V) (hn : u ∉ B)
    (hp : 1 ≤ 200 * (Fintype.card V:ℝ) * (rem F (w u) ⬝ᵥ rem F (w u))) :
    Strong w a ε (insert u B) := by
  intro c hgap hsmall
  let x : J → ℝ := ∑ v ∈ insert u B, c v • w v
  let b := rem F (w u)
  have hx : ∀ i, |x i| ≤ 4*ε := by
    intro i
    simpa only [x,Finset.sum_apply,Pi.smul_apply,smul_eq_mul] using hsmall i
  have hdot : x ⬝ᵥ b = c u * (b ⬝ᵥ b) := by
    rw [show x = ∑ v ∈ insert u B, c v • w v from rfl,sum_dotProduct,
      sum_insert hn,smul_dotProduct,smul_eq_mul]
    have he : ∑ v ∈ B, (c v • w v) ⬝ᵥ b = 0 := by
      apply sum_eq_zero
      intro v hv
      rw [smul_dotProduct,hc v hv b (fun _ he => rem_dot hon he _),smul_zero]
    rw [he,add_zero,show b ⬝ᵥ b = w u ⬝ᵥ b from rem_id hon _]
  have h0 : 0 ≤ b ⬝ᵥ b := sum_nonneg fun i _ => mul_self_nonneg _
  have hz : c u = 0 := by
    rcases hgap u (mem_insert_self _ _) with e|he
    · exact e
    have hm := h.small_dot hon u hx
    change |x ⬝ᵥ b| ≤ _ at hm
    rw [hdot,abs_mul,abs_of_nonneg h0] at hm
    have hm' := mul_le_mul_of_nonneg_left hm (by positivity : (0:ℝ) ≤
      200*(Fintype.card V:ℝ))
    have ha := mul_le_mul he hp zero_le_one (abs_nonneg _)
    have ep := h.positive
    change 1 ≤ 200 * (Fintype.card V:ℝ) * (b ⬝ᵥ b) at hp
    change a * 1 ≤ |c u| * (200 * (Fintype.card V:ℝ) * (b ⬝ᵥ b)) at ha
    exfalso
    linarith [h.small]
  intro v hv
  rcases mem_insert.mp hv with rfl|hv
  · exact hz
  refine hb c (fun i hi => hgap i (mem_insert_of_mem hi)) ?_ v hv
  exact fun i => by simpa only [sum_insert hn,hz,zero_mul,zero_add] using hsmall i

theorem Test.pick (h : Test w a ε) (hu : Budget w U r) :
    ∃ B : Finset V, B.card = r ∧ Disjoint B U ∧ Strong w a ε B := by
  have aux (k : ℕ) (hk : k ≤ r) :
      ∃ (B : Finset V) (F : Finset (J → ℝ)),
        B.card = k ∧ F.card = k ∧ Disjoint B U ∧ ON F ∧
        (∀ v ∈ B, caught F (w v)) ∧ Strong w a ε B := by
    induction k with
    | zero =>
      exact ⟨∅,∅,rfl,rfl,disjoint_empty_left _,by simp [ON],by simp,by simp [Strong]⟩
    | succ k ih =>
      obtain ⟨B,F,hB,hF,hD,hon,hc,hb⟩ := ih ((Nat.le_succ _).trans hk)
      obtain ⟨u,hu,hp⟩ := h.find hon hu (by omega)
      have h0 : 0 < rem F (w u) ⬝ᵥ rem F (w u) := by
        by_contra! he
        linarith [mul_nonpos_of_nonneg_of_nonpos
          (by positivity : (0:ℝ) ≤ 200 * (Fintype.card V:ℝ)) he]
      have hn : u ∉ B := by
        intro hm
        apply h0.ne'
        rw [rem_id hon]
        exact hc u hm _ (fun _ he => rem_dot hon he _)
      obtain ⟨G,hG,hsize,hle,hnew⟩ := enlarged hon _ h0
      refine ⟨insert u B,G,by rw [card_insert_of_notMem hn,hB],hsize.trans (by rw [hF]),
        disjoint_insert_left.mpr ⟨hu,hD⟩,hG,?_,h.step hon hc hb u hn hp⟩
      intro v hv
      rcases mem_insert.mp hv with rfl|hv
      · exact hnew
      exact fun x hx => hc v hv x (fun e he => hx e (hle he))
  obtain ⟨B,_,he,_,hd,_,_,hs⟩ := aux r le_rfl
  exact ⟨B,he,hd,hs⟩

end A57.Search
end
