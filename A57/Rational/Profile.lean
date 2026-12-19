import A57.Rational.Sums

/-!
# Rational tests for the affine line and the positive column

The first test is a two-by-two minor test on powers of the key. The
second uses one nonzero entry among powers of the proposed sum at
each pair of vertices. Under the local span condition it is equivalent
to the sign condition on a column of the frame.
-/
set_option autoImplicit false
namespace A57.Compute
open A57.Search SpectralMixing SpectralMixing.Layers SpectralMixing.Layers.Exact
open A57.Order Matrix Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

def delta (Z : Matrix V V ℚ) (a : V) (i : Index V) (u : V) :=
  (Z^i.val) u u - (Z^i.val) a a

def Line (Z : Matrix V V ℚ) (a b : V) : Prop :=
  (∃ i, delta Z a i b ≠ 0) ∧
  ∀ i j u, delta Z a i u * delta Z a j b = delta Z a j u * delta Z a i b

instance (Z : Matrix V V ℚ) (a b : V) : Decidable (Line Z a b) := by
  unfold Line
  infer_instance

def Covers (X : Matrix V V ℚ) : Prop :=
  ∀ u v, ∃ i : Index V, (X^i.val) u v ≠ 0

instance (X : Matrix V V ℚ) : Decidable (Covers X) := by
  unfold Covers
  infer_instance

noncomputable section
variable {Z X : Matrix V V ℚ} {Q : Matrix V V ℝ} {x : V → ℝ}

theorem delta_cast (Z : Matrix V V ℚ) (a : V) (i : Index V) (u : V) :
    (delta Z a i u : ℝ) =
      powers (liftMatrix Z) i u u - powers (liftMatrix Z) i a a := by
  rw [powers,← lift_pow]
  exact Rat.cast_sub _ _

theorem line_iff (Z : Matrix V V ℚ) (a b : V) :
    Line Z a b ↔ Loops (generated (liftMatrix Z)) a b := by
  have hm (i : Index V) : powers (liftMatrix Z) i ∈ generated (liftMatrix Z) :=
    Submodule.subset_span (Set.mem_range_self i)
  constructor
  · rintro ⟨⟨j,hj⟩,hd⟩
    have hn : (delta Z a j b : ℝ) ≠ 0 := by exact_mod_cast hj
    refine ⟨⟨_,hm j,?_⟩,?_⟩
    · rw [delta_cast] at hn
      exact (sub_ne_zero.mp hn).symm
    · intro u
      let t := (delta Z a j u : ℝ) / (delta Z a j b : ℝ)
      refine ⟨t,fun A ha => ?_⟩
      obtain ⟨c,rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp ha
      rw [Matrix.sum_apply,Matrix.sum_apply,Matrix.sum_apply,Finset.mul_sum,Finset.mul_sum,
        ← Finset.sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      have hi : (delta Z a i u : ℝ) * (delta Z a j b : ℝ) =
          (delta Z a j u : ℝ) * (delta Z a i b : ℝ) := by exact_mod_cast hd i j u
      have h1 : powers (liftMatrix Z) i u u - powers (liftMatrix Z) i a a =
          t * (powers (liftMatrix Z) i b b - powers (liftMatrix Z) i a a) := by
        rw [← delta_cast,← delta_cast]
        unfold t
        rw [div_mul_eq_mul_div,eq_div_iff hn]
        exact hi
      simp only [Matrix.smul_apply,smul_eq_mul]
      linear_combination c i * h1
  · rintro ⟨⟨B,hb,hn⟩,hl⟩
    refine ⟨?_,?_⟩
    · by_contra! hz
      obtain ⟨c,rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hb
      apply hn
      rw [Matrix.sum_apply,Matrix.sum_apply]
      refine sum_congr rfl fun i _ => ?_
      have he := delta_cast Z a i b
      rw [hz,Rat.cast_zero,eq_comm,sub_eq_zero] at he
      simp [Matrix.smul_apply,he]
    · intro i j u
      obtain ⟨t,ht⟩ := hl u
      apply (Rat.cast_inj (α := ℝ)).mp
      simp only [Rat.cast_mul,delta_cast,ht _ (hm i),ht _ (hm j)]
      ring

theorem power_nn (hq : Qᵀ*Q = 1) (hx : liftMatrix X = form Q x)
    (hb : (geometry hq).Built x) (j : ℕ) (u v : V) : 0 ≤ (liftMatrix X ^ j) u v := by
  have hp (u v : V) : 0 ≤ liftMatrix X u v := by
    rw [hx]
    rcases ((clique_iff hq x).mp hb).2 u v with h|h <;> simp [h]
  induction j generalizing v with
  | zero => simp [Matrix.one_apply]; split <;> simp
  | succ j ih =>
    rw [pow_succ,Matrix.mul_apply]
    exact sum_nonneg fun w _ => mul_nonneg (ih w) (hp w v)

theorem covers_iff [Nonempty V] (hq : Qᵀ*Q = 1) (hx : liftMatrix X = form Q x)
    (hb : (geometry hq).Built x) (hl : Local (space Q) (liftMatrix X)) :
    Covers X ↔ ∃ i, ∀ u v, 0 < Q u i * Q v i := by
  let D : Modes (liftMatrix X) := ⟨x,Q,hq,mul_eq_one_comm.mp hq,hx⟩
  constructor
  · intro h
    obtain ⟨z,hz⟩ := generated_le D (show combine (liftMatrix X) 1 ∈ generated (liftMatrix X)
      from (mem_generated _).mpr ⟨_,rfl⟩)
    refine D.positive_column z (fun u v => ?_)
    rw [hz,combine_fin,Matrix.sum_apply]
    simp only [Matrix.smul_apply,Pi.one_apply,one_smul,powers]
    obtain ⟨i,hi⟩ := h u v
    refine sum_pos' (fun i _ => power_nn hq hx hb i.val u v) ⟨i,mem_univ _,?_⟩
    apply lt_of_le_of_ne (power_nn hq hx hb i.val u v)
    rw [← lift_pow]
    exact Ne.symm (Rat.cast_ne_zero.mpr hi)
  · rintro ⟨i,hi⟩ u v
    obtain ⟨c,hc⟩ := hl v (form Q (Pi.single i 1)) ⟨_,rfl⟩
    by_contra! hn
    apply (hi u v).ne'
    rw [← atom,← hc,combine_fin,Matrix.sum_apply]
    refine sum_eq_zero fun j _ => ?_
    rw [Matrix.smul_apply,powers,← lift_pow]
    simp [liftMatrix,hn j]

end
end A57.Compute
