import A57.Search.Residual

/-!
# A row outside a prescribed set

The allowance in the error estimates is uniform in the prefix length.
While at most one sixty-fourth of the columns are present, the energy
of any three previously selected blocks is sufficiently small.
-/

set_option autoImplicit false
noncomputable section
namespace A57.Search
open Finset Matrix
open scoped Classical

variable {J V : Type*} [Fintype J] [Fintype V] [DecidableEq J] [DecidableEq V]
  {w : V → J → ℝ} {a ε : ℝ} {F : Finset (J → ℝ)} {U : Finset V} {r : ℕ}

structure Test (w : V → J → ℝ) (a ε : ℝ) : Prop where
  size : Fintype.card J ≤ Fintype.card V
  large : 1 ≤ Fintype.card V
  unit : ∀ u i, |w u i| ≤ 1
  positive : 0 < a
  max : a ≤ 1
  tolerance : 0 ≤ ε
  small : 1000*(Fintype.card V:ℝ)^3 * ε ≤ a
  gram : Gram w ε

def Budget (w : V → J → ℝ) (U : Finset V) (r : ℕ) : Prop :=
  r ≤ Fintype.card J ∧
  ∀ k : ℕ, k < r →
    (k:ℝ) + (∑ u ∈ U, w u ⬝ᵥ w u) + 1/100 ≤ (Fintype.card J : ℝ)

def Early (w : V → J → ℝ) : Prop :=
  64 * Fintype.card J ≤ Fintype.card V ∧
    ∀ u i, (Fintype.card V:ℝ) * (w u i)^2 ≤ 4

omit [DecidableEq V] in
theorem Test.errors (h : Test w a ε) (hf : F.card ≤ Fintype.card J) :
    ((Fintype.card J:ℝ) + (F.card:ℝ)*(Fintype.card J:ℝ)^2)*ε ≤ 2/1000 := by
  have hj : (Fintype.card J:ℝ) ≤ (Fintype.card V:ℝ) := by exact_mod_cast h.size
  have hk : (F.card:ℝ) ≤ (Fintype.card V:ℝ) := by exact_mod_cast hf.trans h.size
  have hn : (1:ℝ) ≤ (Fintype.card V:ℝ) := by exact_mod_cast h.large
  have hh : (Fintype.card V:ℝ) ≤ (Fintype.card V:ℝ)^3 := by
    simpa only [pow_one] using pow_le_pow_right₀ hn (by decide : 1 ≤ 3)
  have hl : (F.card:ℝ)*(Fintype.card J:ℝ)^2 ≤ (Fintype.card V:ℝ)^3 := by
    rw [show (Fintype.card V:ℝ)^3 = (Fintype.card V:ℝ)*(Fintype.card V:ℝ)^2 by ring]
    gcongr
  have he := mul_le_mul_of_nonneg_right (add_le_add (hj.trans hh) hl) h.tolerance
  linarith [h.small,h.max]

omit [DecidableEq V] in
theorem Test.lower (h : Test w a ε) (hf : F.card ≤ Fintype.card J) (hon : ON F) :
    (Fintype.card J:ℝ) - (F.card:ℝ) - 2/1000 ≤ ∑ u, rem F (w u) ⬝ᵥ rem F (w u) := by
  have ht : (∑ e ∈ F, ∑ u, (e ⬝ᵥ w u)^2) ≤
      (F.card:ℝ)*(1 + (Fintype.card J:ℝ)^2*ε) := by
    rw [← nsmul_eq_mul,← sum_const]
    exact sum_le_sum fun e he => unit_mass h.gram (by simpa using hon e he e he)
  simp only [rem_norm hon,sum_sub_distrib]
  rw [sum_comm (s := univ) (t := F)]
  linarith [column_mass h.gram,h.errors hf]

theorem Test.find (h : Test w a ε) (hon : ON F) (hu : Budget w U r)
    (hk : F.card < r) : ∃ u ∉ U, 1 ≤ 200 * (Fintype.card V:ℝ) *
        (rem F (w u) ⬝ᵥ rem F (w u)) := by
  have hn : (0:ℝ) < (Fintype.card V:ℝ) := by exact_mod_cast h.large
  have hp : (0:ℝ) < 200 * (Fintype.card V:ℝ) := by positivity
  by_contra! hm
  have he := sum_sdiff (f := fun u => rem F (w u) ⬝ᵥ rem F (w u)) (subset_univ U)
  have a1 : ∑ u ∈ U, rem F (w u) ⬝ᵥ rem F (w u) ≤ ∑ u ∈ U, w u ⬝ᵥ w u :=
    sum_le_sum fun _ _ => rem_le hon _
  have a2 : ∑ u ∈ univ \ U, rem F (w u) ⬝ᵥ rem F (w u) ≤ 1/200 := by
    have h1 := sum_le_card_nsmul (univ \ U)
      (fun u => 200 * (Fintype.card V:ℝ) * (rem F (w u) ⬝ᵥ rem F (w u))) 1
      (fun u hu => (hm u (mem_sdiff.mp hu).2).le)
    rw [← Finset.mul_sum,nsmul_eq_mul,mul_one] at h1
    have h2 : ((univ \ U).card:ℝ) ≤ (Fintype.card V:ℝ) := by
      exact_mod_cast card_le_univ (univ \ U)
    apply le_of_mul_le_mul_left _ hp
    linarith
  linarith [h.lower (hk.le.trans hu.1) hon,hu.2 _ hk]

def bulk (j : ℕ) := (4*j+4)/5

omit [Fintype V] [DecidableEq V] [DecidableEq J] in
theorem empty_budget (w : V → J → ℝ) : Budget w ∅ (Fintype.card J) := by
  refine ⟨le_rfl,fun k hk => ?_⟩
  rw [sum_empty]
  have h : (k:ℝ)+1 ≤ (Fintype.card J:ℝ) := by exact_mod_cast hk
  linarith

omit [DecidableEq V] [DecidableEq J] in
theorem Early.budget (h : Early w) (hu : U.card ≤ 3*bulk (Fintype.card J)) :
    Budget w U (bulk (Fintype.card J)) := by
  have hh : bulk (Fintype.card J) ≤ Fintype.card J := by unfold bulk; omega
  refine ⟨hh,fun k hk => ?_⟩
  have hj : 0 < Fintype.card J := lt_of_le_of_lt (Nat.zero_le _) (hk.trans_le hh)
  have hv := h.1
  have hn : (0:ℝ) < (Fintype.card V:ℝ) := by exact_mod_cast (show 0 < Fintype.card V by omega)
  have hl : (Fintype.card V:ℝ) * (∑ u ∈ U, w u ⬝ᵥ w u) ≤
      (U.card:ℝ) * (Fintype.card J:ℝ)*4 := by
    rw [mul_assoc,Finset.mul_sum,← nsmul_eq_mul,← sum_const]
    refine sum_le_sum fun u _ => ?_
    rw [dotProduct,Finset.mul_sum]
    simpa only [nsmul_eq_mul,sq,card_univ] using
      sum_le_card_nsmul univ (fun i => (Fintype.card V:ℝ)*(w u i)^2) 4 (fun i _ => h.2 u i)
  have hi : 64*(U.card:ℝ) ≤ 3*(Fintype.card V:ℝ) := by
    exact_mod_cast (show 64*U.card ≤ 3*Fintype.card V by omega)
  have hem : (∑ u ∈ U, w u ⬝ᵥ w u) ≤ 3*(Fintype.card J:ℝ)/16 := by
    apply le_of_mul_le_mul_left _ hn
    linarith [mul_le_mul_of_nonneg_right hi (Nat.cast_nonneg (α := ℝ) (Fintype.card J))]
  have h2 : 5*(k:ℝ) + 1 ≤ 4 * (Fintype.card J:ℝ) := by
    exact_mod_cast (show 5*k + 1 ≤ 4*Fintype.card J by unfold bulk at hk; omega)
  linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card J)]

end A57.Search
end
