import A57.Hankel.Pivots

/-!
# Initial segments of two Krylov sequences suffice

When a sequence of iterates stops increasing the dimension of an
invariant subspace, all its later terms are in the enlarged subspace.
Take the first such stop for the first mark, then use the other mark.
-/
set_option autoImplicit false
namespace A57.Hankel.Prefix
open Module Submodule
open scoped Classical
variable {E : Type*} [AddCommGroup E] [Module ℚ E]

def chain (U : Submodule ℚ E) (v : ℕ → E) (r : ℕ) :=
  U ⊔ span ℚ (v '' Set.Iio r)

variable {U W : Submodule ℚ E} {v : ℕ → E} {r : ℕ}

theorem base (U : Submodule ℚ E) (v : ℕ → E) (r : ℕ) : U ≤ chain U v r := le_sup_left

theorem term (U : Submodule ℚ E) (v : ℕ → E) {r j : ℕ} (hj : j < r) :
    v j ∈ chain U v r :=
  (le_sup_right : span ℚ (v '' Set.Iio r) ≤ chain U v r)
    (subset_span (Set.mem_image_of_mem _ hj))

theorem bound (hU : U ≤ W) (h : ∀ j < r, v j ∈ W) : chain U v r ≤ W := by
  refine sup_le hU (span_le.mpr ?_)
  rintro _ ⟨j,hj,rfl⟩
  exact h j hj

theorem grows (U : Submodule ℚ E) (v : ℕ → E) (r : ℕ) : chain U v r ≤ chain U v (r+1) :=
  bound (base _ _ _) fun _ hj => term _ _ (Nat.lt_succ_of_lt hj)

theorem mono (U : Submodule ℚ E) (v : ℕ → E) {r k : ℕ} (h : r ≤ k) :
    chain U v r ≤ chain U v k :=
  bound (base _ _ _) fun _ hj => term _ _ (lt_of_lt_of_le hj h)

variable {T : E →ₗ[ℚ] E}

theorem invariant (hu : ∀ x ∈ U, T x ∈ U) (hv : ∀ j, T (v j) = v (j+1))
    (hr : chain U v r = chain U v (r+1)) :
    ∀ x ∈ chain U v r, T x ∈ chain U v r := by
  change chain U v r ≤ (chain U v r).comap T
  nth_rw 2 [hr]
  refine bound (fun x hx => base _ _ _ (hu x hx)) fun j hj => ?_
  change T (v j) ∈ chain U v (r+1)
  rw [hv]
  exact term _ _ (Nat.succ_lt_succ hj)

theorem complete (hu : ∀ x ∈ U, T x ∈ U) (hv : ∀ j, T (v j) = v (j+1))
    (hr : chain U v r = chain U v (r+1)) : ∀ j, v j ∈ chain U v r := by
  intro j
  induction j with
  | zero => rw [hr]; exact term _ _ (Nat.zero_lt_succ _)
  | succ j ih => rw [← hv]; exact invariant hu hv hr _ ih

variable [FiniteDimensional ℚ E]

theorem rank_bound (hn : ∀ j < r, chain U v j ≠ chain U v (j+1)) :
    finrank ℚ U + r ≤ finrank ℚ (chain U v r) := by
  induction r with
  | zero => exact Submodule.finrank_mono (base _ _ _)
  | succ r ih =>
    have hl := ih (fun j hj => hn j (Nat.lt_succ_of_lt hj))
    have hg : finrank ℚ (chain U v r) < finrank ℚ (chain U v (r+1)) :=
      lt_of_not_ge fun he => hn r (Nat.lt_succ_self _)
        (Submodule.eq_of_le_of_finrank_le (grows _ _ _) he)
    omega

theorem first (U : Submodule ℚ E) (v : ℕ → E) :
    ∃ k, chain U v k = chain U v (k+1) ∧ finrank ℚ U + k ≤ finrank ℚ (chain U v k) := by
  have h : ∃ j, chain U v j = chain U v (j+1) := by
    by_contra! hn
    let n := finrank ℚ E
    have hl := rank_bound (r := n+1) fun j _ => hn j
    have hh := (chain U v (n+1)).finrank_le
    omega
  exact ⟨Nat.find h,Nat.find_spec h,rank_bound (fun _ hj => Nat.find_min h hj)⟩

theorem pair {w : ℕ → E} (hv : ∀ j, T (v j) = v (j+1)) (hw : ∀ j, T (w j) = w (j+1)) :
    ∃ k ≤ finrank ℚ E, ∀ W : Submodule ℚ E,
      (∀ j < k, v j ∈ W) → (∀ j < finrank ℚ E - k, w j ∈ W) →
      (∀ j, v j ∈ W) ∧ (∀ j, w j ∈ W) := by
  have hz : ∀ x ∈ (⊥ : Submodule ℚ E), T x ∈ (⊥ : Submodule ℚ E) := by simp
  obtain ⟨k,hk,rk⟩ := first ⊥ v
  let U := chain ⊥ v k
  have hu := invariant hz hv hk
  obtain ⟨l,hl,rl⟩ := first U w
  have hlk : k+l ≤ finrank ℚ E := by
    have hb := rl.trans (chain U w l).finrank_le
    have : k ≤ finrank ℚ U := (Nat.le_add_left _ _).trans rk
    omega
  refine ⟨k,by omega,fun W ha hb => ?_⟩
  have hw₁ : U ≤ W := bound bot_le ha
  have hw₂ : chain U w l ≤ W := bound hw₁ fun j hj => hb j (by omega)
  exact ⟨fun j => hw₁ (complete hz hv hk j),fun j => hw₂ (complete hu hw hl j)⟩

end A57.Hankel.Prefix
