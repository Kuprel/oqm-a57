import A57.Search.Blocks

/-!
# Selecting separated rows of a nearly isometric matrix

The proof uses Gram-Schmidt on the rows. At each step the total
remaining squared length is bounded below, even when the rows selected
for earlier blocks are unavailable. No singular value computation enters
the listing.
-/

set_option autoImplicit false
noncomputable section
namespace A57.Search
open Finset Matrix
open scoped Classical
variable {J V : Type*} [Fintype J] [Fintype V]

def ON (F : Finset (J → ℝ)) : Prop :=
  ∀ u ∈ F, ∀ v ∈ F, u ⬝ᵥ v = if u = v then 1 else 0

def rem (F : Finset (J → ℝ)) (v : J → ℝ) :=
  v - ∑ e ∈ F, (e ⬝ᵥ v) • e

def caught (F : Finset (J → ℝ)) (w : J → ℝ) : Prop :=
  ∀ v : J → ℝ, (∀ e ∈ F, e ⬝ᵥ v = 0) → w ⬝ᵥ v = 0

theorem rem_dot {F : Finset (J → ℝ)} {e : J → ℝ} (h : ON F) (he : e ∈ F)
    (v : J → ℝ) : e ⬝ᵥ rem F v = 0 := by
  simp only [rem,dotProduct_sub,dotProduct_sum,dotProduct_smul,smul_eq_mul]
  rw [sum_eq_single_of_mem e he]
  · rw [h e he e he,if_pos rfl,mul_one,sub_self]
  · intro a ha hn
    rw [h e he a ha,if_neg (Ne.symm hn),mul_zero]

theorem rem_annihilate (F : Finset (J → ℝ)) (v w : J → ℝ) (h : ∀ e ∈ F, e ⬝ᵥ w = 0) :
    rem F v ⬝ᵥ w = v ⬝ᵥ w := by
  rw [rem,sub_dotProduct,sum_dotProduct,sum_eq_zero,sub_zero]
  exact fun e he => by rw [smul_dotProduct,h e he,smul_zero]

theorem rem_id {F : Finset (J → ℝ)} (h : ON F) (v : J → ℝ) :
    rem F v ⬝ᵥ rem F v = v ⬝ᵥ rem F v :=
  rem_annihilate F v _ (fun _ he => rem_dot h he v)

theorem rem_norm {F : Finset (J → ℝ)} (h : ON F) (v : J → ℝ) :
    rem F v ⬝ᵥ rem F v = v ⬝ᵥ v - ∑ e ∈ F, (e ⬝ᵥ v)^2 := by
  rw [rem_id h,dotProduct_comm,rem,sub_dotProduct,sum_dotProduct]
  simp only [smul_dotProduct,smul_eq_mul,sq]

theorem rem_le {F : Finset (J → ℝ)} (h : ON F) (v : J → ℝ) :
    rem F v ⬝ᵥ rem F v ≤ v ⬝ᵥ v := by
  rw [rem_norm h]
  exact sub_le_self _ (sum_nonneg fun _ _ => sq_nonneg _)

theorem enlarged {F : Finset (J → ℝ)} (h : ON F) (v : J → ℝ)
    (hp : 0 < rem F v ⬝ᵥ rem F v) :
    ∃ G, ON G ∧ G.card = F.card + 1 ∧ F ⊆ G ∧ caught G v := by
  let b := rem F v
  let a := (Real.sqrt (b ⬝ᵥ b))⁻¹
  let e := a • b
  have ha : a ≠ 0 := (inv_ne_zero (Real.sqrt_pos.mpr hp).ne')
  have he : e ⬝ᵥ e = 1 := by
    rw [show e = a • b from rfl,smul_dotProduct,dotProduct_smul,smul_eq_mul,
      smul_eq_mul,← mul_assoc,← sq]
    unfold a
    rw [inv_pow,Real.sq_sqrt hp.le]
    exact inv_mul_cancel₀ hp.ne'
  have hz (w : J → ℝ) (hw : w ∈ F) : w ⬝ᵥ e = 0 := by
    rw [show e = a • rem F v from rfl,dotProduct_smul,rem_dot h hw,smul_zero]
  have hn : e ∉ F := fun hm => one_ne_zero (he.symm.trans (hz _ hm))
  have ne (z : J → ℝ) (hz : z ∈ F) : z ≠ e := fun eq => hn (eq ▸ hz)
  refine ⟨insert e F,?_,card_insert_of_notMem hn,subset_insert _ _,?_⟩
  · intro u hu w hw
    rcases mem_insert.mp hu with rfl|hu <;> rcases mem_insert.mp hw with rfl|hw
    · simpa using he
    · rw [dotProduct_comm,hz w hw,if_neg (Ne.symm (ne w hw))]
    · rw [hz u hu,if_neg (ne u hu)]
    · exact h u hu w hw
  · intro w hw
    have hw' := hw e (mem_insert_self _ _)
    rw [show e = a • b from rfl,smul_dotProduct,smul_eq_mul] at hw'
    exact (rem_annihilate F v w (fun u hu => hw _ (mem_insert_of_mem hu))).symm.trans
      ((mul_eq_zero.mp hw').resolve_left ha)

theorem entry_sq (v : J → ℝ) (j : J) : (v j)^2 ≤ v ⬝ᵥ v := by
  rw [sq]
  exact single_le_sum (f := fun i => v i*v i)
    (fun _ _ => mul_self_nonneg _) (mem_univ j)

theorem entry_one {v : J → ℝ} (h : v ⬝ᵥ v = 1) (j : J) : |v j| ≤ 1 := by
  have t := (entry_sq v j).trans_eq h
  nlinarith [sq_abs (v j)]

variable [DecidableEq J] (w : V → J → ℝ) (ε : ℝ)

def Gram : Prop :=
  ∀ i j, |(∑ u, w u i*w u j) - if i = j then 1 else 0| ≤ ε

variable {w ε}

theorem column_mass (h : Gram w ε) :
    (Fintype.card J:ℝ)*(1-ε) ≤ ∑ u, w u ⬝ᵥ w u := by
  simp only [dotProduct]
  rw [sum_comm]
  calc
    _ = ∑ _i : J, (1-ε) := by simp [mul_sub]
    _ ≤ _ := sum_le_sum fun i _ => by
      have hh := (abs_le.mp (h i i)).1
      rw [if_pos rfl] at hh
      linarith

theorem unit_mass (h : Gram w ε) {e : J → ℝ} (he : e ⬝ᵥ e = 1) :
    ∑ u, (e ⬝ᵥ w u)^2 ≤ 1 + (Fintype.card J:ℝ)^2*ε := by
  have eq : ∑ u, (e ⬝ᵥ w u)^2 =
      ∑ i, ∑ j, e i * e j * ∑ u, w u i * w u j := by
    simp only [dotProduct,sq,Finset.sum_mul,Finset.mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun i _ => by
      rw [sum_comm]
      exact sum_congr rfl fun j _ => sum_congr rfl fun _ _ => by ring
  rw [eq]
  calc
    _ ≤ ∑ i, ∑ j, (e i * e j * (if i = j then 1 else 0) + ε) := by
      refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
      have hb : |e i * e j| ≤ 1 := by
        rw [abs_mul]
        exact mul_le_one₀ (entry_one he i) (abs_nonneg _) (entry_one he j)
      have hu := (abs_le.mp (show |e i * e j * ((∑ u, w u i*w u j) -
          if i = j then 1 else 0)| ≤ ε by
        rw [abs_mul]
        exact (mul_le_mul hb (h i j) (abs_nonneg _) zero_le_one).trans_eq (one_mul ε))).2
      linarith
    _ = _ := by
      simp only [sum_add_distrib,mul_ite,mul_one,mul_zero,sum_ite_eq,mem_univ,
        ↓reduceIte,sum_const,card_univ,nsmul_eq_mul]
      rw [show ∑ i, e i*e i = 1 from he]
      ring

end A57.Search
end
