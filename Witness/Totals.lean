import Witness.Reading

/-!
# Controlling the sum of all corrections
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
theorem adjust_abs (d : G.Label) (X : ∀ j, R.Level j → ℤ) (i : G.Label) (j : Fin r) :
    |R.adjust d X j (R.view j i)| ≤ 2*∑ c, |X j c| := by
  have h := single_le_sum (s := univ) (f := fun c => |X j c|)
    (fun c _ => abs_nonneg _) (mem_univ (R.view j i))
  have h' := abs_sum_le_sum_abs (s := univ) (X j)
  rw [adjust]
  split
  · exact (abs_sub _ _).trans (by linarith)
  · rw [sub_zero]
    linarith [abs_nonneg (X j (R.view j i))]

theorem total_abs (d : G.Label) (X : ∀ j, R.Level j → ℤ) (i : G.Label) (a : ℤ) :
    |R.totalValue (R.adjust d X) (fun y => if d = y then a else 0) i| ≤
      (G.volume univ:ℤ) * (2*(∑ j, ∑ c, |X j c|) + |a|) := by
  refine (abs_add_le _ _).trans ?_
  rw [mul_add,abs_mul (G.volume univ:ℤ),Nat.abs_cast]
  apply add_le_add
  · refine (abs_sum_le_sum_abs _ _).trans ?_
    rw [mul_sum,mul_sum]
    apply sum_le_sum
    intro j _
    rw [abs_mul,Nat.abs_cast]
    gcongr
    · exact_mod_cast Nat.le_of_dvd (G.volume_pos univ) (R.total j)
    · exact R.adjust_abs d X i j
  · apply mul_le_mul_of_nonneg_left _ (by positivity)
    by_cases he : d = i <;> simp [he]

namespace Book
variable {R} (D : R.Book n)

omit [Fintype K] in
theorem amount {f : Word (n+span b) → ℤ} (h : Fiber n (b+2) f) (u : Word (n+span b)) :
    ∑ j, ∑ c, |D.sample f u j c| ≤ 2^n * (4*2^b) := by
  have hc : (Fintype.card R.Tickets:ℤ) ≤ 2^n := by
    exact_mod_cast (show Fintype.card R.Tickets ≤ 2^n by
      simpa using Fintype.card_le_of_embedding D.addr)
  rw [← Fintype.sum_sigma (fun k : R.Tickets => |D.sample f u k.1 k.2|)]
  refine le_trans (b := ∑ _ : R.Tickets, (4:ℤ)*2^b) ?_ ?_
  · apply sum_le_sum
    intro k _
    by_cases e : R.last k.1 k.2 = G.unit (R.ix k.1)
    · rw [D.dormant _ _ _ _ e,abs_zero]
      positivity
    · rw [D.matched h u _ _ e]
      exact magnitude _ _
  · rw [sum_const,card_univ,nsmul_eq_mul]
    gcongr

end Book

end Route

end Many
end A57.Witness
end
