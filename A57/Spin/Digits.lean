import A57.Spin.OrderTwo

/-!
# Signs may change independently in each base-four position
-/
set_option autoImplicit false
noncomputable section
namespace A57.Spin
open Finset Matrix
open scoped Classical

open A57.Witness A57.Witness.Double A57.Witness.Word
variable {l n m d g a b : ℕ}

variable {x y : ℤ}

theorem digit_gap (hx : x = 0 ∨ |x| = 2^a) (hy : y = 0 ∨ |y| = 2^a)
    (h : x-y ≠ 0) : ord a (x-y) ∨ ord (a+1) (x-y) := by
  rcases hx with rfl|hx
  · rcases hy with rfl|hy
    · simp at h
    · rw [zero_sub]
      exact Or.inl (ord.pure hy).neg
  rcases hy with rfl|hy
  · rw [sub_zero]
    exact Or.inl (ord.pure hx)
  rcases abs_eq_abs.mp (hx.trans hy.symm) with he|he
  · exact (h (sub_eq_zero.mpr he)).elim
  · rw [he,show -y-y = -(2*y) by ring]
    exact Or.inr (ord.pure hy).twice.neg

theorem column_gap {u v : Fin g → ℤ}
    (hu : ∀ i, u i = 0 ∨ |u i| = 2^(a+2*i.val))
    (hv : ∀ i, v i = 0 ∨ |v i| = 2^(a+2*i.val))
    (he : (∑ i, u i) = ∑ i, v i) : u = v := by
  by_contra hn
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hn
  let f := fun i => u i - v i
  have hh (i) (hi : f i ≠ 0) : ord (a+2*i.val) (f i) ∨ ord (a+2*i.val+1) (f i) :=
    digit_gap (hu i) (hv i) hi
  have hs (i) (b) (h : ord b (f i)) : b = a+2*i.val ∨ b = a+2*i.val+1 :=
    (hh i h.ne).imp h.unique h.unique
  have ht : ∃ b < a+2*g, ord b (∑ i, f i) := by
    refine order_sum _ _ ?_ ?_ ⟨j,mem_univ j,sub_ne_zero.mpr hj⟩
    · intro i _ hi
      rcases hh i hi with h|h
      · exact ⟨_,by omega,h⟩
      · exact ⟨_,by omega,h⟩
    · intro i _ k _ b hi hk
      have := hs i b hi
      have := hs k b hk
      exact Fin.ext (by omega)
  obtain ⟨_,_,ht⟩ := ht
  exact ht.ne (by simp only [f,sum_sub_distrib,he,sub_self])

theorem digits {u v : Fin g → ℤ}
    (hu : ∀ i, u i = 0 ∨ |u i| = 2^(a+2*i.val))
    (hv : ∀ i, v i = 0 ∨ |v i| = 2^(a+2*i.val))
    (he : |∑ i, u i| = |∑ i, v i|) (i : Fin g) : u i = 0 ↔ v i = 0 := by
  rcases abs_eq_abs.mp he with h|h
  · rw [column_gap hu hv h]
  · have hh := column_gap (v := fun j => -v j) hu
      (fun j => by simpa using hv j) (by simpa using h)
    rw [congrFun hh i,neg_eq_zero]

theorem gap_sum {I : Type} [Fintype I] {f : I → ℤ} {e : I → ℕ}
    (hi : Function.Injective e) (hb : ∀ i, e i < b)
    (hw : ∀ i, f i ≠ 0 → ord (a+2*e i) (f i) ∨ ord (a+2*e i+1) (f i))
    (hn : ∃ i, f i ≠ 0) : ∃ k < a+2*b, ord k (∑ i, f i) := by
  have hh (i) (k) (h : ord k (f i)) : k = a+2*e i ∨ k = a+2*e i+1 :=
    (hw i h.ne).imp h.unique h.unique
  refine order_sum _ _ ?_ ?_ ?_
  · intro i _ hf
    have := hb i
    rcases hw i hf with h|h
    · exact ⟨_,by omega,h⟩
    · exact ⟨_,by omega,h⟩
  · intro i _ j _ k h1 h2
    have := hh i k h1
    have := hh j k h2
    exact hi (by omega)
  · simpa using hn

theorem equal_correction {x y u v : ℤ} (hx : ¬(2:ℤ)^a ∣ x)
    (hu : (2:ℤ)^a ∣ u) (hv : (2:ℤ)^a ∣ v)
    (he : |x| = |y|) (hg : |x-2*u| = |y-2*v|) : |u| = |v| := by
  rcases abs_eq_abs.mp he with h|h <;> rcases abs_eq_abs.mp hg with e|e
  · rw [show u=v by omega]
  · exact (hx (by rw [show x=u+v by omega]; exact dvd_add hu hv)).elim
  · exact (hx (by rw [show x=u-v by omega]; exact dvd_sub hu hv)).elim
  · rw [show u= -v by omega,abs_neg]

end A57.Spin
end
