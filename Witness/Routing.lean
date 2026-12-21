import Witness.Routes

/-!
# Reading one product coordinate at a time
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

abbrev Level (j : Fin r) := G.Node (R.dom j)

def last (j : Fin r) (c : R.Level j) : Fin (G.h (R.ix j)) := c ⟨R.ix j,R.member j⟩

def view (j : Fin r) (x : G.Label) := G.cut (R.dom j) x

def totalValue (F : ∀ j, R.Level j → ℤ) (Y : G.Label → ℤ) (x : G.Label) :=
  (∑ j, (R.size j:ℤ) * F j (R.view j x)) + G.volume univ * Y x

omit [Fintype K] in
theorem views {i : Fin r} {x y : G.Label} (hr : G.cut R.root x = G.cut R.root y)
    (hi : ∀ j ≤ i, x (R.ix j) = y (R.ix j)) : R.view i x = R.view i y := by
  funext ⟨k,hk⟩
  rcases mem_union.mp hk with h|h
  · exact congrFun hr ⟨k,h⟩
  · obtain ⟨j,hj,rfl⟩ := mem_image.mp h
    exact hi j (mem_Iic.mp hj)

omit [Fintype K] in
lemma two_digits {x y : ℤ} {q : ℕ} (hf : (q:ℤ) ∣ x-y) (hh : 8*2^b < q)
    (hx : |x| ≤ 4*2^b) (hy : |y| ≤ 4*2^b) : x = y := by
  have hq : 8*(2:ℤ)^b < q := by exact_mod_cast hh
  rw [abs_le] at hx hy
  exact sub_eq_zero.mp (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hf (by omega))

structure Readable (F : ∀ j, R.Level j → ℤ) : Prop where
  zero : ∀ j c, R.last j c = G.unit (R.ix j) → 2 ∣ F j c
  active : ∀ j c, R.last j c ≠ G.unit (R.ix j) → ¬2 ∣ F j c ∧ |F j c| ≤ 4*2^(R.bits j)
  separate : ∀ j c d, R.last j c ≠ G.unit (R.ix j) → R.last j d ≠ G.unit (R.ix j) →
    |F j c| = |F j d| → R.last j c = R.last j d

omit [Fintype K] in
theorem digit {F : ∀ j, R.Level j → ℤ} (h : R.Readable F) {j : Fin r} {c d : R.Level j}
    {q : ℕ} (even : 2 ∣ q) (big : 8*2^(R.bits j) < q) (hm : (q:ℤ) ∣ F j c - F j d) :
    R.last j c = R.last j d := by
  have hd := dvd_trans (show (2:ℤ) ∣ q from by exact_mod_cast even) hm
  by_cases hc : R.last j c = G.unit (R.ix j)
  · have := h.zero _ _ hc
    by_cases hx : R.last j d = G.unit (R.ix j)
    · exact hc.trans hx.symm
    · have := (h.active _ _ hx).1
      omega
  obtain ⟨h₁,h₂⟩ := h.active _ _ hc
  by_cases hx : R.last j d = G.unit (R.ix j)
  · have := h.zero _ _ hx
    omega
  exact h.separate _ _ _ hc hx (congrArg abs (two_digits hm big h₂ (h.active _ _ hx).2))

theorem extract (res : R.Reserve) {F : ∀ j, R.Level j → ℤ} (h : R.Readable F)
    (Y : G.Label → ℤ) {x y : G.Label} (hr : G.cut R.root x = G.cut R.root y)
    (he : R.totalValue F Y x = R.totalValue F Y y) :
    ∀ j, x (R.ix j) = y (R.ix j) := by
  let f := fun j => F j (R.view j x) - F j (R.view j y)
  let g := fun j => (R.size j:ℤ)*f j
  have hs : ∑ j, g j = G.volume univ * (Y y - Y x) := by
    simp only [g,f,mul_sub,sum_sub_distrib]
    simp only [totalValue] at he
    linarith
  intro i
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    obtain ⟨q,hq,hbig,hu,hm⟩ := R.modulus res i
    let D := (R.size i:ℤ) * q
    have hall : D ∣ ∑ j, g j := by
      rw [hs]
      apply dvd_mul_of_dvd_left
      unfold D
      exact_mod_cast hu
    have hrest : D ∣ ∑ j ∈ univ.erase i, g j := by
      apply dvd_sum
      intro j hj
      rcases (mem_erase.mp hj).1.lt_or_gt with hji|hji
      · have heq := R.views (i := j) hr (fun k hk => ih _ (hk.trans_lt hji))
        simp [g,f,heq]
      · apply dvd_mul_of_dvd_left
        unfold D
        exact_mod_cast hm j hji
    rw [← sum_erase_add _ g (mem_univ i)] at hall
    have hd : D ∣ g i := (dvd_add_right hrest).mp hall
    have hp : (R.size i:ℤ) ≠ 0 := by exact_mod_cast (R.positive i).ne'
    have hh : (q:ℤ) ∣ f i := (mul_dvd_mul_iff_left hp).mp hd
    exact R.digit h hq hbig hh

end Route

end Many
end A57.Witness
end
