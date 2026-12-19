import A57.Search.Ordering

/-!
# Capturing exact magnitudes and energies

The mesh uses two endpoint values per column, a parameter per vertex,
and one energy per column. It includes the full interval from −n³ to n³.
The signs are chosen only in the completeness proof.
-/

set_option autoImplicit false
noncomputable section
namespace A57.Search
open Finset Matrix
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V] {K n : ℕ}

theorem round_energy (hn : 2 ≤ n) (K : ℕ) {z : ℝ} (h : |z| ≤ (n:ℝ)^3) :
    ∃ d : Fin (2*n^3*ticks n K+1), |(d.val:ℝ)/ticks n K-(n:ℝ)^3-z| ≤ 1/(ticks n K:ℝ) := by
  obtain ⟨h1,h2⟩ := abs_le.mp h
  obtain ⟨d,hd⟩ := round_exists (ticks_pos hn K) (2*n^3) (x := z+(n:ℝ)^3)
    (by linarith) (by push_cast; linarith)
  exact ⟨d,by rw [sub_sub,add_comm ((n:ℝ)^3)]; exact hd⟩

namespace Profile
variable (P : Profile V)
  (e : Fin (Fintype.card V) ≃ V) (z : V → ℝ)

theorem grid (hn : 2 ≤ Fintype.card V) (K : ℕ)
    (hz : ∀ i, |z i| ≤ (Fintype.card V:ℝ)^3) :
    ∃ p : Param V K,
      (∀ (i : Fin (Fintype.card V)) (u : V),
        (raw p i.val u - |P.Q u (e i)|)^2 ≤ 6*(1/(ticks (Fintype.card V) K:ℝ))) ∧
      ∀ (i : Fin (Fintype.card V)),
        |energy p i-z (e i)| ≤ 1/(ticks (Fintype.card V) K:ℝ) := by
  have hd := ticks_pos hn K
  have hq (u i : V) : (P.Q u i)^2 ≤ 1 := by
    have hp := P.magnitude u i
    nlinarith [sq_abs (P.Q u i),abs_nonneg (P.Q u i)]
  choose x hx using fun u i => digit_exists hd (sq_nonneg (P.Q u i)) (hq u i)
  choose t ht using fun u => digit_exists hd (P.segment u).1 (P.segment u).2
  choose y hy using fun i => round_energy hn K (hz i)
  let p : Param V K := (x P.l ∘ e,x P.r ∘ e,t,y ∘ e)
  refine ⟨p,?_,fun i => hy (e i)⟩
  intro i u
  rw [raw,dif_pos i.isLt]
  exact mag_close hd (sq_nonneg _) (hq P.l (e i)) (sq_nonneg _) (hq P.r (e i))
    (hx _ _) (hx _ _) (ht u) (P.line u (e i))

end Profile

def chooseSign (x y : ℝ) : Bool := if x = 0 ∨ 0 ≤ y then true else false

theorem chooseSign_error (x y : ℝ) :
    |(value (chooseSign x y):ℝ)*x-y| = |x - abs y| := by
  by_cases hy : 0 ≤ y
  · simp [chooseSign,hy,abs_of_nonneg hy,value]
  by_cases hx : x = 0
  · simp [hx]
  simp only [chooseSign,hx,hy,or_self,↓reduceIte,value,Bool.false_eq_true,Int.cast_neg,
    Int.cast_one,neg_mul,one_mul,abs_of_neg (lt_of_not_ge hy)]
  rw [show -x-y = -(x - -y) by ring,abs_neg]

theorem paired_error {x y z w h : ℝ} (hx : |x| ≤ 1) (hw : |w| ≤ 1)
    (h1 : |x-y| ≤ 2*h) (h2 : |z-w| ≤ 2*h) : |x*z - y*w| ≤ 4*h := by
  rw [show x*z - y*w = x*(z-w) + (x-y)*w by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul]
  have hp := (abs_nonneg _).trans h1
  linarith [mul_le_mul hx h2 (abs_nonneg _) zero_le_one,
    mul_le_mul h1 hw (abs_nonneg _) hp]

variable (P : Profile V) (e : Fin (Fintype.card V) ≃ V) (p : Param V K) (k : ℕ)

structure Close (x : Word V) : Prop where
  exactZero : ∀ i < Fintype.card V, ∀ v, (setup p k).m i v = 0 → x i v = true
  unit : ∀ i : Fin (Fintype.card V), ∀ v, |(setup p k).col x i.val v| ≤ 1
  entry : ∀ i : Fin (Fintype.card V), ∀ v,
    |(setup p k).col x i.val v - P.Q v (e i)| ≤ 2*scale (Fintype.card V) (k+1)

theorem exact_signs (hn : 2 ≤ Fintype.card V) (hk : k < K)
    (hm : ∀ i : Fin (Fintype.card V), ∀ u,
      (raw p i.val u - |P.Q u (e i)|)^2 ≤ 6*(1/(ticks (Fintype.card V) K:ℝ))) :
    ∃ x, Close P e p k x := by
  let x : Word V := fun i v =>
    if hi : i < Fintype.card V then chooseSign ((setup p k).m i v) (P.Q v (e ⟨i,hi⟩))
    else true
  have hb (i : Fin (Fintype.card V)) (v : V) :
      0 ≤ raw p i.val v ∧ raw p i.val v ≤ 1 := by
    rw [raw,dif_pos i.isLt]
    exact mag_unit (ticks_pos hn _) _ _ _
  refine ⟨x,?_,?_,?_⟩
  · intro i hi v he
    simp [x,hi,chooseSign,he]
  · intro i v
    obtain ⟨ha,hb,_⟩ := trim_estimate hn k (hb i v)
    rw [Plan.col,signAt,abs_mul]
    have hu : |(value (x i.val v):ℝ)| = 1 := by cases x i.val v <;> norm_num [value]
    rw [hu,one_mul]
    exact (abs_of_nonneg ha).le.trans hb
  · intro i v
    have hd := (trim_estimate hn k (hb i v)).2.2
    have ht := (hm i v).trans (scale_precision hn hk)
    rw [sq_le_sq,abs_of_pos (scale_pos hn _)] at ht
    simp only [Plan.col,signAt,x,dif_pos i.isLt,Fin.eta,chooseSign_error]
    exact (abs_sub_le _ (raw p i.val v) _).trans
      ((add_le_add hd ht).trans_eq (two_mul _).symm)

end A57.Search
end
