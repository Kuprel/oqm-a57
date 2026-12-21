import A57.Gap.Flow

/-!
# The reduced product of the class sizes

After division by their gcd write the class sizes as a,b. Every signed
cross product on a noninteger plane then has the form ab h² for positive
even h. The product ab is one exactly in the equal case.
-/
set_option autoImplicit false
noncomputable section
namespace A57.Signs
open Matrix Finset SpectralMixing A57.Order
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj] {D : Modes (G.adjMatrix ℝ)}

def ratio (p q : ℕ) := (p / p.gcd q) * (q / p.gcd q)

theorem ratio_info {p q : ℕ} (hp : 0 < p) (hq : 0 < q) :
    0 < ratio p q ∧ (ratio p q = 1 ↔ p = q) := by
  have he := Nat.mul_div_cancel' (Nat.gcd_dvd_left p q)
  have hf := Nat.mul_div_cancel' (Nat.gcd_dvd_right p q)
  constructor
  · exact Nat.mul_pos (Nat.div_pos (Nat.le_of_dvd hp (Nat.gcd_dvd_left p q))
      (Nat.gcd_pos_of_pos_left q hp)) (Nat.div_pos (Nat.le_of_dvd hq (Nat.gcd_dvd_right p q))
      (Nat.gcd_pos_of_pos_left q hp))
  · constructor
    · intro h
      have h1 := Nat.eq_one_of_mul_eq_one_left h
      have h2 := Nat.eq_one_of_mul_eq_one_right h
      rw [h1,mul_one] at hf
      rw [h2,mul_one] at he
      exact he.symm.trans hf
    · rintro rfl
      rw [ratio,Nat.gcd_self,Nat.div_self hp,one_mul]

theorem combine {p q r s : ℕ} (hp : 0 < p) (hq : 0 < q)
    (h : p*r = q*s) (ht : 0 < r*s) :
    ∃ k, 0 < k ∧ r*s = ratio p q * k^2 := by
  let a := p / p.gcd q
  let b := q / p.gcd q
  have hg := Nat.gcd_pos_of_pos_left q hp
  have hcop : Nat.Coprime a b := Nat.coprime_div_gcd_div_gcd hg
  have he : a*r = b*s := by
    apply Nat.mul_left_cancel hg
    unfold a b
    rw [← mul_assoc,← mul_assoc,Nat.mul_div_cancel' (Nat.gcd_dvd_left p q),
      Nat.mul_div_cancel' (Nat.gcd_dvd_right p q),h]
  have hb : 0 < b := Nat.div_pos (Nat.le_of_dvd hq (Nat.gcd_dvd_right p q)) hg
  obtain ⟨k,hk⟩ := hcop.symm.dvd_of_dvd_mul_left (show b ∣ a*r by rw [he]; exact dvd_mul_right _ _)
  have hs : s = a*k := by
    apply Nat.mul_left_cancel hb
    rw [← he,hk]
    ring
  refine ⟨k,?_,?_⟩
  · by_contra! hn
    rw [hk,show k = 0 by omega,mul_zero,zero_mul] at ht
    omega
  · change _ = a*b*k^2
    rw [hk,hs]
    ring

theorem decompose_cross {p q : ℕ} {B C : ℤ} (hp : 0 < p) (hq : 0 < q)
    (hb : Even B) (hc : Even C) (he : (p:ℤ)*B = q*C) (hn : 0 < B*C) :
    ∃ h : ℕ, 0 < h ∧ Even h ∧ B*C = (ratio p q:ℤ)*h^2 := by
  obtain ⟨x,rfl⟩ := even_iff_two_dvd.mp hb
  obtain ⟨y,rfl⟩ := even_iff_two_dvd.mp hc
  have h : (p:ℤ)*x = q*y := by linarith
  have hu : p*x.natAbs = q*y.natAbs := by
    simpa [Int.natAbs_mul] using congrArg Int.natAbs h
  have hv : 0 < x*y := by nlinarith
  have ht : 0 < x.natAbs*y.natAbs := by rw [← Int.natAbs_mul]; exact Int.natAbs_pos.mpr hv.ne'
  obtain ⟨k,hk,hz⟩ := combine hp hq hu ht
  refine ⟨2*k,by omega,even_two_mul _,?_⟩
  have hw : x*y = (ratio p q:ℤ)*k^2 := by
    rw [← Int.natAbs_of_nonneg hv.le,Int.natAbs_mul,hz]
    push_cast
    rfl
  push_cast
  linear_combination 4 * hw

namespace Sides
variable (S : Sides D) {i j f : V}

def index := ratio (S.size false) (S.size true)

theorem index_info : 0 < S.index ∧ (S.index = 1 ↔ S.size false = S.size true) :=
  ratio_info (S.size_pos _) (S.size_pos _)

theorem scale (hr : Repeats D) (hi : ¬ whole (D.energy i)) :
    ∃ h : ℕ, 0 < h ∧ Even h ∧
      S.block i false true * S.block i true false = (S.index:ℤ)*h^2 := by
  obtain ⟨m,hm⟩ := S.parities hr
  obtain ⟨_,_,hb,hc⟩ := hm i
  exact decompose_cross (S.size_pos _) (S.size_pos _) hb hc (S.cross hi) (S.cross_pos hi)

end Sides
end A57.Signs
end
