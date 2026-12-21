import A57.Gap.Flow

/-!
# Retaining the cost of the positive plane

At equal sizes the two within-class shifts are unequal odd integers in
the same residue class modulo four. If the total size is six, the cross
term alone gives a stronger reserve.
-/
set_option autoImplicit false
noncomputable section
namespace A57.Signs
open Matrix Finset SpectralMixing A57.Order
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj] {D : Modes (G.adjMatrix ℝ)}

theorem odd_squares {x y p : ℤ} (hp : Even p) (he : Even (x-y)) (hn : x ≠ y) :
    (10:ℝ) ≤ (2*x+1-(p:ℝ))^2 + (2*y+1-(p:ℝ))^2 := by
  let a := 2*x+1-p
  let b := 2*y+1-p
  suffices (10:ℤ) ≤ a^2 + b^2 by
    unfold a b at this
    exact_mod_cast this
  rw [Int.even_iff] at hp he
  have h : a ≤ -1 ∨ 1 ≤ a := by unfold a; omega
  have g : b ≤ -1 ∨ 1 ≤ b := by unfold b; omega
  have f : a ≤ -3 ∨ 3 ≤ a ∨ b ≤ -3 ∨ 3 ≤ b := by unfold a b; omega
  have ha : 1 ≤ a^2 := by rcases h with h|h <;> nlinarith
  have hb : 1 ≤ b^2 := by rcases g with g|g <;> nlinarith
  rcases f with e|e|e|e <;> nlinarith

namespace Sides
variable (S : Sides D) {i j f : V}

def leakage (i : V) : ℝ :=
    (2*S.block i false false+1-(S.size false:ℝ))^2 +
    (2*S.block i true true+1-(S.size true:ℝ))^2 +
    2*(2*S.block i false true-(S.size true:ℝ))*(2*S.block i true false-(S.size false:ℝ))

theorem stays (hi : ¬ whole (D.energy i)) :
    0 ≤ 2*(2*S.block i false true-(S.size true:ℝ))*(2*S.block i true false-(S.size false:ℝ)) := by
  have h : (S.size false : ℝ) * S.block i false true =
      S.size true * (S.block i true false : ℝ) := by exact_mod_cast S.cross hi
  have hp : (0 : ℝ) < S.size false := by exact_mod_cast S.size_pos false
  apply nonneg_of_mul_nonneg_right _ hp
  have he : S.size false * (2*S.block i false true-(S.size true:ℝ)) =
      S.size true * (2*S.block i true false-(S.size false:ℝ)) := by linarith
  rw [show ∀ p a b : ℝ, p*(2*a*b) = 2*(p*a)*b by intros; ring,he,mul_assoc,mul_assoc,← _root_.sq]
  positivity

theorem unequal_diag (hi : ¬ whole (D.energy i)) (hs : S.size false = S.size true) :
    S.block i false false ≠ S.block i true true := by
  have hb : S.block i false true = S.block i true false := by
    have h := S.cross hi
    rw [← hs] at h
    exact mul_left_cancel₀ (by exact_mod_cast (S.size_pos false).ne') h
  intro he
  have h := S.quadratic i
  rw [← he,← hb,← _root_.sq,← _root_.sq] at h
  apply hi
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with h|h
  · exact ⟨S.block i false false + S.block i false true,by push_cast; linarith⟩
  · exact ⟨S.block i false false - S.block i false true,by push_cast; linarith⟩

def reserve : ℕ :=
  if S.size false = S.size true then 10 else if Fintype.card V = 6 then 16 else 0

theorem six {x y : ℤ} (e : (2:ℤ)*x = 4*y) (hy : Even y) :
    (16:ℝ) ≤ 2*(2*x-(4:ℝ))*(2*y-(2:ℝ)) := by
  have he : (x:ℝ) = 2*y := by exact_mod_cast (show x = 2*y by omega)
  have h : (y:ℝ) ≤ 0 ∨ 2 ≤ (y:ℝ) := by
    rw [Int.even_iff] at hy
    exact_mod_cast (show y ≤ 0 ∨ 2 ≤ y by omega)
  rw [he]
  rcases h with h|h <;> nlinarith

theorem saved (hi : ¬ whole (D.energy i)) (hp : Positive D i) (hr : Repeats D) :
    S.reserve ≤ S.leakage i := by
  obtain ⟨m,hm⟩ := S.parities hr
  obtain ⟨hx,hy,hb,hd⟩ := hm i
  have hp' := S.even_size hp hr false
  have hq' := S.even_size hp hr true
  rw [reserve,leakage]
  split
  · next hs =>
    have h := odd_squares (p := (S.size false:ℤ)) (by exact_mod_cast hp')
      (by simpa using hx.sub hy) (S.unequal_diag hi hs)
    rw [hs] at h
    push_cast
    exact (by rw [hs]; exact h : (10:ℝ) ≤ _).trans (le_add_of_nonneg_right (S.stays hi))
  · split
    · next hn =>
      have h := S.cross hi
      have ht : 2*(2*S.block i false true-(S.size true:ℝ))*
          (2*S.block i true false-(S.size false:ℝ)) ≥ 16 := by
        have e := S.sizes
        have p := S.size_pos false
        have q := S.size_pos true
        rw [Nat.even_iff] at hp' hq'
        rcases (show S.size false = 2 ∧ S.size true = 4 ∨ S.size false = 4 ∧ S.size true = 2
            by omega) with ⟨a,b⟩|⟨a,b⟩ <;> rw [a,b] at h ⊢ <;> norm_num at h ⊢
        · exact six h hd
        · rw [mul_right_comm]
          exact six h.symm hb
      push_cast
      exact le_add_of_nonneg_of_le (by positivity) ht
    · rw [Nat.cast_zero]
      exact add_nonneg (by positivity) (S.stays hi)

end Sides
end A57.Signs
end
