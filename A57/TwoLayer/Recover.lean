import A57.TwoLayer.Grow

/-!
# Reading the three possible differences from the block polynomial
-/
set_option autoImplicit false
noncomputable section
namespace A57.TwoLayer
open Finset Matrix
open scoped Classical

open SpectralMixing A57.Witness A57.Witness.Word A57.Witness.Double
variable {X : Type} [Fintype X] [DecidableEq X]

def Possible (z : ℤ) : Prop := z = 1 ∨ z = -1

theorem range {w d p : ℤ} (hw : w=4 ∨ w=6) (hd : Short w d) (hp : Possible p) :
    (d+p)%2=1 ∧ ((d+p)^2=1 ∨ (d+p)^2=9 ∨ (d+p)^2=25 ∨ (d+p)^2=49) := by
  rcases hw with rfl|rfl <;> rcases hd with rfl|rfl|rfl <;> rcases hp with rfl|rfl <;> decide

theorem decode {w a b d p x y z q : ℤ} (hw : w=4 ∨ w=6)
    (ha : a%2=1) (hb : b%4=(p+2)%4) (hd : Short w d) (hp : Possible p)
    (hx : x%2=1) (hy : y%4=(q+2)%4) (hz : Short w z) (hq : Possible q)
    (he : TwoLayer.key a b (d+p) = TwoLayer.key x y (z+q)) :
    a=x ∧ b=y ∧ d=z := by
  have h1 := range hw hd hp
  have h2 := range hw hz hq
  unfold Possible at hp hq
  have ob := TwoLayer.square_odd (show b%2=1 by omega)
  have oy := TwoLayer.square_odd (show y%2=1 by omega)
  simp only [TwoLayer.key,Prod.mk.injEq,mul_pow,show (2:ℤ)^2=4 by decide] at he
  have hs : (d+p)^2 = (z+q)^2 := by omega
  have hh := (sq_eq_sq_iff_eq_or_eq_neg.mp hs).resolve_right (by omega)
  have h3 : b^2=y^2 := by omega
  unfold Short at hd hz
  have h4 : p=q := by rcases hw with rfl|rfl <;> omega
  have h5 := (sq_eq_sq_iff_eq_or_eq_neg.mp h3).resolve_right (by omega)
  exact ⟨by omega,h5,by omega⟩

open A57.Witness.Signals

theorem possible (z : Plane) : Possible (char z right) := by
  obtain ⟨a,b,rfl⟩ := plane z
  rw [right_value]
  cases b <;> simp [Possible,pm]

omit [Fintype X] [DecidableEq X] in
theorem next_mod {b : X → ℤ} (h : ∀ u, b u%2=1) (v : Plane × X) :
    (next b right v)%4=(2-char v.1 right)%4 := by
  have e := h v.2
  have hb := bend_abs v.1
  rcases (show bend v.1=1 ∨ bend v.1 = -1 by
    simpa only [abs_eq (by decide : (0:ℤ) ≤ 1)] using hb) with ht|ht <;>
    simp [next,ht] <;> omega

end A57.TwoLayer
end
