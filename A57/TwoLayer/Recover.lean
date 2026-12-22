import A57.TwoLayer.Grow

/-!
# Reading the three possible differences from the block polynomial

The argument needs only that the squares of 1, w-1 and w+1 differ modulo 32.
-/
set_option autoImplicit false
noncomputable section
namespace A57.TwoLayer
open Finset Matrix
open scoped Classical

open SpectralMixing A57.Witness A57.Witness.Word A57.Witness.Double
variable {X : Type} [Fintype X] [DecidableEq X]

def Possible (z : ℤ) : Prop := z = 1 ∨ z = -1

theorem Wide.even {w : ℤ} (hw : Wide w) : w%2=0 := by
  unfold Wide at hw
  omega

theorem Wide.square {w : ℤ} (hw : Wide w) :
    (w%8=4 ∧ w^2%32=16) ∨ ((w%16=6 ∨ w%16=10) ∧ w^2%32=4) := by
  rcases hw with h|h|h
  · obtain ⟨m,rfl⟩ : ∃ m, w = 8*m+4 := ⟨w/8,by omega⟩
    refine Or.inl ⟨h,?_⟩
    have e : (8*m+4)^2 = 32*(2*m^2+2*m)+16 := by ring
    rw [e]
    omega
  · obtain ⟨m,rfl⟩ : ∃ m, w = 16*m+6 := ⟨w/16,by omega⟩
    refine Or.inr ⟨Or.inl h,?_⟩
    have e : (16*m+6)^2 = 32*(8*m^2+6*m+1)+4 := by ring
    rw [e]
    omega
  · obtain ⟨m,rfl⟩ : ∃ m, w = 16*m+10 := ⟨w/16,by omega⟩
    refine Or.inr ⟨Or.inr h,?_⟩
    have e : (16*m+10)^2 = 32*(8*m^2+10*m+3)+4 := by ring
    rw [e]
    omega

theorem range {w d p : ℤ} (hw : Wide w) (hd : Short w d) (hp : Possible p) :
    (d+p)%2=1 ∧ ((d+p)^2=1 ∨ (d+p)^2=w^2-2*w+1 ∨ (d+p)^2=w^2+2*w+1) := by
  have he := hw.even
  rcases hd with rfl|rfl|rfl <;> rcases hp with rfl|rfl <;>
    refine ⟨by omega,?_⟩ <;>
    first
      | (left; ring1)
      | (right; left; ring1)
      | (right; right; ring1)

/-- The key gives the first entry, the difference and its sign, and
the second entry up to sign. -/
theorem open_key {w a b d p x y z q : ℤ} (hw : Wide w)
    (ha : a%2=1) (hb : b%2=1) (hd : Short w d) (hp : Possible p)
    (hx : x%2=1) (hy : y%2=1) (hz : Short w z) (hq : Possible q)
    (he : TwoLayer.key a b (d+p) = TwoLayer.key x y (z+q)) :
    a=x ∧ (b=y ∨ b = -y) ∧ d=z ∧ p=q := by
  have h1 := range hw hd hp
  have h2 := range hw hz hq
  have hsq := hw.square
  unfold Possible at hp hq
  have ob := TwoLayer.square_odd hb
  have oy := TwoLayer.square_odd hy
  simp only [TwoLayer.key,Prod.mk.injEq,mul_pow,show (2:ℤ)^2=4 by decide] at he
  have hs : (d+p)^2 = (z+q)^2 := by omega
  have hh := (sq_eq_sq_iff_eq_or_eq_neg.mp hs).resolve_right (by omega)
  have h3 : b^2=y^2 := by omega
  unfold Short at hd hz
  unfold Wide at hw
  have h4 : p=q := by omega
  exact ⟨by omega,sq_eq_sq_iff_eq_or_eq_neg.mp h3,by omega,h4⟩

/-- For the two-bit construction the residue of the cross entry fixes its sign. -/
theorem decode {w a b d p x y z q : ℤ} (hw : Wide w)
    (ha : a%2=1) (hb : b%4=(p+2)%4) (hd : Short w d) (hp : Possible p)
    (hx : x%2=1) (hy : y%4=(q+2)%4) (hz : Short w z) (hq : Possible q)
    (he : TwoLayer.key a b (d+p) = TwoLayer.key x y (z+q)) :
    a=x ∧ b=y ∧ d=z := by
  have ob : b % 2 = 1 := by unfold Possible at hp; omega
  have oy : y % 2 = 1 := by unfold Possible at hq; omega
  obtain ⟨ha', hb', hd', hp'⟩ := open_key hw ha ob hd hp hx oy hz hq he
  exact ⟨ha', hb'.resolve_right (by omega), hd'⟩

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
