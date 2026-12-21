import Witness.Seed

/-!
# The two radicands

The two entries are ordered by residues modulo 16. They can be read
directly from mass and area. Their residues also certify all three
nonsquares needed for irreducibility.
-/
set_option autoImplicit false
namespace A57.Witness.Seed
open Signals Word

structure Compatible (B : Block) (A C : ℤ) : Prop where
  mass : (B.mass : ℤ) = 2*(A+C)
  det : B.a*B.d-B.b*B.c = A-C ∨ B.a*B.d-B.b*B.c = C-A
  low : A % 16 = 2
  high : C % 16 = 10
  positive : 0 ≤ A ∧ 0 ≤ C
  profile : B.b^2 - B.c^2 = 3*(B.a^2 - B.d^2)
  nonzero : B.a^2 ≠ B.d^2

namespace Compatible
variable {B D : Block} {A C X Y : ℤ} (h : Compatible B A C)

include h in
theorem terms :
    ((B.mass:ℤ) + 2*B.area = 4*A ∧ (B.mass:ℤ) - 2*B.area = 4*C) ∨
    ((B.mass:ℤ) + 2*B.area = 4*C ∧ (B.mass:ℤ) - 2*B.area = 4*A) := by
  have he : (B.area : ℤ) = |B.a*B.d-B.b*B.c| := Int.natCast_natAbs _
  rw [h.mass,he]
  rcases h.det with e|e <;> rw [e] <;> rw [abs_eq_max_neg] <;> omega

include h in
theorem read (g : Compatible D X Y) (hm : B.mass = D.mass) (ha : B.area = D.area) :
    A = X ∧ C = Y := by
  have e := h.terms
  rw [hm,ha] at e
  have hf := h.low
  have hg := g.high
  have := g.terms
  omega

include h in
theorem good : B.Good := by
  have hl := h.low
  have hh := h.high
  have hp := h.positive
  have h0 := h.terms
  have hm : 2*B.area ≤ B.mass := by omega
  have ha : 4*B.area^2 ≤ B.mass^2 := by
    simpa [mul_pow] using Nat.pow_le_pow_left hm 2
  refine ⟨h.profile,h.nonzero,by omega,by omega,?_⟩
  have hd : (B.mass:ℤ)^2 - 4*(B.area:ℤ)^2 = 16*A*C := by
    rw [show (4:ℤ)*(B.area:ℤ)^2 = (2*(B.area:ℤ))^2 by ring, sq_sub_sq]
    rcases h0 with ⟨h1,h2⟩|⟨h1,h2⟩ <;> rw [h1,h2] <;> ring
  have hd' : ((B.mass^2 - 4*B.area^2 : ℕ) : ℤ) = 16*A*C := by
    rw [Nat.cast_sub ha]
    push_cast
    exact hd
  have ea : A = 2 + 16*(A/16) := by omega
  have ec : C = 10 + 16*(C/16) := by omega
  have hres : 16*A*C = 320 + 512*(5*(A/16) + C/16 + 8*(A/16)*(C/16)) := by
    calc
      _ = 16*(2 + 16*(A/16))*(10 + 16*(C/16)) := by nth_rw 1 [ea,ec]
      _ = _ := by ring
  omega

end Compatible

def small (t : Tag) (x : ℤ × ℤ) : ℤ × ℤ :=
  match t with
  | .center => (306*x.1^2,26*x.2^2)
  | .direct => (2*x.1^2,10*x.2^2)
  | .swapped => (2*x.2^2,10*x.1^2)

theorem mod8 (x : ℤ) (hx : x % 2 = 1) : x^2 % 8 = 1 := by
  rw [sq,Int.mul_emod]
  have : x % 8 = 1 ∨ x % 8 = 3 ∨ x % 8 = 5 ∨ x % 8 = 7 := by omega
  rcases this with e|e|e|e <;> rw [e] <;> decide

theorem compatible_small (t : Tag) (x : ℤ × ℤ) (hx : odd x) (e : ℤ) :
    Compatible (cross (freq t) x 0 e) (small t x).1 (small t x).2 := by
  have h1 := mod8 x.1 hx.1
  have h2 := mod8 x.2 hx.2
  have hn1 : x.1 ≠ 0 := by have := hx.1; omega
  have hn2 : x.2 ≠ 0 := by have := hx.2; omega
  have hN := mul_ne_zero hn1 hn2
  constructor
  · cases t <;> simp [cross,freq,Block.mass,small] <;> ring
  · cases t <;> simp only [cross,freq,small]
    · left; ring
    · left; ring
    · right; ring
  · cases t <;> simp only [small] <;> omega
  · cases t <;> simp only [small] <;> omega
  · cases t <;> simp only [small] <;> constructor <;> positivity
  · cases t <;> simp only [cross,freq] <;> ring
  · cases t <;> simp only [cross,freq] <;> intro e <;> apply hN <;> linarith

theorem compatible_big (L e : ℤ) (hp : 0 < L) (hl : L % 8 = 7) :
    Compatible (cross (freq .center) (1,3) (L-15) e) (L^2+81) (L^2+9) := by
  have hh : L^2 % 16 = 1 := by
    rw [sq,Int.mul_emod]
    have : L % 16 = 7 ∨ L % 16 = 15 := by omega
    rcases this with h|h <;> rw [h] <;> decide
  constructor
  · simp [cross,freq,Block.mass]
    ring
  · left
    simp only [cross,freq]
    ring
  · omega
  · omega
  · constructor <;> positivity
  · simp only [cross,freq]
    ring
  · simp only [cross,freq]
    intro he
    linarith

end A57.Witness.Seed
