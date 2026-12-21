import A57.Spin.Contacts

/-!
# Switching on a single group of high digits
-/
set_option autoImplicit false
noncomputable section
namespace A57.Spin
open Finset Matrix
open scoped Classical

open A57.Witness A57.Witness.Word A57.Witness.Double A57.Witness.Many
variable {t g l : ℕ}

namespace ArrayData
variable (A : ArrayData t g)

def source : A.Tag → Control t
  | .inl (_, .inl _) => none
  | .inl (i, .inr _) => some (.inl i)
  | .inr ⟨_,_,none⟩ => none
  | .inr ⟨j,_,some _⟩ => some (.inr j)

def gate (i : Control t) (r : A.Tag) : ℤ :=
  if A.source r = none ∨ A.source r = i then 1 else 0

def coeff (i : Control t) (r : A.Tag) (x : A.G.Label) : ℤ :=
  A.gate i r * A.gain r x

def tile (i : Control t) (r : A.Tag) (x y : A.G.Label) : ℝ :=
  (A.gate i r:ℝ) * A.wire r x y

theorem tile_binary (i : Control t) (r : A.Tag) (x y : A.G.Label) :
    A.tile i r x y = 0 ∨ A.tile i r x y = 1 := by
  unfold tile gate
  split
  · simpa only [Int.cast_one,one_mul] using A.wire_binary r x y
  · simp

theorem tile_symm (i : Control t) (r : A.Tag) (x y : A.G.Label) :
    A.tile i r x y = A.tile i r y x := by rw [tile,tile,A.wire_symm]

variable (B : A.Table)

def delta (i : Control t) (z : Space g) (x y : A.G.Label) : ℝ :=
  ∑ r, (B.raw r z:ℝ)*A.tile i r x y

def pulse (i : Control t) (z : Space g) (x : A.G.Label) : ℤ :=
  ∑ r, B.raw r z * A.coeff i r x

theorem delta_symm (i : Control t) (z : Space g) (x y : A.G.Label) :
    A.delta B i z x y = A.delta B i z y x := by
  simp only [delta,A.tile_symm i _ x y]

theorem delta_zero (i : Control t) (x y : A.G.Label) :
    A.delta B i (zero _) x y = 0 := by simp [delta,B.reserve]

theorem delta_choice (i : Control t) (z : Space g) (x y : A.G.Label) :
    A.delta B i z x y = 0 ∨ A.delta B i z x y = A.background B z := by
  by_cases h : ∃ r, B.raw r z ≠ 0
  · obtain ⟨r,hr⟩ := h
    rw [delta,sum_eq_single_of_mem r (mem_univ _),A.agrees B z r hr]
    · rcases A.tile_binary i r x y with e|e <;> simp [e]
    · intro s _ hs
      have h0 : B.raw s z = 0 := by
        by_contra h'
        exact hs (B.exclusive z _ _ h' hr)
      simp [h0]
  · push Not at h
    simp [delta,h]

theorem pulse_transform (i : Control t) (q : Space g) (x : A.G.Label) :
    fourier (fun z => A.pulse B i z x) q =
      ∑ r, fourier (B.raw r) q * A.coeff i r x := by
  simp only [fourier,pulse,mul_sum,sum_mul,mul_assoc]
  rw [sum_comm]

variable [NeZero t]

theorem tile_action (i : Control t) (r : A.Tag) :
    Acts A.G.matrix.standard (A.tile i r) (fun x => (A.coeff i r x:ℝ)) := by
  intro x u
  simp only [tile,coeff,mul_assoc,← mul_sum,A.wire_acts r x u,Int.cast_mul]
  ring

theorem delta_action (i : Control t) (z : Space g) :
    Acts A.G.matrix.standard (A.delta B i z) (fun x => (A.pulse B i z x:ℝ)) := by
  intro x u
  simp only [delta,pulse,sum_mul,Int.cast_sum,Int.cast_mul]
  rw [sum_comm,mul_sum]
  refine sum_congr rfl fun r _ => ?_
  rw [show (∑ y, (B.raw r z:ℝ) * A.tile i r x y * A.G.matrix.standard.U y u) =
        (B.raw r z:ℝ)*(∑ y, A.tile i r x y * A.G.matrix.standard.U y u) by
          simp only [mul_assoc,mul_sum],A.tile_action i r x u]
  ring

end ArrayData

end A57.Spin
end
