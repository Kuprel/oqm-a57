import A57.Spin.Offsets

/-!
# Recovery from the absolute values of all channel responses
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

variable (B : A.Table)

def background (z : Space g) : ℤ :=
  if h : ∃ j, B.raw j z ≠ 0 then B.raw h.choose z else 1

theorem agrees (z : Space g) (j : A.Tag) (hj : B.raw j z ≠ 0) :
    A.background B z = B.raw j z := by
  have h : ∃ j, B.raw j z ≠ 0 := ⟨j,hj⟩
  rw [background,dif_pos h,B.exclusive z h.choose j h.choose_spec hj]

theorem background_sign (z : Space g) : |A.background B z| = 1 := by
  rw [background]
  split
  · rename_i h
    exact (B.valid _ z).resolve_left (abs_ne_zero.mpr h.choose_spec)
  · rfl

theorem background_zero : A.background B (zero _) = 1 := by
  simp [background,B.reserve]

abbrev Labels := Word (40*g+1) × A.G.Label

def unit : A.Labels := (zero _,A.G.unit)

def value (i : Control t) (u : A.Labels) : ℤ :=
  let p := (pair (40*g)).symm u.1
  A.readout B (A.background B) p.1 p.2 u.2 i

theorem dark (i : Control t) : A.value B i A.unit = 0 := A.balanced _ _ _

variable [NeZero t]

theorem nonzero (i : Control t) (u : A.Labels) (hu : u ≠ A.unit) :
    A.value B i u ≠ 0 := by
  rcases u with ⟨w,x⟩
  cases w with
  | bit c q =>
    apply A.present B (A.background B) c q x _ i
    rintro ⟨rfl,rfl,rfl⟩
    exact hu rfl

theorem same_off (c d : Bool) (q r : Space g) (x y : A.G.Label)
    (hu : (bit c q,x) ≠ A.unit)
    (he : ∀ i, |A.value B i (bit c q,x)| = |A.value B i (bit d r,y)|) :
    (bit c q,x) = (bit d r,y) := by
  let v := A.background B
  have h : |A.common B v c q x| = |A.common B v d r y| := by
    have eq : |A.common B v c q x - 2*0| = |A.common B v d r y - 2*0| := he none
    simpa using eq
  have hh := A.distinguish_flag B v c q x
  rw [h,A.distinguish_flag] at hh
  have hd : c=d := by cases c <;> cases d <;> simp_all
  have hn : ¬ (2:ℤ)^(5*g) ∣ A.common B v c q x := by
    apply A.limit B
    rintro ⟨rfl,rfl,rfl⟩
    exact hu rfl
  obtain ⟨h1,h2⟩ := A.correction_read B (q := q) (r := r) (x := x) (y := y) fun i =>
    equal_correction hn (A.correction_dvd _ _ _ i) (A.correction_dvd _ _ _ i) h (he i)
  rw [hd,h1,h2]

theorem identify (u w : A.Labels) (he : ∀ i, |A.value B i u| = |A.value B i w|) : u=w := by
  by_cases hu : u = A.unit
  · subst u
    by_contra hw
    have h := he none
    rw [A.dark,abs_zero] at h
    exact A.nonzero _ _ w (Ne.symm hw) (abs_eq_zero.mp h.symm)
  rcases u with ⟨m,x⟩
  rcases w with ⟨n,y⟩
  cases m with
  | bit c q =>
    cases n with
    | bit d r => exact A.same_off B c d q r x y hu he

end ArrayData

end A57.Spin
end
