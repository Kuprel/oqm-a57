import A57.TwoLayer.Edges

/-!
# Disjoint spectra after the last reversal
-/
set_option autoImplicit false
noncomputable section
namespace A57.TwoLayer
open Finset Matrix
open scoped Classical

open SpectralMixing A57.Witness A57.Witness.Word A57.Witness.Double
variable {X : Type} [Fintype X] [DecidableEq X]

namespace Seed
variable (P : Seed X)

def first (u : Plane × X) := boost P.F u - P.grow.a u
def second (u : Plane × X) := boost P.F u - P.grow.b u
def gap (u : Plane × X) := P.h u.2 + char u.1 right

theorem mod_four (u : Plane × X) : boost P.F u%4=0 := by
  obtain ⟨t,ht⟩ := P.even
  unfold boost
  split_ifs <;> omega

theorem odd_final (u : Plane × X) :
    P.first u%2=1 ∧ P.second u%2=1 ∧ P.gap u%2=1 := by
  have hh := range P.allowed (P.small u.2) (possible u.1)
  have hm := P.mod_four u
  have ho := P.grow.odd u
  unfold first second gap
  omega

theorem cross_mod (u : Plane × X) :
    P.second u%4=(char u.1 right+2)%4 := by
  have hh := next_mod (b := P.b) (fun v => (P.odd v).2) u
  have hm := P.mod_four u
  change (boost P.F u - next P.b right u)%4=_
  omega

theorem detect {u v : Plane × X} (he : P.first u = P.first v) :
    boost P.F u = boost P.F v := by
  have hu : |P.grow.a u| < (Fintype.card X:ℤ) := P.upper u
  have hv : |P.grow.a v| < (Fintype.card X:ℤ) := P.upper v
  rw [abs_lt] at hu hv
  unfold first boost at *
  split_ifs at he ⊢ <;> omega

theorem injective : Function.Injective
    fun u => TwoLayer.key (P.first u) (P.second u) (P.gap u) := by
  intro u v h
  obtain ⟨ha,hb,hd⟩ := decode P.allowed (P.odd_final u).1 (P.cross_mod u) (P.small u.2) (possible u.1)
    (P.odd_final v).1 (P.cross_mod v) (P.small v.2) (possible v.1) h
  have hh := P.detect ha
  rw [first,first,hh] at ha
  rw [second,second,hh] at hb
  exact P.grow.unique (Prod.ext (Prod.ext (sub_right_inj.mp ha) (sub_right_inj.mp hb)) hd)

def board : Board (Plane × X) where
  F := P.grow.F
  f x y := indicator (P.grow.S x y)
  g x y := indicator (P.grow.T x y)
  d := P.diff
  binary x y := ⟨by unfold indicator; split <;> simp [Bit],
    by unfold indicator; split <;> simp [Bit],
    TwoLayer.binary (P.grow.signs x y).1 (P.diff_toggle x y)⟩
  loop x := ⟨by simp [indicator,(P.grow.loop _).1],P.diff_loop x⟩
  sym := ⟨fun x y => congrArg indicator (P.grow.sym.1 x y),
    fun x y => congrArg indicator (P.grow.sym.2.1 x y),P.diff_sym⟩
  a := P.first
  b := P.second
  h := P.gap
  action := ⟨Reads.indicate (F:=P.F) P.grow.action.1 (fun _ _ => (P.grow.signs _ _).1),
    Reads.indicate (F:=P.F) P.grow.action.2.1 (fun _ _ => (P.grow.signs _ _).2),
    P.grow.action.2.2.plus (Reads.tip P.F right)⟩
  odd u := (P.odd_final u).2
  unique := P.injective

end Seed

end A57.TwoLayer
end
