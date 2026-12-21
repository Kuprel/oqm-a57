import A57.TwoLayer.Bits

/-!
# Preserving the joint list under the two-bit step
-/
set_option autoImplicit false
noncomputable section
namespace A57.TwoLayer
open Finset Matrix
open scoped Classical

open SpectralMixing A57.Witness A57.Witness.Word A57.Witness.Double
variable {X : Type} [Fintype X] [DecidableEq X]

open A57.Witness.Signals

theorem recover_bit {x y : ℤ} {a c : Bool} (hx : x%2=1) (hy : y%2=1)
    (h : 2*x-pm a = 2*y-pm c) : a = c ∧ x = y := by
  cases a <;> cases c <;> simp [pm] at * <;> omega

theorem sign_odd (a b : Bool) {x : ℤ} (h : x%2=1) : sign a b*x%2=1 := by
  cases a <;> cases b <;> simp [sign] <;> omega

theorem unpack_pair {a b c d : Bool} {x y z t : ℤ}
    (hx : x%2=1 ∧ y%2=1) (hz : z%2=1 ∧ t%2=1)
    (h : advance false a b x y = advance false c d z t) :
    a = c ∧ b = d ∧ x = z ∧ y = t := by
  simp only [advance,beta,Bool.false_eq_true,if_false,Prod.mk.injEq,mul_assoc] at h
  obtain ⟨rfl,he⟩ := recover_bit (sign_odd a b hx.1) (sign_odd c d hz.1) h.1
  obtain ⟨rfl,hf⟩ := recover_bit (sign_odd a b hx.2) (sign_odd a d hz.2) h.2
  have hn : sign a b ≠ 0 := by cases a <;> cases b <;> decide
  exact ⟨rfl,rfl,mul_left_cancel₀ hn he,mul_left_cancel₀ hn hf⟩

omit [Fintype X] in
theorem rev_ok (S : Table X) (hs : ∀ x y, |S x y|=1)
    (hl : ∀ x, S x x = 1) (w : Plane) (hw : bend w = 1) (z : Plane) (x y : X) :
    |raise S w z x y| = 1 := by
  by_cases e : x = y ∧ z=w
  · obtain ⟨rfl,rfl⟩ := e
    simp [raise,deltaAt,hl,hw]
  · have hd : deltaAt w z x y = 0 := by
      by_cases h : x=y
      · simp [deltaAt, h, show z ≠ w from fun r => e ⟨h,r⟩]
      · simp [deltaAt,h]
    simp [raise,hd,abs_mul,hs]

omit [Fintype X] in
theorem rev_sym {S : Table X} (hs : Sym S) (w z : Plane) : Sym (raise S w z) := by
  intro x y
  simp [raise,hs x y,deltaAt,eq_comm (a := x) (b := y)]

theorem four_card (X : Type) [Fintype X] :
    Fintype.card (Plane × X) = 4*Fintype.card X := by
  rw [Fintype.card_prod,Word.card]
  rfl

namespace Seed
variable (P : Seed X)

theorem upper (u : Plane × X) :
    |next P.a left u| < (Fintype.card X:ℤ) := by
  obtain ⟨z,x⟩ := u
  obtain ⟨a,b,rfl⟩ := plane z
  have h := P.bound x
  obtain ⟨t,ht⟩ := P.even
  have hx := abs_le.mp (le_refl |P.a x|)
  rw [abs_lt]
  cases a <;> cases b <;> simp [next,sign,pm] <;> omega

theorem identify : Function.Injective
    fun u => ((next P.a left u,next P.b right u),P.h u.2) := by
  rintro ⟨z,x⟩ ⟨w,y⟩ he
  obtain ⟨a,b,rfl⟩ := plane z
  obtain ⟨c,d,rfl⟩ := plane w
  simp only [next,bend_digits,left_value,right_value,Prod.mk.injEq] at he
  obtain ⟨rfl,rfl,hx,hy⟩ := TwoLayer.unpack_pair (a:=a) (b:=b) (c:=c) (d:=d)
    (P.odd x) (P.odd y) (Prod.ext he.1.1 he.1.2)
  exact Prod.ext rfl (P.unique (Prod.ext (Prod.ext hx hy) he.2))

def grow : Seed (Plane × X) where
  F := P.F.extend 2
  S := shift (raise P.S left)
  T := shift (raise P.T right)
  D := shift (carry P.D)
  signs x y :=
    ⟨rev_ok P.S (fun _ _ => (P.signs _ _).1) (fun _ => (P.loop _).1) _ rfl _ _ _,
     rev_ok P.T (fun _ _ => (P.signs _ _).2) (fun _ => (P.loop _).2.1) _ rfl _ _ _⟩
  sym := ⟨Sym.shifted (rev_sym P.sym.1 _),Sym.shifted (rev_sym P.sym.2.1 _),
    Sym.shifted (fun _ x y => by simp only [carry,P.sym.2.2 x y])⟩
  toggle x y := by
    by_cases e : Word.add x.1 y.1 = Word.zero _
    · have hb : bend (Word.zero _) = 1 := rfl
      have he : Word.zero _ ≠ left := by decide
      simpa [shift,raise,carry,e,hb,deltaAt,he] using P.toggle x.2 y.2
    · simp [shift,carry,e]
  loop x := by
    have hb : bend (Word.zero _) = 1 := rfl
    have he : Word.zero _ ≠ left := by decide
    have hr : Word.zero _ ≠ right := by decide
    simp [shift,raise,carry,hb,deltaAt,he,hr,(P.loop _).1,(P.loop _).2.1,(P.loop _).2.2]
  a := next P.a left
  b := next P.b right
  h u := P.h u.2
  action := ⟨P.action.1.raise _,P.action.2.1.raise _,P.action.2.2.carry⟩
  even := by rw [four_card]; exact ⟨2*Fintype.card X,by omega⟩
  width := P.width
  allowed := P.allowed
  small u := P.small _
  bound u := by
    have h := P.upper u
    rw [four_card,Nat.cast_mul,Nat.cast_ofNat]
    omega
  odd := by
    rintro ⟨z,u⟩
    obtain ⟨a,b,rfl⟩ := plane z
    cases a <;> cases b <;> simp [next,pm,sign]; omega
  unique := P.identify

end Seed

end A57.TwoLayer
end
