import A57.Powers.Tables
import A57.TwoLayer.Finish

/-!
# Two starting sign tables with a common set of toggles
-/
set_option autoImplicit false
noncomputable section
namespace A57.Powers
open Finset Matrix
open scoped Classical

open A57.Witness Word TwoLayer
variable {n : ℕ}

def signMask (a : ℕ) (x : Word n) := 1-2*bits a x

theorem signMask_abs (a : ℕ) (x : Word n) : |signMask a x| = 1 := by
  rcases bits_bit a x with h|h <;> simp [signMask,h]

def readings (a b : ℕ) (u : Word n) :=
  (fast (signMask a) u / 2,fast (signMask b) u / 2)

def seedTest (n a b c : ℕ) : Bool :=
  let z := zero n
  let d := fun x : Word n => bits c x - bits a x
  let V := fun u : Word n => readings a b u
  let D := fun u : Word n => fast d u
  decide (Even (2^n : ℕ) ∧ signMask a z = 1 ∧ signMask b z = 1 ∧ d z = 0 ∧ D z = 0 ∧
    V z = (1,1) ∧
    (∀ u, fast (signMask a) u = 2*(V u).1 ∧ fast (signMask b) u = 2*(V u).2) ∧
    (∀ u, (V u).1 % 2 = 1 ∧ (V u).2 % 2 = 1) ∧
    (∀ u, 2*|(V u).1| < 2^n) ∧
    (∀ u, D u = 0 ∨ D u = 4 ∨ D u = -4) ∧
    (∀ u v, V u = V v → D u = D v → u = v))

def Initial (n : ℕ) : Prop :=
  ∃ (X : Type) (_ : Fintype X) (_ : DecidableEq X) (P : Seed X),
    Fintype.card X = 2^n ∧ P.a P.F.origin = 1 ∧ P.b P.F.origin = 1 ∧ P.h P.F.origin = 0

theorem start {a b c : ℕ} (h : seedTest n a b c = true) : Initial n := by
  simp only [seedTest,decide_eq_true_eq,fast_eq] at h
  obtain ⟨hl,hf,hg,he,hd,hv,hs,ho,hb,hd',hi⟩ := h
  let d := fun x : Word n => bits c x-bits a x
  let P : Seed (Word n) := {
    F := frame n
    S := table (signMask a)
    T := table (signMask b)
    D := table d
    signs := fun x y => ⟨signMask_abs a _,signMask_abs b _⟩
    sym := ⟨symmetric _,symmetric _,symmetric _⟩
    toggle := fun x y => by
      unfold table d signMask
      rcases bits_bit a (add x y) with h|h <;> rcases bits_bit c (add x y) with t|t <;> omega
    loop := fun x => by simp only [table,Word.self]; exact ⟨hf,hg,he⟩
    a := fun u => (readings a b u).1
    b := fun u => (readings a b u).2
    h := fourier d
    action := ⟨by rw [← funext (fun u => (hs u).1)]; exact reads _,
      by rw [← funext (fun u => (hs u).2)]; exact reads _, reads _⟩
    even := by rw [Word.card]; exact hl
    width := 4
    allowed := Or.inl rfl
    small := hd'
    bound := fun u => by rw [Word.card]; exact_mod_cast hb u
    odd := ho
    unique := fun u v e => hi u v (congrArg Prod.fst e) (congrArg Prod.snd e) }
  exact ⟨Word n,inferInstance,inferInstance,P,Word.card n,
    congrArg Prod.fst hv,congrArg Prod.snd hv,hd⟩

theorem start4 : seedTest 4 53830 36656 11590 = true := by decide +kernel
theorem start5 : seedTest 5 1698375554 1815479788 1698420866 = true := by decide +kernel

/-- The two-bit step preserves the three values at the constant column. -/
theorem Initial.step (h : Initial n) : Initial (n+2) := by
  obtain ⟨X,_,_,P,hc,ha,hb,hd⟩ := h
  refine ⟨Plane × X,inferInstance,inferInstance,P.grow,?_,?_,?_,hd⟩
  · rw [four_card,hc,pow_add]; ring
  · change 2 * (1:ℤ) * P.a P.F.origin - 1 = 1
    rw [ha]; decide
  · change 2 * (1:ℤ) * P.b P.F.origin - 1 = 1
    rw [hb]; decide

theorem Initial.close (h : Initial n) : Ready (n+2) := by
  obtain ⟨X,_,_,P,hc,ha,hb,hd⟩ := h
  refine ⟨Plane × X,inferInstance,inferInstance,P.board,?_,?_,?_⟩
  · rw [four_card,hc,pow_add]; ring
  · change (boost P.F (P.F.extend 2).origin - (2 * (1:ℤ) * P.a P.F.origin - 1)) +
      (boost P.F (P.F.extend 2).origin - (2 * (1:ℤ) * P.b P.F.origin - 1)) = low (n+2)
    simp [boost,hc,ha,hb,low,pow_add]
    ring
  · change P.h P.F.origin + 1 = 1
    rw [hd]; decide

theorem initial (h : 4 ≤ n) : Initial n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h4 : n=4
    · subst n; exact start start4
    by_cases h5 : n=5
    · subst n; exact start start5
    have ht := (ih (n-2) (by omega) (by omega)).step
    rwa [Nat.sub_add_cancel (by omega : 2 ≤ n)] at ht

theorem panels (h : 1 ≤ n) : Ready n := by
  by_cases hv : n≤5
  · interval_cases n
    · exact direct base1
    · exact direct base2
    · exact direct base3
    · exact direct base4
    · exact direct base5
  have ht := (initial (n := n-2) (by omega)).close
  rwa [Nat.sub_add_cancel (by omega : 2 ≤ n)] at ht

end A57.Powers
end
