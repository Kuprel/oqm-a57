import A57.Spin.Twins

/-!
# A signed column list on one factor of the tensor
-/
set_option autoImplicit false
noncomputable section
namespace A57.Spin
open Finset Matrix
open scoped Classical

open A57.Witness A57.Witness.Word A57.Witness.Double
variable {g : ℕ} {K : Type}

abbrev Position (g : ℕ) := Option (Fin (g+1))

structure Strip (K : Type) (g : ℕ) where
  twins : Twins K g
  side : Bool
  center : K
  shift : ℕ
  bound : shift ≤ 7*g

namespace Strip

variable (S : Strip K g)

def key (k : K) := S.twins.word S.side k

def used (k : K) := decide (S.key k ≠ S.key S.center)

def writeAt (k : K) : Position g → Bool
  | none => S.used k
  | some j => S.used k && Fin.cases true (S.key k) j

@[simp] theorem lead (k : K) : S.writeAt k (some 0) = S.used k := by
  simp [writeAt]

@[simp] theorem trailing (k : K) (i : Fin g) :
    S.writeAt k (some i.succ) = (S.used k && S.key k i) := by
  simp [writeAt]

@[simp] theorem dormant (j : Position g) : S.writeAt S.center j = false := by
  cases j <;> simp [writeAt,used]

theorem indicator (x y : K) (he : ∀ j, S.writeAt x (some j) = S.writeAt y (some j)) :
    S.key x = S.key y := by
  have hs := he 0
  rw [lead,lead] at hs
  cases hx : S.used x with
  | false =>
    have hy := hs.symm.trans hx
    simp [used] at hx hy
    exact hx.trans hy.symm
  | true =>
    have hy := hs.symm.trans hx
    funext i
    simpa only [trailing,hx,hy,Bool.true_and] using he i.succ

def cost : Position g → ℕ
  | none => S.shift
  | some j => 5*g+2*j.val

theorem limit (j : Position g) : S.cost j ≤ 7*g := by
  rcases j with _|i
  · exact S.bound
  · rw [cost]; omega

def request (p : K × Position g) : Request g :=
  if S.writeAt p.1 p.2 then
    Request.pure (S.cost p.2) (S.limit _) (S.twins.orient S.side p.1)
  else Request.blank _

variable (D : Output S.request)

theorem size (q : Space g) (k : K) (j : Position g) :
    |D.v (k,j) q| = if S.writeAt k j then 2^(S.cost j) else 0 := by
  rw [D.mag]
  simp only [request]
  split <;> rfl

theorem start (k : K) (j : Position g) :
    D.v (k,j) (zero _) = if S.writeAt k j then
      pm (S.twins.orient S.side k) * 2^(S.cost j) else 0 := by
  rw [D.origin]
  simp only [request]
  split <;> rfl

theorem zero_iff (q : Space g) (k : K) (j : Position g) :
    D.v (k,j) q = 0 ↔ S.writeAt k j = false := by
  rw [← abs_eq_zero,S.size]
  cases h : S.writeAt k j <;> simp

theorem centered (q : Space g) (j : Position g) : D.v (S.center,j) q = 0 :=
  (S.zero_iff _ _ _ _).mpr (S.dormant _)

variable [Fintype K]

theorem start_sum (j : Position g) : (∑ k, D.v (k,j) (zero _)) = 0 := by
  apply S.twins.vanish S.side
  intro k
  have he : S.key (S.twins.mate S.side k) = S.key k := S.twins.same _ _
  have hu : S.used (S.twins.mate S.side k) = S.used k := by simp [used,he]
  have hw : S.writeAt (S.twins.mate S.side k) j = S.writeAt k j := by
    cases j <;> simp [writeAt,hu,he]
  rw [S.start,S.start,hw,S.twins.different,pm_not]
  split <;> simp

def low (q : Space g) (k : K) := D.v (k,none) q
def high (q : Space g) (k : K) := ∑ j, D.v (k,some j) q

theorem low_total : (∑ k, S.low D (zero _) k) = 0 := S.start_sum _ _

theorem high_total : (∑ k, S.high D (zero _) k) = 0 := by
  unfold high
  rw [sum_comm]
  exact sum_eq_zero fun _ _ => S.start_sum _ _

end Strip

end A57.Spin
end
