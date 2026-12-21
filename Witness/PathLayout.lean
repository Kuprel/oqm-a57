import Witness.AllLabels
import Witness.Chains

/-!
# Fitting the binary arrays and the short window
-/
set_option autoImplicit false
noncomputable section
namespace A57.Witness
open Word Finset JointLift
namespace Many
variable {r u g m n b t : ℕ}

variable {K : Type} [Fintype K] [DecidableEq K]

open Signals Seed
namespace Paths
variable {G : Grid K} (L : Paths G r b)

open Short
variable [Nonempty K] {a : ℕ}

theorem attach_at (hS : Fintype.card L.S.Tickets < 2^a) (hT : Fintype.card L.T.Tickets < 2^a)
    (hb : 1 ≤ b) (ha : 4 ≤ a) (hm : 12 ≤ m)
    (size : m = a+span b) (low : 2^(m/2+4) ≤ G.volume L.S.root)
    {P : Pair m} (h : Chain P) (hp : Normalized P) :
    ∃ A : Pairing G P, L.Resolves A := by
  subst m
  obtain ⟨DS⟩ := L.S.book hS
  obtain ⟨DT⟩ := L.T.book hT
  exact L.attach DS DT hb ha hm low h hp

theorem fit (hE : Fintype.card L.E.Tickets < 2^t)
    (hS : Fintype.card L.S.Tickets < 2^a) (hT : Fintype.card L.T.Tickets < 2^a)
    (hb : 1 ≤ b) (ha : 4 ≤ a) (hn : 4 ≤ n)
    (hw : n+12 = Route.Book.width b) (size : n+t+8 = a+span b)
    (low : 2^((n+t+8)/2+4) ≤ G.volume L.S.root) :
    Four (G.volume univ * 2^(n+12+t+2)) := by
  obtain ⟨Q,hq,hc⟩ := prepare n t hn
  obtain ⟨A,hr⟩ := L.attach_at hS hT hb ha (by omega) size low hc Q.regular
  obtain ⟨D⟩ := L.E.book hE
  have go := L.realize (t := t) (A := A) Q.regular (E := Q.window.edges) Q.window.separate
    (Slice.binary _ inner_binary) (by rw [Window.edges,Slice.at_zero,inner_zero])
  rw [← hw] at go
  let e := Long.swap n 12 t
  apply go e (Long.paired n 12 t) (Long.fixed n 12 t) D hr
  intro x hx
  obtain ⟨⟨a,z⟩,rfl⟩ := (together (n+12) t).surjective x
  have hnz : a ≠ zero t := by simpa only [together,Equiv.coe_fn_mk,parts_join] using hx
  have he := Q.clear hq a hnz z 0
  change (Seed.raw Q.window.final Q.window.edges (e (join a z))).matrix 0 0 = 0 at he
  rw [Seed.raw_diag,Int.cast_eq_zero] at he
  exact he

theorem layout (hb : 5 ≤ b) (hm : span b + 4 ≤ m)
    (hE : Fintype.card L.E.Tickets < 2^(m - span b))
    (hS : Fintype.card L.S.Tickets < 2^(m - span b))
    (hT : Fintype.card L.T.Tickets < 2^(m - span b))
    (low : 2^(m/2+4) ≤ G.volume L.S.root) : Four (G.volume univ * 2^(m+6)) := by
  let a := m - span b
  let n := Route.Book.width b - 12
  have he : m + 6 = n+12+(a+2)+2 := by unfold n a Route.Book.width span; unfold span at hm; omega
  have ht : n+(a+2)+8 = m := by omega
  rw [he]
  apply L.fit (a := a) _ hS hT (by omega) (by unfold a; omega) (by unfold n Route.Book.width span; omega)
    (by unfold n Route.Book.width span; omega) (by unfold a; omega) (by rw [ht]; exact low)
  exact hE.trans_le (Nat.pow_le_pow_right (by decide) (by unfold a; omega))

end Paths

end Many
end A57.Witness
end
