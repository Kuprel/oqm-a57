import Witness.Margins
import Witness.Combinations
import Witness.Adjusted

/-!
# Reading a component of the original pair from squared magnitudes
-/
set_option autoImplicit false
noncomputable section
namespace A57.Witness
open Word Finset JointLift
namespace Many
variable {r u g m n b t : ℕ}

variable {K : Type} [Fintype K] [DecidableEq K]

open Signals Seed

lemma unique_sign {a s x y : ℤ} (hs : 2*|s| < a) (ho : s % 2 = 1)
    (hx : ∃ p, x = s - a*p) (hy : ∃ p, y = s - a*p) (he : x^2 = y^2) :
    x = y := by
  obtain ⟨p,rfl⟩ := hx
  obtain ⟨q,rfl⟩ := hy
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with ht|ht
  · exact ht
  · have hn : 2*|-s| < a := by simpa using hs
    have eq : s-a*p = -s-a*(-q) := by linarith
    have := (small_equal hs hn eq).1
    omega

lemma recover_square {a s t x y : ℤ} (hs : 2*|s| < a) (ht : 2*|t| < a)
    (hx : ∃ p, x = s - a*p) (hy : ∃ p, y = t - a*p) (he : x^2 = y^2) :
    s^2 = t^2 := by
  obtain ⟨p,rfl⟩ := hx
  obtain ⟨q,rfl⟩ := hy
  exact (reduced hs ht he).1

variable [Nonempty K]

structure Link (G : Grid K) (a : ℤ) (s : Word n → ℤ) where
  network : Stencil G n
  val : Word n → G.Label → ℤ
  transform : ∀ i u, fourier (network.coeff i) u = 2*val u i
  fixed : ∀ u, val u G.unit = s u
  residue : ∀ u i, ∃ z, val u i = s u - a*z
  small : ∀ u, 2*|s u| < a
  bound : ∀ u i, 18*|val u i| < ((G.volume univ:ℤ)/4)*2^(n+4)+15

namespace Link
variable {G : Grid K} {a : ℤ} {s t' : Word n → ℤ} (L : Link G a s)

theorem recover (R : Link G a t') {u v : Word n} {i j : G.Label} (h : L.val u i ^ 2 = R.val v j ^ 2) :
    s u ^ 2 = t' v ^ 2 :=
  recover_square (L.small u) (R.small v) (L.residue u i) (R.residue v j) h

theorem orient {u : Word n} {i j : G.Label} (ho : s u % 2 = 1)
    (h : L.val u i ^ 2 = L.val u j ^ 2) : L.val u i = L.val u j :=
  unique_sign (L.small u) ho (L.residue u i) (L.residue u j) h

theorem parity (ha : 2 ∣ a) (u : Word n) (i : G.Label) (ho : s u % 2 = 1) :
    L.val u i % 2 = 1 := by
  obtain ⟨z,hz⟩ := L.residue u i
  have := dvd_mul_of_dvd_left ha z
  omega

end Link

structure Pairing (G : Grid K) (P : Pair n) where
  modulus : ℤ
  even : 2 ∣ modulus
  S : Link G modulus (fun q => (P.val q).1)
  T : Link G modulus (fun q => (P.val q).2)

end Many
end A57.Witness
end
