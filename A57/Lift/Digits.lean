import A57.Lift.Residue

/-!
# The four square residues give eight possible eigenvalue classes
-/
set_option autoImplicit false
noncomputable section
namespace A57.Lift
open Finset Matrix
open scoped Classical

variable {R : ValuationSubring ℝ}

def point (a b c : ℕ) (r s : R) : R := a + b*r + c*s

theorem digit (x : R) (m : ℤ) (h : (4:R) ∣ x^2-(m:R)) :
    ∃ a b c : ℕ, ∀ r s : R, r^2 = 2 → s^2 = 3 →
      (2:R) ∣ x - point a b c r s := by
  have h4 : (4:R) ∣ x^2-((m%4:ℤ):R) := by
    have hh : (4:ℤ) ∣ m - m%4 := by omega
    obtain ⟨k,hk⟩ := hh
    obtain ⟨w,hw⟩ := h
    refine ⟨w+k,?_⟩
    have he := congrArg (Int.cast : ℤ → R) hk
    push_cast at he
    linear_combination hw + he
  rcases (show m%4=0 ∨ m%4=1 ∨ m%4=2 ∨ m%4=3 by omega) with he|he|he|he
  · refine ⟨0,0,0,fun r s _ _ => halve ?_⟩
    simpa [point,he] using h4
  · refine ⟨1,0,0,fun r s _ _ => halve ?_⟩
    simpa [point,he] using h4
  · refine ⟨0,1,0,fun r s hr _ => halve ?_⟩
    simpa [point,he,hr] using h4
  · refine ⟨0,0,1,fun r s _ hs => halve ?_⟩
    simpa [point,he,hs] using h4

theorem shorten (a b c : ℕ) (r s : R) :
    (2:R) ∣ point a b c r s - point (a%2) (b%2) (c%2) r s := by
  refine ⟨(↑(a/2:ℕ) + ↑(b/2:ℕ)*r + ↑(c/2:ℕ)*s),?_⟩
  have he (m : ℕ) : (m:R) = ↑(m%2:ℕ) + 2*↑(m/2:ℕ) := by
    exact_mod_cast (Nat.mod_add_div m 2).symm
  unfold point
  linear_combination he a + r*he b + s*he c

theorem combine {V : Type*} {x : V → R} {d : V → ℤ}
    (h : ∀ u, (4:R) ∣ x u^2 - (d u:R)) (S : Finset V) :
    ∃ a b c : ℕ, a < 2 ∧ b < 2 ∧ c < 2 ∧
      ∀ r s : R, r^2 = 2 → s^2 = 3 →
        (2:R) ∣ (∑ u ∈ S, x u) - point a b c r s := by
  choose a b c he using fun u => digit _ _ (h u)
  let A := ∑ u ∈ S, a u
  let B := ∑ u ∈ S, b u
  let C := ∑ u ∈ S, c u
  refine ⟨A%2,B%2,C%2,by omega,by omega,by omega,fun r s hr hs => ?_⟩
  have hp : (2:R) ∣ (∑ u ∈ S, x u) - point A B C r s := by
    have ht := Finset.dvd_sum (s := S)
      (f := fun u => x u-point (a u) (b u) (c u) r s) (fun u _ => he u r s hr hs)
    simpa only [point,A,B,C,sum_sub_distrib,sum_add_distrib,← sum_mul,Nat.cast_sum] using ht
  simpa using dvd_add hp (shorten A B C r s)

end A57.Lift
end
