import Witness.Corrections
import Witness.Fibers

/-!
# Using one disjoint family of addresses for a nested sequence of subsets
-/
set_option autoImplicit false
noncomputable section
namespace A57.Witness
open Word Finset JointLift
namespace Many
variable {r u g m n b t : ℕ}

variable {K : Type} [Fintype K] [DecidableEq K]

namespace Route
variable {G : Grid K} (R : Route G r b)

namespace Book
variable {R} (D : R.Book n)

def pair (j : Fin r) (c : R.Level j) (a : Word n) : Prop :=
  a = D.addr ⟨j,c⟩ ∧ R.last j c ≠ G.unit (R.ix j)

omit [Fintype K] in
theorem one {M : Type} [AddCommMonoid M] {a : Word n} (f : ∀ j, R.Level j → M)
    (h : ∀ j c, ¬D.pair j c a → f j c = 0) :
    (∑ j, ∑ c, f j c) = 0 ∨ ∃ j c, D.pair j c a ∧ (∑ j, ∑ c, f j c) = f j c := by
  by_cases he : ∃ j c, D.pair j c a
  · obtain ⟨j,c,hc⟩ := he
    refine Or.inr ⟨j,c,hc,?_⟩
    rw [sum_eq_single j]
    · apply sum_eq_single c
      · intro d _ hd
        apply h
        intro hd'
        exact hd (eq_of_heq (D.distinct (hd'.1.symm.trans hc.1)).2)
      · simp
    · intro i _ hi
      apply sum_eq_zero
      intro d _
      apply h
      intro hd
      exact hi (D.distinct (hd.1.symm.trans hc.1)).1
    · simp
  · exact Or.inl (sum_eq_zero (fun j _ => sum_eq_zero
      (fun c _ => h _ _ (fun hx => he ⟨j,c,hx⟩))))

def patch (f : Word (n+span b) → ℤ) (j : Fin r) (c : R.Level j) (x : Word (n+span b)) : ℤ :=
  let p := parts n (span b) x
  if p.2 = D.addr ⟨j,c⟩ ∧ R.last j c ≠ G.unit (R.ix j) ∧ portion (D.text j c) p.1 ≠ 0 then
    f x else 0

def sample (f : Word (n+span b) → ℤ) (u : Word (n+span b)) (j : Fin r) (c : R.Level j) :=
  fourier (D.patch f j c) u

omit [Fintype K] in
theorem dormant (f : Word (n+span b) → ℤ) (u : Word (n+span b)) (j : Fin r) (c : R.Level j)
    (hc : R.last j c = G.unit (R.ix j)) : D.sample f u j c = 0 := by
  simp [sample,patch,hc,fourier]

omit [Fintype K] in
theorem matched {f : Word (n+span b) → ℤ} (h : Fiber n (b+2) f) (u : Word (n+span b)) :
    D.Matches (D.sample f u) (parts n (span b) u).1 := by
  intro j c hc
  let z := D.addr ⟨j,c⟩
  obtain ⟨a,ha,hf⟩ := h z (D.nz _)
  have e : D.sample f u j c =
      (char (parts n (span b) u).2 z * a) * fourier (portion (D.text j c)) (parts n (span b) u).1 := by
    rw [sample,fourier,← Equiv.sum_comp (together n (span b)) (fun x =>
      char u x * D.patch f j c x),Fintype.sum_prod_type,fourier,mul_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [sum_eq_single z]
    · change char u (join x z) * D.patch f j c (join x z) = _
      rw [char_join]
      by_cases hx : portion (D.text j c) x = 0
      · simp [patch,hx]
      · simp only [patch,parts_join,show z = D.addr ⟨j,c⟩ from rfl,hc,hx,ne_eq,not_false_eq_true,
          and_self,↓reduceIte]
        rw [← show z = D.addr ⟨j,c⟩ from rfl,hf,(selected _ _).resolve_left hx]
        ring
    · intro y _ hy
      change char u (join x y) * D.patch f j c (join x y) = 0
      simp [patch,show y ≠ D.addr ⟨j,c⟩ from hy]
    · simp
  rw [e,abs_mul,abs_mul,ha]
  rcases char_sign (parts n (span b) u).2 z with hh|hh <;> simp [hh]

end Book

end Route

end Many
end A57.Witness
end
