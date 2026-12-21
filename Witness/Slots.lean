import Witness.Joint

/-!
# Placing the second sign

Each position receives a distinct address. The last label at width
three uses all eighteen spare bits. Other labels use at most sixteen.
-/
set_option autoImplicit false
noncomputable section
namespace A57.Witness
open Word Finset
namespace Double
variable {r c : ℕ}

theorem fits (hr : 23 ≤ r) : r ≤ 2^(r-18) := by
  induction r,hr using Nat.le_induction with
  | base => decide
  | succ r hr ih =>
    rw [show r+1-18 = r-18+1 by omega,pow_succ]
    omega

theorem hasAddress (hr : 23 ≤ r) : Nonempty (Fin r ↪ Word (r-18)) := by
  apply Function.Embedding.nonempty_of_card_le
  rw [Fintype.card_fin,Word.card]
  exact fits hr

def address (hr : 23 ≤ r) := (hasAddress hr).some

abbrev padding (i : Fin r) (l : Label c) := 18 - margin l - free (after i) l
abbrev width (i : Fin r) (l : Label c) := padding i l + (r-18 + margin l)

namespace Design
variable (B : Design r c)

include B in
theorem split_width (i : Fin r) (l : Label c) :
    r = free (after i) l + width i l := by
  have := B.length
  have := free_width B.short (after i) l
  unfold width padding
  omega

def target (i : Fin r) (l : Label c) : Word (width i l) :=
  join (join (leading (margin l) (key l)) (address B.length i)) (zero (padding i l))

def auxiliaryTerm (i : Fin r) (l : Label c) (x : Site r c) :=
  wrap i (B.split_width i l) (B.target i l) (secondaryMask l) x.1 * pulse (header l) x.2

theorem auxiliary_abs (i : Fin r) (l : Label c) (x : Site r c) :
    |B.auxiliaryTerm i l x| = pulse (B.target i l) (cut (B.split_width i l) x.1.1.2).1 *
      pulse (header l) x.2 := by
  rw [auxiliaryTerm,abs_mul,wrap_abs _ _ _ (secondaryMask_abs l)]
  unfold pulse
  split <;> split <;> simp

theorem location {i : Fin r} {l : Label c} {x : Site r c} (h : B.auxiliaryTerm i l x ≠ 0) :
    x.2 = header l ∧ leading (r-18 + margin l) x.1.1.2 =
      join (leading (margin l) (key l)) (address B.length i) := by
  rw [← abs_ne_zero,B.auxiliary_abs] at h
  have e := (mul_ne_zero_iff.mp h)
  constructor
  · by_contra hn
    simp [pulse,hn] at e
  · have he : (cut (B.split_width i l) x.1.1.2).1 = B.target i l := by
      by_contra hn
      simp [pulse,hn] at e
    rw [← leading_twice (show r-18 + margin l ≤ width i l by unfold width; omega) x.1.1.2,
      head_cut he,target,leading_join]

theorem located {i : Fin r} {l : Label c} {x : Site r c} (h : B.auxiliaryTerm i l x ≠ 0) :
    x.2 = header l ∧ allows l (leading 2 x.1.1.2) := by
  obtain ⟨hp,hz⟩ := B.location h
  refine ⟨hp,?_⟩
  by_cases he : margin l = 0
  · exact Or.inl he
  have hm : margin l = 2 := by unfold margin at *; split <;> simp_all
  right
  have hh := congrArg (leading (margin l)) hz
  rw [leading_twice (by omega),leading_join] at hh
  rw [hm] at hh
  have hu : ∀ z : Aux, leading 2 z = z := by decide
  exact hh.trans (hu _)

theorem unique_term {i j : Fin r} {l m : Label c} {x : Site r c}
    (h : B.auxiliaryTerm i l x ≠ 0) (g : B.auxiliaryTerm j m x ≠ 0) :
    i = j ∧ l = m := by
  obtain ⟨hp,hz⟩ := B.located h
  obtain ⟨hq,hw⟩ := B.located g
  have hl := B.label_inj hz hw (hp.symm.trans hq)
  subst m
  have e := (B.location h).2.symm.trans (B.location g).2
  have he := congrArg (parts (r-18) (margin l)) e
  simp only [parts_join,Prod.mk.injEq] at he
  exact ⟨(address B.length).injective he.2,rfl⟩

def secondary (x : Site r c) :=
  ∑ p : Fin r × Label c, B.auxiliaryTerm p.1 p.2 x

theorem term_exists {x : Site r c} (h : B.secondary x ≠ 0) :
    ∃ i l, B.auxiliaryTerm i l x ≠ 0 := by
  by_contra! hn
  simp [secondary,hn] at h

theorem abs_secondary (x : Site r c) :
    |B.secondary x| = ∑ p : Fin r × Label c, |B.auxiliaryTerm p.1 p.2 x| := by
  by_cases h : ∃ i l, B.auxiliaryTerm i l x ≠ 0
  · obtain ⟨i,l,h⟩ := h
    have e (p : Fin r × Label c) (_ : p ∈ univ) (hn : p ≠ (i,l)) :
        B.auxiliaryTerm p.1 p.2 x = 0 := by
      by_contra he
      exact hn (Prod.ext (B.unique_term he h).1 (B.unique_term he h).2)
    rw [secondary,sum_eq_single_of_mem (i,l) (mem_univ _) e,
      sum_eq_single_of_mem (i,l) (mem_univ _) (fun p hp hn => by rw [e p hp hn,abs_zero])]
  · push Not at h
    simp [secondary,h]

theorem secondary_ok (x : Site r c) : |B.secondary x| = 0 ∨ |B.secondary x| = 1 := by
  by_cases h : B.secondary x = 0
  · simp [h]
  right
  obtain ⟨i,l,h⟩ := B.term_exists h
  rw [secondary,sum_eq_single_of_mem (i,l) (mem_univ _)]
  · rw [← abs_ne_zero,B.auxiliary_abs] at h
    rw [B.auxiliary_abs]
    unfold pulse at *
    split at h <;> split at h <;> simp_all
  · intro p _ hn
    by_contra he
    exact hn (Prod.ext (B.unique_term he h).1 (B.unique_term he h).2)

end Design

end Double
end A57.Witness
end
