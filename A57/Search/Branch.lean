import A57.Search.Pivots

/-!
# A uniform estimate for extensions of a prefix

Each new column has prescribed magnitudes and a fixed sign on the
zero entries. Its inner products with all earlier columns are band.
The fifteenth power in the bound avoids any logarithmic rounding.
-/

set_option autoImplicit false
noncomputable section
namespace A57.Search
open Finset Matrix
open scoped Classical
variable {J V : Type*} [Fintype J] [Fintype V] [DecidableEq J] [DecidableEq V]
  {w : V → J → ℝ} {a ε : ℝ} {m : V → ℝ} {s : Finset (V → Bool)} {B : Finset V}

def signAt (s : V → Bool) (m : V → ℝ) (u : V) : ℝ := (value (s u) : ℝ)*m u

def band (m : V → ℝ) (a : ℝ) : Finset V :=
  univ.filter (fun u => m u ≠ 0 ∧ m u < a)

def fits (w : V → J → ℝ) (m : V → ℝ) (ε : ℝ) (s : Finset (V → Bool)) : Prop :=
  ∀ x ∈ s, (∀ u, m u = 0 → x u = true) ∧ ∀ i, |∑ u, signAt x m u * w u i| ≤ ε

omit [Fintype J] [DecidableEq J] in
theorem Strong.rigid_block (h : Strong w a ε B) (hs : fits w m ε s) : rigid s (band m a) B := by
  intro x hx y hy z hz t ht ho
  let d (u : V) := diff (x u) (y u) - diff (z u) (t u)
  let c (u : V) := (d u : ℝ)*m u
  have hd (u : V) (hu : u ∉ B ∨ u ∈ band m a) : c u = 0 := by
    simp [c,d,ho _ hu]
  have gap (u : V) (_ : u ∈ B) : c u = 0 ∨ a ≤ |c u| := by
    by_cases hn : u ∈ band m a
    · exact Or.inl (hd u (Or.inr hn))
    by_cases hm : m u = 0
    · exact Or.inl (by simp [c,hm])
    by_cases hh : d u = 0
    · exact Or.inl (by simp [c,hh])
    have ha : a ≤ m u := le_of_not_gt (fun he => hn (mem_filter.mpr ⟨mem_univ _,hm,he⟩))
    have hh' : 1 ≤ |(d u:ℝ)| := by exact_mod_cast (Int.one_le_abs hh)
    right
    rw [show c u = (d u:ℝ)*m u from rfl,abs_mul]
    exact ha.trans ((le_abs_self _).trans (le_mul_of_one_le_left (abs_nonneg _) hh'))
  have low (i : J) : |∑ u ∈ B, c u*w u i| ≤ 4*ε := by
    let p (b : V → Bool) := ∑ u, signAt b m u*w u i
    have hh : ∑ u ∈ B, c u*w u i = p x - p y - (p z - p t) := by
      rw [sum_subset (subset_univ B) (fun u _ hn => by rw [hd u (Or.inl hn),zero_mul])]
      unfold p
      rw [← sum_sub_distrib,← sum_sub_distrib,← sum_sub_distrib]
      refine sum_congr rfl fun u _ => ?_
      simp only [c,d,diff,signAt,Int.cast_sub]
      ring
    rw [hh]
    have hb (b) (h : b ∈ s) : -ε ≤ p b ∧ p b ≤ ε := abs_le.mp ((hs b h).2 i)
    rw [abs_le]
    constructor <;> linarith [hb _ hx,hb _ hy,hb _ hz,hb _ ht]
  intro u
  by_cases hm : m u = 0
  · rw [(hs x hx).1 _ hm,(hs y hy).1 _ hm,(hs z hz).1 _ hm,(hs t ht).1 _ hm]
  by_cases hu : u ∈ B
  · have h0 := h c gap low u hu
    have e : (d u:ℝ) = 0 := (mul_eq_zero.mp h0).resolve_right hm
    exact sub_eq_zero.mp (show d u = 0 by exact_mod_cast e)
  · exact ho u (Or.inl hu)

theorem Test.ordinary (h : Test w a ε) (hs : fits w m ε s) :
    s.card ≤ 2^(Fintype.card V - Fintype.card J + (band m a).card) := by
  obtain ⟨I,hi,_,hI⟩ := h.pick (empty_budget w)
  rw [← hi]
  exact one_block (hI.rigid_block hs)

theorem Test.early (h : Test w a ε) (he : Early w) (hs : fits w m ε s) :
    s.card ≤ 2^(Fintype.card V - 4*bulk (Fintype.card J) + (band m a).card) *
      6^bulk (Fintype.card J) := by
  let r := bulk (Fintype.card J)
  obtain ⟨I,hi,_,hI⟩ := h.pick (he.budget (U := ∅) (by simp))
  obtain ⟨A,ha,hda,hA⟩ := h.pick (he.budget (U := I) (by omega))
  have h2 : (I ∪ A).card = 2*r := by rw [card_union_of_disjoint hda.symm,hi,ha,two_mul]
  obtain ⟨B,hb,hdb,hB⟩ := h.pick (he.budget (U := I ∪ A) (by omega))
  have h3 : (I ∪ A ∪ B).card = 3*r := by rw [card_union_of_disjoint hdb.symm]; omega
  obtain ⟨D,hd,hdd,hD⟩ := h.pick (he.budget (U := I ∪ A ∪ B) h3.le)
  exact four_blocks (hI.rigid_block hs) (hA.rigid_block hs) (hB.rigid_block hs)
    (hD.rigid_block hs) hi ha hb hd (by rw [card_union_of_disjoint hdd.symm]; omega)

theorem Test.extensions (h : Test w a ε) (hs : fits w m ε s) (b : ℕ)
    (he : Fintype.card J < b → Early w) :
    s.card^15 * 2^(15*Fintype.card J + if Fintype.card J < b then Fintype.card J else 0) ≤
      2^(15*(Fintype.card V + (band m a).card)) := by
  split
  next ok =>
    have h0 := (he ok).1
    have h1 := Nat.pow_le_pow_left (h.early (he ok) hs) 15
    apply (Nat.mul_le_mul_right _ h1).trans
    rw [mul_pow,← pow_mul,← pow_mul,show bulk (Fintype.card J)*15 =
      3*(5*bulk (Fintype.card J)) by omega, pow_mul 6]
    have h2 := Nat.pow_le_pow_left (by decide : 6^3 ≤ 2^8) (5*bulk (Fintype.card J))
    apply (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h2)).trans
    rw [← pow_mul,← pow_add,← pow_add]
    apply Nat.pow_le_pow_right (by decide)
    unfold bulk
    omega
  next =>
    apply (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (h.ordinary hs) 15)).trans
    rw [← pow_mul,← pow_add]
    apply Nat.pow_le_pow_right (by decide)
    have := h.size
    omega

end A57.Search
end
