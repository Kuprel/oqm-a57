import A57.Search.Differences

/-!
# Conditioning outside one or four blocks of coordinates

A block is usable if two differences that agree off it and at the
exceptional entries must agree on the block too. The bound is independent
of the positions of those entries in the blocks.
-/

set_option autoImplicit false
noncomputable section
namespace A57.Search
open Finset
open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

def rigid (s : Finset (V → Bool)) (t I : Finset V) : Prop :=
  ∀ a ∈ s, ∀ b ∈ s, ∀ c ∈ s, ∀ d ∈ s,
    (∀ u, u ∉ I ∨ u ∈ t → diff (a u) (b u) = diff (c u) (d u)) →
      ∀ u, diff (a u) (b u) = diff (c u) (d u)

def cut (I : Finset V) (a : V → Bool) (i : ↥I) := a i.val

def outside (t I : Finset V) := (univ \ I) ∪ t

omit [Fintype V] [DecidableEq V] in
theorem cut_eq {I : Finset V} {a b : V → Bool} (h : cut I a = cut I b)
    {u : V} (hu : u ∈ I) : a u = b u := congrFun h ⟨u,hu⟩

theorem outside_eq {t I : Finset V} {a b : V → Bool}
    (h : cut (outside t I) a = cut (outside t I) b)
    {u : V} (hu : u ∉ I ∨ u ∈ t) : a u = b u :=
  cut_eq h (by simpa [outside] using hu)

theorem outside_size (t I : Finset V) :
    (outside t I).card ≤ Fintype.card V - I.card + t.card := by
  apply (card_union_le _ _).trans
  rw [card_sdiff_of_subset (subset_univ I),card_univ]

theorem one_block {s : Finset (V → Bool)} {t I : Finset V} (h : rigid s t I) :
    s.card ≤ 2 ^ (Fintype.card V - I.card + t.card) := by
  have hi : Function.Injective (fun a : ↥s => cut (outside t I) a.val) := by
    intro a b he
    have e := h a.val a.property b.val b.property b.val b.property b.val b.property
      (fun u hu => by rw [outside_eq he hu])
    apply Subtype.ext
    funext u
    specialize e u
    unfold diff at e
    cases ha : a.val u <;> cases hb : b.val u <;> simp_all only [value,sub_self,
      Bool.false_eq_true,↓reduceIte] <;> norm_num at e
  apply le_trans _ (Nat.pow_le_pow_right (by decide : 0 < 2) (outside_size t I))
  simpa only [Fintype.card_coe,Fintype.card_fun,Fintype.card_bool] using
    Fintype.card_le_of_injective _ hi

variable {s : Finset (V → Bool)} {t I J K L : Finset V}

def take (s : Finset (V → Bool)) (I : Finset V) (a : ↥s) := cut I a.val

omit [Fintype V] in
theorem pairs_of_rigid (hi : rigid s t I)
    (fix : ∀ a b : ↥s, ∀ u, (u ∉ I ∧ u ∉ J ∧ u ∉ K ∧ u ∉ L) ∨ u ∈ t → a.val u = b.val u) :
    Pairs (take s I) (take s J) (both (take s K) (take s L)) := by
  intro a b c d he hf ha hb i
  simp only [both,Prod.mk.injEq,take] at he hf
  apply hi _ a.property _ b.property _ c.property _ d.property _ i.val
  intro u hu
  by_cases ht : u ∈ t
  · rw [fix a b _ (Or.inr ht),fix c d _ (Or.inr ht)]
    simp [diff]
  by_cases hj : u ∈ J
  · rw [cut_eq ha hj,cut_eq hb hj]
  by_cases hk : u ∈ K
  · rw [cut_eq he.1 hk,cut_eq hf.1 hk]
    simp [diff]
  by_cases hl : u ∈ L
  · rw [cut_eq he.2 hl,cut_eq hf.2 hl]
    simp [diff]
  have h : (u ∉ I ∧ u ∉ J ∧ u ∉ K ∧ u ∉ L) ∨ u ∈ t := Or.inl ⟨hu.resolve_right ht,hj,hk,hl⟩
  rw [fix a b _ h,fix c d _ h]
  simp [diff]

omit [Fintype V] [DecidableEq V] in
theorem rigid.subset {s' : Finset (V → Bool)} (h : rigid s t I) (hs : s' ⊆ s) :
    rigid s' t I := fun a ha b hb c hc d hd => h a (hs ha) b (hs hb) c (hs hc) d (hs hd)

omit [Fintype V] in
theorem slice_count (hi : rigid s t I) (hj : rigid s t J) (hk : rigid s t K) (hl : rigid s t L)
    (fix : ∀ a b : ↥s, ∀ u, (u ∉ I ∧ u ∉ J ∧ u ∉ K ∧ u ∉ L) ∨ u ∈ t → a.val u = b.val u)
    {r : ℕ} (h1 : I.card = r) (h2 : J.card = r) (h3 : K.card = r) (h4 : L.card = r) :
    s.card ≤ 6^r := by
  rw [← Fintype.card_coe]
  refine four_bound (take s I) (take s J) (take s K) (take s L) ?_
    (pairs_of_rigid hi fix) (pairs_of_rigid hj ?_) (pairs_of_rigid hk ?_)
    (pairs_of_rigid hl ?_) (by simpa using h1) (by simpa using h2) (by simpa using h3) (by simpa using h4)
  · intro a b ha hb hc hd
    refine Subtype.ext (funext fun u => ?_)
    by_cases h : u ∈ I
    · exact cut_eq ha h
    by_cases h' : u ∈ J
    · exact cut_eq hb h'
    by_cases h'' : u ∈ K
    · exact cut_eq hc h''
    by_cases h''' : u ∈ L
    · exact cut_eq hd h'''
    exact fix a b u (Or.inl ⟨h,h',h'',h'''⟩)
  all_goals
    intro a b u hu
    exact fix a b u (by tauto)

theorem four_blocks (hi : rigid s t I) (hj : rigid s t J) (hk : rigid s t K) (hl : rigid s t L)
    {r : ℕ} (h1 : I.card = r) (h2 : J.card = r) (h3 : K.card = r) (h4 : L.card = r)
    (hsize : (I ∪ J ∪ K ∪ L).card = 4*r) :
    s.card ≤ 2 ^ (Fintype.card V - 4*r + t.card) * 6^r := by
  let U := I ∪ J ∪ K ∪ L
  let T := outside t U
  have bound (x : ↥T → Bool) :
      (s.filter (fun a => cut T a = x)).card ≤ 6^r := by
    have hs := filter_subset (fun a => cut T a = x) s
    refine slice_count (hi.subset hs) (hj.subset hs) (hk.subset hs) (hl.subset hs)
      ?_ h1 h2 h3 h4
    intro a b u h
    have he := ((mem_filter.mp a.property).2).trans (mem_filter.mp b.property).2.symm
    apply outside_eq he
    simpa only [U,mem_union,not_or,and_assoc] using h
  have hc := card_eq_sum_card_fiberwise (s := s) (t := univ)
    (f := cut T) (fun _ _ => mem_univ _)
  rw [hc]
  apply (sum_le_sum (fun x _ => bound x)).trans
  rw [sum_const,smul_eq_mul,card_univ,Fintype.card_fun,Fintype.card_bool,Fintype.card_coe]
  apply Nat.mul_le_mul_right
  exact Nat.pow_le_pow_right (by decide : 0 < 2) ((outside_size _ _).trans (by rw [hsize]))

end A57.Search
end
