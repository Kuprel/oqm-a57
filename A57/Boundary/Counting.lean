import A57.Boundary.Compatibility

/-!
# Counting before construction

The top possible coefficient of a weighted independence polynomial
counts full extensions without multiplicity. For fixed coordinates
these are exactly the marked classes in Classification.
-/
set_option autoImplicit false
noncomputable section
namespace A57.Boundary.Data
open Matrix Finset
open scoped Classical
variable {V : Type*} [Fintype V] (D : Data V)

def keys : Finset D.Group := univ.image D.key

def support (H : AddSubgroup D.Group) : Finset D.Group := D.keys.filter (· ∈ H)

theorem positive {g : D.Group} (h : g ∈ D.keys) : 0 < D.weight g := by
  obtain ⟨x,hx,rfl⟩ := mem_image.mp h
  exact card_pos.mpr ⟨x,mem_filter.mpr ⟨hx,rfl⟩⟩

/-- A full subgroup is the annihilator of its occupied residues. -/
theorem annihilator (H : ↥D.survivors) (g : D.Group) :
    g ∈ H.val ↔ ∀ k ∈ D.support H.val, D.Perp k g := by
  have hH := ((D.survives _).mp H.property).1
  refine ⟨fun hg k hk => hH.isotropic _ (mem_filter.mp hk).2 _ hg,fun h => ?_⟩
  obtain ⟨y,rfl⟩ := QuotientAddGroup.mk'_surjective D.base g
  let E := D.extension H
  obtain ⟨e⟩ := E.full_iff.mp (D.full H)
  apply (D.lifted H.val y).mp
  change y.val ∈ E.L
  rw [E.integer_span e]
  intro v
  let x : ↥D.pool :=
    ⟨(e v).val,(D.mem_pool _).mpr ⟨E.in_dual (e v).property.1,(e v).property.2⟩⟩
  have hx : D.key x ∈ H.val := by
    rw [← D.code,E.member_iff]
    exact (e v).property.1
  have hxs : D.key x ∈ D.support H.val :=
    mem_filter.mpr ⟨mem_image.mpr ⟨x,mem_univ _,rfl⟩,hx⟩
  exact h _ hxs ⟨(e v).val,E.in_dual (e v).property.1⟩ y rfl rfl

theorem selfdual (H : ↥D.survivors) (g : D.Group) :
    g ∈ H.val ↔ ∀ k ∈ H.val, D.Perp k g :=
  ⟨fun hg _ hk => ((D.survives _).mp H.property).1.isotropic _ hk _ hg,
    fun h => (D.annihilator H g).mpr fun k hk => h k (mem_filter.mp hk).2⟩

theorem support_injective : Function.Injective fun H : ↥D.survivors => D.support H.val := by
  intro H K h
  apply Subtype.ext
  apply AddSubgroup.ext
  intro g
  rw [D.annihilator H,D.annihilator K,show D.support H.val = D.support K.val from h]

def terms (r : ℕ) : Finset (Finset D.Group) :=
  D.keys.powerset.filter fun S => D.Independent S ∧ ∑ g ∈ S, D.weight g = r

def coeff (r : ℕ) : ℕ := (D.terms r).card

theorem supports (S : Finset D.Group) (hs : S ⊆ D.keys) :
    S ⊆ D.support (D.generated S) :=
  fun _ hx => mem_filter.mpr ⟨hs hx,D.generator hx⟩

theorem term_bound {r : ℕ} {S : Finset D.Group} (h : S ∈ D.terms r) :
    r ≤ D.mass (D.generated S) ∧ D.mass (D.generated S) ≤ Fintype.card V := by
  obtain ⟨hs,hi,rfl⟩ := mem_filter.mp h
  exact ⟨sum_le_sum_of_subset_of_nonneg (D.supports S (mem_powerset.mp hs))
    (fun _ _ _ => Nat.zero_le _),D.size_bound _ (D.generate hi)⟩

theorem degree_bound {r : ℕ} (h : Fintype.card V < r) : D.coeff r = 0 := by
  apply card_eq_zero.mpr
  apply eq_empty_iff_forall_notMem.mpr
  intro S hs
  exact h.not_ge ((D.term_bound hs).1.trans (D.term_bound hs).2)

theorem top (H : ↥D.survivors) : D.support H.val ∈ D.terms (Fintype.card V) := by
  have h := (D.survives _).mp H.property
  exact mem_filter.mpr ⟨mem_powerset.mpr (filter_subset _ _),
    D.independent_of_subset h.1 (fun _ hx => (mem_filter.mp hx).2),h.2⟩

theorem realize_term {S : Finset D.Group} (h : S ∈ D.terms (Fintype.card V)) :
    ∃ H : ↥D.survivors, D.support H.val = S := by
  have hn := D.term_bound h
  obtain ⟨hs,hi,he⟩ := mem_filter.mp h
  let H : ↥D.survivors := ⟨D.generated S,
    (D.survives _).mpr ⟨D.generate hi,le_antisymm hn.2 hn.1⟩⟩
  have sub : S ⊆ D.support H.val := D.supports S (mem_powerset.mp hs)
  refine ⟨H,Subset.antisymm ?_ sub⟩
  intro g hg
  by_contra hgs
  have hp := D.positive (mem_filter.mp hg).1
  have hl : ∑ x ∈ insert g S, D.weight x ≤ D.mass (D.generated S) :=
    sum_le_sum_of_subset_of_nonneg (insert_subset hg sub) (fun _ _ _ => Nat.zero_le _)
  rw [sum_insert hgs,he] at hl
  omega

/-- Top-degree terms and surviving subgroups correspond one to one. -/
theorem count : D.coeff (Fintype.card V) = D.survivors.card := by
  let f : ↥D.survivors → ↥(D.terms (Fintype.card V)) :=
    fun H => ⟨D.support H.val,D.top H⟩
  have hi : Function.Injective f :=
    fun _ _ h => D.support_injective (congrArg Subtype.val h)
  have hs : Function.Surjective f := by
    intro S
    obtain ⟨H,he⟩ := D.realize_term S.property
    exact ⟨H,Subtype.ext he⟩
  simpa only [Fintype.card_coe,coeff] using (Fintype.card_congr (Equiv.ofBijective f ⟨hi,hs⟩)).symm

end A57.Boundary.Data
end
