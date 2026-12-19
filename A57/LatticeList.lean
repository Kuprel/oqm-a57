import A57.Structural

/-!
# A finite list for any fixed frame

Keep only distinct partial sums. Each incoming vector can be added exactly
when it has zero inner product with the partial sum. Every intermediate
list has at most 2^(n-2) entries after the rational frame checks.
-/

set_option autoImplicit false
noncomputable section
namespace A57
open Matrix Finset
open scoped Classical

namespace Marked
variable {I : Type*} [Fintype I]

def accumulate : List (I → ℝ) → Finset (I → ℝ)
  | [] => {0}
  | a :: l =>
      let t := accumulate l
      t ∪ (t.filter (fun y => a ⬝ᵥ y = 0)).image (fun y => a+y)

variable {D : Marked I}

theorem accumulate_sound {l : List (I → ℝ)} (hl : ∀ a ∈ l, D.Atom a)
    {x : I → ℝ} (hx : x ∈ accumulate l) : D.Nearest x := by
  induction l generalizing x with
  | nil =>
    simp only [accumulate,mem_singleton] at hx
    subst x
    simp [Nearest]
  | cons a l ih =>
    have tl : ∀ a ∈ l, D.Atom a := fun b hb => hl b (List.mem_cons_of_mem a hb)
    rw [accumulate] at hx
    rcases mem_union.mp hx with h|h
    · exact ih tl h
    · obtain ⟨y,hy,rfl⟩ := mem_image.mp h
      obtain ⟨hm,ho⟩ := mem_filter.mp hy
      exact (hl a List.mem_cons_self).1.add (ih tl hm) ho

theorem accumulate_complete (l : List (I → ℝ))
    {s : Finset (I → ℝ)} (hs : D.Clique s) (hl : ∀ a ∈ s, a ∈ l) :
    (∑ x ∈ s, x) ∈ accumulate l := by
  induction l generalizing s with
  | nil =>
    have he : s = ∅ := eq_empty_iff_forall_notMem.mpr (fun x h => by simpa using hl x h)
    simp [he,accumulate]
  | cons a l ih =>
    rw [accumulate]
    apply mem_union.mpr
    by_cases ha : a ∈ s
    · right
      have hm : D.Clique (s.erase a) :=
        ⟨fun x hx => hs.1 x (mem_of_mem_erase hx), hs.2.mono (fun _ h => mem_of_mem_erase h)⟩
      have ht : ∀ x ∈ s.erase a, x ∈ l := by
        intro x hx
        exact (List.mem_cons.mp (hl x (mem_of_mem_erase hx))).resolve_left (mem_erase.mp hx).1
      refine mem_image.mpr ⟨_,mem_filter.mpr ⟨ih hm ht,?_⟩, add_sum_erase s (fun i => i) ha⟩
      rw [dotProduct_sum]
      exact sum_eq_zero fun i hi =>
        hs.2 ha (mem_of_mem_erase hi) (Ne.symm (mem_erase.mp hi).1)
    · left
      exact ih hs (fun x hx => (List.mem_cons.mp (hl x hx)).resolve_left
        (fun h => ha (h ▸ hx)))

end Marked

namespace Order
open SpectralMixing SpectralMixing.Layers
variable {V : Type*} [Fintype V] [DecidableEq V] {Q : Matrix V V ℝ}
variable (hq : Qᵀ * Q = 1)

include hq in
theorem form_injective : Function.Injective (form Q) := by
  have recover (z : V → ℝ) : Qᵀ * form Q z * Q = diagonal z := by
    change Qᵀ * (Q * diagonal z * Qᵀ) * Q = _
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,hq,one_mul,Matrix.mul_assoc,hq,mul_one]
  intro x y he
  exact diagonal_injective (by rw [← recover x,he,recover])

theorem points_finite : {z | (geometry hq).Nearest z}.Finite := by
  let f : {z | (geometry hq).Nearest z} → V → V → Bool :=
    fun x u v => decide (form Q x.val u v = 1)
  apply Set.finite_coe_iff.mp
  refine Finite.of_injective f ?_
  intro x y h
  apply Subtype.ext
  apply form_injective hq
  ext u v
  have hx := ((clique_iff hq x.val).mp (Marked.assembly.mpr x.property)).2 u v
  have hy := ((clique_iff hq y.val).mp (Marked.assembly.mpr y.property)).2 u v
  have e := congrFun (congrFun h u) v
  rcases hx with hx|hx <;> rcases hy with hy|hy <;> simp [f,hx,hy] at e ⊢

def atoms : Finset (V → ℝ) :=
  (points_finite hq).toFinset.filter (geometry hq).Leader

theorem mem_atoms (x : V → ℝ) : x ∈ atoms hq ↔ (geometry hq).Atom x := by
  simp [atoms,Marked.Atom]

def cell : Finset (V → ℝ) := Marked.accumulate (atoms hq).toList

theorem mem_cell (x : V → ℝ) : x ∈ cell hq ↔ (geometry hq).Built x := by
  constructor
  · intro hx
    exact Marked.assembly.mpr (Marked.accumulate_sound
      (l := (atoms hq).toList) (fun a ha => (mem_atoms hq a).mp (mem_toList.mp ha)) hx)
  · rintro ⟨s,hs,rfl⟩
    exact Marked.accumulate_complete _ hs
      (fun a ha => mem_toList.mpr ((mem_atoms hq a).mpr (hs.1 a ha)))

def family : Finset (V → ℝ) :=
  if Shape Q then (cell hq).filter (fun z => collision Q z ≠ 0) else ∅

theorem mem_family (x : V → ℝ) : x ∈ family hq ↔ Selects hq x := by
  by_cases h : Shape Q <;> simp [family,h,Selects,mem_cell]

theorem count_positive :
    0 < (family hq).card ↔
      ∃ (G : SimpleGraph V) (D : Modes (G.adjMatrix ℝ)),
        G.Connected ∧ (timeAverage G).rank = 2 ∧ D.Split ∧ D.Q = Q := by
  rw [← occurrence Q hq,card_pos]
  constructor
  · rintro ⟨z,hz⟩
    obtain ⟨h,⟨s,hc,he⟩,hne⟩ := (mem_family hq z).mp hz
    exact ⟨h,s,hc,by rw [he]; exact hne⟩
  · rintro ⟨h,s,hc,hne⟩
    exact ⟨_,(mem_family hq _).mpr ⟨h,⟨s,hc,rfl⟩,hne⟩⟩

def matrices : Finset (Matrix V V ℝ) := (family hq).image (form Q)

theorem count_exact : (matrices hq).card = (family hq).card :=
  card_image_of_injective _ (form_injective hq)

theorem list_outputs (M : Matrix V V ℝ) :
    M ∈ matrices hq ↔ ∃ (G : SimpleGraph V) (D : Modes (G.adjMatrix ℝ)),
      G.adjMatrix ℝ = M ∧ G.Connected ∧ (timeAverage G).rank = 2 ∧ D.Split ∧ D.Q = Q := by
  rw [matrices,mem_image]
  constructor
  · rintro ⟨z,hz,rfl⟩
    have h := (mem_family hq z).mp hz
    obtain ⟨hc,hr,D,hs,heq,_⟩ := realizes h (matrix_draw h)
    exact ⟨draw h,D,(matrix_draw h).symm,hc,hr,hs,heq⟩
  · rintro ⟨G,D,rfl,hc,hr,hs,rfl⟩
    exact ⟨D.energy,(mem_family D.cols _).mpr (selects_of_split D hs hc hr),D.decomp.symm⟩

/-- Bound the size of any collection of distinct nearest points, including
partial lists. The chart is used only in the proof of the bound. -/
theorem width {s : Finset (V → ℝ)} (hp : Shape Q)
    (hb : integralPart (space Q) = space Q) (hs : ∀ z ∈ s, (geometry hq).Nearest z) :
    s.card ≤ 2 ^ (Fintype.card V - 2) := by
  obtain ⟨a,b,hl⟩ := hp.line
  obtain ⟨U,hU,he,_,_⟩ := (full_space hq).coordinates hl (mem_spaces hb)
  let read : (V → ℝ) → U.Bits :=
    fun x e => decide (form Q x e.val.1 e.val.2 = 1)
  have inj : Set.InjOn read (↑s : Set (V → ℝ)) := by
    intro x hx y hy eq
    have px := (clique_iff hq x).mp (hs x hx).built
    have py := (clique_iff hq y).mp (hs y hy).built
    have mem (z : V → ℝ) : form Q z ∈ U.S := he.symm ▸ (show form Q z ∈ space Q from ⟨z,rfl⟩)
    apply form_injective hq
    apply congrArg Subtype.val (show (⟨_,mem x⟩ : U.S) = ⟨_,mem y⟩ from ?_)
    apply hU.independent
    funext e
    change form Q x e.val.1 e.val.2 = form Q y e.val.1 e.val.2
    by_cases h : e.val ∈ U.fixed
    · have d : e.val.1 = e.val.2 := by
        simp only [Table.fixed,mem_insert,mem_singleton] at h
        rcases h with h|h <;> rw [h]
      rw [d,px.1,py.1]
    · have same := congrFun eq ⟨e.val,mem_sdiff.mpr ⟨e.property,h⟩⟩
      rcases px.2 e.val.1 e.val.2 with p|p <;> rcases py.2 e.val.1 e.val.2 with q|q <;>
        simp [read,p,q] at same ⊢
  rw [← hU.word_count, ← card_image_iff.mpr inj]
  exact card_le_univ _

end Order
end A57
end
