import A57.Boundary.Factors

/-!
# Total number of labelled graphs, without remembering marks

At each word, sum the reciprocal marking counts over the successful
subgroups. Multiply the resulting sum over words by n factorial.
-/
set_option autoImplicit false
noncomputable section
namespace A57.Boundary
open Matrix Finset SpectralMixing
open scoped Classical Nat
variable {V : Type*} [Fintype V]

def Data.contribution (D : Data V) : ℚ := ∑ H : ↥D.survivors, (D.extension H).factor

def discounts (w : Word V) : ℚ :=
  if h : ∃ D : Data V, D.record = decode w then h.choose.contribution else 0

def labelledTotal (V : Type*) [Fintype V] : ℚ := (Fintype.card V)! * ∑ w : Word V, discounts w

namespace Labelled

theorem decode_inj : Function.Injective (decode (V := V)) := by
  intro w u he
  funext k p q
  apply Fin.ext
  apply Nat.cast_injective (R := ℝ)
  exact congrFun (congrFun (congrFun he k) p) q

variable [DecidableEq V]

def record (x : Object V) := walkRecord (pair x).1 (pair x).2

def fibre (w : Index V → Port → Port → ℝ) : Finset (Object V) := univ.filter fun x => record x = w

theorem exists_record (x : Object V) : ∃ D : Data V, D.Bounded ∧ record x = D.record := by
  rcases x with ⟨⟨G,hc,hr⟩,p,hp⟩
  let _ := hc.nonempty
  rw [timeAverage_eq] at hr
  obtain ⟨R,hs,_⟩ := (modes (adjacency_hermitian G)).exists_split hr
  obtain ⟨D,E,e,he,hz,hl⟩ := Recovery.recover_at R hc hs p hp
  have eq : E.matrix e = G.adjMatrix ℝ := by
    rw [Extension.matrix,he,hz]
    exact R.decomp.symm
  refine ⟨D,E.bounded e,?_⟩
  change walkRecord (G.adjMatrix ℝ) p = D.record
  rw [← E.records e,eq,hl]

theorem split (V : Type*) [Fintype V] [DecidableEq V] :
    ∑ x : Object V, weight x = ∑ w : Word V, ∑ x ∈ fibre (decode w), weight x := by
  simp only [fibre,sum_filter]
  rw [sum_comm (f := fun w x => if record x = decode w then weight x else 0)]
  refine sum_congr rfl fun x _ => ?_
  obtain ⟨D,⟨u,hu⟩,hx⟩ := exists_record x
  rw [hx,hu]
  simp [decode_inj.eq_iff]

variable (D : Data V)

def fromChoice (s : D.Choices) : Object V :=
  let E := D.extension s.1
  ⟨⟨E.graph s.2,E.connected s.2,E.rank s.2⟩,E.label s.2,E.marked s.2⟩

theorem pair_from (s : D.Choices) : pair (fromChoice D s) = D.output s := by
  unfold fromChoice pair Data.output
  dsimp only
  rw [Extension.adjacency]

theorem from_iff (x : Object V) :
    x ∈ fibre D.record ↔ ∃ s, fromChoice D s = x := by
  rw [fibre,mem_filter,and_iff_right (mem_univ _)]
  constructor
  · intro h
    have hm : pair x ∈ marked D.record :=
      ⟨h,x.1.val,rfl,x.1.property.1,x.1.property.2,x.2.property⟩
    obtain ⟨s,hs⟩ := D.everything _ hm
    exact ⟨s,pair_injective ((pair_from D s).trans hs)⟩
  · rintro ⟨s,rfl⟩
    rw [record,pair_from]
    exact (D.produces s).1

theorem factor_from (s : D.Choices) : weight (fromChoice D s) = (D.extension s.1).factor := by
  change (Nat.card (Markings (timeAverage ((D.extension s.1).graph s.2))) : ℚ)⁻¹ = _
  rw [Extension.markings]
  rfl

theorem sum_fibre : ∑ x ∈ fibre D.record, weight x =
    (Fintype.card V)! * D.contribution := by
  let (H : ↥D.survivors) : Fintype ↥(D.extension H).shell := Fintype.ofFinite _
  have key : ∑ s : D.Choices, (D.extension s.1).factor = ∑ x ∈ fibre D.record, weight x := by
    refine sum_bij (fun s _ => fromChoice D s)
      (fun s _ => (from_iff D _).mpr ⟨s,rfl⟩) ?_ ?_ (fun s _ => (factor_from D s).symm)
    · intro a _ b _ h
      apply D.unique_output
      rw [← pair_from,← pair_from,h]
    · intro x hx
      obtain ⟨s,hs⟩ := (from_iff D x).mp hx
      exact ⟨s,mem_univ _,hs⟩
  rw [← key,Fintype.sum_sigma,Data.contribution,Finset.mul_sum]
  refine sum_congr rfl fun H _ => ?_
  obtain ⟨e⟩ := (D.extension H).full_iff.mp (D.full H)
  change ∑ _e : V ≃ ↥(D.extension H).shell, (D.extension H).factor = _
  rw [sum_const,card_univ,nsmul_eq_mul,Fintype.card_equiv e]

theorem at_word (w : Word V) :
    ∑ x ∈ fibre (decode w), weight x = (Fintype.card V)! * discounts w := by
  unfold discounts
  split
  next h =>
    exact (congrArg (fun u => ∑ x ∈ fibre u, weight x) h.choose_spec.symm).trans
      (sum_fibre h.choose)
  next h =>
    have hem : fibre (decode w) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro x hx
      obtain ⟨F,_,he⟩ := exists_record x
      exact h ⟨F,he.symm.trans (mem_filter.mp hx).2⟩
    rw [hem,sum_empty,mul_zero]

theorem independent (w : Word V) (h : D.record = decode w) :
    discounts w = D.contribution := by
  apply mul_left_cancel₀ (show ((Fintype.card V)! : ℚ) ≠ 0 by positivity)
  rw [← at_word,← h,sum_fibre]

end Labelled

/-- Distinct labelled graphs after forgetting the ordered marks.
The right-hand side uses only the shell sizes at the two ends. -/
theorem labelled_graphs (V : Type*) [Fintype V] [DecidableEq V] :
    (Nat.card (Layers.Target V) : ℚ) = labelledTotal V := by
  rw [← Labelled.total,Labelled.split,labelledTotal,Finset.mul_sum]
  exact sum_congr rfl fun w _ => Labelled.at_word w

end A57.Boundary
end
