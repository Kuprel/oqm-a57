import A57.Boundary.Counting
import A57.Boundary.Transfer

/-!
# The marked enumeration at a prescribed moment word

For the specified walk counts every labelled marked graph has a unique
subgroup and a unique labelling. Each subgroup contributes n! labelled
objects. Its class is independent of the chosen spectral coordinates.
-/
set_option autoImplicit false
noncomputable section
namespace A57.Boundary
open Matrix Finset SpectralMixing
open scoped Classical Nat
variable {V : Type*} [Fintype V] [DecidableEq V]

def probeSet (p : Bool → V) : Port → Finset V
  | none => univ
  | some b => {p b}

def walkRecord (M : Matrix V V ℝ) (p : Bool → V) (k : Index V) (i j : Port) : ℝ :=
  ∑ u ∈ probeSet p i, ∑ v ∈ probeSet p j, (M ^ k.val) u v

theorem Extension.records {D : Data V} (E : Extension D) (e : V ≃ ↥E.shell) :
    walkRecord (E.matrix e) (E.label e) = D.record := by
  have h : probeSet (E.label e) = E.block e := by
    funext p
    rcases p with _|(_|_) <;> rfl
  funext k i j
  rw [walkRecord,E.adjacency,h]
  exact (E.walks e k.val i j).symm

abbrev Pair (V : Type*) := Matrix V V ℝ × (Bool → V)

def marked (w : Index V → Port → Port → ℝ) : Set (Pair V) :=
  {x | walkRecord x.1 x.2 = w ∧
    ∃ G : SimpleGraph V, G.adjMatrix ℝ = x.1 ∧ G.Connected ∧
      (timeAverage G).rank = 2 ∧ Endpoints (timeAverage G) x.2}

namespace Data
variable (D : Data V)

abbrev Choices := (H : ↥D.survivors) × (V ≃ ↥(D.extension H).shell)

def output (s : D.Choices) : Pair V :=
  ((D.extension s.1).matrix s.2,(D.extension s.1).label s.2)

theorem unique_output : Function.Injective D.output := by
  rintro ⟨H,e⟩ ⟨K,f⟩ eq
  obtain ⟨hm,hp⟩ := Prod.mk.inj eq
  have same := Extension.unique_code _ _ e f hm hp
  rw [D.code,D.code] at same
  obtain rfl : H = K := Subtype.ext same
  rw [show e = f from Extension.unique_label _ e f hm hp]

theorem produces (s : D.Choices) : D.output s ∈ marked D.record := by
  let E := D.extension s.1
  exact ⟨E.records s.2,E.graph s.2,(E.adjacency s.2).symm,E.connected s.2,E.rank s.2,
    E.marked s.2⟩

theorem everything (x : Pair V) (h : x ∈ marked D.record) : ∃ s, D.output s = x := by
  rcases x with ⟨M,p⟩
  change walkRecord M p = D.record ∧
    ∃ G : SimpleGraph V, G.adjMatrix ℝ = M ∧ G.Connected ∧
      (timeAverage G).rank = 2 ∧ Endpoints (timeAverage G) p at h
  obtain ⟨hw,G,rfl,hc,hr,hp⟩ := h
  let _ := hc.nonempty
  rw [timeAverage_eq] at hr
  obtain ⟨R,hs,_⟩ := (modes (adjacency_hermitian G)).exists_split hr
  obtain ⟨F,E,e,he,hz,hl⟩ := Recovery.recover_at R hc hs p hp
  have hm : E.matrix e = G.adjMatrix ℝ := by
    rw [Extension.matrix,he,hz]
    exact R.decomp.symm
  have hrecord : F.record = D.record := by rw [← E.records e,hm,hl,hw]
  obtain ⟨m⟩ := motion hrecord
  let B := m.push E
  let f := m.transfer E e
  let H : ↥D.survivors := ⟨B.code,B.survives.mpr (B.full_iff.mpr ⟨f⟩)⟩
  have hB : D.extension H = B := B.inverse
  suffices ∃ e' : V ≃ ↥(D.extension H).shell,
      (D.extension H).matrix e' = G.adjMatrix ℝ ∧ (D.extension H).label e' = p by
    obtain ⟨e',ha,hb⟩ := this
    exact ⟨⟨H,e'⟩,Prod.ext ha hb⟩
  rw [hB]
  exact ⟨f,(m.matrix E e).trans hm,(m.label E e).trans hl⟩

theorem bijection : Set.BijOn D.output Set.univ (marked D.record) :=
  ⟨fun s _ => D.produces s,D.unique_output.injOn,fun x hx => by
    obtain ⟨s,h⟩ := D.everything x hx
    exact ⟨s,Set.mem_univ _,h⟩⟩

theorem labelled : Nat.card ↥(marked D.record) =
    D.coeff (Fintype.card V) * (Fintype.card V)! := by
  have eq : Nat.card D.Choices = Nat.card ↥(marked D.record) := by
    let f : D.Choices → ↥(marked D.record) := fun s => ⟨D.output s,D.produces s⟩
    have hi : Function.Injective f := fun _ _ h => D.unique_output (congrArg Subtype.val h)
    have hs : Function.Surjective f := by
      intro x
      obtain ⟨s,h⟩ := D.everything x x.property
      exact ⟨s,Subtype.ext h⟩
    exact Nat.card_congr (Equiv.ofBijective _ ⟨hi,hs⟩)
  let (H : ↥D.survivors) : Fintype ↥(D.extension H).shell := Fintype.ofFinite _
  rw [← eq,Nat.card_eq_fintype_card,D.count]
  unfold Choices
  rw [Fintype.card_sigma]
  have he (H : ↥D.survivors) :
      Fintype.card (V ≃ ↥(D.extension H).shell) = (Fintype.card V)! := by
    obtain ⟨e⟩ := (D.extension H).full_iff.mp (D.full H)
    exact Fintype.card_equiv e
  simp only [he,sum_const,card_univ,Fintype.card_coe,smul_eq_mul]

theorem invariant (F : Data V) (h : D.record = F.record) :
    D.coeff (Fintype.card V) = F.coeff (Fintype.card V) := by
  have e := D.labelled
  rw [h,F.labelled] at e
  exact Nat.eq_of_mul_eq_mul_right (Nat.factorial_pos _) e.symm

end Data
end A57.Boundary
end
