import A57.Structure
import A57.Boundary.Forgetting
import A57.Boundary.TableCopies

/-!
# Rank two from a bounded table of walks

At a prescribed integer word, the top coefficient counts the marked
isomorphism classes. The factor n! counts all labellings, including the
ordered pair of endpoints. An empty fibre contributes zero. At a fixed
order, a finite sum detects existence without constructing any graph.
For the unmarked classifications see unmarked_bijection, unmarked_count,
automorphism_count and labelled_graphs in the imported modules.
-/
set_option autoImplicit false
noncomputable section
namespace A57.Boundary
open Matrix Finset SpectralMixing Filter Topology
open scoped Classical Nat
variable {V : Type*} [Fintype V]

def multiplicity (w : Word V) : ℕ :=
  if h : ∃ D : Data V, D.record = decode w then h.choose.coeff (Fintype.card V) else 0

theorem multiplicity_eq (w : Word V) (D : Data V) (h : D.record = decode w) :
    multiplicity w = D.coeff (Fintype.card V) := by
  have hs : ∃ F : Data V, F.record = decode w := ⟨D,h⟩
  rw [multiplicity,dif_pos hs]
  exact Data.invariant _ D (hs.choose_spec.trans h.symm)

def number (V : Type*) [Fintype V] : ℕ := ∑ w : Word V, multiplicity w

theorem positive_iff (V : Type*) [Fintype V] :
    0 < number V ↔ (productive V).Nonempty := by
  rw [number,sum_pos_iff_of_nonneg (fun _ _ => Nat.zero_le _)]
  constructor
  · rintro ⟨w,_,hw⟩
    unfold multiplicity at hw
    split at hw
    next h =>
      rw [Data.count] at hw
      exact ⟨h.choose,mem_filter.mpr ⟨Data.in_list _ |>.mpr ⟨w,h.choose_spec⟩,card_pos.mp hw⟩⟩
    next => exact (Nat.lt_irrefl 0 hw).elim
  · rintro ⟨D,hD⟩
    obtain ⟨hd,hp⟩ := mem_filter.mp hD
    obtain ⟨w,hw⟩ := D.in_list.mp hd
    refine ⟨w,mem_univ _,?_⟩
    rw [multiplicity_eq w D hw,D.count]
    exact card_pos.mpr hp

variable [DecidableEq V]

/-- Number of labelled matrices with a prescribed ordered pair of marked
vertices included in the data of each object. -/
theorem labelled_count (w : Word V) :
    Nat.card ↥(marked (decode w)) = multiplicity w * (Fintype.card V)! := by
  by_cases h : ∃ D : Data V, D.record = decode w
  · obtain ⟨D,he⟩ := h
    rw [multiplicity_eq w D he,← he,D.labelled]
  have hem : IsEmpty ↥(marked (decode w)) := by
    constructor
    rintro ⟨⟨M,p⟩,hm⟩
    change walkRecord M p = decode w ∧
      ∃ G : SimpleGraph V, G.adjMatrix ℝ = M ∧ G.Connected ∧
        (timeAverage G).rank = 2 ∧ Endpoints (timeAverage G) p at hm
    obtain ⟨hw,G,rfl,hc,hr,hp⟩ := hm
    let _ := hc.nonempty
    rw [timeAverage_eq] at hr
    obtain ⟨R,hs,_⟩ := (modes (adjacency_hermitian G)).exists_split hr
    obtain ⟨F,E,e,he,hz,hl⟩ := Recovery.recover_at R hc hs p hp
    have eq : E.matrix e = G.adjMatrix ℝ := by
      rw [Extension.matrix,he,hz]
      exact R.decomp.symm
    apply h
    exact ⟨F,by rw [← E.records e,eq,hl,hw]⟩
  rw [Nat.card_of_isEmpty,multiplicity,dif_neg h,zero_mul]

/-- The order criterion has no input beyond the finite index type. -/
theorem criterion (V : Type*) [Fintype V] [DecidableEq V] :
    0 < number V ↔
      ∃ G : SimpleGraph V, G.Connected ∧
        ∃! B : Matrix V V ℝ, (∀ u v, Tendsto (fun T : ℝ =>
          (∫ t in 0..T, ‖NormedSpace.exp (((t : ℂ) * Complex.I) • G.adjMatrix ℂ) u v‖ ^ 2) / T)
          atTop (𝓝 (B u v))) ∧ B.rank = 2 := (positive_iff V).trans (orders V)

end A57.Boundary
end
