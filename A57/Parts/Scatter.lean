import A57.Parts.Color
import Mathlib.Combinatorics.Hall.Finite

/-!
# Reducing a failed marriage condition to an independent set
-/
set_option autoImplicit false
noncomputable section
namespace A57.Parts
open Finset Matrix
open scoped Classical

open SpectralMixing SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj] {D : Modes (G.adjMatrix ℝ)}
  {Y : Finset V} {i j u v : V}

def near (G : SimpleGraph V) [DecidableRel G.Adj] (X : Finset V) :=
  X.biUnion (fun u => G.neighborFinset u)

variable {X S : Finset V}

theorem reach (hu : u ∈ X) (h : G.Adj u v) : v ∈ near G X :=
  mem_biUnion.mpr ⟨u,hu,(G.mem_neighborFinset _ _).mpr h⟩

theorem reduce (h : (near G S).card < S.card) :
    ∃ X : Finset V, G.IsIndepSet X ∧ (near G X).card < X.card := by
  let T := near G S
  refine ⟨S \ T,?_,?_⟩
  · rw [isIndepSet_iff]
    intro u hu v hv _ he
    exact (mem_sdiff.mp hv).2 (reach (mem_sdiff.mp hu).1 he)
  have sub : near G (S \ T) ⊆ T \ S := by
    intro v hv
    obtain ⟨u,hu,e⟩ := mem_biUnion.mp hv
    have ha := (G.mem_neighborFinset _ _).mp e
    exact mem_sdiff.mpr ⟨reach (mem_sdiff.mp hu).1 ha,
      fun hh => (mem_sdiff.mp hu).2 (reach hh ha.symm)⟩
  have a := card_sdiff_add_card_inter S T
  have b := card_sdiff_add_card_inter T S
  rw [inter_comm T S] at b
  change T.card < S.card at h
  exact (card_le_card sub).trans_lt (by omega)

theorem disjoint_near (hi : G.IsIndepSet X) : near G X ⊆ Xᶜ := by
  intro v hv
  obtain ⟨u,hu,e⟩ := mem_biUnion.mp hv
  have ha := (G.mem_neighborFinset _ _).mp e
  exact mem_compl.mpr fun h => ((isIndepSet_iff G).mp hi) hu h ha.ne ha

theorem degree_sum (G : SimpleGraph V) [DecidableRel G.Adj] (X : Finset V) :
    (∑ u ∈ X, G.degree u) ≤ ∑ v ∈ near G X, G.degree v := by
  have h (u : V) : G.degree u = ∑ v, if G.Adj u v then 1 else 0 := by
    rw [← G.card_neighborFinset_eq_degree,neighborFinset_eq_filter,← sum_filter]
    simp
  have eq (u) (hu : u ∈ X) :
      G.degree u = ∑ v ∈ near G X, if G.Adj u v then 1 else 0 := by
    rw [h]
    exact (sum_subset (subset_univ _) (fun v _ hv =>
      if_neg (fun e => hv (reach hu e)))).symm
  rw [sum_congr rfl eq,sum_comm]
  refine sum_le_sum fun v _ => ?_
  rw [h]
  simp only [adj_comm (v := v)]
  exact sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)

theorem unequal (hc : G.Connected) (hn : 1 < Fintype.card V)
    (h : (near G X).card < X.card) : ∃ x y, G.degree x ≠ G.degree y := by
  let _ := Fintype.one_lt_card_iff_nontrivial.mp hn
  obtain ⟨y⟩ := hc.nonempty
  by_contra! he
  have hh := degree_sum G X
  simp only [fun x => he x y,sum_const,smul_eq_mul] at hh
  exact (Nat.mul_lt_mul_of_pos_right h (hc.preconnected.degree_pos_of_nontrivial y)).not_ge hh

theorem cover (h : ∀ X : Finset V, X.card ≤ (near G X).card) :
    ∃ e : Equiv.Perm V, ∀ u, G.Adj u (e u) := by
  obtain ⟨f,hf,he⟩ := (all_card_le_biUnion_card_iff_existsInjective'
    (t := fun u => G.neighborFinset u)).mp h
  exact ⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf,rfl⟩),
    fun u => (G.mem_neighborFinset _ _).mp (he u)⟩

end A57.Parts
end
