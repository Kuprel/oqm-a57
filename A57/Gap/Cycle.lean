import A57.Gap.Twins

/-!
# Identifying the exceptional graph

Connectedness forces every cross edge. The two internal edges are present
together or absent together, and the complete graph is impossible.
-/
set_option autoImplicit false
noncomputable section
namespace A57.Signs
open Matrix Finset SpectralMixing A57.Order
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj] {D : Modes (G.adjMatrix ℝ)}
open SimpleGraph
namespace Sides
variable (S : Sides D) {i j f : V}

theorem bridge (hc : G.Connected) :
    ∃ x y, S.side x = false ∧ S.side y = true ∧ G.Adj x y := by
  by_contra! h
  have ha {x y : V} (he : G.Adj x y) : S.side x = S.side y := by
    cases hx : S.side x <;> cases hy : S.side y
    · rfl
    · exact (h x y hx hy he).elim
    · exact (h y x hy hx he.symm).elim
    · rfl
  have hw {x y : V} (w : G.Walk x y) : S.side x = S.side y := by
    induction w with
    | nil => rfl
    | cons e _ ih => exact (ha e).trans ih
  obtain ⟨w⟩ := hc.preconnected (S.rep false) (S.rep true)
  have ht := hw w
  simp only [S.chosen] at ht
  contradiction

theorem bipartite_four (hc : G.Connected) (hr : Repeats D) (hn : Fintype.card V = 4)
    (u v : V) : G.Adj u v ↔ S.side u ≠ S.side v := by
  obtain ⟨i,j,hij,he⟩ := hr
  obtain ⟨f,hp⟩ := D.connected_column hc
  obtain ⟨x,y,hx,hy,hxy⟩ := S.bridge hc
  have same {a b c : V} (hs : S.side a = S.side b) (ht : S.side c ≠ S.side a) :
      G.Adj a c ↔ G.Adj b c := by
    by_cases e : a = b
    · rw [e]
    exact (S.twins hp hn hij he e hs).2 c ht
  have cross {a b : V} (ha : S.side a = false) (hb : S.side b = true) : G.Adj a b := by
    have h := (same (hx.trans ha.symm) (by simp [hy,hx])).mp hxy
    exact ((same (hy.trans hb.symm) (by simp [ha,hy])).mp h.symm).symm
  have all {a b : V} (h : S.side a ≠ S.side b) : G.Adj a b := by
    cases ha : S.side a <;> cases hb : S.side b
    · exact (h (ha.trans hb.symm)).elim
    · exact cross ha hb
    · exact (cross hb ha).symm
    · exact (h (ha.trans hb.symm)).elim
  refine ⟨?_,all⟩
  intro h hs
  have hi := (S.twins hp hn hij he h.ne hs).1
  rw [if_pos h] at hi
  apply S.not_full hn hp
  intro a b hab
  by_cases ht : S.side a = S.side b
  · have g := (S.twins hp hn hij he hab ht).1
    by_contra h'
    rw [hi,if_neg h'] at g
    norm_num at g
  · exact all ht

include S in
theorem small_cycle (hc : G.Connected) (hr : Repeats D) (hn : Fintype.card V = 4) :
    Nonempty (G ≃g cycleGraph 4) := by
  obtain ⟨f,hp⟩ := D.connected_column hc
  obtain ⟨a,c,hac,hs⟩ := card_eq_two.mp (S.small_sizes hp hr hn false)
  obtain ⟨b,d,hbd,ht⟩ := card_eq_two.mp (S.small_sizes hp hr hn true)
  have ha : S.side a = false := (S.mem _ _).mp (by simp [hs])
  have hc' : S.side c = false := (S.mem _ _).mp (by simp [hs])
  have hb : S.side b = true := (S.mem _ _).mp (by simp [ht])
  have hd : S.side d = true := (S.mem _ _).mp (by simp [ht])
  let g : Fin 4 → V := ![a,b,c,d]
  have hg : Function.Injective g := by
    intro i j h
    have e := congrArg S.side h
    fin_cases i <;> fin_cases j <;>
      simp [g,ha,hb,hc',hd,hac,hac.symm,hbd,hbd.symm] at e h ⊢
  let π := Equiv.ofBijective g ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hg,by simp [hn]⟩)
  suffices Nonempty (cycleGraph 4 ≃g G) by exact ⟨this.some.symm⟩
  refine ⟨⟨π,?_⟩⟩
  intro i j
  change G.Adj (g i) (g j) ↔ _
  rw [S.bipartite_four hc hr hn]
  fin_cases i <;> fin_cases j <;> simp [g,ha,hb,hc',hd] <;> decide

end Sides
end A57.Signs
end
