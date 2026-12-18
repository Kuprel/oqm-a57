import math.MixingLeaves
import math.DistanceRegularGraphs

/-!
# Classification of trees at average mixing rank two
-/

set_option autoImplicit false
noncomputable section
namespace SpectralMixing
open Matrix Finset SimpleGraph
open scoped Classical

namespace Leaf
variable {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    {x y z : V}

private theorem path3_iso (hn : Fintype.card V = 3) (hx : G.degree x = 1)
    (h : G.Adj x y) (hne : x ≠ z) (hz : G.neighborFinset y = {x,z}) :
    Nonempty (G ≃g pathGraph 3) := by
  have hyz : G.Adj y z := by rw [← G.mem_neighborFinset,hz]; simp
  have hno : ¬G.Adj x z := fun k => hyz.ne.symm (unique_adj hx h k)
  let f : Fin 3 → V := ![x,y,z]
  have hf : Function.Injective f := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [f,h.ne,h.ne.symm,hyz.ne,hyz.ne.symm,hne,hne.symm] at hij ⊢
  let e := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hf,by simp [hn]⟩)
  suffices Nonempty (pathGraph 3 ≃g G) by exact ⟨this.some.symm⟩
  refine ⟨⟨e,?_⟩⟩
  intro i j
  change G.Adj (f i) (f j) ↔ _
  have hno' : ¬G.Adj z x := fun k => hno k.symm
  fin_cases i <;> fin_cases j <;> norm_num [f,pathGraph_adj,h,h.symm,hyz,hyz.symm,hno,hno']

private theorem path4_iso (hc : G.Connected) (hn : Fintype.card V = 4) (hx : G.degree x = 1)
    (h : G.Adj x y) (hne : x ≠ z) (hz : G.neighborFinset y = {x,z}) :
    Nonempty (G ≃g pathGraph 4) := by
  have hyz : G.Adj y z := by rw [← G.mem_neighborFinset,hz]; simp
  have ht : ({x,y,z} : Finset V).card < (univ : Finset V).card := by
    rw [card_univ,hn,card_insert_of_notMem (by simp [h.ne,hne]),card_pair hyz.ne]
    decide
  obtain ⟨w,_,hw⟩ := exists_mem_notMem_of_card_lt_card ht
  simp only [mem_insert,mem_singleton,not_or] at hw
  have hxz : ¬G.Adj x z := fun k => hyz.ne.symm (unique_adj hx h k)
  have hxw : ¬G.Adj x w := fun k => hw.2.1 (unique_adj hx h k)
  have hyw : ¬G.Adj y w := by rw [← G.mem_neighborFinset,hz]; simp [hw.1,hw.2.2]
  let f : Fin 4 → V := ![x,y,z,w]
  have hf : Function.Injective f := by
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      simp [f,h.ne,h.ne.symm,hyz.ne,hyz.ne.symm,hne,hne.symm,
        hw.1,Ne.symm hw.1,hw.2.1,Ne.symm hw.2.1,hw.2.2,Ne.symm hw.2.2] at hij ⊢
  let e := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hf,by simp [hn]⟩)
  have hzw : G.Adj z w := by
    let _ : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨a,ha⟩ := hc.preconnected.exists_adj_of_nontrivial w
    obtain ⟨i,rfl⟩ := e.surjective a
    change G.Adj w (f i) at ha
    fin_cases i
    · exact (hxw ha.symm).elim
    · exact (hyw ha.symm).elim
    · exact ha.symm
    · exact (ha.ne rfl).elim
  suffices Nonempty (pathGraph 4 ≃g G) by exact ⟨this.some.symm⟩
  refine ⟨⟨e,?_⟩⟩
  intro i j
  change G.Adj (f i) (f j) ↔ _
  have hzx : ¬G.Adj z x := fun k => hxz k.symm
  have hwx : ¬G.Adj w x := fun k => hxw k.symm
  have hwy : ¬G.Adj w y := fun k => hyw k.symm
  fin_cases i <;> fin_cases j <;> norm_num [f,pathGraph_adj,h,h.symm,hyz,hyz.symm,hzw,hzw.symm,
    hxz,hxw,hyw,hzx,hwx,hwy]

theorem path_of_rank (ht : G.IsTree) (hr : (averageMixing G).rank = 2) :
    Nonempty (G ≃g pathGraph 3) ∨ Nonempty (G ≃g pathGraph 4) := by
  have hn : 3 ≤ Fintype.card V := by
    have hmin := (averageMixing G).rank_le_card_width
    have hne : Fintype.card V ≠ 2 := fun he => by
      have hh := order_two G ht.connected he
      omega
    omega
  let _ := ht.connected.nonempty
  obtain ⟨a,b,ha,h,hb⟩ := two_arm ht hn hr
  obtain ⟨c,hne,hc⟩ := other hb h
  obtain ⟨D,hs,hd⟩ := (modes (adjacency_hermitian G)).exists_split hr
  have hle := D.arm_bound hs hd ha h hb
  rcases show Fintype.card V = 3 ∨ Fintype.card V = 4 by omega with he|he
  · exact Or.inl (path3_iso he ha h hne hc)
  · exact Or.inr (path4_iso ht.connected he ha h hne hc)

private theorem walk_relabel (e : H ≃g G) (k : ℕ) (u v : W) :
    (G.adjMatrix ℝ ^ k) (e u) (e v) = (H.adjMatrix ℝ ^ k) u v := by
  let φ := reindexAlgEquiv ℝ ℝ e.toEquiv.symm
  have ha : φ (G.adjMatrix ℝ) = H.adjMatrix ℝ := by
    ext i j
    change G.adjMatrix ℝ (e i) (e j) = _
    simp only [SimpleGraph.adjMatrix_apply,e.map_rel_iff]
  change φ (G.adjMatrix ℝ ^ k) u v = _
  rw [map_pow,ha]

private theorem swap_relabel (e : H ≃g G) {u v : W}
    (hs : WalkSwap (H.adjMatrix ℝ) u v) : WalkSwap (G.adjMatrix ℝ) (e u) (e v) := by
  obtain ⟨c,h,k⟩ := hs
  have hn := Fintype.card_congr e.toEquiv
  refine ⟨c,?_,?_⟩
  · intro z
    obtain ⟨a,rfl⟩ := e.surjective z
    simp only [← hn,walk_relabel e,h,Matrix.one_apply,e.injective.eq_iff]
  · intro z
    obtain ⟨a,rfl⟩ := e.surjective z
    simp only [← hn,walk_relabel e,k,Matrix.one_apply,e.injective.eq_iff]

private theorem swap_self (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    WalkSwap (G.adjMatrix ℝ) v v := by
  let _ : Nonempty V := ⟨v⟩
  exact ((modes (adjacency_hermitian G)).swap_iff v v).mpr rfl

private theorem of_two_swaps (e : H ≃g G) (u v : W)
    (hne : (H.adjMatrix ℝ ^ 2) u u ≠ (H.adjMatrix ℝ ^ 2) v v)
    (hs : ∀ w, WalkSwap (H.adjMatrix ℝ) w u ∨ WalkSwap (H.adjMatrix ℝ) w v) :
    (averageMixing G).rank = 2 := by
  let _ : Nonempty V := ⟨e u⟩
  let F := modes (adjacency_hermitian G)
  have hd : G.degree (e u) ≠ G.degree (e v) := by
    intro h
    apply hne
    rw [← walk_relabel e,← walk_relabel e,sq,G.adjMatrix_mul_self_apply_self,
      G.adjMatrix_mul_self_apply_self,h]
  refine F.mixing_line.mpr ⟨e u,e v,F.degree_distinct hd,?_⟩
  intro z
  obtain ⟨w,rfl⟩ := e.surjective z
  rcases hs w with h|h
  · have hh := (F.swap_iff _ _).mp (swap_relabel e h)
    exact ⟨0,fun i => by simpa [hh,Matrix.row] using congrFun hh i⟩
  · have hh := (F.swap_iff _ _).mp (swap_relabel e h)
    exact ⟨1,fun i => by simpa [hh,Matrix.row] using congrFun hh i⟩

/-- On P3, A²-I swaps the endpoints. -/
private theorem path3 (e : pathGraph 3 ≃g G) : (averageMixing G).rank = 2 := by
  apply of_two_swaps e 0 1
  · norm_num [sq,Matrix.mul_apply,Fin.sum_univ_three,SimpleGraph.adjMatrix_apply,pathGraph_adj]
  intro w
  fin_cases w
  · exact Or.inl (swap_self _ _)
  · exact Or.inr (swap_self _ _)
  · left
    refine ⟨fun k => if k = 0 then -1 else if k = 2 then 1 else 0,?_,?_⟩ <;>
      intro v <;> fin_cases v <;>
      norm_num [Finset.sum_range_succ,sq,Matrix.mul_apply,Fin.sum_univ_three,
        SimpleGraph.adjMatrix_apply,pathGraph_adj,Matrix.one_apply]

set_option maxHeartbeats 1200000 in
/-- On P4, A³-2A reverses the path. -/
private theorem path4 (e : pathGraph 4 ≃g G) : (averageMixing G).rank = 2 := by
  apply of_two_swaps e 0 1
  · norm_num +decide [sq,Matrix.mul_apply,Fin.sum_univ_four,SimpleGraph.adjMatrix_apply,pathGraph_adj]
  intro w
  fin_cases w
  · exact Or.inl (swap_self _ _)
  · exact Or.inr (swap_self _ _)
  · right
    refine ⟨fun k => if k = 1 then -2 else if k = 3 then 1 else 0,?_,?_⟩ <;>
      intro v <;> fin_cases v <;>
      norm_num +decide [Finset.sum_range_succ,pow_succ,Matrix.mul_apply,Fin.sum_univ_four,
        SimpleGraph.adjMatrix_apply,pathGraph_adj,Matrix.one_apply]
  · left
    refine ⟨fun k => if k = 1 then -2 else if k = 3 then 1 else 0,?_,?_⟩ <;>
      intro v <;> fin_cases v <;>
      norm_num +decide [Finset.sum_range_succ,pow_succ,Matrix.mul_apply,Fin.sum_univ_four,
        SimpleGraph.adjMatrix_apply,pathGraph_adj,Matrix.one_apply]

theorem tree_iff (ht : G.IsTree) :
    (averageMixing G).rank = 2 ↔
      Nonempty (G ≃g pathGraph 3) ∨ Nonempty (G ≃g pathGraph 4) := by
  refine ⟨path_of_rank ht,?_⟩
  rintro (e | e)
  · exact path3 e.some.symm
  · exact path4 e.some.symm

end Leaf
end SpectralMixing
end
