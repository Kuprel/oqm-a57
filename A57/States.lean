import A57.Generators

/-!
# The number of states bounds every field degree

The arithmetic levels index precisely the distinct rows of the physical
average. In a coordinate field one generator per visible level suffices
even for the rational linear span. Consequently every energy has degree
bounded by the number of states visible at its place.
-/

set_option autoImplicit false
noncomputable section
namespace A57.Order.RootCode
open Matrix Finset SpectralMixing
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V] {C : RootCode V}
  {z : V → ℝ} (h : C.Keep z)

def allLevels := univ.image (levels h)

def live (i : V) := (allLevels h).filter fun q => radicand (C.ratio i) q ≠ 0

theorem level_iff (u v : V) :
    levels h u = levels h v ↔ SameSquare (C.point u) (C.point v) := by
  constructor
  · intro e i
    rw [square_eq h,square_eq h,e]
  · intro e
    have ha := (levels_spec h u).2.2
    have hb : C.At u (levels h v) := fun i => (e i).trans ((levels_spec h v).2.2 i)
    exact_mod_cast at_unique ha hb

theorem rows_iff {G : SimpleGraph V} [DecidableRel G.Adj] (he : C.read z = G.adjMatrix ℝ)
    (u v : V) :
    (timeAverage G).row u = (timeAverage G).row v ↔ levels h u = levels h v := by
  let F : Modes (G.adjMatrix ℝ) :=
    ⟨z,C.frame,C.orthogonal,mul_eq_one_comm.mp C.orthogonal,he.symm.trans (C.read_eq z)⟩
  have hs : F.Split := (collision_iff C.frame z).mp ((C.keep_iff z).mp h).2.2
  rw [timeAverage_eq,averageMixing,Modes.mixing_independent _ F,level_iff h]
  constructor
  · intro e
    have eq : F.feature.row u = F.feature.row v := by
      by_contra hn
      have p := F.separation hn
      have a : F.mixing u u = F.mixing v u := congrFun e u
      have b : F.mixing u v = F.mixing v v := congrFun e v
      linarith
    intro i
    have q : F.feature u (i,i) = F.feature v (i,i) := congrFun eq (i,i)
    rw [F.diag_entry,F.diag_entry] at q
    change (C.p i*C.point u i)^2 = (C.p i*C.point v i)^2 at q
    rw [mul_pow,mul_pow] at q
    exact mul_left_cancel₀ (pow_ne_zero _ (C.nz i)) q
  · intro e
    have eq (i j : V) : F.feature u (i,j) = F.feature v (i,j) := by
      rw [hs.feature_eq,hs.feature_eq]
      simp only [F,frame,of_apply,mul_pow,e i]
    funext w
    change F.mixing u w = F.mixing v w
    rw [F.gram,Matrix.mul_apply,Matrix.mul_apply]
    exact sum_congr rfl fun k _ => by rw [eq k.1 k.2]

theorem count_rows {G : SimpleGraph V} [DecidableRel G.Adj] (he : C.read z = G.adjMatrix ℝ) :
    (univ.image (timeAverage G).row).card = (allLevels h).card := by
  let row := (timeAverage G).row
  have hex (r : ↥(univ.image row)) : ∃ u, row u = r.val :=
    let ⟨u,_,hu⟩ := mem_image.mp r.property
    ⟨u,hu⟩
  choose u hu using hex
  refine card_bij (fun r hr => levels h (u ⟨r,hr⟩)) ?_ ?_ ?_
  · exact fun _ _ => mem_image_of_mem _ (mem_univ _)
  · intro a ha b hb e
    let i : ↥(univ.image row) := ⟨a,ha⟩
    let j : ↥(univ.image row) := ⟨b,hb⟩
    exact (hu i).symm.trans (((rows_iff h he (u i) (u j)).mpr e).trans (hu j))
  · intro q hq
    obtain ⟨v,_,rfl⟩ := mem_image.mp hq
    have hr : row v ∈ univ.image row := mem_image_of_mem _ (mem_univ v)
    exact ⟨row v,hr,(rows_iff h he _ v).mp (hu ⟨row v,hr⟩)⟩

theorem degree_bound (i : V) : Module.finrank ℚ (field h i) ≤ (live h i).card := by
  have he (r : ↥(live h i)) : ∃ u, levels h u = r.val := by
    obtain ⟨u,_,hu⟩ := mem_image.mp (mem_filter.mp r.property).1
    exact ⟨u,hu⟩
  choose u hu using he
  let g : V → field h i := fun v => ⟨C.point v i,point_in_field h i v⟩
  let f : ↥(live h i) → field h i := fun r => g (u r)
  let W := Submodule.span ℚ (Set.range f)
  have mem (v : V) : g v ∈ W := by
    by_cases hv : C.point v i = 0
    · have e : g v = 0 := Subtype.ext hv
      rw [e]
      exact W.zero_mem
    have hq : levels h v ∈ live h i := by
      refine mem_filter.mpr ⟨mem_image_of_mem _ (mem_univ _),?_⟩
      rw [← square_eq h]
      exact pow_ne_zero _ hv
    let r : ↥(live h i) := ⟨_,hq⟩
    have hmem : g (u r) ∈ W := Submodule.subset_span (Set.mem_range_self r (f := f))
    have e : (C.point (u r) i)^2 = (C.point v i)^2 := (level_iff h _ v).mp (hu r) i
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp e with eq|eq
    · rwa [show g v = g (u r) from Subtype.ext eq.symm]
    · have hn : g (u r) = -g v := Subtype.ext eq
      rw [hn] at hmem
      simpa using W.neg_mem hmem
  have full : W = ⊤ := by
    refine top_unique fun x _ => ?_
    obtain ⟨a,ha⟩ := (span_field h i x.val).mp x.property
    have hx : x = ∑ j, a j • g j := by
      apply Subtype.ext
      rw [IntermediateField.coe_sum]
      rw [ha]
      refine sum_congr rfl fun j _ => ?_
      simp [Rat.smul_def,g]
    rw [hx]
    exact W.sum_mem fun v _ => W.smul_mem _ (mem v)
  simpa using (finrank_le_of_span_eq_top (v := f) full)

theorem energy_degree_le (i : V) :
    (minpoly ℚ (z i)).natDegree ≤ (live h i).card := by
  rw [energy_degree h]
  exact degree_bound h i

include h in
theorem states_bound {G : SimpleGraph V} [DecidableRel G.Adj]
    (he : C.read z = G.adjMatrix ℝ) (i : V) :
    (minpoly ℚ (z i)).natDegree ≤ (univ.image (timeAverage G).row).card := by
  rw [count_rows h he]
  exact (energy_degree_le h i).trans (card_le_card (filter_subset _ _))

end A57.Order.RootCode
end
