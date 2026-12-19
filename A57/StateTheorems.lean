import A57.Families

/-!
# Consequences for a graph, with no choice of frame in the hypotheses

Every eigenvalue has degree bounded by the number of distinct rows of
the physical average. With at least three rows every automorphism is an
involution or the identity. The action is free and preserves each row
class. In particular the order of the group divides every class size.
-/

set_option autoImplicit false
noncomputable section
namespace A57.Order
open SpectralMixing Matrix Finset
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj]

theorem choose_code (hc : G.Connected) (hr : (timeAverage G).rank = 2) :
    ∃ p : Packet V, Packet.matrix p = G.adjMatrix ℝ := by
  rw [Packet.matrices,physical,← A57.walk_rank_iff]
  exact ⟨hc,hr⟩

theorem eigenvalue_degree (hc : G.Connected) (hr : (timeAverage G).rank = 2)
    {r : ℝ} (he : r ∈ _root_.spectrum ℝ (G.adjMatrix ℝ)) :
    IsIntegral ℚ r ∧ (minpoly ℚ r).natDegree ≤ (univ.image (timeAverage G).row).card := by
  obtain ⟨p,hp⟩ := choose_code hc hr
  let C := Packet.code p
  let z := Packet.value p
  have hz : C.Keep z := Packet.keep p
  have h : C.read z = G.adjMatrix ℝ := hp
  let D : Modes (G.adjMatrix ℝ) :=
    ⟨z,C.frame,C.orthogonal,mul_eq_one_comm.mp C.orthogonal,h.symm.trans (C.read_eq z)⟩
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly,← Polynomial.mem_roots
    (G.adjMatrix ℝ).charpoly_monic.ne_zero,D.roots_modes] at he
  obtain ⟨i,_,rfl⟩ := Multiset.mem_map.mp he
  let _ := RootCode.finite_K hz
  let _ := Algebra.IsIntegral.of_finite ℚ C.K
  exact ⟨(Algebra.IsIntegral.isIntegral (RootCode.energy hz)).map (C.eval i),
    RootCode.states_bound hz h i⟩

namespace RootCode
variable {C : RootCode V} {z : V → ℝ} (hz : C.Keep z)

include hz in
theorem interior_of_three (he : C.read z = G.adjMatrix ℝ)
    (ht : 2 < (univ.image (timeAverage G).row).card) : C.Interior := by
  rw [count_rows hz he] at ht
  by_contra hn
  have h : allLevels hz ⊆ {0,1} := by
    intro x hx
    obtain ⟨u,_,rfl⟩ := mem_image.mp hx
    obtain ⟨ha,hb,hc⟩ := levels_spec hz u
    simp only [mem_insert,mem_singleton]
    by_contra! bad
    exact hn ⟨u,_,by exact_mod_cast lt_of_le_of_ne ha (Ne.symm bad.1),
      by exact_mod_cast lt_of_le_of_ne hb bad.2,hc⟩
  exact ht.not_ge ((card_le_card h).trans card_le_two)

omit [DecidableEq V] in
theorem SignAction.same_square {e : Equiv.Perm V} (h : C.SignAction e) (u : V) :
    SameSquare (C.point (e u)) (C.point u) := by
  obtain ⟨k,hk⟩ := h
  intro i
  rw [(hk i).2,mul_pow,(hk i).1,one_mul]

end RootCode

omit [DecidableRel G.Adj] [DecidableEq V] in
def symmetries (G : SimpleGraph V) : Subgroup (Equiv.Perm V) where
  carrier := {e | ∀ u v, G.Adj (e u) (e v) ↔ G.Adj u v}
  one_mem' := fun _ _ => Iff.rfl
  mul_mem' := by
    intro a b ha hb u v
    exact (ha (b u) (b v)).trans (hb u v)
  inv_mem' := by
    intro a ha u v
    exact (show G.Adj (a.symm u) (a.symm v) ↔ _ by
      simpa using (ha (a.symm u) (a.symm v)).symm)

variable (hc : G.Connected) (hr : (timeAverage G).rank = 2)
  (ht : 2 < (univ.image (timeAverage G).row).card)

include hc hr ht in
theorem free_action :
    (∀ e : symmetries G, e^2 = 1) ∧
    (∀ e f : symmetries G, e*f = f*e) ∧
    (∀ (e : symmetries G) (v : V), e.val v = v → e = 1) ∧
    (∀ (e : symmetries G) (v : V), (timeAverage G).row (e.val v) = (timeAverage G).row v) := by
  obtain ⟨p,hp⟩ := choose_code hc hr
  let C := Packet.code p
  let z := Packet.value p
  have hz : C.Keep z := Packet.keep p
  have h : C.read z = G.adjMatrix ℝ := hp
  have hi := RootCode.interior_of_three hz h ht
  have hs (e : symmetries G) : C.SignAction e.val := by
    apply (RootCode.automorphisms hz (hi.simple hz) e.val).mp
    intro u v
    simp only [h,SimpleGraph.adjMatrix_apply,e.property u v]
  refine ⟨fun e => ?_,fun e f => ?_,fun e v hv => ?_,fun e v => ?_⟩
  · rw [sq]
    exact Subtype.ext (Equiv.ext (RootCode.involution (hs e)))
  · exact Subtype.ext (Equiv.ext (RootCode.commute (hs e) (hs f)))
  · exact Subtype.ext (hi.free (hs e) hv)
  · exact (RootCode.rows_iff hz h _ _).mpr
      ((RootCode.level_iff hz _ _).mpr ((hs e).same_square v))

include hc hr ht in
theorem order_two_power : ∃ d : ℕ, Nat.card (symmetries G) = 2^d := by
  apply (IsPGroup.iff_card (p := 2)).mp
  exact fun e => ⟨1,by simpa using (free_action hc hr ht).1 e⟩

variable {Γ : Subgroup (Equiv.Perm V)}

theorem divides_of_free (hf : ∀ (e : Γ) (u : V), e.val u = u → e = 1)
    (s : Finset V) (hs : ∀ (e : Γ) (u : V), u ∈ s → e.val u ∈ s) :
    Nat.card Γ ∣ s.card := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with he|⟨v,hv⟩
    · simp [he]
    let t := univ.image fun e : Γ => e.val v
    have sub : t ⊆ s := by
      intro x hx
      obtain ⟨e,_,rfl⟩ := mem_image.mp hx
      exact hs e _ hv
    have hn : t.Nonempty := ⟨v,mem_image.mpr ⟨1,mem_univ _,rfl⟩⟩
    have hc : t.card = Nat.card Γ := by
      rw [Nat.card_eq_fintype_card]
      apply card_image_of_injective
      intro e f eq
      have a : (f⁻¹*e).val v = v := by
        change f.val.symm (e.val v) = _
        rw [show e.val v = f.val v from eq,f.val.symm_apply_apply]
      exact inv_mul_eq_one.mp (hf _ v a) |>.symm
    rw [← card_sdiff_add_card_eq_card sub]
    refine dvd_add (ih _ (sdiff_ssubset sub hn) ?_) (dvd_of_eq hc.symm)
    intro e u hu
    obtain ⟨hu,hn⟩ := mem_sdiff.mp hu
    refine mem_sdiff.mpr ⟨hs e _ hu,fun he => hn ?_⟩
    obtain ⟨f,_,he⟩ := mem_image.mp he
    refine mem_image.mpr ⟨e⁻¹*f,mem_univ _,?_⟩
    change e.val.symm (f.val v) = _
    rw [show f.val v = e.val u from he,e.val.symm_apply_apply]

include hc hr ht in
theorem order_dvd_level (v : V) :
    Nat.card (symmetries G) ∣ (univ.filter fun u =>
      (timeAverage G).row u = (timeAverage G).row v).card := by
  obtain ⟨_,_,h1,h2⟩ := free_action hc hr ht
  refine divides_of_free h1 _ (fun e u hu => ?_)
  exact mem_filter.mpr ⟨mem_univ _,(h2 e u).trans (mem_filter.mp hu).2⟩

end A57.Order
end
