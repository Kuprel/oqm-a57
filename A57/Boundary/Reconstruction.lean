import A57.Boundary.Views

/-!
# Reconstruction from one table

Once the first n steps from the pair span, the next step determines
every column of the adjacency. Equality of two such unordered tables
already proves isomorphism. The second pair need not be known to span.
-/
set_option autoImplicit false
noncomputable section
namespace A57.Boundary.Views
open Matrix Finset SpectralMixing
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V]

def walks (A : Matrix V V ℝ) (p : Bool → V) (v : V) (i : Times V) : ℝ :=
  (A ^ i.2.val) (p i.1) v

theorem step (A : Matrix V V ℝ) (p : Bool → V) (v : V) (i : Probe V) :
    walks A p v (later i) = ∑ u, walks A p u (now i) * A u v := by
  simp only [walks,later,now,Fin.val_succ,Fin.val_castSucc,pow_succ,Matrix.mul_apply]

theorem recover {A B : Matrix V V ℝ} {p q : Bool → V}
    (s : Spans (walks A p)) (e : Equiv.Perm V)
    (he : ∀ v, walks A p v = walks B q (e v)) (u v : V) :
    A u v = B (e u) (e v) := by
  apply congrFun (s.test (fun x => A x v) (fun x => B (e x) (e v)) ?_) u
  intro i
  rw [← step,he,step]
  exact (Fintype.sum_equiv e _ _ fun x => by rw [he]).symm

variable {G H : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel H.Adj]

theorem exact_entry (G : SimpleGraph V) [DecidableRel G.Adj] (p : Bool → V) (x : V)
    (i : Times V) :
    (⌊walks (G.adjMatrix ℝ) p x i⌋₊ : ℝ) = walks (G.adjMatrix ℝ) p x i ∧
      ⌊walks (G.adjMatrix ℝ) p x i⌋₊ ≤ Fintype.card V ^ i.2.val := by
  obtain ⟨d,hd,he⟩ := Alphabet.power_bound G i.2.val (p i.1) x
  rw [walks,he,Nat.floor_natCast]
  exact ⟨rfl,hd⟩

omit [Fintype V] [DecidableEq V] in
theorem edge (G : SimpleGraph V) [DecidableRel G.Adj] (x y : V) :
    G.Adj x y ↔ G.adjMatrix ℝ x y = 1 := by
  simp [SimpleGraph.adjMatrix_apply]

theorem same_table {p q : Bool → V} (s : Spans (walks (G.adjMatrix ℝ) p))
    (h : table (walks (G.adjMatrix ℝ) p) = table (walks (H.adjMatrix ℝ) q)) :
    ∃ π : G ≃g H, q = π ∘ p := by
  have matched (x : V) : ∃ y, walks (G.adjMatrix ℝ) p x = walks (H.adjMatrix ℝ) q y := by
    have hm : (fun i => ⌊walks (G.adjMatrix ℝ) p x i⌋₊) ∈ table (walks (H.adjMatrix ℝ) q) := by
      rw [← h]
      exact mem_image_of_mem _ (mem_univ x)
    obtain ⟨y,_,hy⟩ := mem_image.mp hm
    refine ⟨y,funext fun i => ?_⟩
    rw [← (exact_entry G p x i).1,← (exact_entry H q y i).1]
    exact congrArg Nat.cast (congrFun hy i).symm
  choose f hf using matched
  have hi : Function.Injective f := by
    intro x y hxy
    apply s.distinct
    rw [hf,hf,hxy]
  let e := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hi,rfl⟩)
  refine ⟨⟨e,?_⟩,?_⟩
  · intro x y
    rw [edge,edge,recover s e (q := q) (B := H.adjMatrix ℝ) hf]
  · funext b
    change q b = f (p b)
    have h0 := congrFun (hf (p b)) (b,0)
    by_contra hn
    simp [walks,hn] at h0

theorem moves (π : G ≃g H) (p : Bool → V) (x : V) :
    walks (G.adjMatrix ℝ) p x = walks (H.adjMatrix ℝ) (π ∘ p) (π x) := by
  let e := π.toEquiv
  let φ := reindexAlgEquiv ℝ ℝ e
  have eq : φ (G.adjMatrix ℝ) = H.adjMatrix ℝ := by
    ext u v
    change G.adjMatrix ℝ (π.symm u) (π.symm v) = _
    simp only [SimpleGraph.adjMatrix_apply,π.symm.map_rel_iff]
  funext i
  rw [walks,walks,← eq,← map_pow]
  change _ = (G.adjMatrix ℝ ^ i.2.val) (e.symm (e (p i.1))) (e.symm (e x))
  rw [e.symm_apply_apply,e.symm_apply_apply]

theorem isomorphic (π : G ≃g H) :
    tables (walks (G.adjMatrix ℝ)) = tables (walks (H.adjMatrix ℝ)) :=
  change _ _ π.toEquiv (moves π)

theorem shared {t : Table V} (hG : t ∈ tables (walks (G.adjMatrix ℝ)))
    (hH : t ∈ tables (walks (H.adjMatrix ℝ))) : Nonempty (G ≃g H) := by
  obtain ⟨p,hp,he⟩ := mem.mp hG
  obtain ⟨q,_,hf⟩ := mem.mp hH
  obtain ⟨π,_⟩ := same_table hp (he.trans hf.symm)
  exact ⟨π⟩

end A57.Boundary.Views
end
