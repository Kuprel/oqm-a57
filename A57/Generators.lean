import A57.Factorization

/-!
# Generation on each visible product

The separation condition is equivalent to rational polynomial
interpolation on each support. A single polynomial works for the entire
algebra if there is an interior level. Each energy generates its own
coordinate field, even in the presence of ties.
-/
set_option autoImplicit false
noncomputable section
namespace A57.Order.RootCode
open Matrix Finset SpectralMixing SpectralMixing.Layers
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V] (C : RootCode V) (z : V → ℝ)

def SpansAt (u : V) : Prop := ∀ x : C.K, ∃ c : ℕ → ℚ, ∀ i, C.point u i ≠ 0 →
    ∑ k ∈ range (Fintype.card V), (c k:ℝ) * z i ^ k = x.val i

def Generates : Prop := ∀ u, C.SpansAt z u

variable {C z} {w : V → ℝ}

theorem in_K_of_integral (hw : C.multiplier w) : w ∈ C.K := by
  intro i j
  obtain ⟨k,hk⟩ := (C.preserves w).mp hw.1 i j
  exact ⟨k,by simpa using hk⟩

theorem powers_rat (hw : w ∈ C.K) (k : ℕ) (v u : V) : rat ((C.read w ^ k) v u) := by
  have he : C.read w ^ k = C.read (w ^ k) := by
    induction k with
    | zero => rw [pow_zero,pow_zero,C.read_one]
    | succ k ih => rw [pow_succ,pow_succ,ih,C.read_mul]
  rw [he]
  exact (show C.Defined (w^k) from C.K.pow_mem hw k) v u

theorem rational_combination (hw : w ∈ C.K) (F : Retraction) (u v : V) (c : ℕ → ℝ) :
    F.act (combine (C.read w) c v u) =
      combine (C.read w) (fun k => F.act (c k)) v u := by
  simp only [combine,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
  unfold Retraction.act
  rw [map_sum,Rat.cast_sum]
  exact sum_congr rfl fun k _ => F.mul (powers_rat hw k v u)

theorem spans_iff (h : C.Keep z) (hw : w ∈ C.K) :
    C.Generates w ↔ C.distinctValues w := by
  constructor
  · intro g i j hn he u
    by_contra e
    obtain ⟨hi,hj⟩ := mul_ne_zero_iff.mp e
    apply hn
    apply place_injective h
    ext x
    obtain ⟨c,hc⟩ := g u x
    have eq := hc i hi
    rw [he,hc j hj] at eq
    rw [place_apply,place_apply,eq]
  · intro hv
    let _ : Nonempty V := ⟨C.a⟩
    let D : Modes (C.read w) :=
      ⟨w,C.frame,C.orthogonal,mul_eq_one_comm.mp C.orthogonal,C.read_eq w⟩
    have hs : D.Split := by
      intro i j hn he u
      change C.p i*C.point u i * (C.p j*C.point u j) = 0
      rw [mul_mul_mul_comm,hv i j hn he u,mul_zero]
    obtain ⟨F⟩ := C.choose_retraction z h
    intro u x
    obtain ⟨c,hc⟩ := (local_iff D).mpr hs u (C.read x.val) ⟨_,(C.read_eq x.val).symm⟩
    have he (v : V) :
        combine (C.read w) (fun k => F.act (c k)) v u = C.read x.val v u := by
      rw [← rational_combination hw,hc,F.fix (x.property v u)]
    rw [combine_eq D, C.read_eq x.val] at he
    have hp := (col_iff D u _ x.val).mp he
    refine ⟨fun k => F.f (c k), fun i hi => hp i ?_⟩
    exact mul_ne_zero (C.nz i) hi

theorem generates (h : C.Keep z) : C.Generates z :=
  (spans_iff h (kept_in_K h)).mpr h.2

theorem selected_iff_generates (h : C.Pass) :
    w ∈ C.selected ↔ w ∈ C.sums ∧ C.Generates w := by
  obtain ⟨z,hz⟩ := C.pass_iff.mp h
  rw [selected,mem_filter]
  exact and_congr_right fun hw => (spans_iff hz
    (in_K_of_integral (C := C) ((C.mem_sums w).mp hw).nearest.1)).symm

theorem interior_generates (h : C.Keep z) (hi : C.Interior) (x : C.K) :
    ∃ c : ℕ → ℚ, ∀ i, ∑ k ∈ range (Fintype.card V), (c k:ℝ) * z i ^ k = x.val i := by
  obtain ⟨u,hu⟩ := hi.sees
  obtain ⟨c,hc⟩ := generates h u x
  exact ⟨c,fun i => hc i (hu i)⟩

theorem generated_by_energy (h : C.Keep z) (i : V) :
    field h i = IntermediateField.adjoin ℚ {z i} := by
  apply le_antisymm
  · rintro x ⟨a,rfl⟩
    obtain ⟨u,hu⟩ : ∃ u, C.point u i ≠ 0 := by
      rcases C.pivot i with e|e
      · exact ⟨C.a,by rw [e]; exact one_ne_zero⟩
      · exact ⟨C.b,by rw [e.2]; exact one_ne_zero⟩
    obtain ⟨c,hc⟩ := generates h u a
    let K := IntermediateField.adjoin ℚ ({z i} : Set ℝ)
    have hm : z i ∈ K := IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton _)
    change a.val i ∈ K
    rw [← hc i hu]
    exact K.sum_mem fun k _ => K.mul_mem (by simp) (K.pow_mem hm k)
  · apply IntermediateField.adjoin_le_iff.mpr
    rintro t (rfl : t = z i)
    exact ⟨energy h,rfl⟩

theorem energy_degree (h : C.Keep z) (i : V) :
    (minpoly ℚ (z i)).natDegree = Module.finrank ℚ (field h i) := by
  let _ := finite_K h
  let _ := Algebra.IsIntegral.of_finite ℚ C.K
  have hn : IsIntegral ℚ (z i) :=
    (Algebra.IsIntegral.isIntegral (energy h)).map (C.eval i)
  rw [generated_by_energy h,IntermediateField.adjoin.finrank hn]

end A57.Order.RootCode
end
