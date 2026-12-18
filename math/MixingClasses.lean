import math.MixingLinear

/-!
# Structural consequences of a double eigenvalue

Connectivity yields a column of one strict sign in any common frame.
Each repeated block at rank two then has exactly two integer-energy
directions supported on the two even strong-cospectrality classes.
-/

set_option autoImplicit false
noncomputable section
namespace SpectralMixing.Modes
open Matrix Finset Layers
open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V] {A : Matrix V V ℝ} (D : Modes A)

theorem column_nonzero (i : V) : ∃ u, D.Q u i ≠ 0 := by
  by_contra! h
  have e := D.norm_sq i
  simp [h] at e

private def quadratic (M : Matrix V V ℝ) (x : V → ℝ) : ℝ :=
  ∑ u, ∑ v, M u v * (x u * x v)

private theorem quadratic_form (z x : V → ℝ) :
    quadratic (form D.Q z) x = ∑ i, z i * (∑ u, D.Q u i * x u)^2 := by
  unfold quadratic
  simp only [entry,sq,Finset.sum_mul,Finset.mul_sum]
  -- Move the multiplier index before the two vertex indices.
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun u _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun v _ => ?_
  ring

private theorem rayleigh (z : V → ℝ) (i : V) (hi : ∀ j, z j ≤ z i) (x : V → ℝ) :
    quadratic (form D.Q z) x ≤ z i * ∑ u, x u * x u := by
  have hu : form D.Q (fun _ => 1) = 1 := by
    change D.Q * diagonal (fun _ => 1) * D.Qᵀ = _
    rw [diagonal_one,mul_one,D.rows]
  have hx := D.quadratic_form (fun _ => 1) x
  rw [hu] at hx
  simp only [quadratic,Matrix.one_apply,ite_mul,one_mul,zero_mul,sum_ite_eq,mem_univ,
    ↓reduceIte] at hx
  rw [D.quadratic_form,hx,Finset.mul_sum]
  exact sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hi j) (sq_nonneg _)

private theorem form_column (z : V → ℝ) (i u : V) :
    ∑ v, form D.Q z u v * D.Q v i = D.Q u i * z i := by
  change (D.Q * diagonal z * D.Qᵀ * D.Q) u i = _
  rw [Matrix.mul_assoc,D.cols,mul_one,Matrix.mul_diagonal]

private theorem maximizer (z : V → ℝ) (i : V) :
    quadratic (form D.Q z) (fun u => D.Q u i) = z i := by
  calc
    _ = ∑ u, (∑ v, form D.Q z u v * D.Q v i) * D.Q u i := by
      refine sum_congr rfl fun u _ => ?_
      rw [sum_mul]
      exact sum_congr rfl fun v _ => by ring
    _ = z i * ∑ u, D.Q u i * D.Q u i := by
      rw [mul_sum]
      exact sum_congr rfl fun u _ => by rw [D.form_column]; ring
    _ = _ := by rw [D.norm_sq,mul_one]

/-- Absolute values cannot improve the top Rayleigh quotient of a positive
matrix. Strict positivity forces all entries of this column to have one sign. -/
theorem positive_column [Nonempty V] (z : V → ℝ) (hz : ∀ u v, 0 < form D.Q z u v) :
    ∃ i, ∀ u v, 0 < D.Q u i * D.Q v i := by
  obtain ⟨i,_,hi⟩ := exists_max_image univ z univ_nonempty
  let x := fun u => |D.Q u i|
  have hx : ∑ u, x u * x u = 1 := by
    simp only [x,abs_mul_abs_self,D.norm_sq]
  have ub := D.rayleigh z i (fun j => hi j (mem_univ _)) x
  rw [hx,mul_one,← D.maximizer z i] at ub
  have hle (u v : V) : form D.Q z u v * (D.Q u i * D.Q v i) ≤
      form D.Q z u v * (x u * x v) :=
    mul_le_mul_of_nonneg_left (by rw [← abs_mul]; apply le_abs_self) (hz u v).le
  have pos (u v : V) : 0 ≤ D.Q u i * D.Q v i := by
    by_contra! h
    have lt : quadratic (form D.Q z) (fun u => D.Q u i) < quadratic (form D.Q z) x := by
      apply sum_lt_sum (fun a _ => sum_le_sum fun b _ => hle a b)
      refine ⟨u,mem_univ _,sum_lt_sum (fun b _ => hle u b) ⟨v,mem_univ _,?_⟩⟩
      exact mul_lt_mul_of_pos_left (h.trans_le (mul_nonneg (abs_nonneg _) (abs_nonneg _))) (hz u v)
    exact (not_lt_of_ge ub) lt
  have nz (u : V) : D.Q u i ≠ 0 := by
    intro he
    obtain ⟨v,hv⟩ := D.column_nonzero i
    have eq := D.form_column z i u
    rw [he,zero_mul] at eq
    have hh := congrArg (fun a => a * D.Q v i) eq
    simp only [sum_mul,mul_assoc,zero_mul] at hh
    refine (ne_of_gt (sum_pos' (fun j _ => mul_nonneg (hz u j).le (pos j v))
      ⟨v,mem_univ _,mul_pos (hz u v) (mul_self_pos.mpr hv)⟩)) hh
  exact ⟨i,fun u v => lt_of_le_of_ne (pos u v) (mul_ne_zero (nz u) (nz v)).symm⟩

variable {G : SimpleGraph V} [DecidableRel G.Adj]
    (F : Modes (G.adjMatrix ℝ))

theorem connected_column (hc : G.Connected) :
    ∃ i, ∀ u v, 0 < F.Q u i * F.Q v i := by
  let _ := hc.nonempty
  let lengths := univ.image (fun p : V × V => (hc p.1 p.2).some.length)
  apply F.positive_column (fun i => ∑ k ∈ lengths, F.energy i ^ k)
  intro u v
  have he : form F.Q (fun i => ∑ k ∈ lengths, F.energy i ^ k) u v =
      ∑ k ∈ lengths, (G.adjMatrix ℝ ^ k) u v := by
    rw [entry]
    simp only [Finset.mul_sum,Finset.sum_mul,F.power_entry]
    rw [sum_comm]
  rw [he]
  refine sum_pos' (fun k _ => by rw [count_walks]; exact Nat.cast_nonneg _)
    ⟨(hc u v).some.length,mem_image.mpr ⟨(u,v),mem_univ _,rfl⟩,?_⟩
  rw [count_walks,Nat.cast_pos,Fintype.card_pos_iff]
  exact ⟨⟨(hc u v).some,rfl⟩⟩

variable {D} [Nonempty V] {i j : V}

private theorem two_values (hr : D.mixing.rank = 2) (hne : i ≠ j)
    (he : D.energy i = D.energy j) {a b : V}
    (hab : D.feature.row a ≠ D.feature.row b) (u : V) :
    D.feature.row u = D.feature.row a ∨ D.feature.row u = D.feature.row b := by
  obtain ⟨x,y,_,h⟩ := (D.repeated_iff (fun h => hne (h he))).mp hr
  rcases h a with ha|ha <;> rcases h b with hb|hb
  · exact (hab (ha.trans hb.symm)).elim
  · exact (h u).imp (fun hu => hu.trans ha.symm) (fun hu => hu.trans hb.symm)
  · exact (h u).symm.imp (fun hu => hu.trans ha.symm) (fun hu => hu.trans hb.symm)
  · exact (hab (ha.trans hb.symm)).elim

theorem Split.swap_side (hs : D.Split) (hr : D.mixing.rank = 2) (hne : i ≠ j)
    (he : D.energy i = D.energy j) {a : V} (ha : D.Q a i ≠ 0) (u : V) :
    WalkSwap A u a ↔ D.Q u i ≠ 0 := by
  obtain ⟨b,hb⟩ := D.column_nonzero j
  have hz := (mul_eq_zero.mp (hs i j hne he b)).resolve_right hb
  have hab : D.feature.row a ≠ D.feature.row b := by
    intro heq
    exact ha (by simpa [hz] using (hs.row_eq _ _).mp heq i)
  rw [D.swap_iff]
  constructor
  · intro hu hzero
    exact ha (by simpa [hzero] using ((hs.row_eq _ _).mp hu i).symm)
  · intro hn
    rcases two_values hr hne he hab u with h|h
    · exact h
    · exact (hn (by simpa [hz] using (hs.row_eq _ _).mp h i)).elim

theorem Split.cover_sides (hs : D.Split) (hr : D.mixing.rank = 2) (hne : i ≠ j)
    (he : D.energy i = D.energy j) (u : V) : D.Q u i ≠ 0 ∨ D.Q u j ≠ 0 := by
  obtain ⟨a,ha⟩ := D.column_nonzero i
  obtain ⟨b,hb⟩ := D.column_nonzero j
  have hab : D.feature.row a ≠ D.feature.row b := by
    intro h
    exact (mul_ne_zero ((hs.swap_side hr hne he ha b).mp ((D.swap_iff _ _).mpr h.symm)) hb)
      (hs i j hne he b)
  exact (two_values hr hne he hab u).imp
    (fun h => (hs.swap_side hr hne he ha u).mp ((D.swap_iff _ _).mpr h))
    (fun h => (hs.swap_side hr hne.symm he.symm hb u).mp ((D.swap_iff _ _).mpr h))

theorem Split.pair_only (hs : D.Split) (hr : D.mixing.rank = 2) (hne : i ≠ j)
    (he : D.energy i = D.energy j) (k : V) (hk : D.energy k = D.energy i) :
    k = i ∨ k = j := by
  obtain ⟨u,hu⟩ := D.column_nonzero k
  by_contra! hn
  rcases hs.cover_sides hr hne he u with h|h
  · exact mul_ne_zero hu h (hs k i hn.1 hk u)
  · exact mul_ne_zero hu h (hs k j hn.2 (hk.trans he) u)

theorem Split.multiplicity_two (hs : D.Split) (hr : D.mixing.rank = 2) (hne : i ≠ j)
    (he : D.energy i = D.energy j) :
    (univ.filter (fun k => D.energy k = D.energy i)).card = 2 := by
  have h : univ.filter (fun k => D.energy k = D.energy i) = {i,j} := by
    ext k
    simp only [mem_filter,mem_univ,true_and,mem_insert,mem_singleton]
    exact ⟨hs.pair_only hr hne he k,by rintro (rfl|rfl); exact rfl; exact he.symm⟩
  rw [h,card_pair hne]

variable {F}

private theorem sign_assignment (hs : F.Split) (hr : F.mixing.rank = 2) (hne : i ≠ j)
    (he : F.energy i = F.energy j) {a : V} (ha : F.Q a i ≠ 0) :
    ∃ s : V → ℤ, (∀ u, F.Q u i = (s u : ℝ) * F.Q a i) ∧
      ∀ u, if WalkSwap (G.adjMatrix ℝ) u a then s u = 1 ∨ s u = -1 else s u = 0 := by
  let s := fun u => if F.Q u i = 0 then (0 : ℤ) else if F.Q u i = F.Q a i then 1 else -1
  refine ⟨s,?_,?_⟩
  · intro u
    by_cases hz : F.Q u i = 0
    · simp [s,hz]
    · have hh := (F.swap_iff u a).mp ((hs.swap_side hr hne he ha u).mpr hz)
      have eq := sq_eq_sq_iff_eq_or_eq_neg.mp ((hs.row_eq _ _).mp hh i)
      by_cases ht : F.Q u i = F.Q a i
      · simp [s,ht,ha]
      · simpa [s,hz,ht] using eq.resolve_left ht
  · intro u
    rw [hs.swap_side hr hne he ha]
    by_cases hz : F.Q u i = 0
    · simp [s,hz]
    · by_cases ht : F.Q u i = F.Q a i <;> simp [s,hz,ht,ha]

theorem Split.integer_energy (hs : F.Split) (hr : F.mixing.rank = 2)
    (hne : i ≠ j) (he : F.energy i = F.energy j) :
    ∃ z : ℤ, F.energy i = (z : ℝ) := by
  obtain ⟨a,ha⟩ := F.column_nonzero i
  obtain ⟨s,hq,_⟩ := sign_assignment hs hr hne he ha
  refine ⟨∑ u, if G.Adj u a then s u else 0,?_⟩
  apply mul_right_cancel₀ ha
  have hp := F.power_left a i 1
  rw [pow_one,pow_one] at hp
  rw [← hp,Int.cast_sum,sum_mul]
  refine sum_congr rfl fun u _ => ?_
  by_cases hu : G.Adj u a <;> simp [SimpleGraph.adjMatrix_apply,hu,hq u]

omit [Nonempty V] in
/-- A signed subset with zero signed sum has even cardinality. -/
private theorem even_of_balanced (S : Finset V) (s : V → ℤ)
    (hv : ∀ u, if u ∈ S then s u = 1 ∨ s u = -1 else s u = 0)
    (hz : ∑ u, s u = 0) : Even S.card := by
  let P := S.filter fun u => s u = 1
  have he : ∑ u ∈ S, s u = 0 := by
    rw [← hz]
    refine sum_subset (subset_univ _) fun u _ hu => ?_
    simpa [hu] using hv u
  have hp (u : V) (hu : u ∈ S) :
      s u = 2 * (if s u = 1 then (1 : ℤ) else 0) - 1 := by
    have hh := hv u
    rw [if_pos hu] at hh
    rcases hh with h|h <;> simp [h]
  rw [sum_congr rfl hp,sum_sub_distrib,← mul_sum,← sum_filter] at he
  simp only [sum_const,nsmul_eq_mul,mul_one] at he
  exact ⟨P.card,by unfold P; omega⟩

/-- Signs balance against a strictly one-signed column. -/
theorem Split.even_side (hs : F.Split) (hr : F.mixing.rank = 2)
    (hc : G.Connected) (hne : i ≠ j) (he : F.energy i = F.energy j) {a : V}
    (ha : F.Q a i ≠ 0) :
    Even (univ.filter (fun u => WalkSwap (G.adjMatrix ℝ) u a)).card := by
  obtain ⟨k,hk⟩ := F.connected_column hc
  obtain ⟨s,hq,hv⟩ := sign_assignment hs hr hne he ha
  have hki : k ≠ i := by
    intro h
    obtain ⟨b,hb⟩ := F.column_nonzero j
    have nz : F.Q b i ≠ 0 := by
      rw [← h]
      exact (mul_ne_zero_iff.mp (hk b b).ne').1
    exact mul_ne_zero nz hb (hs i j hne he b)
  have eq (u : V) : F.Q u k * F.Q u i = (s u : ℝ) * (F.Q a k * F.Q a i) := by
    rw [hq u]
    by_cases hu : WalkSwap (G.adjMatrix ℝ) u a
    · have e := (hs.row_eq _ _).mp ((F.swap_iff _ _).mp hu) k
      have e' : F.Q u k = F.Q a k := by
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp e with h|h
        · exact h
        · have hpos := hk u a
          rw [h,neg_mul] at hpos
          exact (not_lt_of_ge (neg_nonpos.mpr (mul_self_nonneg _)) hpos).elim
      rw [e']
      ring
    · have hz : s u = 0 := by simpa [hu] using hv u
      simp [hz]
  apply even_of_balanced _ s
  · intro u
    simpa only [mem_filter,mem_univ,true_and] using hv u
  · have hh := F.cross hki
    rw [sum_congr rfl (fun u _ => eq u)] at hh
    rw [← sum_mul,← Int.cast_sum] at hh
    have hka := (mul_ne_zero_iff.mp (hk a a).ne').1
    exact_mod_cast (mul_eq_zero.mp hh).resolve_right (mul_ne_zero hka ha)

theorem Split.even_classes (hs : F.Split) (hr : F.mixing.rank = 2)
    (hc : G.Connected) (hne : i ≠ j) (he : F.energy i = F.energy j) (a : V) :
    Even (univ.filter (fun u => WalkSwap (G.adjMatrix ℝ) u a)).card := by
  rcases hs.cover_sides hr hne he a with ha|ha
  · exact hs.even_side hr hc hne he ha
  · exact hs.even_side hr hc hne.symm he.symm ha

omit [Nonempty V] in
theorem roots_modes (D : Modes A) :
    A.charpoly.roots = Multiset.map D.energy univ.val := by
  conv_lhs =>
    rw [D.decomp,Matrix.charpoly_mul_comm,← Matrix.mul_assoc,D.cols,one_mul,
      Matrix.charpoly_diagonal]
  simpa only [Multiset.map_map,Function.comp_def,Finset.prod] using
    (Polynomial.roots_multiset_prod_X_sub_C (Multiset.map D.energy univ.val))

omit [Nonempty V] in
theorem root_count (D : Modes A) (r : ℝ) :
    A.charpoly.rootMultiplicity r = (univ.filter (fun k => D.energy k = r)).card := by
  rw [← Polynomial.count_roots,D.roots_modes,Multiset.count_map]
  have he : (fun k => r = D.energy k) = (fun k => D.energy k = r) :=
    funext fun k => propext eq_comm
  simp only [he]
  rfl

omit [Nonempty V] in
theorem repeated_structure (hc : G.Connected) (hr : (averageMixing G).rank = 2)
    (r : ℝ) (hrep : 1 < (G.adjMatrix ℝ).charpoly.rootMultiplicity r) :
    (G.adjMatrix ℝ).charpoly.rootMultiplicity r = 2 ∧ (∃ z : ℤ, r = (z : ℝ)) ∧
      ∀ a, Even (univ.filter (fun u => WalkSwap (G.adjMatrix ℝ) u a)).card := by
  let _ := hc.nonempty
  obtain ⟨D,hs,hd⟩ := (modes (adjacency_hermitian G)).exists_split hr
  rw [D.root_count,one_lt_card_iff] at hrep
  obtain ⟨i,j,hi,hj,hne⟩ := hrep
  have hi' := (mem_filter.mp hi).2
  have he := hi'.trans (mem_filter.mp hj).2.symm
  rw [D.root_count,← hi']
  exact ⟨hs.multiplicity_two hd hne he,hs.integer_energy hd hne he,hs.even_classes hd hc hne he⟩

end SpectralMixing.Modes
end
