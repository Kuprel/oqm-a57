import A57.Boundary.Shell

/-!
# Determination by a short sequence of three by three moment matrices

At one energy each mark sees at most one slot. Moments of degree
below twice the order isolate that energy even when comparing two
different lists of energies. One row of its three by three residue
recovers all three coordinates of the slot up to one common sign.
-/
set_option autoImplicit false
noncomputable section
namespace A57.Boundary
open Matrix Finset
open scoped Classical
variable {V : Type*} [Fintype V]

abbrev Port := Option Bool
abbrev Index (V : Type*) [Fintype V] := Fin (2 * Fintype.card V)

theorem interpolation (S : Finset ℝ) (n : ℕ) (hn : 0 < n) (hs : S.card ≤ n)
    (f : ℝ → ℝ) : ∃ c : ℕ → ℝ, ∀ r ∈ S, ∑ k ∈ range n, c k * r^k = f r := by
  let p := Lagrange.interpolate S id f
  have hp : p.natDegree < n := by
    by_cases hz : p = 0
    · simpa [hz] using hn
    have hdeg : p.degree < ↑S.card := Lagrange.degree_interpolate_lt f (Set.injOn_id _)
    exact ((Polynomial.natDegree_lt_iff_degree_lt hz).mpr hdeg).trans_le hs
  refine ⟨p.coeff,fun r hr => ?_⟩
  rw [← Polynomial.eval_eq_sum_range' hp]
  exact Lagrange.eval_interpolate_at_node (v := id) f (Set.injOn_id _) hr

namespace Data
variable (D F : Data V)

def mark : Bool → V → ℝ
  | false => D.a
  | true => D.b

def port : Port → V → ℝ
  | none => D.j
  | some b => D.mark b

def moment (k : ℕ) (p q : Port) := D.port p ⬝ᵥ (D.z^k * D.port q)

def record (k : Index V) (p q : Port) := D.moment k.val p q

theorem seen (i : V) : ∃ b, D.mark b i ≠ 0 := by
  rcases D.cover i with h|h
  · exact ⟨false,h⟩
  · exact ⟨true,h⟩

theorem unique (b : Bool) {i l : V} (h : D.z i = D.z l)
    (hi : D.mark b i ≠ 0) (hl : D.mark b l ≠ 0) : i = l := by
  by_contra hn
  have e : D.mark b i * D.mark b l = 0 := by
    cases b
    · exact (D.disjoint i l hn h).1
    · exact (D.disjoint i l hn h).2
  exact mul_ne_zero hi hl e

include D in
theorem pos : 0 < Fintype.card V := by
  obtain ⟨i,_⟩ := D.common
  exact Fintype.card_pos_iff.mpr ⟨i⟩

def residue (r : ℝ) (b : Bool) (p : Port) :=
  ∑ i, (if D.z i = r then 1 else 0 : ℝ) * D.mark b i * D.port p i

theorem residue_eq (r : ℝ) (b : Bool) (p : Port) {i : V}
    (hi : D.mark b i ≠ 0) (hz : D.z i = r) :
    D.residue r b p = D.mark b i * D.port p i := by
  unfold residue
  rw [sum_eq_single i]
  · simp [hz]
  · intro l _ hli
    by_cases e : D.z l = r
    · have h0 : D.mark b l = 0 := by
        by_contra hn
        exact hli (D.unique b (e.trans hz.symm) hn hi)
      simp [h0]
    · simp [e]
  · simp

theorem residue_moments (r : ℝ) (b : Bool) (p : Port) (n : ℕ) (c : ℕ → ℝ)
    (hc : ∀ i, ∑ k ∈ range n, c k * D.z i ^ k = if D.z i = r then 1 else 0) :
    D.residue r b p = ∑ k ∈ range n, c k * D.moment k (some b) p := by
  simp only [residue,← hc,moment,port,dotProduct,Pi.mul_apply,Pi.pow_apply,
    Finset.sum_mul,Finset.mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

variable {D F}

theorem same_residue (h : D.record = F.record) (r : ℝ) (b : Bool) (p : Port) :
    D.residue r b p = F.residue r b p := by
  let s := univ.image D.z ∪ univ.image F.z
  have hs : s.card ≤ 2 * Fintype.card V := by
    rw [two_mul]
    exact (card_union_le _ _).trans (add_le_add card_image_le card_image_le)
  obtain ⟨c,hc⟩ := interpolation s _ (Nat.mul_pos (by decide) D.pos) hs
    (fun w => if w = r then 1 else 0)
  rw [D.residue_moments r b p _ c (fun i => hc _ (mem_union_left _ (mem_image_of_mem _
        (mem_univ i)))),
      F.residue_moments r b p _ c (fun i => hc _ (mem_union_right _ (mem_image_of_mem _
        (mem_univ i))))]
  refine sum_congr rfl fun k hk => ?_
  exact congrArg (fun a => c k * a (⟨k,mem_range.mp hk⟩ : Index V) (some b) p) h

def Match (D F : Data V) (i l : V) : Prop :=
  D.z i = F.z l ∧ ∃ s : ℝ, s^2 = 1 ∧ ∀ p, D.port p i = s * F.port p l

theorem matching (h : D.record = F.record) (i : V) : ∃ l, D.Match F i l := by
  obtain ⟨b,hb⟩ := D.seen i
  have eq (p : Port) : D.mark b i * D.port p i = F.residue (D.z i) b p :=
    (D.residue_eq _ b p hb rfl).symm.trans (same_residue h _ _ _)
  have ex : ∃ l, F.z l = D.z i ∧ F.mark b l ≠ 0 := by
    by_contra! he
    apply mul_ne_zero hb hb
    change D.mark b i * D.port (some b) i = 0
    rw [eq,residue]
    refine sum_eq_zero fun l _ => ?_
    by_cases hz : F.z l = D.z i
    · simp [he l hz]
    · simp [hz]
  obtain ⟨l,hl,hn⟩ := ex
  have cross (p : Port) : D.mark b i * D.port p i = F.mark b l * F.port p l :=
    (eq p).trans (F.residue_eq _ _ _ hn hl)
  have sqs : (D.mark b i)^2 = (F.mark b l)^2 := by
    rw [sq,sq]
    exact cross (some b)
  refine ⟨l,hl.symm,F.mark b l / D.mark b i,?_,fun p => ?_⟩
  · rw [div_pow,← sqs,div_self (pow_ne_zero _ hb)]
  · rw [div_mul_eq_mul_div,eq_div_iff hb,mul_comm]
    exact cross p

/-- The moment string determines all four vectors, up to a common
permutation of the spectral slots and simultaneous sign changes on the
three input coordinates in each slot. -/
theorem determination (h : D.record = F.record) :
    ∃ e : Equiv.Perm V, ∀ i, D.Match F i (e i) := by
  choose f hf using matching h
  have hi : Function.Injective f := by
    intro i k he
    obtain ⟨b,hb⟩ := D.seen i
    obtain ⟨hi,s,_,hs⟩ := hf i
    obtain ⟨hk,t,ht,heq⟩ := hf k
    rw [he] at hi hs
    have hn : F.port (some b) (f k) ≠ 0 := right_ne_zero_of_mul
      ((hs (some b)).symm ▸ (show D.port (some b) i ≠ 0 from hb))
    apply D.unique b (hi.trans hk.symm) hb
    change D.port (some b) k ≠ 0
    rw [heq]
    exact mul_ne_zero (fun h0 => by simp [h0] at ht) hn
  exact ⟨Equiv.ofBijective f (Fintype.bijective_iff_injective_and_card f |>.mpr
    ⟨hi,rfl⟩),hf⟩

end Data
end A57.Boundary
end
