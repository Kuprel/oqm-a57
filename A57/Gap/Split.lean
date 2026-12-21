import A57.Gap.Compression

/-!
# Splitting the retained sum

For each quadratic pair use the larger root as its representative.
The smaller roots are in bijection with the representatives.
-/
set_option autoImplicit false
noncomputable section
namespace A57.Signs
open Matrix Finset SpectralMixing A57.Order
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj] {D : Modes (G.adjMatrix ℝ)}

namespace Sides
variable (S : Sides D) {i j f : V}

def singles (f : V) := (S.kept f).filter fun i => whole (D.energy i)

def planes (f : V) := ((S.kept f).filter fun i => ¬ whole (D.energy i)).filter
  fun i => S.partner i < D.energy i

theorem single_iff : i ∈ S.singles f ↔ i ∈ S.kept f ∧ whole (D.energy i) := mem_filter

theorem plane_iff : i ∈ S.planes f ↔
    i ∈ S.kept f ∧ ¬ whole (D.energy i) ∧ S.partner i < D.energy i := by
  simp only [planes,mem_filter,and_assoc]

theorem split_sum (f : V) (g : V → ℝ) :
    (∑ i ∈ S.kept f, g i) =
    (∑ i ∈ S.singles f, g i) + ∑ i ∈ S.planes f, (g i + g (S.mate i)) := by
  rw [← sum_filter_add_sum_filter_not (S.kept f) (fun i => whole (D.energy i)),sum_add_distrib]
  congr 1
  rw [← sum_filter_add_sum_filter_not _ (fun i => S.partner i < D.energy i)]
  congr 1
  symm
  apply sum_bij' (fun i _ => S.mate i) (fun i _ => S.mate i)
  · intro i hi
    obtain ⟨hk,hn,hq⟩ := S.plane_iff.mp hi
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨S.paired hk,S.mate_other hn⟩,?_⟩
    rw [S.back hn (S.mate_eq hn),S.mate_eq hn]
    exact not_lt.mpr hq.le
  · intro i hi
    simp only [mem_filter] at hi
    obtain ⟨⟨hk,hn⟩,hq⟩ := hi
    refine S.plane_iff.mpr ⟨S.paired hk,S.mate_other hn,?_⟩
    rw [S.back hn (S.mate_eq hn),S.mate_eq hn]
    exact lt_of_le_of_ne (le_of_not_gt hq) (S.conjugate_ne hn).symm
  · exact fun i _ => S.involution i
  · exact fun i _ => S.involution i
  · exact fun _ _ => rfl

def bill (b c : ℕ) (i : V) : ℝ := b * cost (D.energy i) + c * S.inside i

def allowance (b c : ℕ) (P : ℕ) :=
  ((Fintype.card V:ℝ)-2)*P + (b:ℝ)*S.reserve - (b:ℝ)*((Fintype.card V:ℝ)*(Fintype.card V-1:ℝ)) -
    (c:ℝ)*((S.size false:ℝ)*(S.size false-1:ℝ) + (S.size true:ℝ)*(S.size true-1:ℝ))

theorem grants (hr : Repeats D) (hp : Positive D f) {b c P : ℕ} (hP : b*S.reserve ≤ P) :
    S.allowance b c P ≤
      (∑ i ∈ S.singles f, ((P:ℝ) - S.bill b c i)) +
      ∑ i ∈ S.planes f, (2*(P:ℝ) - (S.bill b c i + S.bill b c (S.mate i))) := by
  have hw : (∑ j ∈ S.kept f, S.inside j) ≤ ∑ j, S.inside j :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => S.inside_nonneg i)
  have he (i : V) : 2*(P:ℝ) - (S.bill b c i + S.bill b c (S.mate i)) =
      ((P:ℝ)-S.bill b c i) + ((P:ℝ)-S.bill b c (S.mate i)) := by ring
  simp only [he]
  rw [← S.split_sum f (fun i => (P:ℝ)-S.bill b c i),sum_sub_distrib,sum_const,nsmul_eq_mul]
  simp only [bill,sum_add_distrib,← Finset.mul_sum]
  rw [allowance,← S.within_budget]
  linarith only [S.charge hr hp (b := (b:ℝ)) (P := P) (by positivity)
    (by exact_mod_cast hP),mul_le_mul_of_nonneg_left hw (Nat.cast_nonneg (α := ℝ) c)]

end Sides
end A57.Signs
end
