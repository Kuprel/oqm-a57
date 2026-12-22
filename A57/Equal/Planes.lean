import A57.Equal.Table
import A57.Gap
import A57.PrimeOrders

/-!
# Counting planes and integer modes in a two-state graph

Remove the positive mode and its conjugate. The other noninteger modes
pair into planes, each with a balanced sign vector on either class.
There are fewer planes than vertices in a class. A plane whose cost is
below the threshold has its quadratic in the table, and distinct planes
have distinct quadratics. The integer modes have distinct costs when both
diagonal coefficients have the same parity and the spectrum is simple.
-/
set_option autoImplicit false
noncomputable section
namespace A57.Signs
open Matrix Finset SpectralMixing A57.Order A57.Equal
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj] {D : Modes (G.adjMatrix ℝ)}
namespace Sides
variable (S : Sides D) {i j f : V}

/-- The cross product of a noninteger mode is the reduced product times a square. -/
theorem index_cross (hi : ¬ whole (D.energy i)) : ∃ k : ℕ, 0 < k ∧
    (S.block i false true : ℝ) * S.block i true false = (S.index : ℝ) * (k:ℝ)^2 := by
  have hn := S.cross_pos hi
  have hu : S.size false * (S.block i false true).natAbs =
      S.size true * (S.block i true false).natAbs := by
    simpa [Int.natAbs_mul] using congrArg Int.natAbs (S.cross hi)
  have ht : 0 < (S.block i false true).natAbs * (S.block i true false).natAbs := by
    rw [← Int.natAbs_mul]
    exact Int.natAbs_pos.mpr hn.ne'
  obtain ⟨k,hk,hz⟩ := combine (S.size_pos _) (S.size_pos _) hu ht
  have h : S.block i false true * S.block i true false = ((S.index * k^2 : ℕ) : ℤ) := by
    rw [← Int.natAbs_of_nonneg hn.le,Int.natAbs_mul,hz]
    rfl
  exact ⟨k,hk,by exact_mod_cast h⟩

/-- Each block of a mode has the same parity as that block of any other mode. -/
theorem block_parity (i j : V) (a b : Bool) : S.block i a b % 2 = S.block j a b % 2 := by
  have h : Even (S.block i a b - S.block j a b) := S.parity i j (S.rep a) b
  rw [Int.even_iff] at h
  omega

theorem one_le_cost (x : ℤ) : (1:ℝ) ≤ cost x := by
  have h : (1:ℤ) ≤ (2*x+1)^2 := by have := sq_pos_of_ne_zero (show 2*x+1 ≠ 0 by omega); omega
  unfold cost
  exact_mod_cast h

/-- The least cost of a plane. -/
theorem plane_floor (hi : i ∈ S.planes f) :
    2 + 8 * (S.index : ℝ) ≤ cost (D.energy i) + cost (D.energy (S.mate i)) := by
  have hn := (S.plane_iff.mp hi).2.1
  obtain ⟨k,hk,hz⟩ := S.index_cross hn
  have hk1 : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hu : (0:ℝ) ≤ S.index := Nat.cast_nonneg _
  have c1 := one_le_cost (S.block i false false)
  have c2 := one_le_cost (S.block i true true)
  rw [S.pair_cost hn,mul_assoc,hz]
  nlinarith [mul_nonneg hu (show (0:ℝ) ≤ (k:ℝ)^2 - 1 by nlinarith)]

/-- The larger root of the quadratic with the given trace and determinant. -/
def Root (θ : ℝ) (e : ℤ × ℤ) : Prop :=
  0 < 2*θ - e.1 ∧ (2*θ - (e.1:ℝ))^2 = (e.1:ℝ)^2 - 4*e.2

/-- A plane of cost below the threshold has its quadratic in the table. -/
theorem plane_entry (hi : i ∈ S.planes f) {T : ℕ}
    (hT : cost (D.energy i) + cost (D.energy (S.mate i)) < T) :
    ∃ e ∈ table S.index (S.block f false false % 2) (S.block f true true % 2) T,
      Root (D.energy i) e ∧ (price e : ℝ) = cost (D.energy i) + cost (D.energy (S.mate i)) := by
  obtain ⟨_,hn,hlt⟩ := S.plane_iff.mp hi
  obtain ⟨k,hk,hz⟩ := S.index_cross hn
  have hq := S.quadratic i
  unfold partner at hlt
  have hc : cost (D.energy i) + cost (D.energy (S.mate i)) =
      (((2*S.block i false false+1)^2 + (2*S.block i true true+1)^2 +
        8*(S.index : ℤ)*(k:ℤ)^2 : ℤ) : ℝ) := by
    rw [S.pair_cost hn]
    unfold cost
    push_cast
    linear_combination 8 * hz
  have hns : ∀ m : ℕ, (m:ℤ)^2 ≠ (S.block i false false - S.block i true true)^2 +
      4*(S.index : ℤ)*(k:ℤ)^2 := by
    intro m hm
    have hm' : (m:ℝ)^2 = ((S.block i false false : ℝ) - S.block i true true)^2 +
        4*(S.index : ℝ)*(k:ℝ)^2 := by exact_mod_cast hm
    have he := (sq_eq_sq₀ (by linarith) (Nat.cast_nonneg m)).mp
      (show (2*D.energy i - S.block i false false - S.block i true true)^2 = (m:ℝ)^2 by
        rw [hm']
        linear_combination 4 * hq + 4 * hz)
    apply S.not_rational hn (((S.block i false false : ℚ) + S.block i true true + m)/2)
    push_cast
    linarith
  have hm := in_table S.index_info.1 hk (by rw [hc] at hT; exact_mod_cast hT) hns
  rw [S.block_parity i f false false,S.block_parity i f true true] at hm
  refine ⟨_,hm,⟨?_,?_⟩,?_⟩
  · push_cast
    linarith
  · push_cast
    linear_combination 4 * hq + 4 * hz
  · rw [hc,← price_eq,Int.cast_natCast]

/-- The total discount of the planes below a threshold. -/
theorem plane_loss (T : ℕ) :
    (∑ i ∈ S.planes f, ((T:ℝ) - (cost (D.energy i) + cost (D.energy (S.mate i))))) ≤
      (loss S.index (S.block f false false % 2) (S.block f true true % 2) T : ℕ) := by
  let _ : Nonempty (ℤ × ℤ) := ⟨(0,0)⟩
  unfold loss
  apply Gap.cover _ _ _ (fun e => T - price e) (fun i e => Root (D.energy i) e)
  · intro i hi hg
    obtain ⟨e,he,hr,hp⟩ := S.plane_entry (f := f) hi (T := T) (by linarith)
    exact ⟨e,he,hr,hp ▸ truncated T (price e)⟩
  · intro i hi j _ e hi' hj'
    refine unique S.split S.rank (S.plane_iff.mp hi).2.1 _ ?_
    have := (sq_eq_sq₀ hi'.1.le hj'.1.le).mp (hi'.2.trans hj'.2.symm)
    linarith

/-- All modes but two are integer modes or lie in the planes. -/
theorem singles_many : Fintype.card V ≤ (S.singles f).card + 2 * (S.planes f).card + 2 := by
  have h := S.split_sum f (fun _ => (1:ℝ))
  simp only [sum_const,nsmul_eq_mul,mul_one] at h
  have hk : (S.kept f).card = (S.singles f).card + 2 * (S.planes f).card := by
    have : ((S.kept f).card : ℝ) = ((S.singles f).card + 2 * (S.planes f).card : ℕ) := by
      push_cast
      linarith
    exact_mod_cast this
  have h1 := pred_card_le_card_erase (s := univ.erase f) (a := S.mate f)
  have h2 := pred_card_le_card_erase (s := (univ : Finset V)) (a := f)
  rw [card_univ] at h2
  unfold kept at hk
  omega

/-- The planes and the positive mode give orthogonal sign vectors on each class. -/
theorem planes_few (hp : Positive D f) (b : Bool) : (S.planes f).card + 1 ≤ S.size b := by
  have hf : f ∉ S.planes f := fun h => (S.kept_iff.mp (S.plane_iff.mp h).1).1 rfl
  have pf (i : V) (hi : i ∈ S.planes f) : S.part f b ⬝ᵥ S.part i b = 0 := by
    obtain ⟨hk,hn,_⟩ := S.plane_iff.mp hi
    rw [← S.balanced hp hn (S.kept_iff.mp hk).1 (S.complement hk hn) b]
    simp only [dotProduct]
    refine sum_congr rfl fun u _ => ?_
    simp only [part,S.positive_sign hp]
    split <;> simp
  have h := S.card_orthogonal b (insert f (S.planes f)) (by
    intro i hi j hj hne
    rcases mem_insert.mp hi with rfl|hi <;> rcases mem_insert.mp hj with rfl|hj
    · exact absurd rfl hne
    · exact pf j hj
    · rw [dotProduct_comm]; exact pf i hi
    · exact S.same_half (S.plane_iff.mp hi).2.1 (S.plane_iff.mp hj).2.1 hne
        (Or.inr ⟨(S.plane_iff.mp hi).2.2,(S.plane_iff.mp hj).2.2⟩) b)
  rwa [card_insert_of_notMem hf] at h

theorem kept_budget (hp : Positive D f) :
    (∑ i ∈ S.singles f, cost (D.energy i)) +
      ∑ i ∈ S.planes f, (cost (D.energy i) + cost (D.energy (S.mate i))) ≤
      (Fintype.card V : ℝ) * (Fintype.card V - 1 : ℝ) := by
  rw [← S.split_sum f (fun i => cost (D.energy i))]
  exact (sum_le_sum_of_subset_of_nonneg (erase_subset _ _) (fun _ _ _ => sq_nonneg _)).trans
    (budget D hp)

theorem singles_two : ((S.singles f).card : ℝ) * (((S.singles f).card : ℝ)^2 - 1) ≤
    3 * ∑ i ∈ S.singles f, cost (D.energy i) := by
  obtain ⟨P,hinj⟩ := S.colors
  exact two_lists _ D.energy P (fun j hj => (S.single_iff.mp hj).2)
    (fun u hu v hv => hinj u v (S.single_iff.mp hu).2 (S.single_iff.mp hv).2)

/-- With diagonals of one parity an integer energy z has the parity of x + BC. -/
theorem single_parity (he : S.block f false false % 2 = S.block f true true % 2) {z : ℤ}
    (hz : D.energy i = z) :
    z % 2 = (S.block f false false + S.block f false true * S.block f true false) % 2 := by
  have q : (z - S.block i false false) * (z - S.block i true true) =
      S.block i false true * S.block i true false := by
    apply Int.cast_injective (α := ℝ)
    push_cast
    rw [← hz,S.quadratic]
  have hx := S.block_parity i f false false
  have hy := S.block_parity i f true true
  have hm : ((z - S.block i false false) * (z - S.block i true true)) % 2 =
      (S.block f false true * S.block f true false) % 2 := by
    rw [q,Int.mul_emod,S.block_parity i f false true,S.block_parity i f true false,
      ← Int.mul_emod]
  have hs : (z - S.block i true true) % 2 = (z - S.block i false false) % 2 := by omega
  rw [Int.mul_emod,hs] at hm
  rcases Int.emod_two_eq_zero_or_one (z - S.block i false false) with h|h <;>
    rw [h] at hm <;> omega

/-- With diagonals of one parity all integer energies have one parity. -/
theorem singles_one (hs : Function.Injective D.energy)
    (he : S.block f false false % 2 = S.block f true true % 2) :
    threshold (S.singles f).card ≤ 3 * ∑ i ∈ S.singles f, cost (D.energy i) := by
  apply one_list _ D.energy (fun j hj => (S.single_iff.mp hj).2)
  intro i hi j hj hc
  obtain ⟨zi,hzi⟩ := (S.single_iff.mp hi).2
  obtain ⟨zj,hzj⟩ := (S.single_iff.mp hj).2
  simp only [Function.comp] at hc
  rw [hzi,hzj] at hc
  have par : Even (zi - zj) := by
    have h1 := S.single_parity he hzi
    have h2 := S.single_parity he hzj
    rw [Int.even_iff]
    omega
  apply hs
  rw [hzi,hzj,same_value hc par]

end Sides
end A57.Signs
end
