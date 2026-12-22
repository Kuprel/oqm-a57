import A57.Signs.Conclusions

/-!
# Orthogonal sign parts on one class

Take columns whose sign parts on one class are mutually orthogonal.
There are at most as many of them as vertices in the class. If the
two numbers agree, the rows of signs are orthogonal as well.
-/
set_option autoImplicit false
noncomputable section
namespace A57.Signs.Sides
open Matrix Finset SpectralMixing A57.Order
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj] {D : Modes (G.adjMatrix ℝ)} (S : Sides D)

theorem part_on (i : V) {u : V} {b : Bool} (h : S.side u = b) :
    S.part i b u = S.sign i u := by
  simp [part,h]

theorem part_off (i : V) {u : V} {b : Bool} (h : S.side u ≠ b) : S.part i b u = 0 := by
  simp [part,h]

theorem part_mul_self (i u : V) (b : Bool) :
    S.part i b u * S.part i b u = if S.side u = b then 1 else 0 := by
  by_cases h : S.side u = b
  · rw [S.part_on i h,if_pos h,← pow_two,S.sq]
  · rw [S.part_off i h,if_neg h,mul_zero]

theorem part_self (i : V) (b : Bool) :
    S.part i b ⬝ᵥ S.part i b = (S.level b).card := by
  unfold dotProduct level
  simp only [S.part_mul_self]
  rw [sum_boole]

theorem part_cross (i u : V) : S.part i false u * S.part i true u = 0 := by
  cases h : S.side u <;> simp [part,h]

/-- The parts on one class of the chosen columns are mutually orthogonal. -/
def Orthogonal (I : Finset V) (b : Bool) : Prop :=
  ∀ i ∈ I, ∀ j ∈ I, i ≠ j → S.part i b ⬝ᵥ S.part j b = 0

/-- One row of the Gram matrix of the rows of signs. -/
def gramRow (I : Finset V) (b : Bool) (u w : V) : ℝ :=
  ∑ i ∈ I, S.part i b u * S.part i b w

theorem gramRow_self (I : Finset V) {b : Bool} {u : V} (hu : S.side u = b) :
    S.gramRow I b u u = I.card := by
  unfold gramRow
  simp only [S.part_mul_self,if_pos hu,sum_const,nsmul_eq_mul,mul_one]

theorem gram_expand {I : Finset V} {b : Bool} (ho : S.Orthogonal I b) {u : V}
    (hu : S.side u = b) :
    ∑ w, S.gramRow I b u w ^ 2 = (I.card : ℝ) * (S.level b).card := by
  have h1 : ∀ w, S.gramRow I b u w ^ 2 =
      ∑ i ∈ I, ∑ j ∈ I, (S.part i b u * S.part j b u) * (S.part i b w * S.part j b w) := by
    intro w
    unfold gramRow
    rw [pow_two,Finset.sum_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    exact sum_congr rfl fun j _ => by ring
  have h2 : ∀ i ∈ I, ∑ w, ∑ j ∈ I,
      (S.part i b u * S.part j b u) * (S.part i b w * S.part j b w) = (S.level b).card := by
    intro i hi
    rw [sum_comm]
    have h3 : ∀ j ∈ I, ∑ w, (S.part i b u * S.part j b u) * (S.part i b w * S.part j b w) =
        (S.part i b u * S.part j b u) * (S.part i b ⬝ᵥ S.part j b) := by
      intro j _
      rw [dotProduct,Finset.mul_sum]
    rw [sum_congr rfl h3,sum_eq_single i]
    · rw [S.part_self,S.part_mul_self,if_pos hu,one_mul]
    · intro j hj hne
      rw [ho i hi j hj (Ne.symm hne),mul_zero]
    · intro h
      exact absurd hi h
  rw [sum_congr rfl fun w _ => h1 w,sum_comm,sum_congr rfl h2,sum_const,nsmul_eq_mul]

theorem family_le {I : Finset V} {b : Bool} (ho : S.Orthogonal I b) :
    I.card ≤ (S.level b).card := by
  have hf := S.gram_expand ho (S.chosen b)
  have hs : S.gramRow I b (S.rep b) (S.rep b) ^ 2 ≤ ∑ w, S.gramRow I b (S.rep b) w ^ 2 :=
    single_le_sum (f := fun w => S.gramRow I b (S.rep b) w ^ 2)
      (fun _ _ => sq_nonneg _) (mem_univ (S.rep b))
  rw [hf,S.gramRow_self I (S.chosen b)] at hs
  by_contra hlt
  have h1 : ((S.level b).card : ℝ) < I.card := by exact_mod_cast not_le.mp hlt
  have h2 : (0 : ℝ) ≤ (S.level b).card := Nat.cast_nonneg _
  have h3 : (0 : ℝ) < I.card := lt_of_le_of_lt h2 h1
  nlinarith [mul_lt_mul_of_pos_left h1 h3]

theorem family_complete {I : Finset V} {b : Bool} (ho : S.Orthogonal I b)
    (hc : I.card = (S.level b).card) {u w : V} (hu : S.side u = b) (hne : w ≠ u) :
    S.gramRow I b u w = 0 := by
  have hf := S.gram_expand ho hu
  have hsplit : S.gramRow I b u u ^ 2 + ∑ x ∈ univ.erase u, S.gramRow I b u x ^ 2 =
      ∑ x, S.gramRow I b u x ^ 2 :=
    add_sum_erase univ (fun x => S.gramRow I b u x ^ 2) (mem_univ u)
  rw [hf,S.gramRow_self I hu,hc] at hsplit
  have hz : ∑ x ∈ univ.erase u, S.gramRow I b u x ^ 2 = 0 := by nlinarith [hsplit]
  have h := (sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp hz w
    (mem_erase.mpr ⟨hne,mem_univ w⟩)
  exact (pow_eq_zero_iff two_ne_zero).mp h

end A57.Signs.Sides
end
