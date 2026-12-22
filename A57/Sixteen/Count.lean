import A57.Sixteen.Rows
import A57.Sixteen.Triple

/-!
# The count that bounds a class of size four modulo eight

All but four planes share both diagonal blocks. Their cross
coefficients have one parity, distinct absolute values and are at most
the class size. This leaves room for a class of at most ten vertices.
-/
set_option autoImplicit false
noncomputable section
namespace A57.Signs.Sides
open Matrix Finset SpectralMixing A57.Order
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj] {D : Modes (G.adjMatrix ℝ)} (S : Sides D)
  (hw : ∀ i, ¬ whole (D.energy i))
include hw

theorem at_most_ten (hm : (S.level false).card % 8 = 4) : (S.level false).card ≤ 10 := by
  obtain ⟨hl,ht,_⟩ := S.halves hw
  have hm' : (S.level true).card % 8 = 4 := by rw [ht]; exact hm
  have hb : ((S.below.filter fun i =>
        S.block i false false ≠ -(S.block (S.rep false) false false % 2)) ∪
      (S.below.filter fun i =>
        S.block i true true ≠ -(S.block (S.rep false) true true % 2))).card ≤ 4 := by
    have h1 := S.few hw hm (S.rep false)
    have h2 := S.few hw hm' (S.rep false)
    exact (card_union_le _ _).trans (by omega)
  generalize hbad : (S.below.filter fun i =>
        S.block i false false ≠ -(S.block (S.rep false) false false % 2)) ∪
      (S.below.filter fun i =>
        S.block i true true ≠ -(S.block (S.rep false) true true % 2)) = bad at hb
  have hgood : ∀ i ∈ S.below \ bad,
      S.block i false false = -(S.block (S.rep false) false false % 2) ∧
      S.block i true true = -(S.block (S.rep false) true true % 2) := by
    intro i hi
    obtain ⟨hil,hib⟩ := mem_sdiff.mp hi
    rw [← hbad,mem_union,mem_filter,mem_filter] at hib
    push Not at hib
    exact ⟨hib.1 hil,hib.2 hil⟩
  have inj : Set.InjOn (fun i : V => (S.block i false true).natAbs / 2)
      (S.below \ bad : Finset V) := by
    intro i hi j hj hij
    have hi' : i ∈ S.below \ bad := hi
    have hj' : j ∈ S.below \ bad := hj
    have hij' : (S.block i false true).natAbs / 2 = (S.block j false true).natAbs / 2 := hij
    by_contra hne
    obtain ⟨xi,yi⟩ := hgood i hi'
    obtain ⟨xj,yj⟩ := hgood j hj'
    have li : D.energy i < S.partner i := (mem_filter.mp (mem_sdiff.mp hi').1).2
    have lj : D.energy j < S.partner j := (mem_filter.mp (mem_sdiff.mp hj').1).2
    have par : Even (S.block i false true - S.block j false true) :=
      S.parity i j (S.rep false) true
    rw [Int.even_iff] at par
    have ai := Int.natAbs_eq (S.block i false true)
    have aj := Int.natAbs_eq (S.block j false true)
    have habs : (S.block i false true).natAbs = (S.block j false true).natAbs := by omega
    have hsq : S.block i false true * S.block i true false =
        S.block j false true * S.block j true false := by
      rw [← S.equal_cross hw i,← S.equal_cross hw j]
      rcases Int.natAbs_eq_natAbs_iff.mp habs with h|h
      · rw [h]
      · rw [h]
        ring
    have e1 : D.energy j ≠ D.energy i := fun h => hne (unique S.split S.rank (hw j) i h).symm
    rcases S.same_plane i j (xj.trans xi.symm) (yj.trans yi.symm) hsq.symm with h|h
    · exact e1 h
    · rcases S.same_plane j i (xi.trans xj.symm) (yi.trans yj.symm) hsq with h'|h'
      · exact e1 h'.symm
      · linarith
  have maps : ∀ i ∈ S.below \ bad, (fun i : V => (S.block i false true).natAbs / 2) i ∈
      range ((S.level false).card / 2 + 1) := by
    intro i _
    have h1 : |S.block i false true| ≤ (((S.level true).erase (S.rep false)).card : ℤ) :=
      S.coeff_abs i (S.rep false) true
    have h2 : ((S.level true).erase (S.rep false)).card ≤ (S.level true).card := card_erase_le
    have h3 := Int.natAbs_eq (S.block i false true)
    rw [abs_le] at h1
    simp only [mem_range]
    omega
  have hc : (S.below \ bad).card ≤ (range ((S.level false).card / 2 + 1)).card :=
    card_le_card_of_injOn (fun i : V => (S.block i false true).natAbs / 2)
      (by intro x hx; exact maps x hx) inj
  rw [card_range] at hc
  have hg := le_card_sdiff bad S.below
  omega

theorem four_dvd {b : Bool} (h3 : 2 < (S.level b).card) : 4 ∣ (S.level b).card := by
  obtain ⟨u,v,w,hu,hv,hx,huv,huw,hvw⟩ := two_lt_card_iff.mp h3
  rw [S.mem] at hu hv hx
  have b1 := S.rows_int hw hu hu
  have b2 := S.rows_int hw hu hv
  have b3 := S.rows_int hw hu hx
  have b4 := S.rows_int hw hv hx
  rw [if_pos rfl] at b1
  rw [if_neg (Ne.symm huv)] at b2
  rw [if_neg (Ne.symm huw)] at b3
  rw [if_neg (Ne.symm hvw)] at b4
  exact four_dvd_of_sign_rows S.below (fun i => S.sign i u) (fun i => S.sign i v)
    (fun i => S.sign i w) (fun i => S.one i u) (fun i => S.one i v)
    (fun i => S.one i w) b1 b2 b3 b4

theorem not_single : (S.level false).card ≠ 1 := by
  intro h1
  obtain ⟨_,ht,_⟩ := S.halves hw
  have z : ∀ b, S.block (S.rep false) b b = 0 := by
    intro b
    have hb : (S.level b).card = 1 := by
      cases b
      · exact h1
      · rw [ht]
        exact h1
    have h := S.coeff_abs (S.rep false) (S.rep b) b
    have hmem : S.rep b ∈ S.level b := (S.mem _ _).mpr (S.chosen b)
    rw [card_erase_of_mem hmem,hb] at h
    exact abs_nonpos_iff.mp (by simpa [block] using h)
  have q := S.quadratic (S.rep false)
  rw [z false,z true,← S.equal_cross hw (S.rep false)] at q
  have hz : (D.energy (S.rep false) - S.block (S.rep false) false true) *
      (D.energy (S.rep false) + S.block (S.rep false) false true) = 0 := by
    simp only [Int.cast_zero,sub_zero] at q
    linear_combination q
  rcases mul_eq_zero.mp hz with h|h
  · exact hw (S.rep false) ⟨S.block (S.rep false) false true,sub_eq_zero.mp h⟩
  · exact hw (S.rep false) ⟨-S.block (S.rep false) false true,by push_cast; linarith⟩

include S in
/-- Two states and no integer eigenvalue leave the orders four, eight
and the multiples of sixteen. -/
theorem orders : Fintype.card V = 4 ∨ Fintype.card V = 8 ∨ 16 ∣ Fintype.card V := by
  obtain ⟨_,_,hn⟩ := S.halves hw
  have h1 := S.not_single hw
  have h0 : 0 < (S.level false).card :=
    card_pos.mpr ⟨S.rep false,(S.mem _ _).mpr (S.chosen false)⟩
  rcases Nat.lt_or_ge (S.level false).card 3 with h|h
  · left
    omega
  · have h4 := S.four_dvd hw (b := false) (by omega)
    by_cases h8 : (S.level false).card % 8 = 4
    · have h10 := S.at_most_ten hw h8
      right
      left
      omega
    · right
      right
      omega

end A57.Signs.Sides
end
