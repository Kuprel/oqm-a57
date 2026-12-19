import A57.Catalogue

/-!
# The finite discriminant group of a rational pool

Take a finite set of unit vectors with rational pairings. Use their
integer span modulo the elements pairing integrally with the span.
The quotient is finite before selecting any subgroup or labeling any
vertices. A self-perpendicular subgroup lifts to an integral group.
-/

set_option autoImplicit false
noncomputable section
namespace A57.Order
open Matrix Finset
open scoped Classical
variable {V : Type*} [Fintype V]

theorem pairing_comm (p x y : V → ℝ) : pairing p x y = pairing p y x :=
  dotProduct_comm _ _

theorem pairing_add (p x y z : V → ℝ) :
    pairing p (x+y) z = pairing p x z + pairing p y z := by
  simp only [pairing,mul_add,add_dotProduct]

theorem pairing_neg (p x y : V → ℝ) : pairing p (-x) y = - pairing p x y := by
  simp only [pairing,mul_neg,neg_dotProduct]

theorem pairing_zero (p y : V → ℝ) : pairing p 0 y = 0 := by
  simp [pairing]

theorem pairing_int (p x y : V → ℝ) (d : ℤ) :
    pairing p (d • x) y = (d:ℝ) * pairing p x y := by
  rw [pairing,mul_smul_comm,smul_dotProduct,zsmul_eq_mul,pairing]

structure Pool (V : Type*) [Fintype V] where
  p : V → ℝ
  nz : ∀ i, p i ≠ 0
  X : Finset (V → ℝ)
  unit : ∀ x ∈ X, pairing p x x = 1
  rational : ∀ x ∈ X, ∀ y ∈ X, rat (pairing p x y)

namespace Pool
variable (P : Pool V)

def R : AddSubgroup (V → ℝ) := AddSubgroup.closure (↑P.X : Set (V → ℝ))

theorem root {x : V → ℝ} (h : x ∈ P.X) : x ∈ P.R :=
  AddSubgroup.subset_closure h

def gen (a : ↥P.X) : P.R := ⟨a,P.root a.property⟩

def radical : AddSubgroup P.R where
  carrier := {x | ∀ y ∈ P.X, whole (pairing P.p x y)}
  zero_mem' := by
    intro y _
    rw [AddSubgroup.coe_zero,pairing_zero]
    exact ⟨0,by simp⟩
  add_mem' := by
    intro x z hx hz y hy
    rw [AddSubgroup.coe_add,pairing_add]
    exact whole_add (hx y hy) (hz y hy)
  neg_mem' := by
    intro x hx y hy
    rw [AddSubgroup.coe_neg,pairing_neg]
    exact whole_neg (hx y hy)

abbrev Group := P.R ⧸ P.radical

def residue : P.R →+ P.Group := QuotientAddGroup.mk' P.radical

theorem residue_zero (x : P.R) : P.residue x = 0 ↔
    ∀ y ∈ P.R, whole (pairing P.p x y) := by
  rw [residue,QuotientAddGroup.mk'_apply,QuotientAddGroup.eq_zero_iff]
  constructor
  · intro h y hy
    induction hy using AddSubgroup.closure_induction with
    | mem y hy => exact h y hy
    | zero => rw [pairing_comm,pairing_zero]; exact ⟨0,by simp⟩
    | add y z _ _ hy hz =>
      rw [pairing_comm,pairing_add,pairing_comm _ y,pairing_comm _ z]
      exact whole_add hy hz
    | neg y _ hy =>
      rw [pairing_comm,pairing_neg,pairing_comm]
      exact whole_neg hy
  · exact fun h y hy => h y (P.root hy)

theorem torsion (a : ↥P.X) : ∃ d : ℕ, 0 < d ∧ (d:ℤ) • P.residue (P.gen a) = 0 := by
  have h (y : ↥P.X) : ∃ c : ℚ, pairing P.p (P.gen a) y = c :=
    P.rational a a.property y y.property
  choose c hc using h
  let d := ∏ y, (c y).den
  refine ⟨d,prod_pos (fun _ _ => Rat.den_pos _),?_⟩
  rw [← map_zsmul,residue,QuotientAddGroup.mk'_apply,QuotientAddGroup.eq_zero_iff]
  intro y hy
  let t : ↥P.X := ⟨y,hy⟩
  change whole (pairing P.p (↑((d:ℤ) • P.gen a) : V → ℝ) t)
  rw [AddSubgroup.coe_zsmul,pairing_int,hc]
  have hd : (c t).den ∣ d := dvd_prod_of_mem (fun i => (c i).den) (mem_univ t)
  obtain ⟨k,hk⟩ := hd
  refine ⟨(c t).num * k,?_⟩
  have hn : ((c t).den:ℝ) ≠ 0 := by exact_mod_cast (c t).den_ne_zero
  rw [hk,Rat.cast_def]
  push_cast
  field_simp

theorem generated (x : P.R) : ∃ a : ↥P.X → ℤ, x = ∑ i, a i • P.gen i := by
  obtain ⟨x,hx⟩ := x
  induction hx using AddSubgroup.closure_induction with
  | mem x hx =>
    let i : ↥P.X := ⟨x,hx⟩
    refine ⟨Pi.single i 1,?_⟩
    rw [sum_eq_single i]
    · rw [Pi.single_eq_same,one_smul]
      rfl
    · intro j _ hj
      rw [Pi.single_eq_of_ne hj,zero_smul]
    · simp
  | zero => exact ⟨0,by simp; rfl⟩
  | add x y hx hy ih jh =>
    obtain ⟨a,ha⟩ := ih
    obtain ⟨b,hb⟩ := jh
    refine ⟨a+b,?_⟩
    simp only [Pi.add_apply,add_zsmul,sum_add_distrib,← ha,← hb]
    rfl
  | neg x hx ih =>
    obtain ⟨a,ha⟩ := ih
    refine ⟨-a,?_⟩
    simp only [Pi.neg_apply,neg_smul,sum_neg_distrib,← ha]
    rfl

instance group_finite : Finite P.Group := by
  choose d hd he using P.torsion
  let f : (∀ i, Fin (d i)) → P.Group :=
    fun a => ∑ i, ((a i).val:ℤ) • P.residue (P.gen i)
  apply Finite.of_surjective f
  intro x
  obtain ⟨y,rfl⟩ := QuotientAddGroup.mk'_surjective P.radical x
  obtain ⟨b,hb⟩ := P.generated y
  have hp (i : ↥P.X) : 0 < (d i:ℤ) := by exact_mod_cast hd i
  let a : ∀ i, Fin (d i) := fun i =>
    ⟨(b i % (d i:ℤ)).toNat,by
      have h := Int.emod_lt_of_pos (b i) (hp i)
      have := hd i
      omega⟩
  refine ⟨a,?_⟩
  change f a = P.residue y
  rw [hb,map_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [map_zsmul]
  have hi : ((a i).val:ℤ) = b i % (d i:ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ (hp i).ne')
  rw [hi]
  have h := congrArg (fun z : ℤ => z • P.residue (P.gen i))
    (Int.emod_add_mul_ediv (b i) (d i))
  simpa only [add_zsmul,mul_comm (d i:ℤ),mul_zsmul,he,smul_zero,add_zero] using h

end Pool
end A57.Order
end
