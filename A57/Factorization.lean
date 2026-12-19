import A57.Fields
import A57.Trace

/-!
# Decomposition into the radical fields

Group coordinates by the kernel of their evaluations on the rational
algebra. The pointwise inverse gives the separating idempotents. The
map to one chosen field per kernel is a rational algebra isomorphism.
The independence of the sign choices at each field is a consequence.
-/

set_option autoImplicit false
noncomputable section
namespace A57.Order.RootCode
open Matrix Finset
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V] (C : RootCode V)

def kernels : Setoid V where
  r i j := ∀ x : C.K, x.val i = 0 ↔ x.val j = 0
  iseqv := by
    constructor
    · exact fun _ _ => Iff.rfl
    · exact fun h x => (h x).symm
    · exact fun h g x => (h x).trans (g x)

abbrev Blocks := Quotient C.kernels

def block (i : V) : C.Blocks := Quotient.mk C.kernels i

theorem block_out (b : C.Blocks) : C.block b.out = b := Quotient.out_eq b

theorem blocks_iff (i j : V) :
    C.block i = C.block j ↔ ∀ x : C.K, x.val i = 0 ↔ x.val j = 0 := Quotient.eq

theorem block_one {i j : V} (h : C.block i = C.block j) (x : C.K) :
    x.val i = 1 ↔ x.val j = 1 := by
  simpa only [Subalgebra.coe_sub,Subalgebra.coe_one,Pi.sub_apply,Pi.one_apply,sub_eq_zero] using
    (C.blocks_iff i j).mp h (x-1)

variable {C} {z : V → ℝ} (h : C.Keep z)

include h in
theorem separate {i j : V} (hne : C.block i ≠ C.block j) :
    ∃ x : C.K, x.val i = 1 ∧ x.val j = 0 := by
  by_contra! hh
  apply hne
  rw [C.blocks_iff]
  intro x
  let y : C.K := ⟨x.val*x.val⁻¹,C.K.mul_mem x.property (pseudoinverse h x.property)⟩
  have hy (k : V) : y.val k = x.val k * (x.val k)⁻¹ := rfl
  constructor
  · intro hi
    by_contra hj
    apply hh (1-y)
    · change 1 - y.val i = 1
      simp [hy,hi]
    · change 1 - y.val j = 0
      simp [hy,hj]
  · intro hj
    by_contra hi
    exact hh y (by simp [hy,hi]) (by simp [hy,hj])

def idempotent (C : RootCode V) (b : C.Blocks) (i : V) : ℝ :=
  if C.block i = b then 1 else 0

include h in
theorem idempotent_mem (b : C.Blocks) : C.idempotent b ∈ C.K := by
  have he (j : V) : ∃ x : C.K, x.val b.out = 1 ∧ (C.block j ≠ b → x.val j = 0) := by
    by_cases ht : C.block j = b
    · exact ⟨1,rfl,fun hn => (hn ht).elim⟩
    · have hn : C.block b.out ≠ C.block j := by rw [C.block_out]; exact Ne.symm ht
      obtain ⟨x,hx,hy⟩ := separate h hn
      exact ⟨x,hx,fun _ => hy⟩
  choose x hx hz using he
  have eq : C.idempotent b = ∏ j, (x j).val := by
    funext i
    rw [idempotent,prod_apply]
    by_cases hi : C.block i = b
    · rw [if_pos hi]
      exact (prod_eq_one fun j _ =>
        (C.block_one ((C.block_out b).trans hi.symm) (x j)).mp (hx j)).symm
    · rw [if_neg hi]
      exact (prod_eq_zero (f := fun c => (x c).val i) (mem_univ i) (hz i hi)).symm
  rw [eq]
  exact C.K.prod_mem fun i _ => (x i).property

abbrev Products := (b : C.Blocks) → field h b.out

def toProducts : C.K →ₐ[ℚ] Products h :=
  AlgHom.pi fun b : C.Blocks => onto h b.out

theorem product_injective : Function.Injective (toProducts h) := by
  intro x y he
  apply Subtype.ext
  funext i
  let b := C.block i
  have hb : x.val b.out = y.val b.out :=
    congrArg Subtype.val (congrFun he b)
  have eq : (x-y).val b.out = 0 := sub_eq_zero.mpr hb
  exact sub_eq_zero.mp (((C.blocks_iff _ _).mp (C.block_out b) (x-y)).mp eq)

theorem product_surjective : Function.Surjective (toProducts h) := by
  intro t
  choose x hx using fun b : C.Blocks => onto_surjective h b.out (t b)
  let e := fun b : C.Blocks => C.idempotent b
  let _ : Fintype C.Blocks := Fintype.ofFinite _
  let y := ∑ b, e b * (x b).val
  have hy : y ∈ C.K := C.K.sum_mem fun b _ =>
    C.K.mul_mem (idempotent_mem h b) (x b).property
  refine ⟨⟨y,hy⟩,?_⟩
  funext b
  apply Subtype.ext
  change y b.out = (t b).val
  unfold y
  rw [Finset.sum_apply,sum_eq_single b]
  · simpa [e,idempotent,C.block_out] using
      (show e b b.out * (x b).val b.out = (t b).val by
        rw [show e b b.out = 1 by simp [e,idempotent,C.block_out],one_mul]
        exact congrArg Subtype.val (hx b))
  · intro a _ ha
    simp [e,idempotent,C.block_out,Ne.symm ha]
  · simp

/-- The algebra is a product with a field for each distinct evaluation kernel. -/
def factorization : C.K ≃ₐ[ℚ] Products h :=
  AlgEquiv.ofBijective (toProducts h) ⟨product_injective h,product_surjective h⟩

theorem factor_apply (x : C.K) (b : C.Blocks) :
    (factorization h x b).val = x.val b.out := rfl

theorem sq_iff (x y : C.K) :
    SameSquare x.val y.val ↔
      ∀ b, factorization h x b = factorization h y b ∨
           factorization h x b = -factorization h y b := by
  constructor
  · intro e b
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (e b.out) with h|h
    · exact Or.inl (Subtype.ext h)
    · exact Or.inr (Subtype.ext h)
  · intro e
    have eq : x^2 = y^2 := by
      apply (factorization h).injective
      rw [map_pow,map_pow]
      funext b
      rw [Pi.pow_apply,Pi.pow_apply]
      exact sq_eq_sq_iff_eq_or_eq_neg.mpr (e b)
    exact fun i => congrArg (fun w : C.K => w.val i) eq

theorem independent_signs (x : C.K) (s : C.Blocks → Bool) :
    ∃! y : C.K, SameSquare y.val x.val ∧ ∀ b, factorization h y b =
      if s b then -factorization h x b else factorization h x b := by
  let t : Products h := fun b => if s b then -factorization h x b else factorization h x b
  obtain ⟨y,he⟩ := (factorization h).surjective t
  refine ⟨y,⟨(sq_iff h y x).mpr ?_,fun b => congrFun he b⟩,?_⟩
  · intro b
    rw [he]
    simp only [t]
    split <;> simp
  · intro w hw
    exact (factorization h).injective ((funext hw.2).trans he.symm)

end A57.Order.RootCode
end
