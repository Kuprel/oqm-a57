import A57.Hankel.Walks

/-!
# Recovering the two Gram matrices and the three ports

A graph with the specified moments realizes both forms in every choice
of pivots. When the first form is nonsingular its walk columns are a
basis. The linear solves recover all three initial vectors.
-/
set_option autoImplicit false
namespace A57.Hankel
open Matrix Finset A57.Boundary SpectralMixing.Layers.Exact
variable {V : Type*} [Fintype V] [LinearOrder V]
  {w : Word V} {M : Mat V} {q : Bool → V} (p : Pivots V)

theorem read_walk (h : walkRecord (liftMatrix M) q = decode w) (k : Index V)
    (b : Bool) (u : Port) :
    read w k (some b) u = (M ^ k.val *ᵥ seed q u) (q b) := by
  have e : read w k (some b) u = product (M ^ k.val) (seed q (some b)) (seed q u) := by
    apply (Rat.cast_inj (α := ℝ)).mp
    rw [lift_sum,h,lift_read]
  rw [e,product,seed,single_dotProduct,one_mul]

theorem col_walk (M : Mat V) (q : Bool → V) (i : V) :
    (columns M q p).col i = (M ^ (p i).2.val) *ᵥ seed q (some (p i).1) := by
  rw [seed,mulVec_single_one]
  rfl

theorem power_symm (hs : Mᵀ = M) (k : ℕ) (i j : V) :
    (M ^ k) i j = (M ^ k) j i := by
  have h : (M ^ k)ᵀ = M ^ k := by rw [transpose_pow,hs]
  exact congrArg (fun A : Mat V => A j i) h

theorem pairing (q : Bool → V) (hs : Mᵀ = M) (x : Vec V) (i : V) :
    ((columns M q p)ᵀ *ᵥ x) i = (M ^ (p i).2.val *ᵥ x) (q (p i).1) := by
  exact sum_congr rfl fun j _ => congrArg (· * x j) (power_symm hs _ _ _)

theorem gram (hs : Mᵀ = M) (h : walkRecord (liftMatrix M) q = decode w) :
    (columns M q p)ᵀ * columns M q p = form w p false := by
  ext i j
  change ((columns M q p)ᵀ *ᵥ (columns M q p).col j) i =
    read w (degree (p i) (p j) false) (some (p i).1) (some (p j).1)
  rw [pairing p q hs,col_walk,mulVec_mulVec,← pow_add,read_walk h]
  rfl

theorem next_gram (hs : Mᵀ = M) (h : walkRecord (liftMatrix M) q = decode w) :
    (columns M q p)ᵀ * M * columns M q p = form w p true := by
  ext i j
  rw [Matrix.mul_assoc]
  change ((columns M q p)ᵀ *ᵥ (M *ᵥ (columns M q p).col j)) i =
    read w (degree (p i) (p j) true) (some (p i).1) (some (p j).1)
  rw [pairing p q hs,col_walk,mulVec_mulVec _ M,← pow_succ',mulVec_mulVec,← pow_add,read_walk h]
  rfl

theorem port_gram (hs : Mᵀ = M) (h : walkRecord (liftMatrix M) q = decode w) (u : Port) :
    (columns M q p)ᵀ *ᵥ seed q u = rhs w p u := by
  funext i
  rw [pairing p q hs,rhs,read_walk h]

theorem nonsingular (hs : Mᵀ = M) (h : walkRecord (liftMatrix M) q = decode w) :
    (form w p false).det ≠ 0 ↔ (columns M q p).det ≠ 0 := by
  rw [← gram p hs h,det_mul,det_transpose]
  simp

theorem recover (hs : Mᵀ = M) (h : walkRecord (liftMatrix M) q = decode w)
    (hd : (form w p false).det ≠ 0) :
    Model (space w p) M q (columns M q p) (columns M q p)⁻¹ := by
  have hu : IsUnit (columns M q p).det := isUnit_iff_ne_zero.mpr ((nonsingular p hs h).mp hd)
  refine ⟨Matrix.nonsing_inv_mul _ hu,gram p hs h,next_gram p hs h,fun u => ?_⟩
  have ht : IsUnit (columns M q p)ᵀ := by
    rw [Matrix.isUnit_iff_isUnit_det,det_transpose]
    exact hu
  apply Matrix.mulVec_injective_of_isUnit ht
  rw [mulVec_mulVec,gram p hs h,port_gram p hs h]
  exact solve_port hd u

end A57.Hankel
