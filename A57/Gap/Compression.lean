import A57.Gap.Within

/-!
# Compressing to a noninteger plane

For a row in one class, its two coordinates in the eigenbasis of the
plane cost at least its projection on the supported sign direction.
Summing the two class estimates avoids a choice of normalized signs.
-/
set_option autoImplicit false
noncomputable section
namespace A57.Signs
open Matrix Finset SpectralMixing A57.Order
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj] {D : Modes (G.adjMatrix ℝ)}

theorem pair_bound (x y u v : ℝ) :
    (x*u+y*v)^2 ≤ (x^2+y^2)*(u^2+v^2) := by nlinarith [sq_nonneg (x*v-y*u)]

namespace Sides
variable (S : Sides D) {i j f : V}

theorem part_norm (i : V) (b : Bool) :
    S.part i b ⬝ᵥ S.part i b = S.size b := by
  have h (u : V) : S.part i b u * S.part i b u = if S.side u = b then (1:ℝ) else 0 := by
    rw [← _root_.sq,part]
    split <;> simp [S.sq]
  simp only [dotProduct,h,sum_boole,size,level]

theorem compression (hi : ¬ whole (D.energy i)) (b : Bool) (z : V → ℝ) :
    (z ⬝ᵥ S.part i b)^2 ≤ S.size b *
      ((z ⬝ᵥ D.Q.col i)^2 + (z ⬝ᵥ D.Q.col (S.mate i))^2) := by
  have h : (S.size b:ℝ) = S.overlap i i b ^ 2 + S.overlap i (S.mate i) b ^ 2 := by
    rw [← S.part_norm i b,S.on_pair hi b]
    simp only [overlap,_root_.sq]
  rw [dotProduct_comm,S.on_pair hi b,h]
  exact pair_bound _ _ _ _

theorem compressed_row (hp : Positive D f) (hi : ¬ whole (D.energy i)) (hk : i ∈ S.kept f)
    {b : Bool} {u : V} (hu : u ∈ S.level b) :
    (S.band u ⬝ᵥ S.part i b)^2 = cost (S.block i b b) := by
  have hb := S.balanced hp hi (S.kept_iff.mp hk).1 (S.complement hk hi) b
  have hh := (S.mem u b).mp hu
  rw [S.same_block _ _ (fun v hv => by simp [part,show S.side v ≠ b by rwa [hh] at hv]) hb,
    S.apply_part,S.constant hi,hh,part,if_pos hh]
  rw [show ∀ s a : ℝ, 2*(s*a)+s = s*(2*a+1) by intros; ring,mul_pow,S.sq,one_mul]
  rfl

theorem both_sides (hp : Positive D f) (hi : ¬ whole (D.energy i)) (hk : i ∈ S.kept f) :
    cost (S.block i false false) + cost (S.block i true true) ≤
    S.inside i + S.inside (S.mate i) := by
  let a := fun u => (S.band u ⬝ᵥ D.Q.col i)^2 + (S.band u ⬝ᵥ D.Q.col (S.mate i))^2
  have h (b : Bool) : cost (S.block i b b) ≤ ∑ u ∈ S.level b, a u := by
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < S.size b by exact_mod_cast S.size_pos b)
    rw [Finset.mul_sum,show (S.size b:ℝ) * cost (S.block i b b) =
        ∑ _u ∈ S.level b, cost (S.block i b b) by rw [sum_const,nsmul_eq_mul,size]]
    refine sum_le_sum fun u hu => ?_
    rw [← S.compressed_row hp hi hk hu]
    exact S.compression hi _ _
  rw [inside,inside,← sum_add_distrib,← S.across]
  exact add_le_add (h false) (h true)

end Sides
end A57.Signs
end
