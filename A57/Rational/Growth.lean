import A57.Rational.Work

/-!
# Bounding the factors outside the saving

The class Bound 0 contains fixed polynomials in n. Bound 1 bounds the
binary logarithm by a constant times n log n. Constants may depend on K.
-/
set_option autoImplicit false
namespace A57.Compute
open A57.Search

def Bound (d : ℕ) (f : ℕ → ℕ) := ∃ c : ℕ, ∀ n ≥ 2, f n ≤ n^(c*n^d)

namespace Bound
variable {d : ℕ} {f g : ℕ → ℕ}

theorem const (d k : ℕ) : Bound d (fun _ => k) := by
  refine ⟨k,fun n hn => Nat.lt_two_pow_self.le.trans
    ((Nat.pow_le_pow_left hn _).trans (Nat.pow_le_pow_right (by omega) ?_))⟩
  exact Nat.le_mul_of_pos_right _ (pow_pos (by omega) _)

theorem order (d : ℕ) : Bound d (fun n => n) := by
  refine ⟨1,fun n hn => ?_⟩
  have hh : 1 ≤ 1*n^d := by rw [one_mul]; exact Nat.pow_pos (show 0 < n by omega)
  simpa only [pow_one] using Nat.pow_le_pow_right (show 0 < n by omega) hh

theorem add (hf : Bound d f) (hg : Bound d g) : Bound d (fun n => f n + g n) := by
  obtain ⟨a,ha⟩ := hf
  obtain ⟨b,hb⟩ := hg
  refine ⟨a+b+1,fun n hn => ?_⟩
  have hp : 0 < n := by omega
  have h1 := (ha n hn).trans (Nat.pow_le_pow_right hp
    (Nat.mul_le_mul_right (n^d) (Nat.le_add_right a b)))
  have h2 := (hb n hn).trans (Nat.pow_le_pow_right hp
    (Nat.mul_le_mul_right (n^d) (Nat.le_add_left b a)))
  rw [add_mul (a+b) 1,one_mul,pow_add]
  apply (Nat.add_le_add h1 h2).trans
  rw [← mul_two]
  apply Nat.mul_le_mul_left
  exact hn.trans (by simpa using Nat.pow_le_pow_right hp (show 1 ≤ n^d from pow_pos hp _))

theorem mul (hf : Bound d f) (hg : Bound d g) : Bound d (fun n => f n * g n) := by
  obtain ⟨a,ha⟩ := hf
  obtain ⟨b,hb⟩ := hg
  exact ⟨a+b,fun n hn => by rw [add_mul,pow_add]; exact Nat.mul_le_mul (ha n hn) (hb n hn)⟩

theorem power (hf : Bound d f) (j : ℕ) : Bound d (fun n => (f n)^j) := by
  obtain ⟨a,ha⟩ := hf
  exact ⟨a*j,fun n hn => by rw [mul_right_comm a j,pow_mul n (a*n^d)]
                            exact Nat.pow_le_pow_left (ha n hn) _⟩

theorem grow (hf : Bound 0 f) (j : ℕ) : Bound 1 (fun n => (f n)^(j*n)) := by
  obtain ⟨a,ha⟩ := hf
  refine ⟨a*j,fun n hn => ?_⟩
  have h := Nat.pow_le_pow_left (ha n hn) (j*n)
  simpa only [pow_zero,mul_one,pow_one,← pow_mul,mul_assoc] using h

theorem nth (hf : Bound 0 f) : Bound 1 (fun n => (f n)^n) := by
  simpa only [one_mul] using hf.grow 1

theorem factorial : Bound 1 Nat.factorial :=
  ⟨1, fun n _ => by simpa using Nat.factorial_le_pow n⟩

theorem mesh (K : ℕ) : Bound 0 (fun n => ticks n K) :=
  (order 0).power (2*(16*(K+1))+3)

theorem grid (K : ℕ) : Bound 1 (fun n => gridSize n K) :=
  (((mesh K).add (const 0 1)).grow 3).mul
    (((((const 0 2).mul ((order 0).power 3)).mul (mesh K)).add (const 0 1)).nth)

theorem outside (K : ℕ) : Bound 1 (fun n => overhead n K) :=
  (grid K).mul ((const 1 K).mul (((order 1).add (const 1 1)).mul (const 0 2).nth))

theorem sumPrice : Bound 1 perSum :=
  (const 1 1).add (((order 1).mul (const 0 2).nth).mul
    ((const 1 1).add ((const 1 2).mul (order 1))))

theorem chartPrice : Bound 1 perChart := by
  have hb : Bound 1 candidates := (((const 0 2).mul (order 0)).add (const 0 1)).nth
  exact (((((const 1 1).add hb).add (hb.mul hb)).add hb).add
    ((order 1).mul (hb.mul hb))).add (hb.mul sumPrice)

theorem exactPrice (K : ℕ) : Bound 1 (fun n => factor n K) :=
  (outside K).mul ((const 1 1).add
    (((order 0).mul (order 0)).nth.mul chartPrice))

end Bound

theorem leading (K : ℕ) : ∃ c : ℕ, ∀ n ≥ 2,
    (work (Fin n) K)^245760 ≤ n^(c*n) * 2^(122879*n*n) := by
  obtain ⟨c,hc⟩ := ((Bound.exactPrice K).power 245760).mul
    (((Bound.const 0 2).grow 123264))
  refine ⟨c,fun n hn => ?_⟩
  have h := work_bound (V := Fin n) (by simpa using hn) K
  have h' := hc n hn
  rw [pow_one] at h'
  rw [Fintype.card_fin,limit,pow_add,← mul_assoc,mul_right_comm] at h
  exact h.trans (Nat.mul_le_mul_right _ h')

end A57.Compute
