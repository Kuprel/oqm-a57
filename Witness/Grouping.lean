import Witness.Ten

/-!
# Grouping the higher digits four at a time

Besides powers of two, the sequence pair of length ten and its
doublings permit intervals of length 5·2^k for k ≥ 2. Two such
intervals or powers of two suffice for a hexadecimal digit.
-/
set_option autoImplicit false
noncomputable section
namespace A57.Witness.Golay
open Matrix Finset
variable {d a : ℕ} [NeZero d]

theorem grow_ten (k : ℕ) (h : 10 * 2^k ≤ d) :
    ∃ u v : ZMod d → ℝ, supported 0 (10 * 2^k) u ∧ supported 0 (10 * 2^k) v ∧
      gram u + gram v = ((20:ℝ)*2^k) • (1 : Matrix (ZMod d) (ZMod d) ℝ) := by
  induction k with
  | zero => simpa using ten (d := d) (by simpa using h)
  | succ k ih =>
    rw [pow_succ,← mul_assoc,mul_two] at h ⊢
    obtain ⟨u,v,hu,hv,hg⟩ := ih (by omega)
    have hs := shifted (a := 10*2^k) hv (by positivity) h
    obtain ⟨hp,hm⟩ := concatenate hu hs
    refine ⟨_,_,hp,hm,?_⟩
    have e (x y : ZMod d → ℝ) : gram (x+y) + gram (x-y) = gram x + gram y + (gram x+gram y) := by
      simp only [gram,circulant_add,circulant_sub,transpose_add,transpose_sub]
      noncomm_ring
    rw [e,shift_gram,hg,pow_succ,← mul_assoc,mul_two,add_smul]

theorem by_five (k : ℕ) (h : a+2^(k+2)*5 ≤ d) : Full d a (2^(k+2)*5) 2 := by
  have hs : 2^(k+2)*5 = 10*2^k + 10*2^k := by rw [pow_add]; ring
  rw [hs] at h ⊢
  obtain ⟨u,v,hu,hv,he⟩ := grow_ten (d := d) k (by omega)
  let n := 10*2^k
  refine ⟨Bool,inferInstance,(fun b => if b then shift (a+n) v else shift a u),le_of_eq
    Fintype.card_bool,?_,?_⟩
  · simp only [Fintype.sum_bool,ite_true,ite_false,Bool.false_eq_true,shift_gram,add_comm (gram v),
      he,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
    congr 1
    ring
  · intro w hw x
    simp only [Fintype.sum_bool, Bool.false_eq_true, ↓reduceIte]
    rw [add_comm (shift _ v x * _)]
    have hp : 0 < n := by unfold n; positivity
    have h1 := shifted (a := a) hu hp (by omega)
    have h2 := shifted (a := a+n) hv hp (by omega)
    apply glue (a := a) (z := x.val) (m := n) (n := n)
    · simpa [abs_mul,hw] using h1 x
    · simpa [abs_mul,hw] using h2 x

def useful (i : ℕ) : Bool := i == 0 || i == 1 || i == 2 || i == 4 ||
  i == 5 || i == 8 || i == 10

theorem piece (k i : ℕ) (hi : useful i) (h : a+2^(k+2)*i ≤ d) :
    Full d a (2^(k+2)*i) 2 := by
  simp [useful,or_assoc] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · simpa using (nil (d := d) (a := a)).weaken (show 0 ≤ 2 by decide)
  · rw [mul_one] at h ⊢
    exact pair (k+1) h
  · rw [← pow_succ] at h ⊢
    exact pair (k+2) h
  · rw [show (4:ℕ) = 2^2 by decide,← pow_add] at h ⊢
    exact pair (k+3) h
  · exact by_five k h
  · rw [show (8:ℕ) = 2^3 by decide,← pow_add] at h ⊢
    exact pair (k+4) h
  · rw [show (10:ℕ) = 2*5 by decide,← mul_assoc,← pow_succ] at h ⊢
    exact by_five (k+1) h

theorem compact (k i : ℕ) (hi : i < 16) (h : a+2^(k+2)*i ≤ d) :
    Full d a (2^(k+2)*i) 4 := by
  have check : ∀ n : Fin 16, ∃ b c : Fin 11, useful b ∧ useful c ∧ n.val = b.val+c.val := by
    decide +kernel
  obtain ⟨b,c,hb,hc,e⟩ := check ⟨i,hi⟩
  change i = _ at e
  rw [e,mul_add] at h ⊢
  exact (piece (d := d) (a := a) k b hb (by omega)).append
    (piece (a := a + 2^(k+2)*b.val) k c hc (by omega))

end A57.Witness.Golay
end
