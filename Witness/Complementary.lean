import Witness.Golay

/-!
# Filling an arbitrary interval with complementary sequences

Use two sequences per nonconstant binary digit and one for the last
singleton. The support condition below is convenient for multiplying
each sequence by an arbitrary sign depending on the chosen entry.
-/
set_option autoImplicit false
noncomputable section
namespace A57.Witness.Golay
open Matrix Finset

def Full (d a m r : ℕ) [NeZero d] : Prop :=
  ∃ (J : Type) (_ : Fintype J) (f : J → ZMod d → ℝ), Fintype.card J ≤ r ∧
    (∑ j, gram (f j)) = (m:ℝ) • (1 : Matrix (ZMod d) (ZMod d) ℝ) ∧
    ∀ w : J → ℝ, (∀ j, |w j| = 1) → supported a m (fun x => ∑ j, f j x * w j)

variable {d a m n r s : ℕ} [NeZero d]

theorem Full.weaken (h : Full d a m r) (e : r ≤ s) : Full d a m s := by
  obtain ⟨J,i,f,hc,h⟩ := h
  exact ⟨J,i,f,hc.trans e,h⟩

theorem Full.append (h : Full d a m r) (g : Full d (a+m) n s) : Full d a (m+n) (r+s) := by
  obtain ⟨J,_,f,hc,hf,hs⟩ := h
  obtain ⟨K,_,v,hd,hv,ht⟩ := g
  refine ⟨J ⊕ K,inferInstance,Sum.elim f v,?_,?_,?_⟩
  · rw [Fintype.card_sum]
    omega
  · simp only [Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,hf,hv,Nat.cast_add,add_smul]
  · intro w hw x
    simp only [Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr]
    exact glue (hs (fun j => w (.inl j)) (fun j => hw _) x)
      (ht (fun k => w (.inr k)) (fun k => hw _) x)

theorem nil : Full d a 0 0 := by
  refine ⟨Empty,inferInstance,fun _ => 0,by simp,by simp,?_⟩
  intro w _ x
  simp

theorem one (h : a+1 ≤ d) : Full d a 1 1 := by
  refine ⟨Unit,inferInstance,fun _ => shift a (Pi.single 0 1),by simp,?_,?_⟩
  · rw [Fintype.sum_unique,shift_gram]
    simp only [gram,circulant_single_one,transpose_one,one_mul,Nat.cast_one,one_smul]
  · intro w hw x
    simp only [Fintype.sum_unique,abs_mul,hw,mul_one]
    exact shifted impulse (by decide) h x

theorem pair (k : ℕ) (h : a+2^(k+1) ≤ d) : Full d a (2^(k+1)) 2 := by
  rw [pow_succ,mul_two] at h ⊢
  obtain ⟨u,v,hu,hv,he⟩ := golay d k (by omega)
  refine ⟨Bool,inferInstance,(fun b => if b then shift (a+2^k) v else shift a u),le_of_eq
    Fintype.card_bool,?_,?_⟩
  · simp only [Fintype.sum_bool,ite_true,ite_false,Bool.false_eq_true,shift_gram,add_comm (gram v),
      he,Nat.cast_add,Nat.cast_pow,Nat.cast_ofNat,pow_succ,mul_two]
  · intro w hw x
    simp only [Fintype.sum_bool, Bool.false_eq_true, ↓reduceIte]
    rw [add_comm (shift _ v x * _)]
    have hp : 0 < (2:ℕ)^k := by positivity
    have h1 := shifted (a := a) hu (by positivity) (by omega)
    have h2 := shifted (a := a+2^k) hv (by positivity) (by omega)
    apply glue (a := a) (z := x.val) (m := 2^k) (n := 2^k)
    · simpa [abs_mul,hw] using h1 x
    · simpa [abs_mul,hw] using h2 x

theorem fill (g : ℕ) (h : m < 2^(g+1)) (hm : a+m ≤ d) : Full d a m (2*g+1) := by
  induction g generalizing m a with
  | zero =>
    norm_num at h
    have : m = 0 ∨ m = 1 := by omega
    rcases this with rfl|rfl
    · exact nil.weaken (by decide)
    · exact one hm
  | succ g ih =>
    by_cases e : m < 2^(g+1)
    · exact (ih e hm).weaken (by omega)
    obtain ⟨n,hn⟩ : ∃ n, m = 2^(g+1)+n := ⟨m-2^(g+1),by omega⟩
    rw [pow_succ (2:ℕ) (g+1)] at h
    subst m
    have p := pair (a := a) (d := d) g (by omega)
    have q := ih (a := a+2^(g+1)) (m := n) (by omega) (by omega)
    exact (p.append q).weaken (by omega)

end A57.Witness.Golay
end
