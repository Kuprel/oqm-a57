import Witness.Partition

/-!
# Unsigned supports

Every cylinder spans the first word and both auxiliary bits. For the
first sign all but one z bit are also free after taking the absolute
value. For the second sign there are at least three free z bits.
-/
set_option autoImplicit false
noncomputable section
namespace A57.Witness
open Word Finset
namespace Double
variable {r c : ℕ}

variable {a k : ℕ}

def sheet (q : r = a+k) (z : Word k) (p : Word c) (x : Site r c) :=
  pulse z (cut q x.1.1.2).1 * pulse p x.2

theorem W_sheet (q : r = a+k) (z : Word k) (p : Word c) (u : Site r c) :
    W (sheet q z p) u = (W (fun _ => 1) u.1.1.1 * (4*delta u.1.2)) *
      (char (cut q u.1.1.2).1 z * W (fun _ => 1) (cut q u.1.1.2).2 * char u.2 p) := by
  let g := fun w : Word r => pulse z (cut q w).1 * (fun _ => (1:ℤ)) (cut q w).2
  let h := fun x : Twin r => (1:ℤ) * g x.2
  let f := fun x : Core r => h x.1 * (1:ℤ)
  have e : sheet q z p = fun x => f x.1 * pulse p x.2 := by
    funext x
    simp only [sheet,f,h,g,mul_one,one_mul]
  rw [e,W_prod,W_pulse,phase_word]
  unfold f
  rw [W_prod h (fun _ => 1),W_aux]
  unfold h
  rw [W_prod (fun _ => 1) g]
  unfold g
  rw [W_at q z (fun _ => 1)]
  ring

def valid (u : Site r c) (x : ℤ) :=
  modulus r * 8 ∣ x ∧ (u.1.1.1 ≠ zero _ ∨ u.1.2 ≠ zero _ → x = 0)

theorem valid_sheet (q : r = a+k) (ha : 3 ≤ a) (z : Word k) (p : Word c) (u : Site r c) :
    valid u (W (sheet q z p) u) := by
  rw [W_sheet,W_one,W_one]
  simp only [orig_word]
  change valid u ((if u.1.1.1 = zero _ then (2:ℤ)^r else 0) * (4*delta u.1.2) *
    (char _ z * (if (cut q u.1.1.2).2 = zero _ then 2^a else 0) * char u.2 p))
  constructor
  · have e : modulus r * 8 = (2:ℤ)^r * 4 * 2^3 := by rw [modulus,pow_add]; ring
    rw [e]
    split_ifs <;> try simp
    obtain ⟨t,ht⟩ := pow_dvd_pow (2:ℤ) ha
    rw [ht]
    refine ⟨delta u.1.2 * char (cut q u.1.1.2).1 z * t * char u.2 p,?_⟩
    ring
  · rintro (h|h) <;> simp [h,delta]

theorem valid_sum {I : Type} [Fintype I] (u : Site r c) (f : I → Site r c → ℤ)
    (h : ∀ i, valid u (W (f i) u)) : valid u (W (fun x => ∑ i, f i x) u) := by
  rw [W_sum f]
  exact ⟨Finset.dvd_sum (fun i _ => (h i).1),
    fun he => sum_eq_zero (fun i _ => (h i).2 he)⟩

namespace Design
variable (B : Design r c)

include B in
theorem one_cut : r = r-1+1 := by have := B.length; omega

include B in
theorem main_sheets (x : Site r c) :
    |primary x| = ∑ b : Bool, sheet B.one_cut (bit b nil) (face c b) x := by
  have e : (cut B.one_cut x.1.1.2).1 = bit (decide (firstOne x.1.1.2 = 0)) nil := by
    have h := head_cut (x := x.1.1.2) (q := B.one_cut) rfl
    exact h.symm.trans (front_one (by have := B.length; omega) _)
  rw [B.main_abs,B.first_bit]
  simp only [sheet,e,Fintype.sum_bool]
  cases decide (firstOne x.1.1.2 = 0) <;> simp [pulse]

def cover (u : Site r c) := W (fun x => |B.diff x|) u

theorem cover_valid (u : Site r c) : valid u (B.cover u) := by
  let f := fun b : Bool => sheet B.one_cut (bit b nil) (face c b)
  let g := fun p : Fin r × Label c =>
    sheet (B.split_width p.1 p.2) (B.target p.1 p.2) (header p.2)
  have hf := valid_sum u f (fun b => valid_sheet B.one_cut
    (by have := B.length; omega) (bit b nil) (face c b) u)
  have hg := valid_sum u g (fun p => valid_sheet (B.split_width p.1 p.2)
    (three_free _ _) (B.target p.1 p.2) (header p.2) u)
  have e : B.cover u = W (fun x => ∑ b, f b x) u + W (fun x => ∑ p, g p x) u := by
    rw [cover,← W_add]
    congr 1
    funext x
    rw [B.abs_diff,B.main_sheets,B.abs_secondary]
    simp only [B.auxiliary_abs,f,g,sheet]
  rw [e]
  exact ⟨dvd_add hf.1 hg.1,fun h => by rw [hf.2 h,hg.2 h,add_zero]⟩

theorem cover_zero (u : Site r c) (h : u.1.1.1 ≠ zero _ ∨ u.1.2 ≠ zero _) :
    B.cover u = 0 := (B.cover_valid u).2 h

theorem W_diff (u : Site r c) : W B.diff u = W primary u + W B.secondary u :=
  W_add _ _ _

theorem W_cross (u : Site r c) : W B.cross u = B.cover u - W primary u + W B.secondary u := by
  unfold cross
  rw [W_add,W_sub]
  rfl

theorem W_total (u : Site r c) : W B.total u = W B.common u + B.cover u := W_add _ _ _

end Design

end Double
end A57.Witness
end
