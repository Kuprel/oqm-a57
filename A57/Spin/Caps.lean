import A57.Spin.Seeds

/-!
# Binary masks with prescribed exact exponents
-/
set_option autoImplicit false
noncomputable section
namespace A57.Spin
open Finset Matrix
open scoped Classical

open A57.Witness A57.Witness.Double A57.Witness.Word
variable {l n m d g a b : ℕ}

open Tiles

structure Cap (n a : ℕ) where
  raw : Word n → ℤ
  bit : ∀ x, raw x = 0 ∨ raw x = 1
  exactAt : ∀ u, ord a (fourier raw u)
  bound : ∀ u, |fourier raw u| ≤ 2^(2*(a+1))

def Cap.enlarge (C : Cap n a) : Cap (n+1) a where
  raw := pad C.raw
  bit x := by
    cases x with
    | bit b y => cases b; exact C.bit y; exact Or.inl rfl
  exactAt u := by cases u; rw [pad_sum]; apply C.exactAt
  bound u := by cases u; rw [pad_sum]; apply C.bound

def startCap (a : ℕ) : Cap (2*(a+1)) a := by
  let f := fun x => (1+bent (a+1) x)/2
  have hv (x) : f x = 0 ∨ f x = 1 := by
    unfold f
    rcases unit_cases (bent_abs (a+1) x) with h|h <;> omega
  have h2 (x) : 2 * f x = 1 + bent (a+1) x := by
    unfold f
    rcases unit_cases (bent_abs (a+1) x) with h|h <;> omega
  refine ⟨f,hv,?_,?_⟩
  · intro u
    have ht : 2 * fourier f u =
        fourier (bent (a+1)) u + W (fun _ => 1) u := by
      rw [← W_word,← W_smul,← W_word,← W_add]
      exact congrArg (fun k => W k u) (funext fun x => (h2 x).trans (add_comm _ _))
    apply ord.half
    rw [ht]
    apply (ord.pure ((sparse_bent _).2.1 u)).add_high
    rw [W_one]
    split
    · exact pow_dvd_pow _ (show a+1+1 ≤ 2*(a+1) by omega)
    · exact dvd_zero _
  · intro u
    apply (abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ _ : Word (2*(a+1)), (1:ℤ) := by
        refine sum_le_sum fun x _ => ?_
        rcases hv x with h|h <;> simp [h]
      _ = _ := by simp

def capOf (h : 2*(a+1) ≤ n) : Cap n a := Classical.choice (by
  induction n, h using Nat.le_induction with
  | base => exact ⟨startCap a⟩
  | succ n _ ih => exact ⟨(Classical.choice ih).enlarge⟩)

theorem char_small (u x : Word n) : ord 0 (char u x) := ord.pure (by simp)

theorem high_gap (l : ℕ) (i : Dir l) : 2^(code l i) ≤ 2^l := by
  refine Nat.pow_le_pow_right (by decide) ?_
  cases i <;> simp

def depth (l : ℕ) := 2^l + 2*(l+1) + 2
def pairs (l : ℕ) := 2 * depth l
def markers (l : ℕ) := 2*pairs l+1
def short (i : Dir l) := depth l - 2^(code l i)
def long (i : Dir l) := depth l + 2^(code l i)

theorem pair_sizes (i : Dir l) : pairs l = short i + long i := by
  unfold pairs short long depth
  have := high_gap _ i
  omega

theorem short_bound (i : Dir l) : 2*(l+1)+2 ≤ short i := by
  unfold short depth
  have := high_gap _ i
  omega

theorem same_norm (i : Dir l) : 2^long i = step (code l i) * 2^short i := by
  unfold step
  rw [← pow_add,pow_succ 2 (code l i)]
  congr 1
  unfold short long depth
  have := high_gap _ i
  omega

def tag (i : Dir l) (b : Bool) : ℕ := 2*code l i + b.toNat

theorem tag_lt (i : Dir l) (b : Bool) : tag i b < 2*(l+1) := by
  cases i <;> cases b <;> simp [tag] <;> omega

theorem tag_inj (l : ℕ) : Function.Injective (fun p : Dir l × Bool => tag p.1 p.2) := by
  rintro ⟨i,d⟩ ⟨j,b⟩ he
  have h : code l i = code l j ∧ d=b := by
    cases d <;> cases b <;> simp [tag] at he ⊢ <;> omega
  exact Prod.ext ((code l).injective h.1) h.2

end A57.Spin
end
