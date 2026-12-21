import A57.Spin.Flips

/-!
# A binary cube with one extra matching
-/
set_option autoImplicit false
noncomputable section
namespace A57.Spin
open Finset Matrix
open scoped Classical

abbrev Bits (l : ℕ) := Fin l → Bool
abbrev Side (l : ℕ) := Bits l × Bool
abbrev Dir (l : ℕ) := Option (Fin l)

variable {l : ℕ}

def code (l : ℕ) : Dir l ↪ ℕ where
  toFun
    | none => 0
    | some i => i.val + 1
  inj' := by rintro (_|i) (_|j) <;> simp [Fin.ext_iff]

@[simp] theorem code_none (l : ℕ) : code l none = 0 := rfl
@[simp] theorem code_some (i : Fin l) : code l (some i) = i.val + 1 := rfl
@[simp] theorem card_bits (l : ℕ) : Fintype.card (Bits l) = 2^l := by
  simp [Bits]
@[simp] theorem card_side (l : ℕ) : Fintype.card (Side l) = 2^(l+1) := by
  rw [Fintype.card_prod,card_bits,Fintype.card_bool,pow_succ]

def changeBit (i : Fin l) (x : Bits l) (j : Fin l) := if j = i then !(x j) else x j
def negate (x : Bits l) (i : Fin l) := !(x i)
def hop (x : Bits l) : Dir l → Bits l
  | none => negate x
  | some i => changeBit i x

@[simp] theorem changed (i : Fin l) (x : Bits l) : changeBit i x i = !(x i) := if_pos rfl

@[simp] theorem stays (i : Fin l) (x : Bits l) {j : Fin l} (h : j ≠ i) :
    changeBit i x j = x j := if_neg h

@[simp] theorem hop_twice (x : Bits l) (i : Dir l) : hop (hop x i) i = x := by
  funext j
  cases i with
  | none => simp [hop,negate]
  | some i => by_cases h : j = i <;> simp [hop,changeBit,h]

theorem other_index (hl : 2 ≤ l) (i : Fin l) : ∃ j : Fin l, j ≠ i := by
  by_cases h : i.val = 0
  · exact ⟨⟨1,by omega⟩,by intro e; have := congrArg Fin.val e; simp [h] at this⟩
  · exact ⟨⟨0,by omega⟩,fun e => h (congrArg Fin.val e.symm)⟩

theorem hop_ne (hl : 2 ≤ l) (x : Bits l) (i : Dir l) : hop x i ≠ x := by
  intro h
  rcases i with _|i
  · let j : Fin l := ⟨0,by omega⟩
    have hh := congrFun h j
    cases hx : x j <;> simp [hop,negate,hx] at hh
  · have hh := congrFun h i
    cases hx : x i <;> simp [hop,hx] at hh

theorem hop_injective (hl : 2 ≤ l) (x : Bits l) : Function.Injective (hop x) := by
  rintro (_|i) (_|j) he
  · rfl
  · obtain ⟨i,hi⟩ := other_index hl j
    have e := congrFun he i
    cases hx : x i <;> simp [hop,negate,hi,hx] at e
  · obtain ⟨j,hj⟩ := other_index hl i
    have e := congrFun he j
    cases hx : x j <;> simp [hop,negate,hj,hx] at e
  · by_contra! h
    have hj : i ≠ j := fun h' => h (congrArg some h')
    have e := congrFun he i
    cases hx : x i <;> simp [hop,hj,hx] at e

def wal (x a : Bits l) : ℤ := ∏ i, pm (x i && a i)
def parity (a : Bits l) : ℤ := ∏ i, pm (a i)

@[simp] theorem wal_sq (x a : Bits l) : wal x a ^ 2 = 1 := by simp [wal,← prod_pow]
@[simp] theorem parity_sq (a : Bits l) : parity a ^ 2 = 1 := by simp [parity,← prod_pow]
@[simp] theorem wal_abs (x a : Bits l) : |wal x a| = 1 := by simp [wal,Finset.abs_prod]
@[simp] theorem parity_abs (a : Bits l) : |parity a| = 1 := by simp [parity,Finset.abs_prod]

theorem wal_negate (x a : Bits l) : wal (negate x) a = parity a * wal x a := by
  rw [wal,parity,wal,← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  unfold negate
  cases x i <;> cases a i <;> decide

theorem wal_flip (x a : Bits l) (i : Fin l) :
    wal (changeBit i x) a = pm (a i) * wal x a := by
  have h : pm (a i) = ∏ j, if j = i then pm (a i) else 1 := by simp
  rw [wal,wal,h,← prod_mul_distrib]
  refine prod_congr rfl fun j _ => ?_
  by_cases he : j = i
  · subst j
    rw [if_pos rfl,changed]
    cases x i <;> cases a i <;> decide
  · simp [he]

def high : Dir l → Side l → ℤ
  | none, t => parity t.1 * pm t.2
  | some i, t => pm (t.1 i)

def low : Dir l → Side l → ℤ
  | none, t => parity t.1
  | some i, t => pm (t.1 i)

@[simp] theorem high_abs (i : Dir l) (t : Side l) : |high i t| = 1 := by
  cases i <;> simp [high,abs_mul]
@[simp] theorem low_abs (i : Dir l) (t : Side l) : |low i t| = 1 := by
  cases i <;> simp [low]

theorem high_inj {t u : Side l} (he : ∀ i, high i t = high i u) : t = u := by
  have h : t.1 = u.1 := funext fun i => pm_injective (he (some i))
  have hs := he none
  rw [high,high,h] at hs
  exact Prod.ext h (pm_injective (mul_left_cancel₀ (by
    intro e; have := parity_abs u.1; simp [e] at this) hs))

theorem wal_hop (x : Bits l) (t : Side l) (i : Dir l) :
    wal (hop x i) t.1 = low i t * wal x t.1 := by
  cases i
  · exact wal_negate _ _
  · exact wal_flip _ _ _

end A57.Spin
end
