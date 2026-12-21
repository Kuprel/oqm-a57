import Witness.Parities
import Witness.Change

/-!
# The four cross connections

Each cross connection is obtained from a sign on a product by taking
the indicator of its positive values. The table on four bits is checked
as an independent finite calculation.
-/
set_option autoImplicit false
namespace A57.Witness
namespace Seed
open Word Signals Finset
variable {n : ℕ}

inductive Tag
  | center
  | direct
  | swapped
deriving DecidableEq

def tag (p : Word 4) : Tag :=
  if p = zero _ then .center else if Tiles.bent 2 p = 1 then .direct else .swapped

structure Coeff where
  x : ℤ
  u : ℤ
  y : ℤ
  v : ℤ
deriving DecidableEq

def data : Tag → Coeff
  | .center => ⟨0,1,-1,0⟩
  | .direct => ⟨1,0,0,1⟩
  | .swapped => ⟨1,0,1,0⟩

def freq : Tag → Coeff
  | .center => ⟨15,1,5,9⟩
  | .direct => ⟨-1,1,-3,1⟩
  | .swapped => ⟨-1,1,1,-3⟩

def tableAt (p : Word 4) : Coeff :=
  ⟨fourier (fun x => (data (tag x)).x) p, fourier (fun x => (data (tag x)).u) p,
   fourier (fun x => (data (tag x)).y) p, fourier (fun x => (data (tag x)).v) p⟩

set_option maxHeartbeats 3500000 in
theorem table (p : Word 4) : tableAt p = freq (tag p) := by
  let w (a b c d : Bool) := bit a (bit b (bit c (bit d nil)))
  have h : ∀ a b c d, tableAt (w a b c d) = freq (tag (w a b c d)) := by
    decide +kernel
  cases p
  rename_i a p
  cases p
  rename_i b p
  cases p
  rename_i c p
  cases p
  rename_i d p
  cases p
  exact h a b c d

def mix (f g : Word 4 → ℤ) (S T : Word n → ℤ) (s : ℤ) (z : Word (n+4)) : ℤ :=
  let a := parts n 4 z
  f a.1 * S a.2 + s * g a.1 * T a.2

theorem tensor (f : Word 4 → ℤ) (S : Word n → ℤ) (p : Word 4) (q : Word n) :
    fourier (fun z => f (parts n 4 z).1 * S (parts n 4 z).2) (join p q) =
      fourier f p * fourier S q := by
  rw [fourier,← Equiv.sum_comp (together n 4) (fun z =>
    char (join p q) z * (f (parts n 4 z).1 * S (parts n 4 z).2)),Fintype.sum_prod_type]
  rw [fourier,fourier,sum_mul]
  refine sum_congr rfl fun a _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun x _ => ?_
  change char (join p q) (join a x) * _ = _
  simp only [together,Equiv.coe_fn_mk,char_join,parts_join]
  ring

theorem sum_mix (f g : Word 4 → ℤ) (S T : Word n → ℤ) (s : ℤ) (p : Word 4) (q : Word n) :
    fourier (mix f g S T s) (join p q) = fourier f p * fourier S q + s * fourier g p * fourier T q := by
  rw [mul_assoc s,← tensor,← tensor]
  simp only [mix,fourier,mul_add,sum_add_distrib]
  congr 1
  rw [mul_sum]
  exact sum_congr rfl fun z _ => by ring

def bin (f : Word n → ℤ) (x : Word n) : ℤ := if f x = 1 then 1 else 0

theorem binary (f : Word n → ℤ) (x : Word n) : bin f x = 0 ∨ bin f x = 1 := by
  unfold bin
  split <;> simp

def bias (p : Word 4) (q : Word n) : ℤ :=
  if p = zero _ ∧ q = zero _ then 2^(n+3) else 0

theorem bin_sum (f : Word (n+4) → ℤ) (h : ∀ x, |f x| = 1) (p : Word 4) (q : Word n) :
    2 * fourier (bin f) (join p q) = 2 * bias p q + fourier f (join p q) := by
  have eq (x : Word (n+4)) : 2 * bin f x = 1 + f x := by
    have he := h x
    rw [abs_eq (show (0 : ℤ) ≤ 1 by decide)] at he
    rcases he with he|he <;> norm_num [bin,he]
  have he : join p q = zero (n+4) ↔ p = zero _ ∧ q = zero _ := by
    constructor
    · intro e
      have ht := congrArg (parts n 4) e
      simpa using ht
    · rintro ⟨rfl,rfl⟩
      exact join_zero n 4
  have ho : (∑ x, char (join p q) x) = 2 * bias p q := by
    have ho := Word.orthogonal (join p q) (zero _)
    simp only [Word.at_zero,mul_one,he] at ho
    rw [ho,bias]
    split <;> simp [pow_succ]
    ring
  rw [fourier,mul_sum,← ho,fourier,← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  rw [mul_left_comm,eq,mul_add,mul_one]

def edge1 (P : Pair n) (s : ℤ) :=
  mix (fun x => (data (tag x)).x) (fun x => (data (tag x)).u) P.S P.T s

def edge2 (P : Pair n) (s : ℤ) :=
  mix (fun x => (data (tag x)).y) (fun x => (data (tag x)).v) P.T P.S s

theorem signs (P : Pair n) {s : ℤ} (hs : |s| = 1) (z : Word (n+4)) :
    |edge1 P s z| = 1 ∧ |edge2 P s z| = 1 := by
  obtain ⟨hS,hT⟩ := P.sgn (parts n 4 z).2
  cases hx : tag (parts n 4 z).1 <;> simp [edge1,edge2,mix,hx,data,abs_mul,hs,hS,hT]

def cross (F : Coeff) (x : ℤ × ℤ) (z e : ℤ) : Block :=
  ⟨z+F.x*x.1+F.u*x.2, z+F.y*x.2+F.v*x.1, z+F.y*x.2-F.v*x.1, z+F.x*x.1-F.u*x.2, e⟩

def raw (P : Pair n) (E : Word (n+4) → ℤ) (x : Word (n+4)) : Block :=
  ⟨bin (edge1 P 1) x,bin (edge2 P 1) x,bin (edge2 P (-1)) x,bin (edge1 P (-1)) x,E x⟩

def spectrum (P : Pair n) (E : Word (n+4) → ℤ) (p : Word 4) (q : Word n) : Block :=
  cross (freq (tag p)) (P.val q) (bias p q) (fourier E (join p q))

theorem eval1 (P : Pair n) {s : ℤ} (hs : |s| = 1) (p : Word 4) (q : Word n) :
    fourier (bin (edge1 P s)) (join p q) =
      bias p q + (freq (tag p)).x*(P.val q).1 + s*(freq (tag p)).u*(P.val q).2 := by
  have h := bin_sum _ (fun z => (signs P hs z).1) p q
  rw [edge1,sum_mix,(P.sum q).1,(P.sum q).2] at h
  rw [← table]
  simp only [tableAt,edge1]
  linarith

theorem eval2 (P : Pair n) {s : ℤ} (hs : |s| = 1) (p : Word 4) (q : Word n) :
    fourier (bin (edge2 P s)) (join p q) =
      bias p q + (freq (tag p)).y*(P.val q).2 + s*(freq (tag p)).v*(P.val q).1 := by
  have h := bin_sum _ (fun z => (signs P hs z).2) p q
  rw [edge2,sum_mix,(P.sum q).2,(P.sum q).1] at h
  rw [← table]
  simp only [tableAt,edge2]
  linarith

attribute [local simp] at_two at_three

theorem scalar (f : Word n → ℤ) (u : Word n) :
    (∑ x, (char u x:ℝ) * (f x:ℝ)) = (fourier f u : ℝ) := by
  simp [fourier]

theorem equation (P : Pair n) (E : Word (n+4) → ℤ) (p : Word 4) (q : Word n) (i j : Part) :
    (∑ x, (char (join p q) x:ℝ) * (raw P E x).matrix i j) = (spectrum P E p q).matrix i j := by
  have ha := eval1 P (show |(1:ℤ)| = 1 by decide) p q
  have hb := eval2 P (show |(1:ℤ)| = 1 by decide) p q
  have hc := eval2 P (show |(-1:ℤ)| = 1 by decide) p q
  have hd := eval1 P (show |(-1:ℤ)| = 1 by decide) p q
  fin_cases i <;> fin_cases j <;>
    simp [Block.matrix,raw,spectrum,cross,scalar,ha,hb,hc,hd] <;> ring

theorem raw_binary (P : Pair n) {E : Word (n+4) → ℤ} (h : Pivots.Binary E)
    (x : Word (n+4)) (i j : Part) :
    (raw P E x).matrix i j = 0 ∨ (raw P E x).matrix i j = 1 := by
  fin_cases i <;> fin_cases j <;> simp [Block.matrix,raw,binary,h x]

theorem raw_diag (P : Pair n) (E : Word (n+4) → ℤ) (x : Word (n+4)) (i : Part) :
    (raw P E x).matrix i i = E x := by
  fin_cases i <;> simp [Block.matrix,raw]

theorem symmetric (B : Block) (i j : Part) : B.matrix i j = B.matrix j i := by
  have h := congrArg (fun M => M i j) B.hermitian.eq
  simpa using h.symm

end Seed
end A57.Witness
