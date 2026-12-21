import Witness.Displacements

/-!
# Changing the order by a Hadamard factor

Old edges join only equal labels. The new edges join vertices in the
same part at previously unused displacements. In each spectral block
only the common diagonal changes.
-/
set_option autoImplicit false
noncomputable section
namespace A57.Witness
open Matrix Finset
attribute [local simp] at_two at_three

namespace Block

def translate (B : Block) (t : ℤ) := { B with e := B.e + t }

theorem translate_matrix (B : Block) (t : ℤ) (i j : Part) :
    (B.translate t).matrix i j = B.matrix i j + if i = j then (t : ℝ) else 0 := by
  fin_cases i <;> fin_cases j <;> simp [translate,matrix]

def residue (B : Block) (p : ℤ) : Key := (B.e % p, B.mass, B.area)

theorem residue_shift (B : Block) {p t : ℤ} (ht : p ∣ t) :
    (B.translate t).residue p = B.residue p := by
  obtain ⟨z,rfl⟩ := ht
  simp only [residue,translate,Int.add_mul_emod_self_left]
  rfl

theorem residue_of_key {A B : Block} (p : ℤ) (h : A.key = B.key) :
    A.residue p = B.residue p :=
  congrArg (fun k : Key => (k.1 % p,k.2)) h

end Block

structure Base (n : ℕ) where
  raw : Word n → Matrix Part Part ℝ
  binary : ∀ x i j, raw x i j = 0 ∨ raw x i j = 1
  symmetric : ∀ x i j, raw x i j = raw x j i
  loopless : ∀ i, raw (Word.zero n) i i = 0
  spectrum : Word n → Block
  equation : ∀ u i j, (∑ x, (Word.char u x : ℝ) * raw x i j) = (spectrum u).matrix i j
  good : ∀ u, (spectrum u).Good

namespace Base
variable {n : ℕ} {I : Type} [Fintype I] [DecidableEq I] {H : Hadamard I}
variable (B : Base n) (P : Displacements n H)

def system : Transform n Part where
  raw := B.raw
  block u := (B.spectrum u).matrix
  modes u := (B.spectrum u).mode
  equation := B.equation

def clear : Prop := ∀ x, P.which x ≠ none → ∀ i, B.raw x i i = 0

abbrev Site (n : ℕ) (I : Type) := (Word n × I) × Part

def matrix : Matrix (Site n I) (Site n I) ℝ :=
  .of fun x y =>
    (if x.1.2 = y.1.2 then B.raw (Word.add x.1.1 y.1.1) x.2 y.2 else 0) +
    (if x.2 = y.2 then P.extra (Word.add x.1.1 y.1.1) x.1.2 y.1.2 else 0)

theorem binary_lift (hc : B.clear P) (x y : Site n I) :
    B.matrix P x y = 0 ∨ B.matrix P x y = 1 := by
  rcases x with ⟨⟨x,i⟩,a⟩
  rcases y with ⟨⟨y,j⟩,b⟩
  have old := B.binary (Word.add x y) a b
  have extra := P.binary (Word.add x y) i j
  simp only [matrix,of_apply]
  by_cases hab : a = b
  · subst b
    by_cases he : P.which (Word.add x y) = none
    · by_cases hij : i = j
      · simpa [Displacements.extra,he,hij] using old
      · simp [Displacements.extra,he,hij]
    · simpa [hc _ he a] using extra
  · by_cases hij : i = j
    · simpa [hab,hij] using old
    · simp [hab,hij]

theorem symmetric_lift (x y : Site n I) : B.matrix P x y = B.matrix P y x := by
  simp only [matrix,of_apply]
  rw [Word.comm y.1.1,B.symmetric _ y.2,P.symmetric _ y.1.2]
  simp only [eq_comm (a := y.1.2),eq_comm (a := y.2)]

def graph : SimpleGraph (Site n I) where
  Adj x y := B.matrix P x y = 1
  symm := by
    constructor
    intro x y h
    exact (B.symmetric_lift P y x).trans h
  loopless := by
    constructor
    intro x
    simp [matrix,B.loopless,Displacements.extra,P.origin]

theorem adjacency [DecidableRel (B.graph P).Adj] (hc : B.clear P) :
    (B.graph P).adjMatrix ℝ = B.matrix P := by
  ext x y
  rw [SimpleGraph.adjMatrix_apply]
  split
  · exact (show B.matrix P x y = 1 from ‹(B.graph P).Adj x y›).symm
  · exact ((B.binary_lift P hc x y).resolve_right ‹¬ (B.graph P).Adj x y›).symm

def block (w : Word n × I) := (B.spectrum w.1).translate (P.offset w.1 w.2)

theorem unique {p : ℤ}
    (hb : Function.Injective fun u => (B.spectrum u).residue p)
    (hd : ∀ u j, p ∣ P.offset u j)
    (hp : ∀ u, Function.Injective (P.offset u)) :
    Function.Injective fun w => (B.block P w).key := by
  rintro ⟨u,i⟩ ⟨v,j⟩ he
  change ((B.spectrum u).translate (P.offset u i)).key =
    ((B.spectrum v).translate (P.offset v j)).key at he
  have hr := Block.residue_of_key p he
  rw [Block.residue_shift _ (hd _ _), Block.residue_shift _ (hd _ _)] at hr
  obtain rfl := hb hr
  have ht : (B.spectrum u).e + P.offset u i = (B.spectrum u).e + P.offset u j :=
    congrArg Prod.fst he
  rw [hp u (add_left_cancel ht)]

theorem inherited {H : Hadamard I} (x u : Word n) (i j : I) (a b : Part) :
    (∑ y, ∑ k : I, (if i = k then B.raw (Word.add x y) a b else 0) *
      (H.standard.walsh n).U (y,k) (u,j)) =
      (H.standard.walsh n).U (x,i) (u,j) * (B.spectrum u).matrix a b := by
  simp only [ite_mul,zero_mul,sum_ite_eq,mem_univ,↓reduceIte]
  trans (Transform.scale n * H.standard.U i j) *
    (∑ y, B.raw (Word.add x y) a b * (Word.char u y : ℝ))
  · rw [mul_sum]
    exact sum_congr rfl fun k _ => by simp only [Flat.walsh,of_apply]; ring
  · have e : (∑ k, B.raw (Word.add x k) a b * (Word.char u k : ℝ)) =
        (Word.char u x : ℝ) * (B.spectrum u).matrix a b := B.system.shift x u a b
    rw [e]
    simp only [Flat.walsh,of_apply]
    ring

theorem action (x u : Word n × I) (a b : Part) :
    (∑ y, B.matrix P (x,a) (y,b) * (H.standard.walsh n).U y u) =
      (H.standard.walsh n).U x u * (B.block P u).matrix a b := by
  rcases x with ⟨x,i⟩
  rcases u with ⟨u,j⟩
  rw [Fintype.sum_prod_type]
  simp only [matrix,of_apply,add_mul,sum_add_distrib,block,Block.translate_matrix,mul_add]
  rw [B.inherited (H := H)]
  by_cases h : a = b
  · simp only [h,↓reduceIte,P.eigen]
  · simp [h]

end Base
end A57.Witness
end
