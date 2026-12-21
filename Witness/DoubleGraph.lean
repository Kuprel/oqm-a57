import Witness.PairModes

/-!
# The regular graph on two copies of a binary space

All entries are checked before taking the graph. The transform used to
supply the orthonormal modes is the transform of its adjacency matrix.
-/
set_option autoImplicit false
noncomputable section
namespace A57.Witness
open SpectralMixing Matrix Finset
namespace Double

abbrev bits (r c : ℕ) := dim (Site r c)
abbrev Position (r c : ℕ) := Word (bits r c)
abbrev Vertex (r c : ℕ) := Position r c × Side

variable {r c : ℕ}

def unpack (r c : ℕ) : Position r c ≃ Site r c := Cube.pack.symm

@[simp] theorem unpack_zero : unpack r c (Word.zero _) = orig _ := rfl

theorem size (r c : ℕ) : Fintype.card (Vertex r c) = 2^(2*r+c+3) := by
  have h : bits r c = c + (2+(r+r)) := rfl
  rw [Fintype.card_prod,Word.card,Fintype.card_fin,h,← pow_succ]
  congr 1
  omega

theorem W_real (f : Site r c → ℤ) (u : Position r c) :
    (W f (unpack r c u):ℝ) =
      ∑ x, (Word.char u x:ℝ) * (f (unpack r c x):ℝ) := by
  unfold unpack
  rw [← W_pack]
  simp [Word.fourier]

namespace Design
variable (B : Design r c)

def raw (x : Site r c) := twoBlock (B.total x) (B.diff x) (B.cross x)

theorem actual (u : Position r c) (i j : Side) :
    ∑ x, (Word.char u x:ℝ) * B.raw (unpack r c x) i j = B.block (unpack r c u) i j := by
  fin_cases i <;> fin_cases j <;>
    simp [raw,block,twoBlock,W_real,mul_div_assoc',mul_add,mul_sub,← sum_div,
      sum_add_distrib,sum_sub_distrib]

def system : Transform (bits r c) Side where
  raw x := B.raw (unpack r c x)
  block u := B.block (unpack r c u)
  modes u := B.modesAt (unpack r c u)
  equation := B.actual

theorem binary_entry (x y : Vertex r c) : B.system.matrix x y = 0 ∨ B.system.matrix x y = 1 := by
  let z := unpack r c (Word.add x.1 y.1)
  obtain ⟨h1,h2,h3⟩ := B.binary z
  have half {a : ℤ} (h : a = 0 ∨ a = 2) : (a:ℝ)/2 = 0 ∨ (a:ℝ)/2 = 1 := by
    rcases h with rfl|rfl <;> norm_num
  have hl := half h1
  have hr := half h2
  have hc := half h3
  push_cast at hl hr
  change (B.raw z x.2 y.2 = 0 ∨ B.raw z x.2 y.2 = 1)
  generalize x.2 = i
  generalize y.2 = j
  fin_cases i <;> fin_cases j
  · exact hl
  · exact hc
  · exact hc
  · exact hr

theorem symmetric_entry (x y : Vertex r c) : B.system.matrix y x = B.system.matrix x y := by
  change B.raw (unpack r c (Word.add y.1 x.1)) y.2 x.2 =
    B.raw (unpack r c (Word.add x.1 y.1)) x.2 y.2
  rw [Word.comm]
  generalize x.2 = i
  generalize y.2 = j
  fin_cases i <;> fin_cases j <;> rfl

theorem loop (x : Vertex r c) : B.system.matrix x x = 0 := by
  change B.raw (unpack r c (Word.add x.1 x.1)) x.2 x.2 = 0
  rw [Word.self,unpack_zero,raw,B.origin.1,B.origin.2]
  generalize x.2 = i
  fin_cases i <;> simp [twoBlock]

def graph : SimpleGraph (Vertex r c) where
  Adj x y := B.system.matrix x y = 1
  symm := by
    constructor
    intro x y h
    exact (B.symmetric_entry x y).trans h
  loopless := by
    constructor
    intro x
    rw [B.loop]
    exact zero_ne_one

variable [DecidableRel B.graph.Adj]

theorem adjacency : B.system.matrix = B.graph.adjMatrix ℝ := by
  ext x y
  rw [SimpleGraph.adjMatrix_apply]
  split
  · exact ‹B.graph.Adj x y›
  · exact (B.binary_entry x y).resolve_right ‹¬B.graph.Adj x y›

def data : Modes (B.graph.adjMatrix ℝ) where
  Q := B.system.Q
  energy := B.system.energy
  cols := B.system.columns
  rows := B.system.lift.rows
  decomp := B.adjacency.symm.trans B.system.lift.decomp

theorem energy (w : Vertex r c) :
    B.data.energy w = (B.modesAt (unpack r c w.1)).energy w.2 := rfl

theorem same_frequency {w z : Vertex r c} (h : B.data.energy w = B.data.energy z) :
    w.1 = z.1 := by
  apply (unpack r c).injective
  have he := B.eq_mode (unpack r c w.1) w.2
  rw [← B.energy w,h,B.energy z] at he
  exact B.isolated he (B.eq_mode _ _)

theorem valency (x : Vertex r c) :
    (B.graph.degree x:ℝ) = (W B.total (orig _):ℝ)/2 + (W B.cross (orig _):ℝ)/2 := by
  have he : (B.graph.adjMatrix ℝ *ᵥ Function.const _ 1) x = (B.graph.degree x:ℝ) := by
    rw [SimpleGraph.adjMatrix_mulVec_const_apply,mul_one]
  rw [← he,← B.adjacency,Matrix.mulVec,dotProduct,Fintype.sum_prod_type,sum_comm]
  trans ∑ j, B.block (orig _) x.2 j
  · refine sum_congr rfl fun j _ => ?_
    simpa only [Word.at_zero,Int.cast_one,mul_one,one_mul,Function.const_apply] using!
      B.system.shift x.1 (Word.zero _) x.2 j
  · rw [Fin.sum_univ_two,block,(B.center_eq _ origin_center).1]
    generalize x.2 = i
    fin_cases i <;> simp [twoBlock,add_comm]

theorem regular (x y : Vertex r c) : B.graph.degree x = B.graph.degree y :=
  Nat.cast_injective (R := ℝ) ((B.valency x).trans (B.valency y).symm)

end Design
end Double
end A57.Witness
end
