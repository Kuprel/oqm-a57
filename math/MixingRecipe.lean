import math.MixingGram

/-!
# An executable version of the integer recipe

All data, preparation, word tests and output here are finite. The index of
a layer is a vertex merely to obtain exactly n matrices. A cell indexes one
of the n rows of the interpolation matrix. The two marked loops are padded
with zero. A choice of skew basis is checked before use.
-/

set_option autoImplicit false
namespace SpectralMixing.Layers.Exact
open Matrix Finset

abbrev Digit (V : Type*) [Fintype V] :=
  Option (Fin (Fintype.card V ^ (Fintype.card V - 1) + 1))

def readDigit {V : Type*} [Fintype V] : Digit V → ℚ
  | none => -1
  | some k => k.val

/-- The only parameters before assigning a word. -/
structure Recipe (V : Type*) [Fintype V] where
  data : V → V → V → Digit V
  a : V
  b : V
  cell : V → V × V
  pick : Finset (V × V × V)

namespace Recipe
variable {V : Type*} [Fintype V] [DecidableEq V] (D : Recipe V)

def layer (i : V) : Matrix V V ℚ :=
  Matrix.of fun u v => readDigit (V := V) (D.data i u v)

def fixed : Finset (V × V) := {(D.a,D.a),(D.b,D.b)}

def positions : Finset (V × V) := univ.image D.cell

abbrev Bits := ↥(D.positions \ D.fixed) → Bool

def rows : Matrix V V ℚ :=
  Matrix.of fun k i => D.layer i (D.cell k).1 (D.cell k).2

def delta (i u : V) : ℚ := D.layer i u u - D.layer i D.a D.a

/-- One nonconstant loop coordinate and the vanishing of all cross differences. -/
def LoopTest : Prop :=
  (∃ i, D.delta i D.b ≠ 0) ∧
  ∀ i j u, D.delta i u * D.delta j D.b = D.delta j u * D.delta i D.b

def skew (p : V × V × V) : Matrix V V ℚ :=
  Matrix.of fun i j => D.layer p.2.1 i p.1 * D.layer p.2.2 p.1 j -
    D.layer p.2.2 i p.1 * D.layer p.2.1 p.1 j

/-- No matrix properties or graph assumptions are carried as proof fields. -/
def Ready : Prop :=
  (∀ i, (D.layer i)ᵀ = D.layer i) ∧
  (∀ i j, D.layer i * D.layer j = D.layer j * D.layer i) ∧
  (∀ u v, ∃ i, D.layer i u v ≠ 0) ∧
  D.LoopTest ∧
  D.fixed ⊆ D.positions ∧
  (∀ p ∈ D.positions \ D.fixed, (p.1 = D.a ∨ p.1 = D.b) ∧ p.1 ≠ p.2) ∧
  exactDet D.rows ≠ 0 ∧
  BasisTest D.skew D.pick

instance : Decidable D.Ready := by
  unfold Ready LoopTest
  infer_instance

def pad (w : D.Bits) (k : V) : ℚ :=
  if h : D.cell k ∈ D.positions \ D.fixed then if w ⟨D.cell k,h⟩ then 1 else 0 else 0

/-- Solve the coordinate system by Cramer's rule. -/
def weights (w : D.Bits) : V → ℚ :=
  (exactDet D.rows)⁻¹ • (fun i => exactDet (D.rows.updateCol i (D.pad w)))

def scores (w : D.Bits) : Matrix V V ℚ :=
  ∑ i, D.weights w i • D.layer i

/-- By linearity this is the sum of the bit matrices in equation (1). -/
def response (M : Matrix V V ℚ) (p : V × V × V) : Matrix V V ℚ :=
  M * D.skew p - D.skew p * M

def WordTest (M : Matrix V V ℚ) : Prop :=
  (∀ u v, M u v = 0 ∨ M u v = 1) ∧ gramDet (D.response M) D.pick ≠ 0

instance (M : Matrix V V ℚ) : Decidable (D.WordTest M) := by
  unfold WordTest
  have h : Decidable (∀ u v, M u v = 0 ∨ M u v = 1) :=
    @Fintype.decidableForallFintype V _ (fun _ =>
      @Fintype.decidableForallFintype V _ (fun _ => inferInstance) _) _
  infer_instance

/-- Return precisely the accepted rational score matrix. The outer test
is shared by all words. The definitions above contain no real numbers. -/
def run : D.Bits → Option (Matrix V V ℚ) :=
  if D.Ready then fun w =>
    withEntries (D.scores w) fun M => if D.WordTest M then some M else none
  else fun _ => none

theorem run_iff (w : D.Bits) (M : Matrix V V ℚ) :
    D.run w = some M ↔ D.Ready ∧ D.WordTest (D.scores w) ∧ D.scores w = M := by
  by_cases h : D.Ready
  · by_cases hw : D.WordTest (D.scores w) <;> simp [run,h,hw,withEntries_eq]
  · simp [run,h]

/-- A finite enumeration of the parameters. Its growth makes it a specification,
not a practical way to construct large examples. -/
instance : Fintype (Recipe V) := Fintype.ofEquiv
  ((V → V → V → Digit V) × V × V × (V → V × V) × Finset (V × V × V))
  { toFun := fun p => ⟨p.1,p.2.1,p.2.2.1,p.2.2.2.1,p.2.2.2.2⟩
    invFun := fun R => (R.data,R.a,R.b,R.cell,R.pick)
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }

end Recipe

/-- A finite set of rational matrices. The only argument is the vertex type. -/
def enumerate (V : Type*) [Fintype V] [DecidableEq V] : Finset (Matrix V V ℚ) :=
  univ.biUnion fun D : Recipe V => univ.biUnion fun w : D.Bits => (D.run w).toFinset

theorem mem_enumerate {V : Type*} [Fintype V] [DecidableEq V] (M : Matrix V V ℚ) :
    M ∈ enumerate V ↔ ∃ (D : Recipe V) (w : D.Bits), D.run w = some M := by
  simp [enumerate,Option.mem_toFinset,Option.mem_def]

end SpectralMixing.Layers.Exact
