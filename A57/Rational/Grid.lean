import A57.Search.Count

/-!
# Rational search for integral keys

The data are finite. Mesh values use integer square roots. Sign tables
have exactly n columns and the tests use only rational arithmetic.
-/
set_option autoImplicit false
namespace A57.Compute
open A57.Search Finset Matrix SpectralMixing.Layers.Exact

variable {V : Type*} [Fintype V] {K : ℕ}

abbrev Index (V : Type*) [Fintype V] := Fin (Fintype.card V)
abbrev Signs (V : Type*) [Fintype V] := Index V → V → Bool

def scaleQ (n k : ℕ) : ℚ := 1 / (n:ℚ)^(16*(k+1))

def tol (n k : ℕ) := (n:ℚ)^3 * scaleQ n (k+1)

def rawQ (p : Param V K) (i : ℕ) (v : V) : ℚ :=
  if h : i < Fintype.card V then
    ((mixture (p.1 ⟨i,h⟩) (p.2.1 ⟨i,h⟩) (p.2.2.1 v)).sqrt:ℚ) / ticks (Fintype.card V) K
  else 0

def magQ (p : Param V K) (k i : ℕ) (v : V) :=
  let x := rawQ p i v
  if x < scaleQ (Fintype.card V) (k+1) then 0 else x

def energyQ (p : Param V K) (i : Index V) : ℚ :=
  ((p.2.2.2 i).val:ℚ) / ticks (Fintype.card V) K - (Fintype.card V:ℚ)^3

def weight (p : Param V K) (k : ℕ) :=
  ∑ i ∈ range (Fintype.card V), (univ.filter fun v =>
    magQ p k i v ≠ 0 ∧ magQ p k i v < scaleQ (Fintype.card V) k).card

def entry (p : Param V K) (k : ℕ) (x : Signs V) (i : ℕ) (v : V) : ℚ :=
  if hi : i < Fintype.card V
  then (value (x ⟨i,hi⟩ v):ℚ) * magQ p k i v else 0

def GoodQ (p : Param V K) (k j : ℕ) (x : Signs V) : Prop :=
  (∀ i ∈ range j, ∀ v, magQ p k i v = 0 →
    (if h : i < Fintype.card V then x ⟨i,h⟩ v else true) = true) ∧
  (∀ i ∈ range j, ∀ v, |entry p k x i v| ≤ 1) ∧
  (∀ i ∈ range j, i < first V → ∀ v, (Fintype.card V:ℚ)*(entry p k x i v)^2 ≤ 4) ∧
  (∀ i ∈ range j, ∀ l ∈ range j,
    |(∑ v, entry p k x i v * entry p k x l v) - if i = l then 1 else 0| ≤
      tol (Fintype.card V) k)

instance (p : Param V K) (k j : ℕ) : DecidablePred (GoodQ p k j) := by
  intro x
  unfold GoodQ
  infer_instance

variable [DecidableEq V]

def steps (p : Param V K) (k : ℕ) : ℕ → Finset (Signs V)
  | 0 => {fun _ _ => true}
  | j+1 =>
    if hj : j < Fintype.card V then
      (steps p k j).biUnion fun x =>
        (univ.filter fun y => GoodQ p k (j+1) (Function.update x ⟨j,hj⟩ y)).image
          (Function.update x ⟨j,hj⟩)
    else ∅

def signedSum (p : Param V K) (k : ℕ) (x : Signs V) (u v : V) :=
  ∑ i : Index V, entry p k x i.val u * energyQ p i * entry p k x i.val v

def readKey (p : Param V K) (k : ℕ) (x : Signs V) : Matrix V V ℚ :=
  Matrix.of fun u v => (round (signedSum p k x u v) : ℚ)

def segment (p : Param V K) (k : ℕ) : Finset (Matrix V V ℚ) :=
  if 245760 * weight p k ≤ Fintype.card V * Fintype.card V then
    (steps p k (Fintype.card V)).image (readKey p k) else ∅

def keys (V : Type*) [Fintype V] [DecidableEq V] (K : ℕ) : Finset (Matrix V V ℚ) :=
  (univ : Finset (Param V K)).biUnion fun p => (range K).biUnion (segment p)

end A57.Compute
