import A57.Hankel.Elimination

/-!
# The rational test at a word

Form two integer matrices from walk counts. They give all compatibility
tests on residues. For the weights use only the shape of the interval
of rational matrices, lengths, one pairing, and integrality. Selection
finishes with the total weight. No candidate adjacency is involved.
-/
set_option autoImplicit false
namespace A57.Hankel
open Matrix Finset SpectralMixing.Layers.Exact A57.Boundary

abbrev Samples (V : Type*) [Fintype V] (p : Pivots V) :=
  (i : V) → Fin (Fintype.card V ^ (p i).2.val + 1)

variable {V : Type*} [Fintype V] [LinearOrder V]

namespace Space
variable (S : Space V)

def mark (b : Bool) := S.port (some b)
def total := S.port none

def step (q : Port) (k : ℕ) : Vec V := iterate S.T (S.port q) k

theorem step_eq (q : Port) (k : ℕ) : S.step q k = S.T ^ k *ᵥ S.port q :=
  iterate_eq _ _ _

def moment (k : Index V) (u v : Port) :=
  product S.B (S.port u) (S.step v k.val)

def Anchored (p : Pivots V) : Prop :=
  ∀ i, S.step (some (p i).1) (p i).2.val = Pi.single i 1

def Linked : Prop :=
  ∃ k : Index V, S.moment k (some false) (some true) ≠ 0

def Distinct := point S.T (S.mark false) ≠ point S.T (S.mark true)

instance : Decidable S.Distinct :=
  decidable_of_iff ((inspector S.T (S.mark false) (S.mark true)).1 = true)
    (by simp [inspector_eq,Distinct])

structure Valid (w : Word V) (p : Pivots V) : Prop where
  invertible : exactDet S.B ≠ 0
  symmetric : S.Bᵀ = S.B
  shifted : S.Cᵀ = S.C
  integralB : integralMatrix S.B
  integralC : integralMatrix S.C
  definite : positive S.B = true
  shift : S.B * S.T = S.C
  trace : S.T.trace = 0
  second : (S.T * S.T).trace = product S.C S.total S.total
  anchored : S.Anchored p
  reproduces : S.moment = read w
  linked : S.Linked
  distinct : S.Distinct

instance (w : Word V) (p : Pivots V) : Decidable (S.Valid w p) := by
  let P := exactDet S.B ≠ 0 ∧ S.Bᵀ = S.B ∧ S.Cᵀ = S.C ∧
    integralMatrix S.B ∧ integralMatrix S.C ∧ positive S.B = true ∧
    S.B * S.T = S.C ∧ S.T.trace = 0 ∧ (S.T*S.T).trace = product S.C S.total S.total ∧
    S.Anchored p ∧ S.moment = read w ∧ S.Linked ∧ S.Distinct
  have : Decidable P := by unfold P Anchored Linked; infer_instance
  exact decidable_of_iff P ⟨fun ⟨a,b,c,d,e,f,g,h,i,j,k,l,m⟩ => ⟨a,b,c,d,e,f,g,h,i,j,k,l,m⟩,
    fun r => ⟨r.invertible,r.symmetric,r.shifted,r.integralB,r.integralC,r.definite,r.shift,
      r.trace,r.second,r.anchored,r.reproduces,r.linked,r.distinct⟩⟩

def Eligible (x : Vec V) : Prop :=
  integral (S.B *ᵥ x) ∧ integral (S.C *ᵥ x) ∧
  product S.B x x = 1 ∧ product S.B S.total x = 1 ∧
  Between (point S.T (S.mark false)) (point S.T (S.mark true)) (point S.T x)

instance (x : Vec V) : Decidable (S.Eligible x) := by unfold Eligible; infer_instance

def localTest (test : Vec V → Bool) (x : Vec V) : Prop :=
  integral (S.B *ᵥ x) ∧ integral (S.C *ᵥ x) ∧
  product S.B x x = 1 ∧ product S.B S.total x = 1 ∧ test x = true

instance (test : Vec V → Bool) (x : Vec V) : Decidable (S.localTest test x) := by
  unfold localTest
  infer_instance

def screened (test : Vec V → Bool) (p : Pivots V) (a : Samples V p) : Finset (Vec V) :=
  withVec (solve S.B (fun i => (a i).val)) fun x =>
    if S.localTest test x then {x} else ∅

def selectPool (p : Pivots V) (test : Vec V → Bool) := univ.biUnion (S.screened test p)

def pool (p : Pivots V) := S.selectPool p (inspector S.T (S.mark false) (S.mark true)).2

theorem pool_eq (p : Pivots V) :
    S.pool p = (univ.image (fun a : Samples V p =>
      solve S.B (fun i => (a i).val))).filter S.Eligible := by
  let test := (inspector S.T (S.mark false) (S.mark true)).2
  have eq (x : Vec V) : S.localTest test x ↔ S.Eligible x := by
    simp [test,inspector_eq,localTest,Eligible]
  ext x
  change x ∈ S.selectPool p test ↔ _
  simp only [selectPool,screened,withVec_eq,mem_biUnion,mem_univ,true_and,mem_filter,mem_image]
  constructor
  · rintro ⟨a,ha⟩
    split at ha
    · obtain rfl := mem_singleton.mp ha
      exact ⟨⟨a,rfl⟩,(eq _).mp (by assumption)⟩
    · simp at ha
  · rintro ⟨⟨a,rfl⟩,he⟩
    exact ⟨a,by rw [if_pos ((eq _).mpr he)]; simp⟩

def keys (p : Pivots V) := (S.pool p).image residue

def Compatible (r s : Vec V) : Prop :=
  Whole (product S.B r s) ∧ Whole (product S.C r s)

def Safe (U : Finset (Vec V)) := ∀ r ∈ U, ∀ s ∈ U, S.Compatible r s

instance (U : Finset (Vec V)) : Decidable (S.Safe U) := by unfold Safe Compatible; infer_instance

def shell (p : Pivots V) (U : Finset (Vec V)) :=
  (S.pool p).filter fun x => residue x ∈ U

def Good (p : Pivots V) (U : Finset (Vec V)) : Prop :=
  S.Safe U ∧ (∀ b, S.mark b ∈ S.shell p U) ∧ (S.shell p U).card = Fintype.card V

instance (p : Pivots V) (U : Finset (Vec V)) : Decidable (S.Good p U) := by
  unfold Good
  infer_instance

@[noinline] def selectSupports (D : Finset (Vec V)) : Finset (Finset (Vec V)) :=
  (D.image residue).powerset.filter fun U =>
    let hits := D.filter fun x => residue x ∈ U
    S.Safe U ∧ (∀ b, S.mark b ∈ hits) ∧ hits.card = Fintype.card V

def supports (p : Pivots V) : Finset (Finset (Vec V)) := S.selectSupports (S.pool p)

theorem supports_eq (p : Pivots V) :
    S.supports p = (S.keys p).powerset.filter (S.Good p) := rfl

def hits (w : Word V) (p : Pivots V) :=
  if S.Valid w p then S.supports p else ∅

end Space

def count (w : Word V) (p : Pivots V) : ℕ := ((cached (space w p)).hits w p).card

def top (w : Word V) : ℕ := univ.sup (count w)

def orderSum (V : Type*) [Fintype V] [LinearOrder V] := ∑ w : Word V, top w

end A57.Hankel
