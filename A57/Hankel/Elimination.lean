import A57.Hankel.Pivots

/-!
# Sharing the elimination across all candidate points

The list of projected directions needs to be computed only once.
The same elimination works for the two marks and every candidate.
-/
set_option autoImplicit false
namespace A57.Hankel
open Matrix SpectralMixing.Layers.Exact
variable {V : Type*} [Fintype V]

section
variable [DecidableEq V]

def next (A B : Mat V) (f : Mat V → List (Mat V)) : List (Mat V) :=
  let t := inner A B / inner A A
  withEntries (B - t • A) f

theorem next_eq (A B : Mat V) (f : Mat V → List (Mat V)) :
    next A B f = f (trim A B) := by
  rw [next,withEntries_eq]
  rfl

def batch (A : Mat V) : List (Mat V) → List (Mat V)
  | [] => []
  | B :: L => next A B fun Y => Y :: batch A L

theorem batch_eq (A : Mat V) (L : List (Mat V)) : batch A L = L.map (trim A) := by
  induction L with
  | nil => rfl
  | cons B L ih => rw [batch,next_eq,ih,List.map_cons]

def plan : List (Mat V) → List (Mat V)
  | [] => []
  | A :: L => A :: plan (batch A L)
termination_by L => L.length
decreasing_by simp [batch_eq]

def applyPlan : List (Mat V) → Mat V → Mat V
  | [],X => X
  | A :: L,X => withEntries (trim A X) (applyPlan L)

theorem plan_eq (L : List (Mat V)) (X : Mat V) :
    applyPlan (plan L) X = remove L X := by
  match L with
  | [] => rw [plan,applyPlan,remove]
  | A :: L =>
    rw [plan,applyPlan,withEntries_eq,remove,withEntries_eq,batch_eq,tabulate_eq,plan_eq]
termination_by L.length
decreasing_by simp

end

variable [LinearOrder V]

def inspector (T : Mat V) (a b : Vec V) : Bool × (Vec V → Bool) :=
  let L := plan (directions T)
  let f := fun x => applyPlan L (vecMulVec x x)
  withEntries (f a) fun A => withEntries (f b) fun B =>
    (decide (A ≠ B),fun x => withEntries (f x) fun X => decide (Between A B X))

theorem inspector_eq (T : Mat V) (a b : Vec V) :
    inspector T a b = (decide (point T a ≠ point T b),
      fun x => decide (Between (point T a) (point T b) (point T x))) := by
  apply Prod.ext
  · apply Bool.eq_iff_iff.mpr
    simp [inspector,withEntries_eq,plan_eq,point]
    exact ⟨fun h => decide_eq_true h,fun h => of_decide_eq_true h⟩
  · funext x
    apply Bool.eq_iff_iff.mpr
    simp [inspector,withEntries_eq,plan_eq,point]
    exact ⟨fun h => decide_eq_true h,fun h => of_decide_eq_true h⟩

end A57.Hankel
