import A57.Reducible
import A57.Balance

/-!
# The partition by equal states
-/
set_option autoImplicit false
noncomputable section
namespace A57.Peak
open Finset Matrix
open scoped Classical

open A57.Order A57.Order.RootCode
variable {V : Type*} [Fintype V] [DecidableEq V] {C : RootCode V} {z : V → ℝ}
  (h : C.Keep z)

abbrev Level := ↥(allLevels h)

def index (u : V) : Level h :=
  ⟨levels h u,mem_image_of_mem _ (mem_univ _)⟩

def group (t : Level h) := univ.filter fun u => index h u = t
def size (t : Level h) := (group h t).card

theorem member {u : V} {t : Level h} : u ∈ group h t ↔ index h u = t := by
  simp [group]

theorem attained (t : Level h) : ∃ u, index h u = t := by
  obtain ⟨u,_,hu⟩ := mem_image.mp t.property
  exact ⟨u,Subtype.ext hu⟩

def pick (t : Level h) : V := (attained h t).choose

@[simp] theorem picked (t : Level h) : index h (pick h t) = t :=
  (attained h t).choose_spec

theorem pos (t : Level h) : 0 < size h t :=
  card_pos.mpr ⟨pick h t,(member h).mpr (picked h t)⟩

theorem total {M : Type*} [AddCommMonoid M] (f : V → M) :
    ∑ t : Level h, ∑ u ∈ group h t, f u = ∑ u, f u := sum_fiberwise _ (index h) f

theorem size_sum : ∑ t : Level h, size h t = Fintype.card V := by
  simpa [size] using total h (fun _ => (1:ℕ))

theorem same (i : V) {u v : V} (e : index h u = index h v) :
    (C.point u i)^2 = (C.point v i)^2 :=
  (level_iff h u v).mp (congrArg Subtype.val e) i

def sign (i u : V) : ℤ := if C.point u i = C.point (pick h (index h u)) i then 1 else -1

theorem plus_minus (i u : V) : sign h i u = 1 ∨ sign h i u = -1 := by
  unfold sign
  split <;> simp

theorem signed (i u : V) :
    C.point u i = sign h i u * C.point (pick h (index h u)) i := by
  have ht := same h i (picked h (index h u)).symm
  unfold sign
  split
  · rename_i he; rw [Int.cast_one,one_mul,he]
  · rename_i hn
    rw [Int.cast_neg,Int.cast_one,neg_one_mul]
    exact (sq_eq_sq_iff_eq_or_eq_neg.mp ht).resolve_left hn

end A57.Peak
end
