import Witness.LinearWalsh
import Witness.StencilAction

/-!
# Recovery from the modified signed signal
-/
set_option autoImplicit false
noncomputable section
namespace A57.Witness
open Word Finset JointLift
namespace Many
variable {r u g m n b t : ℕ}

variable {K : Type} [Fintype K] [DecidableEq K]

namespace Route
variable {G : Grid K} (R : Route G r b)

namespace Book
variable {R} (D : R.Book n)

def modified (d : G.Label) (f : Word (n+span b) → ℤ)
    (u : Word (n+span b)) (s : ℤ) (i : G.Label) :=
  s - R.tax d (2*s) (D.sample f u) i

theorem transform (d : G.Label) (f : Word (n+span b) → ℤ)
    (u : Word (n+span b)) (s : ℤ) (h : fourier f u = 2*s) (i : G.Label) :
    fourier (D.response d f i) u = 2*D.modified d f u s i := by
  have ht : fourier (fun z => R.tax d (f z) (D.atPoint f z) i) u =
      R.tax d (2*s) (D.sample f u) i := by
    simp only [tax,fee,adjust,atPoint,sample,W.add,W.sum,W.mul,W.sub,W.test,h]
  unfold response
  rw [W.sub,W.mul,ht,h,modified]
  ring

theorem unchanged {d : G.Label} (hd : G.cut R.root d ≠ G.cut R.root G.unit)
    (f : Word (n+span b) → ℤ) (u : Word (n+span b)) (s : ℤ) :
    D.modified d f u s G.unit = s := by
  rw [modified,R.tax_zero hd _ _ (fun j => D.dormant f u j _ rfl),sub_zero]

variable [Nonempty K]

theorem recover (res : R.Reserve) (hr : R.root.Nonempty) {d : G.Label}
    (hd : ∀ j, d (R.ix j) = G.unit (R.ix j))
    {f : Word (n+span b) → ℤ} (h : Fiber n (b+2) f) (u : Word (n+span b)) (s : ℤ)
    {x y : G.Label} (he : G.cut R.root x = G.cut R.root y)
    (hx : D.modified d f u s x = D.modified d f u s y) :
    ∀ j, x (R.ix j) = y (R.ix j) := by
  have H := R.adjust_read hr hd D (D.matched h u) (D.dormant _ _)
  apply R.extract res H (fun z => if d = z then 2*s else 0) he
  rw [← R.four_tax,← R.four_tax]
  exact congrArg (fun z : ℤ => 4*z) (sub_right_inj.mp hx)

theorem residue (hr : R.root.Nonempty) (d : G.Label) (f : Word (n+span b) → ℤ)
    (u : Word (n+span b)) (s : ℤ) (x : G.Label) :
    ∃ a : ℤ, D.modified d f u s x = s - ((G.volume R.root:ℤ)/4)*a := by
  obtain ⟨a,ha⟩ := R.tax_dvd d (2*s) (D.sample f u) x hr
  exact ⟨a,by rw [modified,ha]⟩

end Book

end Route

end Many
end A57.Witness
end
