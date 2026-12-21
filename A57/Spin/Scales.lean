import A57.Spin.ReadColumn
import A57.Spin.ReadBits
import Witness.BinaryTiles

/-!
# Scales for a tensor of Hadamard matrices
-/
set_option autoImplicit false
noncomputable section
namespace A57.Spin
open Finset Matrix
open scoped Classical

open A57.Witness A57.Witness.Word A57.Witness.Double A57.Witness.Many
variable {t g l : ℕ}

abbrev Port (t : ℕ) := Fin t × Bool
abbrev Local (G : Grid (Fin t)) (j : Port t) := Fin (G.h j.1)

def location (j : Port t) : ℕ := 2*j.1.val + j.2.toNat

theorem location_lt (j : Port t) : location j < 2*t := by
  rcases j with ⟨i,b⟩
  cases b <;> simp [location]
  omega

theorem location_inj : Function.Injective (location (t := t)) := by
  rintro ⟨i,b⟩ ⟨j,c⟩ h
  cases b <;> cases c <;> simp [location,Fin.ext_iff] at h ⊢ <;> omega

structure ArrayData (t g : ℕ) where
  G : Grid (Fin t)
  big : 100 ≤ g
  many : 2*t ≤ g
  size : ∀ i, G.h i ≤ 2^g
  expo : ℕ
  bound : expo ≤ g
  valid : ∀ i, ord expo ((G.h i:ℤ)/2)

namespace ArrayData
variable (A : ArrayData t g)

def system (i : Fin t) : Twins (Fin (A.G.h i)) g :=
  twins (by rw [Fintype.card_fin]; exact dvd_trans (by decide : 4 ∣ 256) (A.G.multiple _))
    (by rw [Fintype.card_fin]; apply A.size)

def page (j : Port t) : Strip (Local A.G j) g where
  twins := A.system j.1
  side := j.2
  center := A.G.unit j.1
  shift := 3*g + location j - A.expo
  bound := by have := location_lt j; have := A.many; omega

def factor (j : Port t) : ℤ := (A.G.h j.1:ℤ)/2

theorem factor_ne (j : Port t) : A.factor j ≠ 0 := (A.valid j.1).ne

theorem scale (j : Port t) : A.expo + (A.page j).shift = 3*g + location j := by
  change A.expo + (3*g + location j - A.expo) = _
  have := A.bound
  omega

theorem keys {x y : A.G.Label} (he : ∀ j : Port t,
    (A.page j).key (x j.1) = (A.page j).key (y j.1)) : x = y :=
  funext fun i => (A.system i).determine _ _ (fun b => he (i,b))

abbrev Assignment := ∀ j, Output (A.page j).request

variable (D : A.Assignment)

def baseAt (q : Space g) (x : A.G.Label) (j : Port t) :=
  A.factor j * (A.page j).baseline (D j) q (x j.1)

def digitAt (q : Space g) (x : A.G.Label) (j : Port t) :=
  A.factor j * (A.page j).signal (D j) q (x j.1)

theorem resolution (q r : Space g) (x y : A.G.Label)
    (he : ∀ j, |A.digitAt D q x j| = |A.digitAt D r y j|) : x=y := by
  apply A.keys
  intro j
  have h := he j
  rw [digitAt,digitAt,abs_mul,abs_mul] at h
  exact (A.page j).read (D j) q r _ _ (mul_left_cancel₀ (abs_ne_zero.mpr (A.factor_ne j)) h)

theorem low_scale (q : Space g) (x : A.G.Label) (j : Port t) :
    (2:ℤ)^(3*g) ∣ A.baseAt D q x j := by
  have he := mul_dvd_mul (A.valid j.1).dvd ((A.page j).small_dvd (D j) q (x j.1))
  rw [← pow_add,A.scale] at he
  exact dvd_trans (pow_dvd_pow _ (Nat.le_add_right _ _)) he

theorem high_scale (q : Space g) (x : A.G.Label) (j : Port t) :
    (2:ℤ)^(5*g) ∣ A.digitAt D q x j := dvd_mul_of_dvd_right
  ((A.page j).signal_dvd (D j) _ _) _

theorem at_zero (j : Port t) : A.digitAt D (zero _) A.G.unit j = 0 := by
  change A.factor j * (A.page j).signal (D j) (zero _) (A.page j).center = 0
  rw [Strip.center_zero,mul_zero]

theorem base_test (x : A.G.Label) (j : Port t) : A.baseAt D (zero _) x j = 0 ↔
    (A.page j).key (x j.1) = (A.page j).key (A.G.unit j.1) := by
  rw [baseAt,mul_eq_zero,or_iff_right (A.factor_ne j),Strip.small_zero]
  rfl

theorem base_ord (x : A.G.Label) (j : Port t) (hn : A.baseAt D (zero _) x j ≠ 0) :
    ord (3*g+location j) (A.baseAt D (zero _) x j) := by
  rw [← A.scale]
  exact (A.valid _).times ((A.page j).small_value _ _ (right_ne_zero_of_mul hn))

def total (q : Space g) (x : A.G.Label) := ∑ j, A.baseAt D q x j

theorem total_zero : A.total D (zero _) A.G.unit = 0 :=
  sum_eq_zero fun j _ => (A.base_test D _ j).mpr rfl

theorem total_ord {x : A.G.Label} (hn : x ≠ A.G.unit) :
    ∃ a < 4*g, ord a (A.total D (zero _) x) := by
  refine order_sum _ _ ?_ ?_ ?_
  · intro j _ he
    have := A.many
    have := location_lt j
    exact ⟨_,by omega,A.base_ord D _ j he⟩
  · intro i _ j _ a hi hj
    have h1 := hi.unique (A.base_ord D _ _ hi.ne)
    have h2 := hj.unique (A.base_ord D _ _ hj.ne)
    exact location_inj (Nat.add_left_cancel (h1.symm.trans h2))
  · by_contra! he
    exact hn (A.keys fun j => (A.base_test D x j).mp (he j (mem_univ _)))

end ArrayData

end A57.Spin
end
