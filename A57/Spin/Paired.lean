import A57.Spin.Caps

/-!
# The common sign of all rotation angles at a marker frequency
-/
set_option autoImplicit false
noncomputable section
namespace A57.Spin
open Finset Matrix
open scoped Classical

open A57.Witness A57.Witness.Double A57.Witness.Word
variable {l n m d g a b : ℕ}

abbrev Core (l : ℕ) := Word (2*pairs l)
abbrev Marker (l : ℕ) := Word (markers l)

structure Paired (l : ℕ) where
  mask : Dir l → Bool → Core l → ℤ
  small : ∀ i, Sparse (mask i false) (short i)
  large : ∀ i, Sparse (mask i true) (long i)
  together : ∀ i u, fourier (mask i false) u * fourier (mask i true) u =
    fourier (Tiles.bent (pairs l)) u

def pattern (l : ℕ) : Paired l := by
  have hall : ∀ i : Dir l, Together (pairs l) (short i) (long i) :=
    fun i => together_exists (pair_sizes i)
  unfold Together at hall
  choose f g hf hg he using hall
  exact ⟨fun i b => if b then g i else f i,hf,hg,he⟩

def orientation (u : Core l) :=
  decide (fourier (Tiles.bent (pairs l)) u ≠ 2^(pairs l))

theorem oriented (u : Core l) :
    fourier (Tiles.bent (pairs l)) u = pm (orientation u) * 2^(pairs l) := by
  obtain ⟨z,hz,hf⟩ := Tiles.bent_sum (pairs l) u
  have hp : (0:ℤ) < 2^(pairs l) := by positivity
  rcases hz with rfl|rfl
  · simp [orientation,hf,pm]
  · have hn : -(2:ℤ)^(pairs l) ≠ 2^(pairs l) := by omega
    simp [orientation,hf,pm,hn]

def reserve (i : Dir l) (b : Bool) : Cap (2*pairs l) (tag i b) :=
  capOf (by
    have := tag_lt i b
    have h : 0 < (2:ℕ)^l := by positivity
    unfold pairs depth
    omega)

namespace Paired
variable (P : Paired l)

theorem bit (i : Dir l) (b : Bool) (x : Core l) :
    |P.mask i b x| = 0 ∨ |P.mask i b x| = 1 := by
  cases b
  · exact (P.small i).1 x
  · exact (P.large i).1 x

def scale (i : Dir l) (u : Core l) := fourier (P.mask i false) u

theorem magnitude (i : Dir l) (u : Core l) : |P.scale i u| = 2^short i :=
  (P.small i).2.1 u

theorem nonzero (i : Dir l) (u : Core l) : P.scale i u ≠ 0 :=
  (ord.pure (P.magnitude i u)).ne

theorem ratio (i : Dir l) (u : Core l) :
    fourier (P.mask i true) u = P.scale i u * (pm (orientation u) * step (code l i)) := by
  apply mul_left_cancel₀ (P.nonzero i u)
  have hs : P.scale i u * P.scale i u = (2:ℤ)^short i * 2^short i := by
    rw [← sq,← sq,← sq_abs,P.magnitude]
  have he : (2:ℤ)^long i = step (code l i) * (2:ℤ)^short i := by exact_mod_cast same_norm i
  have hf : P.scale i u * fourier (P.mask i true) u = fourier (Tiles.bent (pairs l)) u :=
    P.together i u
  rw [hf,oriented,← mul_assoc,hs,pair_sizes i,pow_add,he]
  ring

def charge (c : Bool) (u : Core l) (i : Dir l) (b : Bool) :=
  fourier (fun x => |P.mask i b x|) u + sign c true * (2 * fourier (reserve i b).raw u)

theorem order (c : Bool) (u : Core l) (i : Dir l) (b : Bool) :
    ord (tag i b+1) (P.charge c u i b) := by
  have h : |sign c true|=1 := by cases c <;> decide
  have hs := ((reserve i b).exactAt u).twice.sign h
  rw [charge,add_comm (fourier _ _)]
  apply hs.add_high
  have := short_bound i
  have ht := tag_lt i b
  cases b
  · exact dvd_trans (pow_dvd_pow _ (show tag i false+1+1 ≤ 2*short i by omega))
      ((P.small i).2.2 u)
  · have hl : short i ≤ long i := (Nat.sub_le _ _).trans (Nat.le_add_right _ _)
    exact dvd_trans (pow_dvd_pow _ (show tag i true+1+1 ≤ 2*long i by omega))
      ((P.large i).2.2 u)

end Paired

end A57.Spin
end
