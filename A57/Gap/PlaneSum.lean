import A57.Gap.Codes
import A57.Gap.IntegerSum

/-!
# Passing from actual planes to the discount sum

The larger root is recovered from the entry, even for unequal sizes.
Thus two representatives cannot claim the same discount.
-/
set_option autoImplicit false
noncomputable section
namespace A57.Signs
open Matrix Finset SpectralMixing A57.Order
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj] {D : Modes (G.adjMatrix ℝ)}
open A57.Gap

namespace Sides
variable (S : Sides D) {i j f : V}

def bandIndex := min S.index 3

theorem band_pos : 0 < S.bandIndex := lt_min S.index_info.1 (by decide)

theorem band_one : S.bandIndex = 1 ↔ S.size false = S.size true := by
  rw [← S.index_info.2,bandIndex]
  omega

def code (i : V) (m : ℤ) (h : ℕ) :=
  key S.bandIndex (reflect m (S.block i false false)) (reflect m (S.block i true true)) h

def fee (i : V) (m : ℤ) (h : ℕ) :=
  price S.bandIndex (reflect m (S.block i false false)) (reflect m (S.block i true true)) h

def scaled (i : V) (h : ℕ) :=
  (S.block i false true:ℤ)*S.block i true false = S.index * (h:ℤ)^2

theorem correct_tag (hi : i ∈ S.planes f) {h : ℕ} (hs : S.scaled i h) (m : ℤ) :
    Fits S.index m (D.energy i) (S.code i m h) := by
  have hp := (S.plane_iff.mp hi).2.2
  unfold partner at hp
  have e : (S.block i false true:ℝ)*S.block i true false = S.index * (h:ℝ)^2 := by
    unfold scaled at hs
    exact_mod_cast hs
  rw [Fits,code,bandIndex,undo,radius_eq]
  push_cast
  constructor
  · linarith
  · linear_combination 4 * S.quadratic i + 4 * e

def pairBill (i : V) :=
    S.bill (base S.bandIndex) (extra S.bandIndex) i +
      S.bill (base S.bandIndex) (extra S.bandIndex) (S.mate i)

theorem cheap (hp : Positive D f) (hi : i ∈ S.planes f)
    {h : ℕ} (hs : S.scaled i h) (m : ℤ) :
    (S.fee i m h:ℝ) ≤ S.pairBill i := by
  obtain ⟨hk,hn,_⟩ := S.plane_iff.mp hi
  have he : (S.block i false true:ℝ)*S.block i true false = S.index * (h:ℝ)^2 := by
    unfold scaled at hs
    exact_mod_cast hs
  have hl : S.bandIndex ≤ S.index := min_le_left _ _
  have hc := mul_le_mul_of_nonneg_left (S.both_sides hp hn hk)
    (Nat.cast_nonneg (α := ℝ) (extra S.bandIndex))
  have hh := mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ) |>.mpr hl)
    (show (0:ℝ) ≤ 8*(base S.bandIndex:ℝ)*(h:ℝ)^2 by positivity)
  have hu := S.pair_cost hn
  rw [mul_assoc (8:ℝ),he] at hu
  rw [fee,price_eq,pairBill,bill,bill]
  linarith only [hc,hh,congrArg (fun x : ℝ => base S.bandIndex*x) hu]

theorem plane_sum (hp : Positive D f) (hr : Repeats D) (P : ℕ)
    (hm : P ≤ maximum S.bandIndex) :
    (∑ i ∈ S.planes f, (2*(P:ℝ) - S.pairBill i)) ≤ planeLoss S.bandIndex P := by
  obtain ⟨m,hpar⟩ := S.parities hr
  let _ : Nonempty Record := ⟨⟨⟨0,0,0⟩,0⟩⟩
  apply cover _ _ (costs S.bandIndex) (fun r => 2*P-r.price)
    (fun i r => Fits S.index m (D.energy i) r.tag)
  · intro i hi hg
    have hn := (S.plane_iff.mp hi).2.1
    obtain ⟨h,hp',he,hs⟩ := S.scale hr hn
    have hc := S.cheap hp hi hs m
    have ht : S.fee i m h < 2*maximum S.bandIndex := by
      refine lt_of_lt_of_le (b := 2*P) ?_ (Nat.mul_le_mul_left 2 hm)
      exact_mod_cast (show (S.fee i m h:ℝ) < 2*P by linarith)
    have hk := S.correct_tag hi hs m
    obtain ⟨hx,hy,_⟩ := hpar i
    obtain ⟨r,hr',hrt,hrp⟩ := in_table S.band_pos (reflected hx) (reflected hy) hp' he ht
      (hk.nonsquare (S.not_rational hn))
    refine ⟨r,hr',by rw [hrt]; exact hk,?_⟩
    have hl : (r.price:ℝ) ≤ S.fee i m h := by exact_mod_cast hrp
    refine le_trans ?_ (truncated (2*P) r.price)
    push_cast
    linarith
  · intro i hi j _ _ hi' hj'
    exact unique S.split S.rank (S.plane_iff.mp hi).2.1 _ (hi'.unique hj')

end Sides
end A57.Signs
end
