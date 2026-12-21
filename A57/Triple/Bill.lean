import A57.Triple.Cover
import A57.Triple.Gap
import A57.Triple.Grid
import A57.Triple.Bands

/-!
# The price of the paired eigenvalues
-/
set_option autoImplicit false
noncomputable section
namespace A57.Triple
open Finset Matrix
open scoped Classical

open SpectralMixing A57.Order A57.Order.RootCode A57.Peak
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

namespace Frame
variable (D : Frame G) {i j k : V}

open Signs

variable {t : D.L} {f : V}

def bill (i : V) := cost (D.z i) + cost (D.z (D.mate i))

theorem bill_eq (i : V) : D.bill i = 2 * cost (D.center i) + 8 * D.radius i ^ 2 := by
  unfold bill cost center radius
  ring

theorem center_cost (hi : ¬whole (D.z i)) (hc : D.cut i t) :
    ∃ k : ℕ, cost (D.center i) = cost k :=
  odd_cost ⟨_,D.center_value hi hc⟩

theorem radius_pos (hi : i ∈ D.pairs f) : 0 < D.radius i :=
  div_pos (sub_pos.mpr (D.pair_iff.mp hi).2) (by norm_num)

theorem band_unique (hi : i ∈ D.pairs f) (hj : j ∈ D.pairs f)
    (hc : D.cut i t) (hd : D.cut j t)
    (h1 : cost (D.center i) = cost (D.center j))
    (h2 : band (D.radius i) = band (D.radius j)) : i = j := by
  have h3 : D.center i = D.center j := by
    rw [D.center_value (D.free hi) hc,D.center_value (D.free hj) hd] at h1 ⊢
    rw [same_value h1 (D.same_parity i j _ _)]
  have h4 : D.radius i = D.radius j := by
    by_contra hn
    exact (band_close (D.radius_pos hi).le (D.radius_pos hj).le
      (D.min_radius (D.free hi) hc) (D.min_radius (D.free hj) hd) h2).not_ge
        (D.gap (D.free hi) (D.free hj) hc hd hn)
  apply D.simple
  rw [← D.center_radius i,← D.center_radius j,h3,h4]

theorem price_le (hi : i ∈ D.pairs f) (hc : D.cut i t)
    {k : ℕ} (he : cost (D.center i) = cost k) :
    (price (k,band (D.radius i)) : ℝ) ≤ D.bill i := by
  rw [D.bill_eq,he]
  have hb := band_bound (D.radius_pos hi).le (D.min_radius (D.free hi) hc)
  simp only [price,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one,cost]
  linarith

theorem lower {s : Finset V} (hs : s ⊆ D.pairs f) (hc : D.cover s) :
    (target s.card:ℝ) ≤ ∑ i ∈ s, D.bill i := by
  obtain ⟨t,ht⟩ := hc
  choose! a ha using fun i hi => D.center_cost (D.free (hs hi)) (ht i hi)
  let tag (i : V) := (a i,band (D.radius i))
  have hinj : Set.InjOn tag (s : Set V) := by
    intro i hi j hj he
    apply D.band_unique (hs hi) (hs hj) (ht i hi) (ht j hj) _ (congrArg Prod.snd he)
    rw [ha i hi,ha j hj,show a i = a j from congrArg Prod.fst he]
  have hp := packed (s.image tag)
  rw [card_image_of_injOn hinj,sum_image hinj] at hp
  have ht' := Nat.cast_le (α := ℝ) |>.mpr hp
  rw [Nat.cast_sum] at ht'
  exact ht'.trans (sum_le_sum fun i hi => D.price_le (hs hi) (ht i hi) (ha i hi))

end Frame

end A57.Triple
end
