import A57.Transport

/-!
# More than two states

An interior vertex sees every coordinate. Thus the selected action has
simple spectrum. A permutation preserving the action has a diagonal
indicator of its fixed points. Affine interpolation makes this indicator
constant in the presence of any interior vertex.
-/

set_option autoImplicit false
noncomputable section
namespace A57.Order.RootCode
open Matrix Finset
open scoped Classical
variable {V : Type*} [Fintype V] (C : RootCode V)

def At (u : V) (t : ℝ) : Prop := ∀ i,
  (C.point u i)^2 = (1-t)*(C.point C.a i)^2 + t*(C.point C.b i)^2

def Interior : Prop := ∃ u t, 0 < t ∧ t < 1 ∧ C.At u t

variable {C}

theorem Interior.sees (h : C.Interior) : ∃ u, ∀ i, C.point u i ≠ 0 := by
  obtain ⟨u,t,h0,h1,he⟩ := h
  refine ⟨u,fun i => ?_⟩
  have hp : 0 < (C.point u i)^2 := by
    rw [he i]
    rcases C.pivot i with h|h
    · exact add_pos_of_pos_of_nonneg
        (mul_pos (sub_pos.mpr h1) (sq_pos_of_ne_zero (h ▸ one_ne_zero)))
        (mul_nonneg h0.le (sq_nonneg _))
    · rw [h.1,h.2]
      simpa using h0
  exact fun hx => by simp [hx] at hp

variable [DecidableEq V] {z : V → ℝ} {e : Equiv.Perm V}

theorem Interior.simple (h : C.Interior) (hz : C.Keep z) : Function.Injective z := by
  obtain ⟨u,hu⟩ := h.sees
  intro i j he
  by_contra hn
  exact mul_ne_zero (hu i) (hu j) (hz.2 i j hn he u)

theorem pair_orthogonal (C : RootCode V) (u v : V) :
    pairing C.p (C.point u) (C.point v) = if u = v then 1 else 0 := by
  have h := congrArg (fun M : Matrix V V ℝ => M u v) (mul_eq_one_comm.mp C.orthogonal)
  simpa only [Matrix.mul_apply,transpose_apply,Matrix.one_apply,frame,of_apply,
    pairing,dotProduct,Pi.mul_apply] using h

theorem fixed_affine (h : C.SignAction e) {u : V} {t : ℝ} (hu : C.At u t) :
    (if u = e u then (1 : ℝ) else 0) =
      (1-t)*(if C.a = e C.a then 1 else 0) + t*(if C.b = e C.b then 1 else 0) := by
  obtain ⟨k,hk⟩ := h
  rw [← C.pair_orthogonal,← C.pair_orthogonal,← C.pair_orthogonal]
  simp only [pairing,dotProduct,Pi.mul_apply,Finset.mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [(hk i).2,(hk i).2,(hk i).2]
  linear_combination C.p i ^ 2 * k i * hu i

theorem Interior.free (hi : C.Interior) (hs : C.SignAction e) {v : V} (hv : e v = v) :
    e = Equiv.refl _ := by
  obtain ⟨u,t,h0,h1,hu⟩ := hi
  have ha := fixed_affine hs hu
  have hb : C.a = e C.a ↔ C.b = e C.b := by
    split_ifs at ha <;> first | tauto | exfalso; linarith
  have const (x : V) : (if x = e x then (1 : ℝ) else 0) =
      (if C.b = e C.b then 1 else 0) := by
    obtain ⟨r,_,_,hr⟩ := C.interpolate x
    rw [fixed_affine hs (show C.At x r from hr)]
    simp only [hb]
    ring
  apply Equiv.ext
  intro x
  have he := (const x).trans (const v).symm
  rw [if_pos hv.symm] at he
  change e x = x
  exact Eq.symm (by by_contra hn; rw [if_neg hn] at he; exact zero_ne_one he)

theorem Interior.fixed_point (hi : C.Interior) (hz : C.Keep z) (he : C.Transports C z z e)
    {v : V} (hv : e v = v) : e = Equiv.refl _ :=
  hi.free ((automorphisms hz (hi.simple hz) e).mp he) hv

end A57.Order.RootCode
end
