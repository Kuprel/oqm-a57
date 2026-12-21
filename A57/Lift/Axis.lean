import A57.Lift.Center

/-!
# Obtaining the integer coordinate from a closed walk count
-/
set_option autoImplicit false
noncomputable section
namespace A57.Lift
open Finset Matrix
open scoped Classical

open SpectralMixing IsLocalRing A57.Parity
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {R : ValuationSubring ℝ} {D : Modes (G.adjMatrix ℝ)}

theorem axis [Nonempty V] (T : Chart R D) (hr : D.mixing.rank = 2)
    (hs : Function.Injective D.energy) :
    ∃ d, Direction (fun u i => R.subtype (T.q u i)^2) d ∧ ∃ v, Odd (d v) := by
  obtain ⟨a,b,hd,h⟩ := D.mixing_line.mp hr
  have ne := mt (D.moment_eq hs a b).mp hd
  obtain ⟨k,hk⟩ := Function.ne_iff.mp ne
  let w := fun u => ((G.adjMatrix ℤ)^(k:ℕ)) u u
  have he (u) : (w u:ℝ) = returns (G.adjMatrix ℝ) u k := by
    have hA : ((G.adjMatrix ℤ)^(k:ℕ)).map (algebraMap ℤ ℝ) =
        (G.adjMatrix ℝ)^(k:ℕ) := by
      rw [Matrix.map_pow,adj_map]
    simpa [w,returns] using
      congrArg (fun M : Matrix V V ℝ => M u u) hA
  have hn : w a ≠ w b := fun hw => hk ((he a).symm.trans (hw ▸ he b))
  have hn' : (w b:ℝ)-w a ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hn.symm)
  apply center _ hn
  intro i
  let p := fun u => R.subtype (T.q u i)^2
  let z := (p b - p a)/((w b:ℝ)-w a)
  refine ⟨p a-z*w a,z,fun u => ?_⟩
  obtain ⟨t,ht⟩ := h u
  have hl := (D.moment_line hs u a b t).mpr ht k
  rw [← he,← he,← he] at hl
  have hp : p u = (1-t)*p a+t*p b := by
    have hh := ht (i,i)
    simp only [row_apply,D.diag_entry,← T.spec,mul_pow] at hh
    apply mul_right_cancel₀ (pow_ne_zero 2 (T.nz i))
    unfold p
    linear_combination hh
  change p u = _
  rw [hp,hl]
  unfold z
  field_simp
  ring

end A57.Lift
end
