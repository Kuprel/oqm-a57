import Witness.Rotation

/-!
# A family at every order 2^(2r+7), r ≥ 10

The order-only statement includes the required continuous-time
probability limit. The binary connections and the separation of
all blocks have been proved for arbitrary r.
-/
set_option autoImplicit false
noncomputable section
namespace A57.Witness
open Matrix Finset SpectralMixing Filter Topology
open scoped Classical

def Four (n : ℕ) : Prop :=
  ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V), Fintype.card V = n ∧
    ∃ G : SimpleGraph V, G.Connected ∧
      (G.adjMatrix ℝ).charpoly.roots.Nodup ∧
      (∀ r ∈ (G.adjMatrix ℝ).charpoly.roots, (minpoly ℚ r).natDegree = 4) ∧
      ∃! M : Matrix V V ℝ, (∀ u v, Tendsto (fun T : ℝ =>
        (∫ t in 0..T, ‖NormedSpace.exp (((t : ℂ) * Complex.I) • G.adjMatrix ℂ) u v‖ ^ 2)
          / T) atTop (𝓝 (M u v))) ∧ M.rank = 2 ∧ (univ.image M.row).card = 4

def walsh (n : ℕ) : Flat (Word n) where
  U := .of fun x u => Transform.scale n * Word.char u x
  ortho := by
    ext u v
    rw [mul_apply]
    simp only [transpose_apply,of_apply,mul_mul_mul_comm (Transform.scale n) _ (Transform.scale n),
      ← mul_sum,Transform.inner,← sq]
    by_cases h : u = v
    · simpa [h,one_apply] using Transform.scale_sq n
    · simp [h,one_apply]
  weight := Transform.scale n ^ 2
  nonzero := pow_ne_zero _ (Transform.scale_ne _)
  constant x u := by
    have h : (Word.char u x : ℝ)^2 = 1 := by
      rw [sq]
      exact_mod_cast Word.square u x
    simp [mul_pow,h]

namespace Base
variable {n : ℕ} (B : Base n)

def original : SimpleGraph (Word n × Part) where
  Adj x y := B.raw (Word.add x.1 y.1) x.2 y.2 = 1
  symm := by
    constructor
    intro x y h
    rw [Word.comm,B.symmetric]
    exact h
  loopless := by
    constructor
    intro x
    simp [B.loopless]

theorem old_entry [DecidableRel B.original.Adj] (x y : Word n) (i j : Part) :
    B.original.adjMatrix ℝ (x,i) (y,j) = B.raw (Word.add x y) i j := by
  rw [SimpleGraph.adjMatrix_apply]
  split
  · exact Eq.symm (show B.raw (Word.add x y) i j = 1 from ‹B.original.Adj (x,i) (y,j)›)
  · exact ((B.binary _ _ _).resolve_right ‹¬ B.original.Adj (x,i) (y,j)›).symm

def resolved [DecidableRel B.original.Adj]
    (sep : Function.Injective fun u => (B.spectrum u).residue 256) :
    Resolution B.original where
  basis := walsh n
  block := B.spectrum
  good u := (B.good u).valid
  unique := fun _ _ h => sep (Block.residue_of_key 256 h)
  action x u i j := by
    have he : (∑ y, B.raw (Word.add x y) i j * (Word.char u y : ℝ)) =
        (Word.char u x : ℝ) * (B.spectrum u).matrix i j := B.system.shift x u i j
    simp only [B.old_entry,walsh,of_apply,mul_left_comm _ (Transform.scale n),← mul_sum,he]
    ring

theorem four (sep : Function.Injective fun u => (B.spectrum u).residue 256) :
    Four (2^(n+2)) := by
  let h := (B.resolved sep).proof (Word.zero n)
  refine ⟨Word n × Part,inferInstance,inferInstance,?_,B.original,
    h.connected,h.simple_roots,h.quartic,?_⟩
  · simp [Part,pow_add]
  · rw [← walk_property]
    exact ⟨h.rank,h.state_count⟩

end Base

theorem quartic_powers (r : ℕ) (hr : 10 ≤ r) : Four (2^(2*r+7)) := by
  obtain ⟨B,h⟩ := Long.constructed (r-10)
  rw [show 2*r+7 = Signals.inner (r-10)+22+2 by unfold Signals.inner; omega]
  exact B.four h.1

end A57.Witness
end
