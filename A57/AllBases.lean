import A57.FourKey

/-!
# Eigenspaces without a splitting convention

For a prescribed orthogonal matrix Q, compare its columns to a finite
parameter. In every column of the change-of-basis matrix, all nonzero
entries must belong to just one energy. This includes arbitrary changes
of orthonormal basis inside a repeated eigenspace.
-/

set_option autoImplicit false
noncomputable section
namespace A57.Order
open Matrix SpectralMixing SpectralMixing.Layers
open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V]
  {P Q : Matrix V V ℝ} {z w : V → ℝ}

def InBlocks (P Q : Matrix V V ℝ) (z w : V → ℝ) : Prop :=
  ∀ i j, (Pᵀ * Q) i j ≠ 0 → z i = w j

def OneBlock (P Q : Matrix V V ℝ) (z : V → ℝ) : Prop :=
  ∀ i k j, (Pᵀ * Q) i j ≠ 0 → (Pᵀ * Q) k j ≠ 0 → z i = z k

omit [DecidableEq V] in
theorem one_block :
    OneBlock P Q z ↔ ∃ w, InBlocks P Q z w := by
  constructor
  · intro h
    have hv (j : V) : ∃ r : ℝ, ∀ i, (Pᵀ * Q) i j ≠ 0 → z i = r := by
      by_cases ht : ∃ i, (Pᵀ * Q) i j ≠ 0
      · obtain ⟨k,hk⟩ := ht
        exact ⟨z k,fun i hi => h i k j hi hk⟩
      · exact ⟨0,fun i hi => (ht ⟨i,hi⟩).elim⟩
    choose w hw using hv
    exact ⟨w,fun i j => hw j i⟩
  · rintro ⟨w,hw⟩ i k j hi hk
    exact (hw i j hi).trans (hw k j hk).symm

theorem block_iff (hp : Pᵀ * P = 1) (hq : Qᵀ * Q = 1) :
    InBlocks P Q z w ↔ form P z = form Q w := by
  have blocks : InBlocks P Q z w ↔
      diagonal z * (Pᵀ * Q) = (Pᵀ * Q) * diagonal w := by
    constructor
    · intro h
      ext i j
      rw [Matrix.diagonal_mul,Matrix.mul_diagonal]
      by_cases ht : (Pᵀ * Q) i j = 0
      · rw [ht,zero_mul,mul_zero]
      rw [h i j ht,mul_comm]
    · intro h i j ht
      have he := congrArg (fun M : Matrix V V ℝ => M i j) h
      rw [Matrix.diagonal_mul,Matrix.mul_diagonal,mul_comm (z i)] at he
      exact mul_left_cancel₀ ht he
  rw [blocks]
  change _ ↔ P * diagonal z * Pᵀ = Q * diagonal w * Qᵀ
  have hp' : P * Pᵀ = 1 := mul_eq_one_comm.mp hp
  have hq' : Q * Qᵀ = 1 := mul_eq_one_comm.mp hq
  constructor
  · intro h
    calc
      _ = P * (diagonal z * (Pᵀ * Q)) * Qᵀ := by
        simp only [Matrix.mul_assoc,hq',Matrix.mul_one]
      _ = _ := by rw [h]; simp only [← Matrix.mul_assoc,hp',Matrix.one_mul]
  · intro h
    calc
      _ = Pᵀ * (P * diagonal z * Pᵀ) * Q := by
        simp only [← Matrix.mul_assoc,hp,Matrix.one_mul]
      _ = _ := by rw [h]; simp only [Matrix.mul_assoc,hq,Matrix.mul_one]

theorem all_energies (hq : Qᵀ * Q = 1) (w : V → ℝ) :
    (∃ p : Packet V, InBlocks (Packet.code p).frame Q (Packet.value p) w) ↔
      ∃ G : SimpleGraph V, G.adjMatrix ℝ = form Q w ∧ G.Connected ∧
        (timeAverage G).rank = 2 := by
  rw [← all_graphs,← Packet.matrices]
  refine exists_congr fun p => ?_
  rw [block_iff (Packet.code p).orthogonal hq,Packet.matrix,RootCode.read_eq]

theorem all_bases (hq : Qᵀ * Q = 1) :
    (∃ p : Packet V, OneBlock (Packet.code p).frame Q (Packet.value p)) ↔
      ∃ (G : SimpleGraph V) (D : Modes (G.adjMatrix ℝ)),
        G.Connected ∧ (timeAverage G).rank = 2 ∧ D.Q = Q := by
  constructor
  · rintro ⟨p,hp⟩
    obtain ⟨w,hw⟩ := one_block.mp hp
    obtain ⟨G,he,hc,hr⟩ := (all_energies hq w).mp ⟨p,hw⟩
    exact ⟨G,⟨w,Q,hq,mul_eq_one_comm.mp hq,he⟩,hc,hr,rfl⟩
  · rintro ⟨G,D,hc,hr,rfl⟩
    obtain ⟨p,hp⟩ := (all_energies hq D.energy).mpr ⟨G,D.decomp,hc,hr⟩
    exact ⟨p,one_block.mpr ⟨D.energy,hp⟩⟩

end A57.Order

namespace A57.FourFrame
open A57.Order SpectralMixing SpectralMixing.Layers
open scoped Classical

theorem cycle_bases {a b : ℝ} (h : a^2 + b^2 = 1/2) :
    (∃ p : Packet I, InBlocks (Packet.code p).frame (Q a b) (Packet.value p) (z 0 1)) ∧
    ((∃ (G : SimpleGraph I) (D : Modes (G.adjMatrix ℝ)),
        G.Connected ∧ (timeAverage G).rank = 2 ∧ D.Split ∧ D.Q = Q a b) ↔ a*b = 0) := by
  refine ⟨(all_energies (orth h) (z 0 1)).mpr ?_,occurs h⟩
  rw [read h]
  have hm : M 0 1 ∈ matrices (orth norm) := by
    rw [outputs norm,if_pos (mul_zero t)]
    exact Finset.mem_singleton_self _
  obtain ⟨G,D,he,hc,hr,_⟩ := (list_outputs (orth norm) _).mp hm
  exact ⟨G,he,hc,hr⟩

end A57.FourFrame
end
