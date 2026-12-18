import math.MixingPartition

/-!
# Recovering the family by linear constraints

For any output A, its intrinsic space consists of all matrices B commuting
with A whose column at u lies in the span of the first n power columns at u.
This description recovers the entire space using one linear system. No
eigenvalue, choice of basis, search for tables or prior marking is needed.
-/

set_option autoImplicit false
noncomputable section
namespace SpectralMixing.Layers
open Matrix Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {A B : Matrix V V ℝ}

def Compatible (A B : Matrix V V ℝ) : Prop :=
  Commute A B ∧ ∀ u, ∃ c : ℕ → ℝ, ∀ v, combine A c v u = B v u

private theorem separate {D : Modes A} (hs : D.Split) (hc : Compatible A B) {i j : V}
    (hne : i ≠ j) : (D.Qᵀ * B * D.Q) i j = 0 := by
  by_cases he : D.energy i = D.energy j
  · rw [Matrix.mul_apply]
    refine sum_eq_zero fun u _ => ?_
    obtain ⟨c,hc⟩ := hc.2 u
    rw [combine_eq D] at hc
    rcases mul_eq_zero.mp (hs i j hne he u) with hi|hj
    · have hz (z : V → ℝ) : (D.Qᵀ * form D.Q z) i u = 0 := by
        change (D.Qᵀ * (D.Q * diagonal z * D.Qᵀ)) i u = _
        rw [← Matrix.mul_assoc,← Matrix.mul_assoc,D.cols,one_mul,Matrix.diagonal_mul,
          transpose_apply,hi,mul_zero]
      rw [Matrix.mul_apply]
      simp_rw [← hc]
      rw [← Matrix.mul_apply,hz,zero_mul]
    · rw [hj,mul_zero]
  · have hl : diagonal D.energy * D.Qᵀ = D.Qᵀ * A := by
      conv_rhs => rhs; rw [D.decomp]
      rw [← Matrix.mul_assoc,← Matrix.mul_assoc,D.cols,one_mul]
    have hr : D.Q * diagonal D.energy = A * D.Q := by
      conv_rhs => lhs; rw [D.decomp]
      rw [Matrix.mul_assoc,D.cols,mul_one]
    let C := D.Qᵀ * B * D.Q
    have hcom : diagonal D.energy * C = C * diagonal D.energy := by
      unfold C
      rw [← Matrix.mul_assoc,← Matrix.mul_assoc,hl,Matrix.mul_assoc D.Qᵀ A,
        hc.1.eq,← Matrix.mul_assoc,Matrix.mul_assoc _ A,← hr,← Matrix.mul_assoc]
    have heq := congrArg (fun M : Matrix V V ℝ => M i j) hcom
    simp only [Matrix.diagonal_mul,Matrix.mul_diagonal] at heq
    have e : (D.energy i - D.energy j) * C i j = 0 := by
      rw [sub_mul,heq,mul_comm (C i j),sub_self]
    exact (mul_eq_zero.mp e).resolve_left (sub_ne_zero.mpr he)

/-- The reconstruction works without assuming symmetry of the unknown B. -/
theorem recover_iff [Nonempty V] (D : Modes A) (hs : D.Split) :
    B ∈ space D.Q ↔ Compatible A B := by
  constructor
  · intro hb
    have ha : A ∈ space D.Q := ⟨D.energy,D.decomp.symm⟩
    exact ⟨(full_space D.cols).commute _ ha _ hb,
      fun u => (local_iff D).mpr hs u B hb⟩
  · intro hc
    let C := D.Qᵀ * B * D.Q
    have he : diagonal C.diag = C := by
      ext i j
      by_cases hij : i = j
      · rw [hij,diagonal_apply_eq]; rfl
      · rw [diagonal_apply_ne _ hij]
        exact (separate hs hc hij).symm
    refine ⟨C.diag,?_⟩
    change D.Q * diagonal C.diag * D.Qᵀ = B
    rw [he]
    unfold C
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,D.rows,one_mul,
      Matrix.mul_assoc,D.rows,mul_one]

theorem Table.Valid.recover {T : Table V} (h : T.Valid) {G : SimpleGraph V}
    [DecidableRel G.Adj] (hg : G ∈ h.outputs) (M : Matrix V V ℝ) :
    M ∈ T.S ↔ Compatible (G.adjMatrix ℝ) M := by
  let _ : Nonempty V := ⟨T.a⟩
  obtain ⟨hm,hl⟩ := (h.mem_outputs G).mp hg
  obtain ⟨Q,hq,he⟩ := h.full.frame
  rw [he] at hm hl ⊢
  obtain ⟨z,hz⟩ := hm
  let D : Modes (G.adjMatrix ℝ) := ⟨z,Q,hq,mul_eq_one_comm.mp hq,hz.symm⟩
  exact recover_iff D ((local_iff D).mp hl)

end SpectralMixing.Layers
end
