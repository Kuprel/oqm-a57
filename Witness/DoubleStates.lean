import Witness.DoubleGraph

/-!
# Connectivity and the two average states

A simple mode with no zero coordinates forces connectivity. For equality
of two average states we check all products in each equal-energy space.
In particular the argument does not drop any terms at repeated roots.
-/
set_option autoImplicit false
noncomputable section
namespace A57.Witness
open SpectralMixing Matrix Finset
namespace Double
variable {r c : ℕ}

def firstMode (r c : ℕ) : Vertex r c := (Word.zero _,0)

namespace Design
variable (B : Design r c) [DecidableRel B.graph.Adj]

theorem nonvanishing (x : Vertex r c) : B.data.Q x (firstMode r c) ≠ 0 := by
  change Transform.scale _ * (Word.char (Word.zero _) x.1:ℝ) *
    (B.modesAt (unpack r c (Word.zero _))).Q x.2 0 ≠ 0
  rw [unpack_zero,B.firstQ,Word.at_zero,Int.cast_one,mul_one]
  apply mul_ne_zero (Transform.scale_ne _)
  generalize x.2 = i
  fin_cases i <;> exact Transform.scale_ne 1

theorem only_first (w : Vertex r c) (h : B.data.energy w = B.data.energy (firstMode r c)) :
    w = firstMode r c := by
  have hh := B.same_frequency h
  refine Prod.ext hh (B.first_separated ?_)
  rw [B.energy,B.energy,hh] at h
  exact h

theorem projection (x y : Vertex r c) :
    B.data.proj (B.data.energy (firstMode r c)) x y ≠ 0 := by
  classical
  have he : (univ.filter (fun w => B.data.energy w = B.data.energy (firstMode r c))) =
      {firstMode r c} := by
    ext i
    simp only [mem_filter,mem_univ,true_and,mem_singleton]
    exact ⟨B.only_first i,fun h => h ▸ rfl⟩
  rw [Modes.proj,he,sum_singleton]
  exact mul_ne_zero (B.nonvanishing x) (B.nonvanishing y)

theorem connected : B.graph.Connected := by
  classical
  have : Nonempty (Vertex r c) := ⟨firstMode r c⟩
  constructor
  intro x y
  by_contra hn
  have hz (k : ℕ) : (B.graph.adjMatrix ℝ ^ k) x y = 0 := by
    have : IsEmpty {p : B.graph.Walk x y | p.length = k} := ⟨fun p => hn ⟨p.val⟩⟩
    simp [count_walks]
  apply B.projection x y
  rw [B.data.proj_as_poly (univ.image B.data.energy) (fun i => mem_image_of_mem _ (mem_univ i))]
  simp [hz]

theorem average : timeAverage B.graph = B.data.mixing :=
  timeAverage_modes B.graph B.data

theorem same_side {x y : Vertex r c} (h : x.2 = y.2) :
    B.data.feature.row x = B.data.feature.row y := by
  funext ij
  rcases ij with ⟨⟨u,i⟩,⟨v,j⟩⟩
  by_cases he : B.data.energy (u,i) = B.data.energy (v,j)
  · have hv : u = v := B.same_frequency he
    subst v
    have hprod (z : Vertex r c) :
        B.data.Q z (u,i) * B.data.Q z (u,j) =
          Transform.scale (bits r c) ^ 2 *
            ((B.modesAt (unpack r c u)).Q z.2 i * (B.modesAt (unpack r c u)).Q z.2 j) := by
      have hs : (Word.char u z.1:ℝ)^2 = 1 := by
        rw [sq]
        exact_mod_cast Word.square u z.1
      change (Transform.scale (bits r c) * (Word.char u z.1:ℝ) *
          (B.modesAt (unpack r c u)).Q z.2 i) *
        (Transform.scale (bits r c) * (Word.char u z.1:ℝ) *
          (B.modesAt (unpack r c u)).Q z.2 j) = _
      linear_combination (Transform.scale (bits r c) ^ 2 * (B.modesAt (unpack r c u)).Q z.2 i *
        (B.modesAt (unpack r c u)).Q z.2 j) * hs
    simp only [Matrix.row,Modes.feature,of_apply,if_pos he,hprod,h]
  · simp [Matrix.row,Modes.feature,he]

theorem distinct_sides :
    B.data.feature.row (Word.zero _,0) ≠ B.data.feature.row (Word.zero _,1) := by
  let u : Site r c := (((Word.zero r,Word.zero r),axis 0),Word.zero c)
  have hu : scalar u := ⟨rfl,axis_ne _⟩
  let v := (unpack r c).symm u
  let w : Vertex r c := (v,0)
  intro h
  have he : B.data.Q (Word.zero _,0) w ^ 2 = B.data.Q (Word.zero _,1) w ^ 2 := by
    simpa [Matrix.row,Modes.feature,sq] using congrFun h (w,w)
  change B.system.Q (Word.zero _,0) w ^ 2 = B.system.Q (Word.zero _,1) w ^ 2 at he
  rw [B.system.entry_square,B.system.entry_square] at he
  have hv : unpack r c v = u := (unpack r c).apply_symm_apply u
  change Transform.scale (bits r c) ^ 2 * (B.modesAt (unpack r c v)).Q 0 0 ^ 2 =
    Transform.scale (bits r c) ^ 2 * (B.modesAt (unpack r c v)).Q 1 0 ^ 2 at he
  rw [hv,B.axesQ u hu] at he
  simp [Transform.scale_ne] at he

theorem rank : (timeAverage B.graph).rank = 2 := by
  have : Nonempty (Vertex r c) := ⟨firstMode r c⟩
  rw [B.average,B.data.mixing_line]
  refine ⟨(Word.zero _,0),(Word.zero _,1),B.distinct_sides,?_⟩
  rintro ⟨u,i⟩
  fin_cases i
  · refine ⟨0,?_⟩
    intro k
    simpa [Matrix.row] using
      congrFun (B.same_side (x := (u,0)) (y := (Word.zero _,0)) rfl) k
  · refine ⟨1,?_⟩
    intro k
    simpa [Matrix.row] using
      congrFun (B.same_side (x := (u,1)) (y := (Word.zero _,1)) rfl) k

theorem state_count : (univ.image (timeAverage B.graph).row).card = 2 := by
  classical
  let f := fun i : Side => (timeAverage B.graph).row (Word.zero _,i)
  have hf : Function.Injective f := by
    have h : f 0 ≠ f 1 := by
      unfold f
      rw [B.average,ne_eq,FourTypes.rows_iff]
      exact B.distinct_sides
    intro i j
    fin_cases i <;> fin_cases j <;> simp [h,h.symm]
  have hi : univ.image (timeAverage B.graph).row = univ.image f := by
    ext w
    simp only [mem_image,mem_univ,true_and]
    constructor
    · rintro ⟨x,rfl⟩
      refine ⟨x.2,?_⟩
      unfold f
      rw [B.average,FourTypes.rows_iff]
      exact B.same_side rfl
    · rintro ⟨i,rfl⟩
      exact ⟨(Word.zero _,i),rfl⟩
  rw [hi,card_image_of_injective _ hf,card_univ,Fintype.card_fin]

end Design
end Double
end A57.Witness
end
