import Witness.Profiles
import math.MixingDegrees
import A57.Walk

/-!
# Consequences for the continuous-time walk

The same four affine coordinates work for all the modes. An interior
coordinate sees every eigenvalue, which forces connectedness.
-/
set_option autoImplicit false
noncomputable section
namespace A57.Witness
open Matrix Finset SpectralMixing
attribute [local simp] at_two at_three
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- The properties of a diagonalization needed for the four-state conclusion.
The indexing of the vertices within the four parts can be arbitrary. -/
structure FourTypes (G : SimpleGraph V) [DecidableRel G.Adj] where
  data : Modes (G.adjMatrix ℝ)
  label : V → Part
  mark : Part → V
  section_mark : ∀ i, label (mark i) = i
  simple : Function.Injective data.energy
  degree : ∀ i, (minpoly ℚ (data.energy i)).natDegree = 4
  profile : ∀ x w, data.Q x w ^ 2 =
    (1-level (label x)) * data.Q (mark 0) w ^ 2 + level (label x) * data.Q (mark 1) w ^ 2
  changes : ∃ w, data.Q (mark 0) w ^ 2 ≠ data.Q (mark 1) w ^ 2

namespace FourTypes
variable (h : FourTypes G)


theorem average_eq : timeAverage G = h.data.mixing :=
  timeAverage_modes G h.data

theorem line (x : V) (ij : V × V) :
    h.data.feature x ij = (1-level (h.label x))*h.data.feature (h.mark 0) ij +
      level (h.label x)*h.data.feature (h.mark 1) ij := by
  rcases ij with ⟨i,j⟩
  by_cases he : h.data.energy i = h.data.energy j
  · obtain rfl := h.simple he
    simpa [Modes.feature,sq] using h.profile x i
  · simp [Modes.feature,he]

theorem distinguish (x y : V) :
    h.data.feature.row x = h.data.feature.row y ↔ (h.label x) = (h.label y) := by
  constructor
  · intro eq
    obtain ⟨i,hi⟩ := h.changes
    have hs : h.data.Q x i ^ 2 = h.data.Q y i ^ 2 := by
      simpa [Matrix.row,Modes.feature,sq] using congrFun eq (i,i)
    rw [h.profile x i,h.profile y i] at hs
    apply levels
    have hz : (level (h.label x)-level (h.label y)) *
        (h.data.Q (h.mark 0) i ^ 2 - h.data.Q (h.mark 1) i ^ 2) = 0 := by linarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right (sub_ne_zero.mpr hi))
  · intro he
    funext ij
    change h.data.feature x ij = h.data.feature y ij
    rw [h.line x,h.line y,he]

include h in
theorem rank : (timeAverage G).rank = 2 := by
  have : Nonempty V := ⟨h.mark 0⟩
  rw [h.average_eq,h.data.mixing_line]
  refine ⟨h.mark 0,h.mark 1,?_,fun x => ⟨level (h.label x),h.line x⟩⟩
  rw [ne_eq,h.distinguish,h.section_mark,h.section_mark]
  decide

theorem rows_iff {A : Matrix V V ℝ}
    (D : Modes A) (x y : V) : D.mixing.row x = D.mixing.row y ↔
      D.feature.row x = D.feature.row y := by
  constructor
  · intro eq
    by_contra hn
    have hp := D.separation hn
    have hx : D.mixing x x = D.mixing y x := congrFun eq x
    have hy : D.mixing x y = D.mixing y y := congrFun eq y
    linarith
  · intro eq
    rw [D.gram]
    funext v
    simp only [Matrix.row,Matrix.mul_apply]
    exact sum_congr rfl fun k _ => congrArg (· * D.featureᵀ k v) (congrFun eq k)

theorem states (x y : V) :
    (timeAverage G).row x = (timeAverage G).row y ↔ (h.label x) = (h.label y) := by
  rw [h.average_eq,rows_iff,h.distinguish x y]

include h in
theorem state_count : (univ.image (timeAverage G).row).card = 4 := by
  classical
  let f := fun i : Part => (timeAverage G).row (h.mark i)
  have hi : Function.Injective f := fun i j e => by
    simpa only [h.section_mark] using (h.states (h.mark i) (h.mark j)).mp e
  have he : univ.image (timeAverage G).row = univ.image f := by
    ext w
    simp only [mem_image,mem_univ,true_and]
    constructor
    · rintro ⟨x,rfl⟩
      exact ⟨h.label x,(h.states _ _).mpr (h.section_mark _)⟩
    · rintro ⟨i,rfl⟩
      exact ⟨h.mark i,rfl⟩
  rw [he,card_image_of_injective _ hi]
  simp [Part]

theorem interior (i : V) : h.data.Q (h.mark 2) i ≠ 0 := by
  intro hz
  have eq := h.profile (h.mark 2) i
  rw [hz] at eq
  norm_num [h.section_mark,level] at eq
  have h₀ : h.data.Q (h.mark 0) i ^ 2 = 0 := by
    linarith [sq_nonneg (h.data.Q (h.mark 0) i),sq_nonneg (h.data.Q (h.mark 1) i)]
  have h₁ : h.data.Q (h.mark 1) i ^ 2 = 0 := by
    linarith
  have all (x : V) : h.data.Q x i * h.data.Q x i = 0 := by
    rw [← sq,h.profile,h₀,h₁]
    ring
  have hc := h.data.norm_sq i
  simp [all] at hc

include h in
theorem reaches (v : V) : G.Reachable (h.mark 2) v := by
  by_contra hn
  have hz (k : ℕ) : (G.adjMatrix ℝ ^ k) (h.mark 2) v = 0 := by
    have : IsEmpty {p : G.Walk (h.mark 2) v | p.length = k} := ⟨fun p => hn ⟨p.val⟩⟩
    simp [count_walks]
  have hv := h.data.moments_zero h.simple (fun i => h.data.Q (h.mark 2) i * h.data.Q v i)
    (by
      intro k
      rw [← hz k.val,h.data.power_entry]
      exact sum_congr rfl fun i _ => by ring)
  have zero (i : V) : h.data.Q v i = 0 := (mul_eq_zero.mp (hv i)).resolve_left (h.interior i)
  have hc := congrArg (fun A => A v v) h.data.rows
  simp [Matrix.mul_apply,zero] at hc

include h in
theorem connected : G.Connected := by
  have : Nonempty V := ⟨h.mark 0⟩
  exact ⟨fun u v => (h.reaches u).symm.trans (h.reaches v)⟩

include h in
theorem simple_roots : (G.adjMatrix ℝ).charpoly.roots.Nodup := by
  rw [h.data.roots_modes,Multiset.nodup_map_iff_inj_on Finset.univ.nodup]
  exact fun _ _ _ _ e => h.simple e

include h in
theorem quartic (r : ℝ) (hr : r ∈ (G.adjMatrix ℝ).charpoly.roots) :
    (minpoly ℚ r).natDegree = 4 := by
  rw [h.data.roots_modes,Multiset.mem_map] at hr
  obtain ⟨i,_,rfl⟩ := hr
  exact h.degree i

end FourTypes
end A57.Witness
end
