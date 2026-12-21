import A57.Spin.Lift

/-!
# The state classes of the continuous-time average
-/
set_option autoImplicit false
noncomputable section
namespace A57.Spin
open Finset Matrix
open scoped Classical

open SpectralMixing A57.Witness
variable {l : ℕ} {X : Type} [Fintype X] [DecidableEq X]

namespace Layout
variable (L : Layout X l)

variable [DecidableRel L.graph.Adj]

theorem simple : Function.Injective L.data.energy := L.injective

theorem average : timeAverage L.graph = L.data.mixing := by
  rw [timeAverage_eq,averageMixing]
  exact Modes.mixing_independent _ _

theorem squares (x w : Spot X l) :
    (2:ℝ)^(l+1) * L.data.Q x w ^ 2 =
      L.basis.weight * (1 + (L.panel w.1).slope w.2 * level x.2) := by
  simp only [data,Q,of_apply,mul_pow,L.basis.constant]
  rw [mul_left_comm,Panel.entry]

theorem features (x y : Spot X l) :
    L.data.feature.row x = L.data.feature.row y ↔ x.2 = y.2 := by
  constructor
  · intro he
    obtain ⟨u,h,d,hu,_⟩ := L.active
    let t : Side l := (fun _ => false,false)
    let w := (u,t)
    have eq : L.data.Q x w ^ 2 = L.data.Q y w ^ 2 := by
      simpa [Matrix.row,Modes.feature,sq] using congrFun he (w,w)
    have hg := L.squares x w
    rw [eq,L.squares] at hg
    have h1 := add_left_cancel (mul_left_cancel₀ L.basis.nonzero hg)
    have hh : (L.panel w.1).slope w.2 = 1 := by simp [w,t,hu,Panel.slope,pm]
    rw [hh,one_mul,one_mul] at h1
    exact level_injective h1.symm
  · intro he
    funext w
    obtain ⟨i,j⟩ := w
    by_cases h : L.data.energy i = L.data.energy j
    · obtain rfl := L.simple h
      have eq : L.data.Q x i ^ 2 = L.data.Q y i ^ 2 := by
        apply mul_left_cancel₀ (show (2:ℝ)^(l+1) ≠ 0 by positivity)
        rw [L.squares,L.squares,he]
      simpa [Matrix.row,Modes.feature,sq] using eq
    · simp [Matrix.row,Modes.feature,h]

theorem same (x y : Spot X l) :
    (timeAverage L.graph).row x = (timeAverage L.graph).row y ↔ x.2 = y.2 := by
  rw [L.average,FourTypes.rows_iff,L.features]

theorem count : (univ.image (timeAverage L.graph).row).card = 2^(l+1) := by
  obtain ⟨u,_,_⟩ := L.trivial
  let f := fun v : Side l => (timeAverage L.graph).row (u,v)
  have hi : Function.Injective f := fun _ _ he => (L.same _ _).mp he
  have hh : univ.image (timeAverage L.graph).row = univ.image f := by
    ext r
    simp only [mem_image,mem_univ,true_and]
    constructor
    · rintro ⟨x,rfl⟩
      exact ⟨x.2,(L.same _ _).mpr rfl⟩
    · rintro ⟨v,rfl⟩
      exact ⟨(u,v),rfl⟩
  rw [hh,card_image_of_injective _ hi,card_univ,card_side]

theorem line (x y z : Spot X l) (a : ℝ) (ha : level z.2 = (1-a)*level x.2 + a*level y.2)
    (w : Spot X l × Spot X l) : L.data.feature z w =
      (1-a)*L.data.feature x w + a*L.data.feature y w := by
  rcases w with ⟨i,j⟩
  by_cases he : L.data.energy i = L.data.energy j
  · obtain rfl := L.simple he
    simp only [Modes.feature,of_apply,if_true,← sq]
    apply mul_left_cancel₀ (show (2:ℝ)^(l+1) ≠ 0 by positivity)
    rw [mul_add,mul_left_comm _ (1-a),mul_left_comm ((2:ℝ)^(l+1)) a,
      L.squares,L.squares,L.squares,ha]
    ring
  · simp [Modes.feature,he]

theorem rank : (timeAverage L.graph).rank = 2 := by
  obtain ⟨u,_,_⟩ := L.trivial
  let x : Spot X l := (u,fun _ => false,false)
  let y : Spot X l := (u,fun _ => false,true)
  let _ : Nonempty (Spot X l) := ⟨x⟩
  have hxy : x.2 ≠ y.2 := by simp [x,y]
  have hne : level y.2 - level x.2 ≠ 0 :=
    sub_ne_zero.mpr fun h => hxy (level_injective h.symm)
  rw [L.average,L.data.mixing_line]
  refine ⟨x,y,mt (L.features x y).mp hxy,fun z =>
    ⟨(level z.2-level x.2)/(level y.2-level x.2),L.line x y z _ ?_⟩⟩
  field_simp
  ring

end Layout

end A57.Spin
end
