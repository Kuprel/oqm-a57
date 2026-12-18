import math.MixingCodes
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# The four-vertex table

Check the integer layers, all bit assignments and the resulting cycle
without taking a square root or computing a single eigenvalue. The two
marked positions are (0,0), (2,2), the two free positions (0,1), (0,2).
-/

set_option autoImplicit false
noncomputable section
namespace SpectralMixing.Layers.Four
open Matrix Finset Module Submodule
open scoped Classical

abbrev I := Fin 4
abbrev Mat := Matrix I I ℝ

def block (a b x y : ℝ) : Mat :=
  !![a,x,y,y; x,a,y,y; y,y,b,x+a-b; y,y,x+a-b,b]

def layer : (I → ℝ) →ₗ[ℝ] Mat where
  toFun z := block (z 0) (z 1) (z 2) (z 3)
  map_add' x y := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [block] <;> ring
  map_smul' t x := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [block] <;> ring

theorem at_coords (z : I → ℝ) :
    ![layer z 0 0,layer z 2 2,layer z 0 1,layer z 0 2] = z := by
  funext i
  fin_cases i <;> rfl

theorem independent : Function.Injective layer := by
  intro z w h
  rw [← at_coords z,h,at_coords]

abbrev S := LinearMap.range layer

theorem full : Full S := by
  refine ⟨?_,?_,?_⟩
  · rw [S,LinearMap.finrank_range_of_inj independent,finrank_pi]
  · rintro _ ⟨z,rfl⟩
    change (block _ _ _ _)ᵀ = block _ _ _ _
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  · rintro _ ⟨z,rfl⟩ _ ⟨w,rfl⟩
    show layer z * layer w = layer w * layer z
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [layer,block,Matrix.mul_apply,Fin.sum_univ_four] <;> ring

theorem integral : integralPart S = S := by
  refine le_antisymm (integralPart_le S) ?_
  rintro _ ⟨z,rfl⟩
  rw [← (Pi.basisFun ℝ I).sum_repr z,map_sum]
  apply (integralPart S).sum_mem
  intro k _
  rw [map_smul]
  apply (integralPart S).smul_mem
  refine subset_span (show _ ∈ {M | M ∈ palette I ∧ M ∈ S} from ⟨in_palette ?_,⟨_,rfl⟩⟩)
  intro i j
  apply ternary
  fin_cases k <;> fin_cases i <;> fin_cases j <;>
    norm_num [layer,block,Pi.basisFun_apply,Pi.single_apply,I,Fin.ext_iff]

theorem loops : Loops S 0 2 := by
  refine ⟨⟨layer ![1,0,0,0],⟨_,rfl⟩,one_ne_zero⟩,fun i => ?_⟩
  refine ⟨![0,0,1,1] i,?_⟩
  rintro _ ⟨z,rfl⟩
  fin_cases i <;> simp [layer,block]

def T : Table I where
  layers := ⟨S,mem_spaces integral⟩
  a := 0
  b := 2
  pairs := {(0,0),(2,2),(0,1),(0,2)}

theorem valid : T.Valid := by
  refine ⟨full,loops,?_,?_,?_,?_⟩
  · change ({(0,0),(2,2)} : Finset (I × I)) ⊆ {(0,0),(2,2),(0,1),(0,2)}
    decide
  · change ∀ e ∈ ({(0,0),(2,2),(0,1),(0,2)} : Finset (I × I)) \ {(0,0),(2,2)},
      (e.1 = 0 ∨ e.1 = 2) ∧ e.1 ≠ e.2
    decide
  · change ({(0,0),(2,2),(0,1),(0,2)} : Finset (I × I)).card = 4
    decide
  · rintro ⟨_,z,rfl⟩ ⟨_,w,rfl⟩ he
    have hz : z = w := by
      rw [← at_coords z,← at_coords w]
      have hh (i j : I) (h : (i,j) ∈ T.pairs) : layer z i j = layer w i j :=
        congrFun he ⟨(i,j),h⟩
      rw [hh 0 0 (by decide),hh 2 2 (by decide),hh 0 1 (by decide),hh 0 2 (by decide)]
    subst w
    rfl

theorem covers : T.Covers := by
  intro i j
  refine ⟨layer (fun _ => 1),⟨_,rfl⟩,?_⟩
  fin_cases i <;> fin_cases j <;> norm_num [layer,block]

def X : T.Free := ⟨(0,1),by decide⟩
def Y : T.Free := ⟨(0,2),by decide⟩

theorem completed (w : T.Bits) :
    valid.complete w = block 0 0 (T.bits w X) (T.bits w Y) := by
  obtain ⟨z,hz⟩ := valid.in_space w
  have h0 : z 0 = 0 := (congrArg (fun M => M 0 0) hz).trans (valid.diag_zero w 0)
  have h1 : z 1 = 0 := (congrArg (fun M => M 2 2) hz).trans (valid.diag_zero w 2)
  have h2 : z 2 = T.bits w X := by
    change layer z 0 1 = _
    rw [hz,valid.at_pair w ⟨(0,1),by decide⟩]
    exact dif_pos X.property
  have h3 : z 3 = T.bits w Y := by
    change layer z 0 2 = _
    rw [hz,valid.at_pair w ⟨(0,2),by decide⟩]
    exact dif_pos Y.property
  rw [← hz]
  change block (z 0) (z 1) (z 2) (z 3) = _
  rw [h0,h1,h2,h3]

private theorem no_crossing (x : ℝ) : ¬ Local S (block 0 0 x 0) := by
  let A := block 0 0 x 0
  have h (k : ℕ) : (A^k) 2 0 = 0 ∧ (A^k) 3 0 = 0 := by
    induction k with
    | zero => norm_num [Matrix.one_apply,I,Fin.ext_iff]
    | succ k hk =>
      rw [pow_succ']
      simp only [Matrix.mul_apply,Fin.sum_univ_four,hk.1,hk.2]
      simp [A,block]
  intro hl
  obtain ⟨c,hc⟩ := hl 0 (layer (fun _ => 1)) ⟨_,rfl⟩
  have hu : combine A c 2 0 = 1 := hc 2
  simp [combine,Matrix.sum_apply,h] at hu

private theorem complete_graph : ¬ Local S (block 0 0 1 1) := by
  let A := block 0 0 1 1
  have h (k : ℕ) : (A^k) 1 0 = (A^k) 2 0 := by
    induction k with
    | zero => norm_num [Matrix.one_apply,I,Fin.ext_iff]
    | succ k hk =>
      rw [pow_succ']
      simp only [Matrix.mul_apply,Fin.sum_univ_four,hk]
      simp [A,block]
  intro hl
  obtain ⟨c,hc⟩ := hl 0 (layer ![0,0,1,0]) ⟨_,rfl⟩
  have h₁ : combine A c 1 0 = 1 := hc 1
  have h₂ : combine A c 2 0 = 0 := hc 2
  apply one_ne_zero (α := ℝ)
  rw [← h₁,← h₂]
  simp [combine,Matrix.sum_apply,h]

private theorem cycle_local : Local S (block 0 0 0 1) := by
  rintro i _ ⟨z,rfl⟩
  let a := z 0
  let b := z 1
  let x := z 2
  let y := z 3
  let d := ![a,a,b,b] i
  let t := ![x,x,x+a-b,x+a-b] i
  refine ⟨fun k => if k = 0 then d-t else if k = 1 then y else if k = 2 then t/2 else 0,?_⟩
  intro j
  rw [combine,Fintype.card_fin,sum_range_succ _ 3,sum_range_succ _ 2,
    sum_range_succ _ 1,sum_range_succ _ 0,sum_range_zero]
  norm_num [pow_two]
  fin_cases i <;> fin_cases j <;>
    simp [d,t,a,b,x,y,layer,block,I,Fin.ext_iff,Matrix.mul_apply,
      Fin.sum_univ_four] <;> ring

theorem word_iff (w : T.Bits) :
    valid.rules.Accept w ↔ w X = false ∧ w Y = true := by
  rw [← valid.rules_spec.1,Table.Valid.Keep,completed]
  change _ ∧ Local S _ ↔ _
  rw [show T.bits w X = (if w X then 1 else 0) from rfl,
    show T.bits w Y = (if w Y then 1 else 0) from rfl]
  cases w X <;> cases w Y <;> simp [no_crossing,complete_graph,cycle_local]
  intro i j
  fin_cases i <;> fin_cases j <;> norm_num [block]

def word : T.Bits := fun k => decide (k.val = ((0,2) : I × I))

def exampleCode : Code I := ⟨T,valid,covers,word,(word_iff word).mpr (by decide)⟩

theorem example_matrix : exampleCode.matrix = block 0 0 0 1 := by
  exact completed word

theorem example_cycle : Nonempty (exampleCode.graph ≃g SimpleGraph.cycleGraph 4) := by
  refine ⟨⟨Equiv.swap 1 2,?_⟩⟩
  intro i j
  rw [exampleCode.adj_iff,example_matrix]
  change (SimpleGraph.cycleGraph 4).Adj (Equiv.swap (1 : I) 2 i)
      (Equiv.swap (1 : I) 2 j) ↔ _
  fin_cases i <;> fin_cases j <;> norm_num [block] <;> decide

theorem unique_word (w : T.Bits) : valid.rules.Accept w ↔ w = word := by
  constructor
  · intro h
    obtain ⟨hx,hy⟩ := (word_iff w).mp h
    have hf : ∀ k : T.Free, k = X ∨ k = Y := by
      rintro ⟨k,hk⟩
      have hs : k ∈ ({(0,1),(0,2)} : Finset (I × I)) := by
        have he : T.pairs \ T.fixed = {(0,1),(0,2)} := by decide
        rwa [he] at hk
      rcases mem_insert.mp hs with h|h
      · exact Or.inl (Subtype.ext h)
      · exact Or.inr (Subtype.ext (mem_singleton.mp h))
    funext k
    rcases hf k with rfl|rfl
    · exact hx
    · exact hy
  · rintro rfl
    exact exampleCode.accepted

theorem example_result :
    exampleCode.graph.Connected ∧ (timeAverage exampleCode.graph).rank = 2 ∧
      Nonempty (exampleCode.graph ≃g SimpleGraph.cycleGraph 4) :=
  ⟨exampleCode.correct_time.1,exampleCode.correct_time.2,example_cycle⟩

end SpectralMixing.Layers.Four
end
