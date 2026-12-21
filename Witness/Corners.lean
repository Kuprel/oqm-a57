import Witness.Grids

/-!
# A matrix supported on labels agreeing off a chosen set
-/
set_option autoImplicit false
noncomputable section
namespace A57.Witness
open Word Finset JointLift
namespace Many
variable {r u g m n b t : ℕ}

variable {K : Type} [Fintype K] [DecidableEq K]

namespace Grid
variable (G : Grid K) {s : Finset K}

abbrev Node (s : Finset K) := ∀ i : ↥s, Fin (G.h i)

def cut (s : Finset K) (x : G.Label) : G.Node s := fun i => x i.val

def extend (c : G.Node s) : G.Label :=
  fun i => if h : i ∈ s then c ⟨i,h⟩ else G.unit i

omit [Fintype K] in
theorem extend_at (c : G.Node s) {i : K} (hi : i ∈ s) : G.extend c i = c ⟨i,hi⟩ := by
  simp [extend,hi]

omit [Fintype K] in
theorem node_size (s : Finset K) : Fintype.card (G.Node s) = G.volume s := by
  simp only [Node,Fintype.card_pi,Fintype.card_fin,volume]
  exact (prod_subtype s (fun _ => Iff.rfl) G.h).symm

def localEntry (c : G.Node s) (i : K) (x y : Fin (G.h i)) : ℝ :=
  if i ∈ s then (G.M i).C x (G.extend c i) * (G.M i).C y (G.extend c i)
  else if x = y then 1 else 0

def atom (c : G.Node s) (x y : G.Label) := ∏ i, G.localEntry c i (x i) (y i)

def support (s : Finset K) (x y : G.Label) := G.atom (G.cut s G.unit) x y

theorem symmetric (c : G.Node s) (x y : G.Label) :
    G.atom c x y = G.atom c y x := by
  apply prod_congr rfl
  intro i _
  simp only [localEntry,eq_comm (a := x i),mul_comm]

theorem diagonal (c : G.Node s) (x : G.Label) : G.atom c x x = 1 := by
  apply prod_eq_one
  intro i _
  rcases (G.M i).entry (x i) (G.extend c i) with h|h <;> simp [localEntry,h]

theorem absolute (c : G.Node s) (x y : G.Label) :
    |G.atom c x y| = G.support s x y := by
  rw [atom,abs_prod,support,atom]
  apply prod_congr rfl
  intro i _
  by_cases h : i ∈ s
  · have he : G.extend (G.cut s G.unit) i = (G.M i).unit := by rw [G.extend_at _ h]; rfl
    rcases (G.M i).entry (x i) (G.extend c i) with hx|hx <;>
      rcases (G.M i).entry (y i) (G.extend c i) with hy|hy <;>
      simp [localEntry,h,hx,hy,he,(G.M i).ones]
  · simp [localEntry,h,abs_ite]

theorem supported (s : Finset K) (x y : G.Label) :
    G.support s x y = 0 ∨ G.support s x y = 1 := by
  by_cases h : ∀ i, i ∉ s → x i = y i
  · right
    apply prod_eq_one
    intro i _
    by_cases hi : i ∈ s
    · have he : G.extend (G.cut s G.unit) i = (G.M i).unit := by rw [G.extend_at _ hi]; rfl
      simp [localEntry,hi,he,(G.M i).ones]
    · simp [localEntry,hi,h i hi]
  · push Not at h
    obtain ⟨i,hi,hx⟩ := h
    left
    apply prod_eq_zero (mem_univ i)
    simp [localEntry,hi,hx]

theorem possibilities (c : G.Node s) (x y : G.Label) :
    (G.support s x y = 0 ∧ G.atom c x y = 0) ∨
    (G.support s x y = 1 ∧ (G.atom c x y = 1 ∨ G.atom c x y = -1)) := by
  have ha := G.absolute c x y
  rcases G.supported s x y with h|h
  · exact Or.inl ⟨h,abs_eq_zero.mp (ha.trans h)⟩
  · exact Or.inr ⟨h,(abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp (ha.trans h)⟩

end Grid

end Many
end A57.Witness
end
