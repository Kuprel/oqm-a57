import A57.Supply

/-!
# A bounded calculation of the atoms

First take the finite ball of integral multipliers. Find both signs
of each strict shortest pair using only that ball. Only then use the
mark to select orientations. The coefficient test and all compatible
sums use the resulting finite list.
-/
set_option autoImplicit false
noncomputable section
namespace A57.Order.RootCode
open Matrix Finset
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V] (C : RootCode V)

def limit (V : Type*) [Fintype V] : ℝ := (Fintype.card V : ℝ) * (Fintype.card V - 1 : ℝ)

def ball : Set (V → ℝ) := {x | C.multiplier x ∧ x ⬝ᵥ x ≤ limit V}

theorem limit_nearest {x : V → ℝ} (h : C.data.Nearest x) : x ⬝ᵥ x ≤ limit V := by
  rw [C.data_eq] at h
  have hp := (clique_iff C.orthogonal x).mp h.built
  rw [metric_eq C.orthogonal]
  calc
    _ ≤ ∑ u : V, ∑ v : V, ((1:ℝ) - if v = u then 1 else 0) := by
      refine sum_le_sum fun u _ => sum_le_sum fun v _ => ?_
      by_cases he : v = u
      · subst v
        simp [hp.1]
      · rcases hp.2 u v with e|e <;> simp [e,he]
    _ = limit V := by simp [sum_sub_distrib,limit,mul_sub]

theorem bounded_entry {x : V → ℝ} (h : x ∈ C.ball) (u v : V) :
    C.read x u v ∈ (Icc (-(Fintype.card V:ℤ)) (Fintype.card V:ℤ)).image
      (fun i : ℤ => (i:ℝ)) := by
  obtain ⟨k,hk⟩ := (C.preserves _).mp h.1.1 u v
  refine mem_image.mpr ⟨k,mem_Icc.mpr ?_,hk.symm⟩
  have he : (C.read x u v)^2 ≤ x ⬝ᵥ x := by
    rw [C.read_eq,metric_eq C.orthogonal]
    exact (single_le_sum (s := univ) (f := fun w => (SpectralMixing.Layers.form C.frame x u w)^2)
      (fun _ _ => sq_nonneg _) (mem_univ v)).trans
       (single_le_sum (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) (mem_univ u))
  rw [hk] at he
  have hh := he.trans h.2
  unfold limit at hh
  have hpos : (0:ℝ) ≤ Fintype.card V := by positivity
  have h₁ : -(Fintype.card V:ℝ) ≤ (k:ℝ) := by
    by_contra! lt
    nlinarith [mul_pos_of_neg_of_neg (show (k:ℝ) + Fintype.card V < 0 by linarith)
      (show (k:ℝ) - Fintype.card V < 0 by linarith)]
  have h₂ : (k:ℝ) ≤ (Fintype.card V:ℝ) := by
    by_contra! lt
    nlinarith [mul_pos (show (0:ℝ) < k + Fintype.card V by linarith)
      (show (0:ℝ) < k - Fintype.card V by linarith)]
  exact ⟨by exact_mod_cast h₁, by exact_mod_cast h₂⟩

theorem finite_ball : C.ball.Finite := by
  let S := (Icc (-(Fintype.card V:ℤ)) (Fintype.card V:ℤ)).image (fun i : ℤ => (i:ℝ))
  let f : ↥C.ball → V → V → ↥S := fun x u v =>
    ⟨C.read x.val u v, C.bounded_entry x.property u v⟩
  apply Set.finite_coe_iff.mp
  apply Finite.of_injective f
  intro x y h
  apply Subtype.ext
  apply C.read_injective
  ext u v
  exact congrArg Subtype.val (congrFun (congrFun h u) v)

def short : Finset (V → ℝ) := C.finite_ball.toFinset

def pairs : Finset (V → ℝ) :=
  C.short.filter fun x => x ≠ 0 ∧ ∀ y ∈ C.short, y ≠ 0 → y ≠ x →
    x ⬝ᵥ x < (x - (y+y)) ⬝ᵥ (x - (y+y))

def pieces : Finset (V → ℝ) :=
  C.pairs.filter fun x => C.mark ⬝ᵥ x = x ⬝ᵥ x

theorem mem_short (x : V → ℝ) :
    x ∈ C.short ↔ x ∈ C.data.lattice ∧ x ⬝ᵥ x ≤ limit V := C.finite_ball.mem_toFinset

theorem mem_pairs (x : V → ℝ) :
    x ∈ C.pairs ↔ x ∈ C.short ∧ C.data.Leader x := by
  rw [pairs,mem_filter]
  refine and_congr_right fun hx => and_congr_right fun _ => ?_
  constructor
  · intro h y hy hn he
    by_contra! hh
    have hp : 0 ≤ (x-y) ⬝ᵥ (x-y) := sum_nonneg (fun i _ => mul_self_nonneg _)
    have hle : y ⬝ᵥ y ≤ x ⬝ᵥ x := by
      simp only [sub_dotProduct,add_dotProduct,dotProduct_add,dotProduct_sub,dotProduct_comm y x]
        at hh hp
      linarith
    exact (h y ((C.mem_short _).mpr ⟨hy,hle.trans ((C.mem_short _).mp hx).2⟩) hn he).not_ge hh
  · exact fun h y hy => h y ((C.mem_short _).mp hy).1

theorem mem_pieces (x : V → ℝ) : x ∈ C.pieces ↔ C.data.Atom x := by
  rw [pieces,mem_filter,C.mem_pairs]
  constructor
  · exact fun h => ⟨⟨((C.mem_short _).mp h.1.1).1,h.2⟩,h.1.2⟩
  · exact fun h => ⟨⟨(C.mem_short _).mpr ⟨h.1.1,C.limit_nearest h.1⟩,h.2⟩,h.1.2⟩

/-- Only finite monomial supports in the computed set of pieces. -/
def supports : Finset (Finset (V → ℝ)) :=
  C.pieces.powerset.filter fun s =>
    (↑s : Set (V → ℝ)).Pairwise (fun x y => x ⬝ᵥ y = 0)

def obstruction : Finset (Finset (V → ℝ)) :=
  C.supports.filter fun s => Reduction.coefficient (difference (Matrix.of C.point)) s ≠ 0

def sums : Finset (V → ℝ) := Marked.accumulate C.pieces.toList

def selected : Finset (V → ℝ) := C.sums.filter C.distinctValues

theorem mem_supports (s : Finset (V → ℝ)) : s ∈ C.supports ↔ C.data.Clique s := by
  rw [supports,mem_filter,mem_powerset]
  refine and_congr ?_ Iff.rfl
  exact ⟨fun h x hx => (C.mem_pieces x).mp (h hx),fun h x hx => (C.mem_pieces x).mpr (h x hx)⟩

theorem obstruction_iff : C.obstruction.Nonempty ↔ C.Pass := by
  simp only [obstruction,Finset.Nonempty,mem_filter,C.mem_supports]
  rfl

theorem mem_sums (x : V → ℝ) : x ∈ C.sums ↔ C.data.Built x := by
  constructor
  · intro hx
    exact (Marked.accumulate_sound (D := C.data) (l := C.pieces.toList)
      (fun y hy => (C.mem_pieces y).mp (mem_toList.mp hy)) hx).built
  · rintro ⟨s,hs,rfl⟩
    exact Marked.accumulate_complete _ hs
      (fun a ha => mem_toList.mpr ((C.mem_pieces a).mpr (hs.1 a ha)))

theorem mem_selected (x : V → ℝ) : x ∈ C.selected ↔ C.Keep x := by
  rw [selected,mem_filter,C.mem_sums]
  rfl

theorem selected_eq : C.selected = C.elements := by
  ext x
  rw [C.mem_selected,C.mem_elements]

end A57.Order.RootCode
end
