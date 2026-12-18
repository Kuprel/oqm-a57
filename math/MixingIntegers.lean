import math.MixingLocal

/-!
# Every productive family has a bounded integer basis

Integer walk matrices span the distinct spectral projectors. A repeated
eigenvalue needs additional directions. Each of its split columns has just
one nonzero absolute value, so its projector is a scalar multiple of a
matrix with entries in {0, 1, -1}. This finishes the integer spanning set.
-/

set_option autoImplicit false
noncomputable section
namespace SpectralMixing.Layers
open Matrix Module Submodule Finset

variable (V : Type*) [Fintype V] [DecidableEq V]

/-- Nonnegative integers up to n^(n-1), along with -1. -/
def alphabet : Finset ℝ :=
  insert (-1) ((range (Fintype.card V ^ (Fintype.card V - 1) + 1)).image (fun d : ℕ => (d : ℝ)))

/-- Finite set of all possible layers, before imposing any conditions. -/
def palette : Finset (Matrix V V ℝ) := by
  classical
  exact (univ : Finset (V → V → ↥(alphabet V))).image fun f => .of fun i j => (f i j : ℝ)

variable {V} {A : Matrix V V ℝ}

theorem in_palette (h : ∀ i j, A i j ∈ alphabet V) : A ∈ palette V :=
  mem_image.mpr ⟨fun i j => ⟨A i j,h i j⟩,mem_univ _,rfl⟩

omit [DecidableEq V] in
theorem ternary [Nonempty V] {x : ℝ} (h : x = 0 ∨ x = 1 ∨ x = -1) : x ∈ alphabet V := by
  have hn := Fintype.card_pos (α := V)
  have hp : 0 < Fintype.card V ^ (Fintype.card V - 1) := pow_pos hn _
  rw [alphabet,mem_insert]
  rcases h with rfl|rfl|rfl
  · exact Or.inr (mem_image.mpr ⟨0,mem_range.mpr (by omega),Nat.cast_zero⟩)
  · exact Or.inr (mem_image.mpr ⟨1,mem_range.mpr (by omega),Nat.cast_one⟩)
  · exact Or.inl rfl

theorem power_palette [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ}
    (hk : k < Fintype.card V) : (G.adjMatrix ℝ)^k ∈ palette V := by
  apply in_palette
  intro u v
  obtain ⟨d,hd,he⟩ := Alphabet.power_bound G k u v
  have le := hd.trans (pow_le_pow_right₀ (show 1 ≤ Fintype.card V from Fintype.card_pos)
    (show k ≤ Fintype.card V - 1 by omega))
  exact mem_insert.mpr (Or.inr (mem_image.mpr ⟨d,mem_range.mpr (Nat.lt_succ_of_le le),he.symm⟩))

variable {D : Modes A}

private theorem constant_nonzero [Nonempty V] (hs : D.Split) (hr : D.mixing.rank = 2)
    {i j : V} (hne : i ≠ j) (he : D.energy i = D.energy j) :
    ∃ d : ℝ, d ≠ 0 ∧ ∀ v, D.Q v i = 0 ∨ D.Q v i = d ∨ D.Q v i = -d := by
  have hrep : ¬ Function.Injective D.energy := fun h => hne (h he)
  obtain ⟨a,b,hn,h⟩ := (D.repeated_iff hrep).mp hr
  have nz (l : V) : D.Q a l ≠ 0 ∨ D.Q b l ≠ 0 := by
    by_contra! hz
    have e (v : V) : D.Q v l * D.Q v l = 0 := by
      rcases h v with hv|hv
      · rw [(D.feature_eq_iff _ _).mp hv l l rfl,hz.1,zero_mul]
      · rw [(D.feature_eq_iff _ _).mp hv l l rfl,hz.2,zero_mul]
    have hh := D.norm_sq l
    simp [e] at hh
  have e (v : V) : (D.Q v i)^2 = (D.Q a i)^2 ∨ (D.Q v i)^2 = (D.Q b i)^2 :=
    (h v).imp (fun hv => (hs.row_eq _ _).mp hv i) (fun hv => (hs.row_eq _ _).mp hv i)
  rcases nz j with ha|hb
  · have ha' := (mul_eq_zero.mp (hs i j hne he a)).resolve_right ha
    refine ⟨D.Q b i,(nz i).resolve_left (not_not.mpr ha'),fun v => ?_⟩
    rcases e v with hv|hv
    · exact Or.inl (by simpa [ha'] using hv)
    · exact Or.inr (sq_eq_sq_iff_eq_or_eq_neg.mp hv)
  · have hb' := (mul_eq_zero.mp (hs i j hne he b)).resolve_right hb
    refine ⟨D.Q a i,(nz i).resolve_right (not_not.mpr hb'),fun v => ?_⟩
    rcases e v with hv|hv
    · exact Or.inr (sq_eq_sq_iff_eq_or_eq_neg.mp hv)
    · exact Or.inl (by simpa [hb'] using hv)

/-- In a repeated eigenspace a single split projector needs only signs. -/
theorem sign_layer [Nonempty V] (hs : D.Split) (hr : D.mixing.rank = 2)
    {i j : V} (hne : i ≠ j) (he : D.energy i = D.energy j) :
    ∃ c : ℝ, c ≠ 0 ∧ c • form D.Q (Pi.single i 1) ∈ palette V := by
  obtain ⟨d,hd,h⟩ := constant_nonzero hs hr hne he
  refine ⟨(d*d)⁻¹, inv_ne_zero (mul_ne_zero hd hd), in_palette ?_⟩
  intro u v
  rw [Matrix.smul_apply,smul_eq_mul,atom]
  apply ternary
  have e : d⁻¹ * d⁻¹ * (d * d) = 1 := by field_simp
  rcases h u with hu|hu|hu <;> rcases h v with hv|hv|hv <;> simp [hu,hv,e]

/-- The span of the bounded integer layers lying in a given space. -/
def integralPart (S : Space V) : Space V :=
  span ℝ {M | M ∈ palette V ∧ M ∈ S}

theorem integralPart_le (S : Space V) : integralPart S ≤ S :=
  span_le.mpr fun _ h => h.2

private theorem single_layer [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (D : Modes (G.adjMatrix ℝ)) (hs : D.Split) (hr : D.mixing.rank = 2) (i : V) :
    form D.Q (Pi.single i 1) ∈ integralPart (space D.Q) := by
  classical
  by_cases h : ∃ j, i ≠ j ∧ D.energy i = D.energy j
  · obtain ⟨j,hne,he⟩ := h
    obtain ⟨c,hc,hm⟩ := sign_layer hs hr hne he
    exact ((integralPart _).smul_mem_iff hc).mp
      (subset_span (show _ ∈ {M | M ∈ palette V ∧ M ∈ space D.Q} from
        ⟨hm,(space D.Q).smul_mem c ⟨_,rfl⟩⟩))
  · obtain ⟨c,hc⟩ := D.realize (fun r => if r = D.energy i then 1 else 0)
    have e : form D.Q (Pi.single i 1) = combine (G.adjMatrix ℝ) c := by
      rw [combine_eq D]
      congr 1
      funext j
      by_cases hij : j = i
      · simp [hij,hc]
      · have diff : D.energy j ≠ D.energy i := fun he => h ⟨j,Ne.symm hij,he.symm⟩
        simp [hc,diff,hij]
    rw [e,combine]
    refine (integralPart _).sum_mem fun k hk => (integralPart _).smul_mem _ ?_
    exact subset_span (show _ ∈ {M | M ∈ palette V ∧ M ∈ space D.Q} from
      ⟨power_palette G (mem_range.mp hk), D.energy ^ k,(D.pow_decomp k).symm⟩)

/-- The bounded integer layers span every family that has even one output. -/
theorem integer_span [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (D : Modes (G.adjMatrix ℝ)) (hs : D.Split) (hr : D.mixing.rank = 2) :
    integralPart (space D.Q) = space D.Q := by
  apply le_antisymm (integralPart_le _)
  rintro _ ⟨z,rfl⟩
  have e : z = ∑ i, z i • Pi.single i (1 : ℝ) := by
    funext j
    simp [Finset.sum_apply, Pi.single_apply]
  rw [e,map_sum]
  refine (integralPart _).sum_mem fun i _ => ?_
  rw [map_smul]
  exact (integralPart _).smul_mem _ (single_layer G D hs hr i)

end SpectralMixing.Layers
end
