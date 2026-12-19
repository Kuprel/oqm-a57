import A57.Actions

/-!
# Recovery and exact classification by integral units

The reverse implication recovers the weights, pivot units and their
integral group. The forward implication uses only the data in a RootCode,
shortest vectors in parity classes and the separation of visible values.
The last statement uses the continuous-time walk itself.
-/
set_option autoImplicit false
noncomputable section
namespace A57.Order
open Matrix Finset SpectralMixing SpectralMixing.Layers Filter Topology
open scoped Classical
variable {V : Type*} [Fintype V]

def integerDual (p : V → ℝ) (x : V → V → ℝ) : AddSubgroup (V → ℝ) where
  carrier := {y | ∀ u, whole (pairing p (x u) y)}
  zero_mem' := fun _ => ⟨0, by simp [pairing]⟩
  add_mem' := by
    intro y z hy hz u
    rw [pairing,mul_add,dotProduct_add]
    exact whole_add (hy u) (hz u)
  neg_mem' := by
    intro y hy u
    rw [pairing,mul_neg,dotProduct_neg]
    exact whole_neg (hy u)

variable [DecidableEq V]

theorem integral_dual {p : V → ℝ} (hn : ∀ i, p i ≠ 0) {x : V → V → ℝ}
    {Q : Matrix V V ℝ} (hq : Qᵀ * Q = 1) (he : ∀ u i, Q u i = p i*x u i) :
    integralOn p (integerDual p x) := by
  intro y hy z hz
  have h : pairing p y z = ∑ u, pairing p (x u) y * pairing p (x u) z := by
    calc
      pairing p y z = ∑ i, (p i * (∑ u, pairing p (x u) y * x u i)) * (p i * z i) := by
        simp only [expand_of_matrix hn hq he]
        rfl
      _ = _ := by
        simp only [Finset.mul_sum,Finset.sum_mul,pairing,dotProduct,Pi.mul_apply]
        rw [sum_comm]
        exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  change ∀ u, ∃ a : ℤ, pairing p (x u) y = a at hy
  change ∀ u, ∃ b : ℤ, pairing p (x u) z = b at hz
  choose a ha using hy
  choose b hb using hz
  exact ⟨∑ u, a u*b u,by simp only [h,ha,hb,Int.cast_sum,Int.cast_mul]⟩

theorem roots_of_pattern {P : Pattern V} (hp : P.Valid)
    (hi : ∃ i, ∀ u v, 0 < P.frame u i * P.frame v i) :
    ∃ C : RootCode V, C.frame = P.frame := by
  let p := fun i => if P.frame P.a i = 0 then P.frame P.b i else P.frame P.a i
  have hn (i : V) : p i ≠ 0 := by
    unfold p
    split
    · next h => exact (hp.cover i).resolve_left (not_not.mpr h)
    · next h => exact h
  let x := fun u i => P.frame u i / p i
  have he (u i : V) : P.frame u i = p i*x u i :=
    (mul_div_cancel₀ _ (hn i)).symm
  have hall (u v : V) : pairing p (x u) (x v) = if u = v then 1 else 0 := by
    have h := congrArg (fun M : Matrix V V ℝ => M u v) hp.rows
    simpa only [Matrix.mul_apply,transpose_apply,he,Matrix.one_apply,pairing,dotProduct,Pi.mul_apply] using h
  have hm (u : V) : x u ∈ integerDual p x := by
    intro v
    rw [hall]
    split
    · exact ⟨1,by simp⟩
    · exact ⟨0,by simp⟩
  have hu (u : V) : pairing p (x u) (x u) = 1 := by simp [hall]
  have hd : Function.Injective x := by
    intro u v huv
    by_contra h
    have hh := hall u v
    rw [huv,hu,if_neg h] at hh
    exact one_ne_zero hh
  have hor : ∃ i, ∀ u, 0 < x u i := by
    obtain ⟨i,h⟩ := hi
    refine ⟨i,fun u => ?_⟩
    have ha : P.frame P.a i ≠ 0 := left_ne_zero_of_mul (h P.a P.a).ne'
    change 0 < P.frame u i / p i
    have e : P.frame u i / p i = P.frame u i * P.frame P.a i / (P.frame P.a i)^2 := by
      simp only [p,if_neg ha]
      field_simp
    rw [e]
    exact div_pos (h u P.a) (sq_pos_of_ne_zero ha)
  have hpiv (i : V) : x P.a i = 1 ∨ (x P.a i = 0 ∧ x P.b i = 1) := by
    by_cases h : P.frame P.a i = 0
    · have hb := (hp.cover i).resolve_left (not_not.mpr h)
      exact Or.inr (by simp [x,p,h,hb])
    · exact Or.inl (by simp [x,p,h])
  have hv : ∃ i, (x P.a i)^2 ≠ (x P.b i)^2 := by
    obtain ⟨i,h⟩ := hp.diff
    rw [he,he,mul_pow,mul_pow] at h
    exact ⟨i,fun hh => h (congrArg (fun t => p i^2*t) hh)⟩
  have ha (u : V) : ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ ∀ i,
      (x u i)^2 = (1-t)*(x P.a i)^2 + t*(x P.b i)^2 := by
    refine ⟨P.height u,(hp.range _).1,(hp.range _).2,fun i => ?_⟩
    simp only [x,div_pow,hp.affine u i]
    ring
  let C : RootCode V := ⟨p,hn,integerDual p x,integral_dual hn hp.orthogonal he,
    x,hm,hu,hd,hor,P.a,P.b,hpiv,hv,ha⟩
  exact ⟨C,Matrix.ext fun u i => (he u i).symm⟩

variable (G : SimpleGraph V) [DecidableRel G.Adj]

theorem recover (hc : G.Connected) (hr : (timeAverage G).rank = 2) :
    ∃ (C : RootCode V) (z : V → ℝ), C.Keep z ∧ C.read z = G.adjMatrix ℝ := by
  let _ := hc.nonempty
  have hh := hr
  rw [timeAverage_eq] at hh
  obtain ⟨P,z,hp,hs,he⟩ := pattern_exists G hh
  let D : Modes (G.adjMatrix ℝ) := ⟨z,P.frame,hp.orthogonal,hp.rows,he.symm⟩
  obtain ⟨C,hC⟩ := roots_of_pattern hp (D.connected_column hc)
  refine ⟨C,z,(C.keep_iff _).mpr ?_,by rw [C.read_eq,hC]; exact he⟩
  have sel := selects_of_split D hs hc hr
  simp only [show C.frame = D.Q from hC]
  exact sel

theorem codes_outputs (M : Matrix V V ℝ) :
    (∃ (C : RootCode V) (z : V → ℝ), C.Keep z ∧ C.read z = M) ↔
      ∃ G : SimpleGraph V, G.adjMatrix ℝ = M ∧ G.Connected ∧ (timeAverage G).rank = 2 := by
  constructor
  · rintro ⟨C,z,h,rfl⟩
    obtain ⟨G,he,hc,hr⟩ := C.sound h
    exact ⟨G,he.symm,hc,hr⟩
  · rintro ⟨G,rfl,hc,hr⟩
    exact recover G hc hr

theorem codes_walk :
    (∃ (C : RootCode V) (z : V → ℝ), C.Keep z ∧ C.read z = G.adjMatrix ℝ) ↔
      G.Connected ∧ ∃! M : Matrix V V ℝ, (∀ u v, Tendsto (fun T : ℝ =>
        (∫ t in 0..T, ‖NormedSpace.exp (((t : ℂ) * Complex.I) • G.adjMatrix ℂ) u v‖ ^ 2) / T)
        atTop (𝓝 (M u v))) ∧ M.rank = 2 := by
  rw [← A57.walk_rank_iff G 2]
  constructor
  · rintro ⟨C,z,h,he⟩
    have ok := realizes ((C.keep_iff z).mp h) ((C.read_eq z).symm.trans he)
    exact ⟨ok.1,ok.2.1⟩
  · exact fun h => recover G h.1 h.2

end A57.Order
end
