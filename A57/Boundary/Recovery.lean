import A57.Boundary.Endpoint

/-!
# Recovering every split eigenbasis, with its spectrum

A saturated shell has an inverse. In spectral coordinates take the
ordinary integer vertex lattice and mark rows attaining the endpoints.
This direction does not use the coefficient test or a supplied graph list.
-/
set_option autoImplicit false
noncomputable section
namespace A57.Boundary
open Matrix Finset A57.Order SpectralMixing SpectralMixing.Layers
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V]

namespace Recovery
variable {M : Matrix V V ℝ} (F : Modes M)

theorem row_dot (u v : V) : F.Q.row u ⬝ᵥ F.Q.row v = if u = v then 1 else 0 := by
  simpa only [Matrix.mul_apply,transpose_apply,Matrix.one_apply,Matrix.row,dotProduct] using
    congrArg (fun A : Matrix V V ℝ => A u v) F.rows

theorem row_total (u : V) : (∑ v, F.Q.row v) ⬝ᵥ F.Q.row u = 1 := by
  simp [sum_dotProduct,row_dot]

theorem total_norm : (∑ v, F.Q.row v) ⬝ᵥ (∑ v, F.Q.row v) = (Fintype.card V : ℝ) := by
  simp [dotProduct_sum,row_total]

def lattice := integerDual (1 : V → ℝ) F.Q.row

theorem mem_lattice (x : V → ℝ) :
    x ∈ lattice F ↔ ∀ v, whole (F.Q.row v ⬝ᵥ x) := by
  change (∀ v, whole (pairing 1 (F.Q.row v) x)) ↔ _
  simp [pairing]

theorem integral : ∀ x ∈ lattice F, ∀ y ∈ lattice F, whole (x ⬝ᵥ y) := by
  have h := integral_dual (p := (1 : V → ℝ)) (by simp) (x := F.Q.row)
    F.cols (by simp [Matrix.row])
  simpa only [integralOn,pairing,one_mul,lattice] using h

theorem member (v : V) : F.Q.row v ∈ lattice F := by
  rw [mem_lattice]
  intro u
  rw [row_dot]
  split
  · exact ⟨1,by simp⟩
  · exact ⟨0,by simp⟩

theorem stable (hi : ∀ u v, whole (M u v)) (x : V → ℝ) (hx : x ∈ lattice F) :
    F.energy*x ∈ lattice F := by
  rw [mem_lattice]
  intro u
  have hu : F.energy * F.Q.row u ∈ lattice F := by
    rw [mem_lattice]
    intro v
    rw [← form_entry, show form F.Q F.energy = M from F.decomp.symm]
    exact hi v u
  have e : F.Q.row u ⬝ᵥ (F.energy*x) = (F.energy * F.Q.row u) ⬝ᵥ x := by
    simp only [dotProduct,Pi.mul_apply]
    exact sum_congr rfl fun i _ => by ring
  rw [e]
  exact integral F _ hu _ hx

theorem label {D : Data V} (E : Extension D) (h : ∀ v, F.Q.row v ∈ E.shell) :
    ∃ e : V ≃ ↥E.shell, E.frame e = F.Q := by
  let _ := Fintype.ofFinite ↥E.shell
  let f : V → ↥E.shell := fun v => ⟨F.Q.row v,h v⟩
  have hin : Function.Injective f := by
    intro u v he
    by_contra hn
    have e : F.Q.row u = F.Q.row v := congrArg Subtype.val he
    have hh := row_dot F u v
    rw [e,row_dot,if_neg hn,if_pos rfl] at hh
    exact one_ne_zero hh
  have eq := le_antisymm (Fintype.card_le_of_injective f hin)
    (by simpa only [Nat.card_eq_fintype_card] using E.capacity)
  exact ⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hin,eq⟩),rfl⟩

variable {G : SimpleGraph V} [DecidableRel G.Adj] (R : Modes (G.adjMatrix ℝ))

theorem second : (∑ v, R.Q.row v) ⬝ᵥ (R.energy * ∑ v, R.Q.row v) = R.energy ⬝ᵥ R.energy := by
  rw [total_moment,metric_eq R.cols,show form R.Q R.energy = G.adjMatrix ℝ from R.decomp.symm]
  exact sum_congr rfl fun u _ => sum_congr rfl fun v _ =>
    by by_cases h : G.Adj u v <;> simp [SimpleGraph.adjMatrix_apply,h]

theorem trace : ∑ i, R.energy i = 0 := by
  rw [← trace_form R.cols,show form R.Q R.energy = G.adjMatrix ℝ from R.decomp.symm]
  simp [Matrix.trace,Matrix.diag,SimpleGraph.adjMatrix_apply]

omit [Fintype V] [DecidableEq V] in
theorem adj_integral (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) :
    whole (G.adjMatrix ℝ u v) := by
  by_cases h : G.Adj u v
  · exact ⟨1,by simp [SimpleGraph.adjMatrix_apply,h]⟩
  · exact ⟨0,by simp [SimpleGraph.adjMatrix_apply,h]⟩

theorem recover_profiles (hc : G.Connected) (hs : R.Split) (p : Bool → V)
    (hv : ∃ i, (R.Q (p false) i)^2 ≠ (R.Q (p true) i)^2)
    (ha : ∀ u, ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ ∀ i,
      (R.Q u i)^2 = (1-t)*(R.Q (p false) i)^2 + t*(R.Q (p true) i)^2) :
    ∃ (D : Data V) (E : Extension D) (e : V ≃ ↥E.shell),
      E.frame e = R.Q ∧ D.z = R.energy ∧ E.label e = p := by
  let _ := hc.nonempty
  let a := p false
  let b := p true
  obtain ⟨k,hk⟩ := hv
  have hab : a ≠ b := fun h => hk (congrArg (fun v => (R.Q v k)^2) h)
  choose t hl hr aff using ha
  have ht (u : V) : 0 ≤ t u ∧ t u ≤ 1 := ⟨hl u,hr u⟩
  have cov (i : V) : R.Q a i ≠ 0 ∨ R.Q b i ≠ 0 := by
    by_contra! he
    have hz (u : V) : R.Q u i * R.Q u i = 0 := by
      rw [← sq,aff,he.1,he.2]
      ring
    have e := congrArg (fun A : Matrix V V ℝ => A i i) R.cols
    simp [Matrix.mul_apply,hz] at e
  obtain ⟨i,hi⟩ := R.connected_column hc
  let D : Data V := {
    z := R.energy, a := R.Q.row a, b := R.Q.row b, j := ∑ v, R.Q.row v
    aa := by simp [row_dot]
    bb := by simp [row_dot]
    ab := by simp [row_dot,hab]
    ja := row_total R a, jb := row_total R b, jj := total_norm R
    varies := ⟨k,hk⟩, cover := cov
    common := ⟨i,mul_ne_zero_iff.mp (hi a b).ne'⟩
    disjoint := fun i l hl he => ⟨hs i l hl he a,hs i l hl he b⟩
    trace := trace R, second := second R }
  let E : Extension D :=
    ⟨lattice R,member R a,member R b,(lattice R).sum_mem fun v _ => member R v,
      stable R (adj_integral G),integral R⟩
  have hp (u : V) : R.Q.row u ∈ E.shell := by
    refine ⟨member R u,by simp [row_dot],row_total R u,t u,(ht u).1,(ht u).2,?_,aff u⟩
    by_cases e : t u = 0 ∨ t u = 1
    · exact Or.inr e
    have see (j : V) : R.Q u j ≠ 0 := by
      have pos : 0 < (R.Q u j)^2 := by
        rw [aff]
        rcases cov j with hj|hj
        · exact add_pos_of_pos_of_nonneg
            (mul_pos (sub_pos.mpr (lt_of_le_of_ne (ht u).2 fun hh => e (.inr hh)))
              (sq_pos_of_ne_zero hj)) (mul_nonneg (ht u).1 (sq_nonneg _))
        · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr (ht u).2) (sq_nonneg _))
            (mul_pos (lt_of_le_of_ne (ht u).1 fun hh => e (.inl hh.symm)) (sq_pos_of_ne_zero hj))
      exact fun he => by simp [he] at pos
    left
    intro j l eq
    by_contra hn
    exact mul_ne_zero (see j) (see l) (hs j l hn eq u)
  obtain ⟨e,he⟩ := label R E hp
  refine ⟨D,E,e,he,rfl,?_⟩
  funext i
  apply e.injective
  apply Subtype.ext
  rw [E.at_label]
  have eq : (e (p i)).val = R.Q.row (p i) :=
    congrArg (fun M : Matrix V V ℝ => M.row (p i)) he
  rw [eq]
  cases i <;> rfl

theorem recover_at (hc : G.Connected) (hs : R.Split) (p : Bool → V)
    (h : Endpoints (timeAverage G) p) :
    ∃ (D : Data V) (E : Extension D) (e : V ≃ ↥E.shell),
      E.frame e = R.Q ∧ D.z = R.energy ∧ E.label e = p := by
  rw [timeAverage_eq,averageMixing,Modes.mixing_independent _ R,endpoints_iff _ hs] at h
  exact recover_profiles R hc hs p h.1 h.2

theorem recover (hc : G.Connected) (hr : (timeAverage G).rank = 2) (hs : R.Split) :
    ∃ (D : Data V) (E : Extension D) (e : V ≃ ↥E.shell),
      E.frame e = R.Q ∧ D.z = R.energy := by
  let _ := hc.nonempty
  rw [timeAverage_eq,averageMixing,Modes.mixing_independent _ R] at hr
  obtain ⟨a,b,k,hk,h⟩ := R.endpoints hs hr
  let w := fun u => (R.Q u k)^2
  let t := fun u => (w u - w a)/(w b - w a)
  have ht (u : V) : 0 ≤ t u ∧ t u ≤ 1 := by
    have hd : 0 < w b - w a := sub_pos.mpr hk
    exact ⟨div_nonneg (sub_nonneg.mpr (h u).1) hd.le,
      (div_le_one hd).mpr (sub_le_sub_right (h u).2.1 _)⟩
  have aff (u i : V) : (R.Q u i)^2 = (1-t u)*(R.Q a i)^2 + t u*(R.Q b i)^2 :=
    (h u).2.2 i
  let p := fun i : Bool => if i then b else a
  obtain ⟨D,E,e,he,hz,_⟩ := recover_profiles R hc hs p ⟨k,hk.ne⟩
    (fun u => ⟨t u,(ht u).1,(ht u).2,aff u⟩)
  exact ⟨D,E,e,he,hz⟩

end Recovery
end A57.Boundary
end
