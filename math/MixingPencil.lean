import math.MixingCodes

/-!
# A second implementation of the word rules by a matrix pencil

The integer generators alone give a fixed space of skew matrices. A word
survives the exclusions exactly when its commutator on that space has
trivial kernel. This yields an alternative preprocessing step using only
matrix products and elimination, with no diagonalization or word search.
-/

set_option autoImplicit false
noncomputable section
namespace SpectralMixing.Layers
open Matrix Module Submodule Finset
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The matrix xyᵀ - yxᵀ for the u-th columns of two symmetric layers. -/
def alternating (u : V) (B C : Matrix V V ℝ) : Matrix V V ℝ :=
  B * diagonal (Pi.single u (1 : ℝ)) * C - C * diagonal (Pi.single u (1 : ℝ)) * B

def alternatingSpace (S : Set (Matrix V V ℝ)) : Space V :=
  span ℝ {X | ∃ u, ∃ B ∈ S, ∃ C ∈ S, alternating u B C = X}

theorem alternating_mem (u : V) {S : Set (Matrix V V ℝ)}
    {B C : Matrix V V ℝ} (hb : B ∈ S) (hc : C ∈ S) :
    alternating u B C ∈ alternatingSpace S :=
  subset_span (show _ ∈ {X | ∃ u, ∃ B ∈ S, ∃ C ∈ S, alternating u B C = X} from
    ⟨u,B,hb,C,hc,rfl⟩)

theorem alternating_swap (u : V) (B C : Matrix V V ℝ) :
    alternating u C B = -alternating u B C := (neg_sub _ _).symm

theorem alternating_span (S : Set (Matrix V V ℝ)) :
    alternatingSpace ↑(span ℝ S) = alternatingSpace S := by
  have step (u : V) (B : Matrix V V ℝ)
      (h : ∀ C ∈ S, alternating u B C ∈ alternatingSpace S)
      (C : Matrix V V ℝ) (hc : C ∈ span ℝ S) :
      alternating u B C ∈ alternatingSpace S := by
    induction hc using span_induction with
    | mem x hx => exact h x hx
    | zero => simp [alternating]
    | add x y _ _ hx hy =>
      have eq : alternating u B (x+y) = alternating u B x + alternating u B y := by
        simp only [alternating, Matrix.mul_add, Matrix.add_mul]
        abel
      rw [eq]
      exact add_mem hx hy
    | smul t x _ hx =>
      rw [show alternating u B (t • x) = t • alternating u B x by
        simp only [alternating, Matrix.mul_smul, Matrix.smul_mul,smul_sub]]
      exact (alternatingSpace S).smul_mem t hx
  apply le_antisymm
  · apply span_le.mpr
    rintro _ ⟨u,B,hb,C,hc,rfl⟩
    refine step u B ?_ C hc
    intro Z hz
    rw [alternating_swap]
    exact neg_mem (step u Z (fun D hd => alternating_mem u hz hd) B hb)
  · apply span_le.mpr
    rintro _ ⟨u,B,hb,C,hc,rfl⟩
    exact alternating_mem u (subset_span hb) (subset_span hc)

variable {Q : Matrix V V ℝ}

private theorem middle (hq : Qᵀ * Q = 1) (u : V) (x y : V → ℝ) (i j : V) :
    (Qᵀ * (form Q x * diagonal (Pi.single u (1 : ℝ)) * form Q y) * Q) i j =
      x i * y j * (Q u i * Q u j) := by
  have hx : Qᵀ * form Q x = diagonal x * Qᵀ := by
    change Qᵀ * (Q * diagonal x * Qᵀ) = _
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,hq,one_mul]
  have hy : form Q y * Q = Q * diagonal y := by
    change Q * diagonal y * Qᵀ * Q = _
    rw [Matrix.mul_assoc,hq,mul_one]
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,hx,Matrix.mul_assoc,hy]
  rw [Matrix.mul_apply,sum_eq_single u]
  · simp only [Matrix.mul_diagonal,Matrix.diagonal_mul,transpose_apply,Pi.single_eq_same]
    ring
  · intro k _ hk
    simp [hk]
  · simp

theorem alternating_entry (hq : Qᵀ * Q = 1) (u : V) (x y : V → ℝ) (i j : V) :
    (Qᵀ * alternating u (form Q x) (form Q y) * Q) i j =
      (x i * y j - y i * x j) * (Q u i * Q u j) := by
  rw [alternating,Matrix.mul_sub,Matrix.sub_mul,Matrix.sub_apply,middle hq,middle hq,sub_mul]

variable {A : Matrix V V ℝ} (D : Modes A)

private theorem conjugate_injective (hq : Qᵀ * Q = 1) :
    Function.Injective (fun X : Matrix V V ℝ => Qᵀ * X * Q) := by
  intro X Y he
  have hi := mul_eq_one_comm.mp hq
  have hx (Z : Matrix V V ℝ) : Q * (Qᵀ * Z * Q) * Qᵀ = Z := by
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,hi,one_mul,Matrix.mul_assoc,hi,mul_one]
  exact (hx X).symm.trans ((congrArg (fun Z => Q * Z * Qᵀ) he).trans (hx Y))

private theorem commutes_iff (X : Matrix V V ℝ) :
    Commute A X ↔ ∀ i j, D.energy i ≠ D.energy j → (D.Qᵀ * X * D.Q) i j = 0 := by
  have hl : D.Qᵀ * A = diagonal D.energy * D.Qᵀ := by
    conv_lhs => rhs; rw [D.decomp]
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,D.cols,one_mul]
  have hr : A * D.Q = D.Q * diagonal D.energy := by
    conv_lhs => lhs; rw [D.decomp]
    rw [Matrix.mul_assoc,D.cols,mul_one]
  change A * X = X * A ↔ _
  rw [← (conjugate_injective D.cols).eq_iff]
  rw [← Matrix.mul_assoc,hl,Matrix.mul_assoc (diagonal _),Matrix.mul_assoc (diagonal _),
    ← Matrix.mul_assoc _ X A, Matrix.mul_assoc _ A,hr,← Matrix.mul_assoc _ D.Q]
  rw [← Matrix.ext_iff]
  simp only [Matrix.diagonal_mul,Matrix.mul_diagonal]
  constructor
  · intro h i j hne
    have hzero : (D.energy i - D.energy j) * (D.Qᵀ * X * D.Q) i j = 0 := by
      rw [sub_mul,h i j,mul_comm (D.energy j),sub_self]
    exact (mul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr hne)
  · intro h i j
    by_cases he : D.energy i = D.energy j
    · rw [he,mul_comm]
    · rw [h i j he,mul_zero,zero_mul]

/-- Tests on a fixed linear space of skew matrices. -/
def Separated (S : Space V) (M : Matrix V V ℝ) : Prop :=
  ∀ X ∈ alternatingSpace ↑S, Commute M X → X = 0

private theorem tied_entries (hs : D.Split) {i j : V} (he : D.energy i = D.energy j)
    (X : Matrix V V ℝ) (hx : X ∈ alternatingSpace ↑(space D.Q)) :
    (D.Qᵀ * X * D.Q) i j = 0 := by
  unfold alternatingSpace at hx
  induction hx using span_induction with
  | mem X h =>
    obtain ⟨u,_,⟨x,rfl⟩,_,⟨y,rfl⟩,rfl⟩ := h
    rw [alternating_entry D.cols]
    by_cases hij : i = j
    · rw [hij,mul_comm (y j),sub_self,zero_mul]
    · rw [hs i j hij he u,mul_zero]
  | zero => simp
  | add x y _ _ hx hy => rw [Matrix.mul_add, Matrix.add_mul, Matrix.add_apply,hx,hy,add_zero]
  | smul t x _ hx => simp only [Matrix.mul_smul,Matrix.smul_mul,Matrix.smul_apply,hx,smul_zero]

theorem separated_iff : Separated (space D.Q) A ↔ D.Split := by
  constructor
  · intro h i j hij he u
    let x : V → ℝ := Pi.single i (1 : ℝ)
    let y : V → ℝ := Pi.single j (1 : ℝ)
    let W := alternating u (form D.Q x) (form D.Q y)
    have hw : W ∈ alternatingSpace ↑(space D.Q) := alternating_mem u ⟨_,rfl⟩ ⟨_,rfl⟩
    have hc : Commute A W := by
      apply (commutes_iff D W).mpr
      intro k l hne
      unfold W
      rw [alternating_entry D.cols]
      simp only [x,y,Pi.single_apply]
      have h₁ : k = i → l ≠ j := fun hk hl => hne (by rw [hk,hl,he])
      have h₂ : k = j → l ≠ i := fun hk hl => hne (by rw [hk,hl,he])
      by_cases hk : k = i
      · simp [hk,h₁ hk,hij]
      by_cases hk' : k = j
      · simp [hk',h₂ hk',Ne.symm hij]
      · simp [hk,hk']
    have hz := h W hw hc
    have ha := alternating_entry D.cols u x y i j
    change (D.Qᵀ * W * D.Q) i j = _ at ha
    simpa [hz,x,y,Pi.single_apply,hij,Ne.symm hij] using ha.symm
  · intro hs X hx hc
    apply conjugate_injective D.cols
    change D.Qᵀ * X * D.Q = D.Qᵀ * (0 : Matrix V V ℝ) * D.Q
    rw [Matrix.mul_zero,Matrix.zero_mul]
    ext i j
    by_cases he : D.energy i = D.energy j
    · exact tied_entries D hs he X hx
    · exact (commutes_iff D X).mp hc i j he

theorem separated_local [Nonempty V] {S : Space V} (hf : Full S)
    (hm : A ∈ S) : Separated S A ↔ Local S A := by
  obtain ⟨Q,hq,rfl⟩ := hf.frame
  obtain ⟨z,hz⟩ := hm
  let E : Modes A := ⟨z,Q,hq,mul_eq_one_comm.mp hq,hz.symm⟩
  exact (separated_iff E).trans (local_iff E).symm

namespace Table.Valid
variable {T : Table V} (h : T.Valid)

/-- For each free position, store one linear map on the fixed space.
At a word, simply add the maps corresponding to bits that are set. -/
def pencil (h : T.Valid) :
    T.Values →ₗ[ℝ] (↥(alternatingSpace (T.S : Set (Matrix V V ℝ))) →ₗ[ℝ] Matrix V V ℝ) where
  toFun x := {
    toFun := fun Z => h.extend x * Z.val - Z.val * h.extend x
    map_add' := by
      intro X Y
      simp only [Submodule.coe_add,Matrix.mul_add,Matrix.add_mul]
      abel
    map_smul' := by
      intro t X
      simp only [SetLike.val_smul,Matrix.mul_smul,Matrix.smul_mul,RingHom.id_apply,smul_sub] }
  map_add' := by
    intro x y
    apply LinearMap.ext
    intro Z
    change h.extend (x+y) * Z.val - Z.val * h.extend (x+y) =
        (h.extend x * Z.val - Z.val * h.extend x) + (h.extend y * Z.val - Z.val * h.extend y)
    simp only [map_add,Matrix.add_mul,Matrix.mul_add]
    abel
  map_smul' := by
    intro t x
    apply LinearMap.ext
    intro Z
    change h.extend (t • x) * Z.val - Z.val * h.extend (t • x) =
        t • (h.extend x * Z.val - Z.val * h.extend x)
    simp only [map_smul,Matrix.smul_mul,Matrix.mul_smul,smul_sub]

theorem pencil_sum (w : T.Bits) :
    h.pencil (T.bits w) = ∑ e : T.Free, if w e then h.pencil (Pi.single e 1) else 0 := by
  rw [bits_sum,map_sum]
  exact sum_congr rfl fun e _ => by cases w e <;> simp

theorem pencil_iff (w : T.Bits) :
    Function.Injective (h.pencil (T.bits w)) ↔ Local T.S (h.complete w) := by
  let _ : Nonempty V := ⟨T.a⟩
  rw [← separated_local h.full (h.in_space w),← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
  constructor
  · intro hi X hx hc
    exact congrArg Subtype.val (hi ⟨X,hx⟩ (sub_eq_zero.mpr hc.eq))
  · intro hs X hx
    exact Subtype.ext (hs X.val X.property (sub_eq_zero.mp hx))

theorem accept_iff (w : T.Bits) :
    h.rules.Accept w ↔ (∀ u v, h.complete w u v = 0 ∨ h.complete w u v = 1) ∧
      Function.Injective (h.pencil (T.bits w)) := by
  rw [← h.rules_spec.1, h.pencil_iff]
  rfl

end Table.Valid

end SpectralMixing.Layers
end
