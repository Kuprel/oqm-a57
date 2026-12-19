import A57.Search.Approximation

/-!
# The exact reconstruction

Any integral matrix having the prescribed bounded spectrum and squared
row profile occurs in the finite search. Only grid arithmetic, tests of
prefixes and rounding occur in the list.
-/
set_option autoImplicit false
noncomputable section
namespace A57.Search
open Finset Matrix SpectralMixing.Layers
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V] {K : ℕ}
  {P : Profile V} {e : Fin (Fintype.card V) ≃ V} {p : Param V K} {k : ℕ} {x : Word V}

omit [DecidableEq V] in
theorem sum_error (f g : V → ℝ) {d : ℝ} (h : ∀ v, |f v - g v| ≤ d) :
    |∑ v, f v - ∑ v, g v| ≤ (Fintype.card V:ℝ)*d := by
  rw [← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  simpa only [card_univ,nsmul_eq_mul] using
    sum_le_card_nsmul univ (fun v => |f v-g v|) d (fun v _ => h v)

theorem Close.good (h : Close P e p k x) (hn : 2 ≤ Fintype.card V)
    (ho : ∀ i : Fin (Fintype.card V), i.val < first V →
      ∀ v, (Fintype.card V:ℝ)*(P.Q v (e i))^2 ≤ 3) :
    (setup p k).Good (Fintype.card V) x := by
  refine ⟨h.exactZero,fun i hi => h.unit ⟨i,hi⟩,?_,?_⟩
  · intro i hi H v
    let j : Fin (Fintype.card V) := ⟨i,hi⟩
    have ht := (abs_le.mp (paired_error (h.unit j v) (P.magnitude v (e j))
      (h.entry j v) (h.entry j v))).2
    rw [← sq,← sq] at ht
    have hl := mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α := ℝ) (Fintype.card V))
    change (Fintype.card V:ℝ) * ((setup p k).col x j.val v)^2 ≤ 4
    linarith [ho j H v,product_small hn k]
  · intro i hi j hj
    let a : Fin (Fintype.card V) := ⟨i,hi⟩
    let b : Fin (Fintype.card V) := ⟨j,hj⟩
    have hg : ∑ v, P.Q v (e a)*P.Q v (e b) = if i = j then 1 else 0 := by
      have ht := congrArg (fun m : Matrix V V ℝ => m (e a) (e b)) P.cols
      simpa only [Matrix.mul_apply,transpose_apply,Matrix.one_apply,Equiv.apply_eq_iff_eq,
        a,b,Fin.mk.injEq] using ht
    rw [← hg]
    apply le_trans _ (product_tolerance hn k)
    exact sum_error _ _ (fun v => paired_error (h.unit a v) (P.magnitude v (e b))
      (h.entry a v) (h.entry b v))

def approx (p : Param V K) (k : ℕ) (x : Word V) (u v : V) : ℝ :=
  ∑ i : Fin (Fintype.card V),
    (setup p k).col x i.val u * energy p i * (setup p k).col x i.val v

def recover (p : Param V K) (k : ℕ) (x : Word V) : Matrix V V ℝ :=
  Matrix.of fun u v => (round (approx p k x u v) : ℝ)

theorem triple_error {b c d f g z n t h : ℝ}
    (hb : |b| ≤ 1) (hd : |d| ≤ 1) (hz : |z| ≤ n)
    (hc : |c-z| ≤ t) (he : |b*d - f*g| ≤ 4*h) :
    |b*c*d - f*z*g| ≤ t+n*(4*h) := by
  rw [show b*c*d - f*z*g = (c-z)*(b*d) + z*(b*d-f*g) by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul b d,abs_mul z]
  exact add_le_add ((mul_le_mul hc (mul_le_one₀ hb (abs_nonneg _) hd)
    (mul_nonneg (abs_nonneg _) (abs_nonneg _)) ((abs_nonneg _).trans hc)).trans_eq (mul_one _))
    (mul_le_mul hz he (abs_nonneg _) ((abs_nonneg _).trans hz))

theorem Close.matrix (h : Close P e p k x) (hn : 2 ≤ Fintype.card V) (hk : k < K)
    {z : V → ℝ} (hz : ∀ i, |z i| ≤ (Fintype.card V:ℝ)^3)
    (he : ∀ i, |energy p i-z (e i)| ≤ 1/(ticks (Fintype.card V) K:ℝ))
    (hw : ∀ u v, Order.whole (form P.Q z u v)) :
    recover p k x = form P.Q z := by
  ext u v
  have hb : |approx p k x u v - form P.Q z u v| < 1/2 := by
    rw [approx,SpectralMixing.Layers.entry,← Equiv.sum_comp e (fun i => P.Q u i*z i*P.Q v i)]
    apply lt_of_le_of_lt _ (entry_error hn hk)
    have hs := sum_error
      (fun i : Fin (Fintype.card V) =>
        (setup p k).col x i.val u * energy p i * (setup p k).col x i.val v)
      (fun i => P.Q u (e i)*z (e i)*P.Q v (e i))
      (fun i => triple_error (h.unit i u) (h.unit i v) (hz (e i)) (he i)
        (paired_error (h.unit i u) (P.magnitude v (e i)) (h.entry i u) (h.entry i v)))
    rw [Fintype.card_fin] at hs
    exact hs
  obtain ⟨m,hm⟩ := hw u v
  rw [hm] at hb
  rw [hm,recover,of_apply]
  apply congrArg Int.cast
  rw [round_eq_iff]
  have ha := abs_lt.mp hb
  exact ⟨by linarith,by linarith⟩

def batch (p : Param V K) (k : ℕ) : Finset (Matrix V V ℝ) :=
  if (setup p k).sparse then
    ((setup p k).prefixes (Fintype.card V)).image (recover p k) else ∅

def search (V : Type*) [Fintype V] (K : ℕ) : Finset (Matrix V V ℝ) :=
  (univ : Finset (Param V K)).biUnion fun p => (range K).biUnion (batch p)

omit [DecidableEq V] in
theorem recover_same (p : Param V K) (k : ℕ) {y x : Word V}
    (hyx : ∀ i < Fintype.card V, y i = x i) : recover p k y = recover p k x := by
  ext u v
  simp only [recover,Matrix.of_apply]
  apply congrArg Int.cast
  apply congrArg round
  unfold approx
  exact sum_congr rfl fun i _ => by simp only [Plan.col,hyx _ i.isLt]

omit [DecidableEq V] in
theorem in_batch {y : Word V} (hsp : (setup p k).sparse)
    (hy : y ∈ (setup p k).prefixes (Fintype.card V)) :
    recover p k y ∈ batch p k := by
  rw [batch,if_pos hsp]
  exact mem_image_of_mem _ hy

omit [DecidableEq V] in
theorem batch_subset (p : Param V K) (k : ℕ) (hk : k ∈ range K) :
    batch p k ⊆ search V K := by
  unfold search
  intro m hm
  exact mem_biUnion.mpr ⟨p,mem_univ _,mem_biUnion.mpr ⟨k,hk,hm⟩⟩

theorem Profile.listed (P : Profile V) (hn : 2 ≤ Fintype.card V) (hK : 245760 ≤ K)
    {z : V → ℝ} (hz : ∀ i, |z i| ≤ (Fintype.card V:ℝ)^3)
    (hw : ∀ u v, Order.whole (form P.Q z u v)) :
    form P.Q z ∈ search V K := by
  obtain ⟨e,ho⟩ := P.ordering hn
  obtain ⟨p,hm,he⟩ := P.grid e z hn K hz
  obtain ⟨k,hk,hsp⟩ := some_band hn hK p
  obtain ⟨x,hx⟩ := exact_signs P e p k hn (mem_range.mp hk) hm
  obtain ⟨y,hy,hyx⟩ := (setup p k).captures _ x (hx.good hn ho)
  have hr := hx.matrix hn (mem_range.mp hk) hz he hw
  have hm := batch_subset p k hk (in_batch hsp hy)
  rw [recover_same p k hyx,hr] at hm
  exact hm

end A57.Search
end
