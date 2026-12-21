import A57.Gap.Complete

/-!
# A supported line on a two-element class

Its entries add to zero. The two vertices therefore have identical
external neighbours. The common eigenvalue determines their internal edge.
-/
set_option autoImplicit false
noncomputable section
namespace A57.Signs
open Matrix Finset SpectralMixing A57.Order
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj] {D : Modes (G.adjMatrix ℝ)}
namespace Sides
variable (S : Sides D) {i j f : V}

theorem pair_action (hp : Positive D f) (hn : i ≠ j) (he : D.energy i = D.energy j)
    {b : Bool} {x y : V} (hxy : x ≠ y) (ht : S.level b = {x,y}) :
    (D.energy i = if G.Adj x y then -1 else 0) ∧
    ∀ u, S.side u ≠ b → (G.Adj x u ↔ G.Adj y u) := by
  obtain ⟨k,hk,hb⟩ := S.supports hn he b
  have hx : S.side x = b := (S.mem _ _).mp (by simp [ht])
  have hz (v : V) (hv : v ∉ S.level b) : D.Q v k = 0 :=
    S.on_level hb (mt (S.mem _ _).mpr hv)
  have ha : S.amp k b ≠ 0 := by
    have h := S.nonzero k
    cases b <;> simp_all
  have hq : D.Q x k ≠ 0 := fun e => ha (hx ▸ (S.eq_zero x k).mp e)
  have ht' : D.Q x k + D.Q y k = 0 := by
    rw [← sum_pair (f := fun v => D.Q v k) hxy,← ht,← S.lone_sum hp hb]
    exact sum_subset (subset_univ _) fun v _ h => hz v h
  have hy : D.Q y k = -D.Q x k := by linarith
  have act (u : V) :
      G.adjMatrix ℝ x u * D.Q x k + G.adjMatrix ℝ y u * D.Q y k = D.energy k * D.Q u k := by
    rw [← sum_pair (f := fun v => G.adjMatrix ℝ v u * D.Q v k) hxy,← ht,← eigen]
    exact sum_subset (subset_univ _) fun v _ h => by rw [hz v h,mul_zero]
  constructor
  · rw [hk]
    apply mul_right_cancel₀ hq
    rw [← act x,hy]
    by_cases h : G.Adj x y
    · simp [SimpleGraph.adjMatrix_apply,h,h.symm]
    · simp [SimpleGraph.adjMatrix_apply,h,show ¬ G.Adj y x from fun e => h e.symm]
  · intro u hu
    have h := act u
    rw [S.on_level hb hu,mul_zero,hy] at h
    by_cases a : G.Adj x u <;> by_cases c : G.Adj y u <;>
      simp [SimpleGraph.adjMatrix_apply,a,c,hq] at h ⊢

theorem small_sizes (hp : Positive D f) (hr : Repeats D) (hn : Fintype.card V = 4)
    (b : Bool) : (S.level b).card = 2 := by
  have hf := S.even_size hp hr false
  have ht := S.even_size hp hr true
  have pf := S.size_pos false
  have pt := S.size_pos true
  have he := S.sizes
  rw [Nat.even_iff] at hf ht
  change S.size b = 2
  cases b <;> omega

theorem twins (hp : Positive D f) (hn : Fintype.card V = 4) (hij : i ≠ j)
    (he : D.energy i = D.energy j) {x y : V} (hxy : x ≠ y) (hs : S.side x = S.side y) :
    (D.energy i = if G.Adj x y then -1 else 0) ∧
    ∀ u, S.side u ≠ S.side x → (G.Adj x u ↔ G.Adj y u) := by
  apply S.pair_action hp hij he hxy
  symm
  apply eq_of_subset_of_card_le
  · intro z hz
    simp only [mem_insert,mem_singleton] at hz
    rcases hz with rfl|rfl <;> simp [S.mem,hs]
  · rw [S.small_sizes hp ⟨_,_,hij,he⟩ hn,card_pair hxy]

end Sides
end A57.Signs
end
