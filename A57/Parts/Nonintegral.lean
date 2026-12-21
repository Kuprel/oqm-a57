import A57.Parts.Mass

/-!
# An irrational eigenvalue from order six onward
-/
set_option autoImplicit false
noncomputable section
namespace A57.Parts
open Finset Matrix
open scoped Classical

open SpectralMixing SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj] {D : Modes (G.adjMatrix ℝ)}
  {Y : Finset V} {i j u v : V}

open A57.Signs A57.Order

theorem nonintegral (hc : G.Connected) (hs : D.Split) (hr : D.mixing.rank = 2)
    (hn : 6 ≤ Fintype.card V) : ∃ i, ¬ whole (D.energy i) := by
  let _ := hc.nonempty
  obtain ⟨f,hf⟩ := D.connected_column hc
  by_contra! hh
  have col : ∃ P : V → Prop, ∀ i j, whole (D.energy i) → whole (D.energy j) →
      cost (D.energy i) = cost (D.energy j) → (P i ↔ P j) → i = j := by
    by_cases simple : Function.Injective D.energy
    · refine ⟨fun i => 0 ≤ 2*D.energy i+1,fun i j _ _ he hp => simple ?_⟩
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with h|h
      · linarith
      · by_cases hi : 0 ≤ 2*D.energy i+1
        · linarith [hp.mp hi]
        · linarith [mt hp.mpr hi]
    · have h : ¬(G.adjMatrix ℝ).charpoly.roots.Nodup := by
        rw [D.roots_modes,Multiset.nodup_map_iff_inj_on univ.nodup]
        exact fun he => simple (fun _ _ eq => he _ (mem_univ _) _ (mem_univ _) eq)
      have hb := Signs.repeated hc (by rwa [actual D]) h
      rw [actual D] at hb
      obtain ⟨S⟩ := sides hs hr hb
      exact S.colors
  obtain ⟨P,hP⟩ := col
  have he := two_lists (univ.erase f) D.energy P (fun j _ => hh j)
    (fun u _ v _ => hP u v (hh u) (hh v))
  have hb := budget D hf
  rw [card_erase_of_mem (mem_univ _),card_univ,Nat.cast_sub (by omega),Nat.cast_one] at he
  have hn' : 6 ≤ (Fintype.card V:ℝ) := by exact_mod_cast hn
  nlinarith [mul_pos (by linarith : (0:ℝ) < Fintype.card V-1)
    (show (0:ℝ) < (Fintype.card V:ℝ)*((Fintype.card V:ℝ)-5) by
      exact mul_pos (by linarith) (by linarith))]

theorem local_root (hu : D.Q u i ≠ 0)
    (he : ∀ v, G.Adj u v → D.Q v i ^ 2 = D.Q u i ^ 2) : whole (D.energy i) := by
  let s : V → ℤ := fun v => if D.Q v i = D.Q u i then 1 else -1
  refine ⟨∑ v, if G.Adj u v then s v else 0,?_⟩
  apply mul_right_cancel₀ hu
  rw [← eigen,Int.cast_sum,sum_mul]
  refine sum_congr rfl fun v _ => ?_
  by_cases h : G.Adj u v
  · rw [if_pos h,if_pos h]
    by_cases hc : D.Q v i = D.Q u i
    · simp [s,hc]
    · simpa [s,hc] using (sq_eq_sq_iff_eq_or_eq_neg.mp (he v h)).resolve_left hc
  · simp [h]

end A57.Parts
end
