import A57.Rational.Saving

/-!
# A direct comparison with arbitrary connected graph censuses

Choose all edges away from one universal vertex independently.
A list meeting every connected isomorphism class must have room for
all of these choices after allowing every permutation of the vertices.
-/

set_option autoImplicit false
noncomputable section
namespace A57.Compute
open SimpleGraph Finset
open scoped Classical

namespace Comparison
variable {m : ℕ} {V : Type*}

abbrev Bits (m : ℕ) := (Σ i : Fin m, Fin i.val) → Bool

theorem count (m : ℕ) : Fintype.card (Bits m) = 2^(m.choose 2) := by
  simp only [Bits,Fintype.card_fun,Fintype.card_bool,Fintype.card_sigma,Fintype.card_fin]
  rw [Fin.sum_univ_eq_sum_range (fun i => i),sum_range_id,Nat.choose_two_right]

def edge (x : Bits m) : Option (Fin m) → Option (Fin m) → Prop
  | none, none => False
  | some _, none | none, some _ => True
  | some i, some j =>
    (∃ h : i.val < j.val, x ⟨j,⟨i.val,h⟩⟩ = true) ∨
    (∃ h : j.val < i.val, x ⟨i,⟨j.val,h⟩⟩ = true)

def cone (e : V ≃ Option (Fin m)) (x : Bits m) : SimpleGraph V where
  Adj u v := edge x (e u) (e v)
  symm := by
    constructor
    intro u v
    cases e u <;> cases e v <;> simp only [edge] <;> tauto
  loopless := by
    constructor
    intro u
    cases e u <;> simp [edge]

theorem connected (e : V ≃ Option (Fin m)) (x : Bits m) : (cone e x).Connected := by
  let _ : Nonempty V := ⟨e.symm none⟩
  have hub (u : V) : (cone e x).Reachable u (e.symm none) := by
    rcases h : e u with _|i
    · rw [← h,Equiv.symm_apply_apply]
    · apply Adj.reachable
      change edge x _ _
      rw [h,Equiv.apply_symm_apply,edge]
      trivial
  exact ⟨fun u v => (hub u).trans (hub v).symm⟩

theorem bit (e : V ≃ Option (Fin m)) (x : Bits m) (i : Fin m) (j : Fin i.val) :
    (cone e x).Adj (e.symm (some i)) (e.symm (some ⟨j.val,j.isLt.trans i.isLt⟩)) ↔
      x ⟨i,j⟩ = true := by
  change edge x _ _ ↔ _
  simp [edge,j.isLt,not_lt_of_ge j.isLt.le]

theorem distinct (e : V ≃ Option (Fin m)) : Function.Injective (cone e) := by
  intro x y he
  funext ⟨i,j⟩
  apply Bool.eq_iff_iff.mpr
  rw [← bit e,← bit e,he]

theorem census {n : ℕ} (hn : 1 ≤ n) (C : Finset (SimpleGraph (Fin n)))
    (hC : ∀ G : SimpleGraph (Fin n), G.Connected → ∃ H ∈ C, Nonempty (G ≃g H)) :
    2^((n-1).choose 2) ≤ C.card * n.factorial := by
  let e : Fin n ≃ Option (Fin (n-1)) :=
    Fintype.equivOfCardEq (by rw [Fintype.card_option,Fintype.card_fin,Fintype.card_fin]; omega)
  have hw (x : Bits (n-1)) : ∃ H : ↥C, ∃ σ : Equiv.Perm (Fin n),
      ∀ u v, (cone e x).Adj u v ↔ H.val.Adj (σ u) (σ v) := by
    obtain ⟨H,hH,⟨f⟩⟩ := hC _ (connected e x)
    exact ⟨⟨H,hH⟩,f.toEquiv,fun _ _ => f.map_adj_iff.symm⟩
  choose H σ h using hw
  have hi : Function.Injective (fun x => (H x,σ x)) := by
    intro x y he
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj he
    apply distinct e
    apply SimpleGraph.ext
    funext u v
    exact propext (by rw [h x,h y,h₁,h₂])
  have bound := Fintype.card_le_of_injective _ hi
  rwa [count,Fintype.card_prod,Fintype.card_coe,Fintype.card_perm,Fintype.card_fin] at bound

end Comparison

/-- Any further fixed n^(d n) factor is allowed in the work bound. -/
theorem fewer_than_census (K d : ℕ) : ∃ N, ∀ n ≥ N, ∀ C : Finset (SimpleGraph (Fin n)),
    (∀ G : SimpleGraph (Fin n), G.Connected → ∃ H ∈ C, Nonempty (G ≃g H)) →
    work (Fin n) K * n^(d*n) < C.card := by
  obtain ⟨N,hN⟩ := beats K d
  refine ⟨N+1,fun n hn C hC => ?_⟩
  have hm := (hN n (by omega)).trans_le (Comparison.census (by omega) C hC)
  by_contra! hc
  exact hm.not_ge (Nat.mul_le_mul_right _ hc)

end A57.Compute
end
