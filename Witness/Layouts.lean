import Witness.Combined
import Witness.Chains

/-!
# Fitting the three words and the window on the same coordinates
-/
set_option autoImplicit false
noncomputable section
namespace A57.Witness
open Word Finset
namespace JointLift
variable {n b l t : ℕ}

open Signals Short Tiles
variable {I : Type} [Fintype I] [DecidableEq I] {m r : ℕ}

theorem fit (H : Hadamard I) (h : 256 ∣ Fintype.card I)
    (size : Fintype.card I ≤ 2^r) (digits : Fintype.card I ≤ 2^(3*l))
    (hr : 4 ≤ r) (layout : m = r+span l) (low : 2^(m/2+4) ≤ Fintype.card I)
    {P : Pair m} (hp : Chain P) : Nonempty (Packet H P (l+1)) := by
  subst m
  obtain ⟨a,ha⟩ := h
  let K : ℤ := 64*a
  have hk : (H.q:ℤ) = 2*K := by unfold K; have := H.size; omega
  apply packet hk (by unfold K; omega) size digits hr hp
  intro q
  let x := (r+span l)/2
  have ht : (2:ℤ)^(x+4) ≤ Fintype.card I := by exact_mod_cast low
  rw [show x+4 = x+1+3 by omega,pow_add] at ht
  have hk' : 2*(2:ℤ)^(x+1) ≤ K := by unfold K; norm_num at ht; omega
  obtain ⟨h₁,h₂⟩ := hp.tight q
  exact ⟨lt_of_lt_of_le (by gcongr) hk',lt_of_lt_of_le (by gcongr) hk'⟩

theorem place (H : Hadamard I) (h : 256 ∣ Fintype.card I) (w : I → Word b)
    (hw : m = width 1 b) (ht : Fintype.card I ≤ 2^t) :
    ∃ δ : Displacements (m+t) H, Register δ w ∧
      ∀ x, δ.which x ≠ none → (parts m t x).1 ≠ zero t := by
  subst m
  obtain ⟨f,hf⟩ := addresses H ht
  let D : Placement H b t := ⟨w,f,hf⟩
  have hd : 256 ∣ (H.q:ℤ) * 2 := by
    have : 256 ∣ H.q*2 := by rwa [mul_comm,← H.size]
    exact_mod_cast this
  refine ⟨D.displacements 1,registered D hd,?_⟩
  intro x hx
  have hl : D.label 1 (parts _ _ x) ≠ none := hx
  obtain ⟨he,hj,_⟩ := D.used hl
  rw [← he]
  exact D.avoids _ hj

theorem layout (H : Hadamard I) (h : 256 ∣ Fintype.card I)
    (size : Fintype.card I ≤ 2^r) (digits : Fintype.card I ≤ 2^(3*l))
    (hr : 4 ≤ r) (ht : Fintype.card I ≤ 2^t) (hn : 4 ≤ n)
    (hw : n+12 = width 1 (l+1)) (htotal : n+t+8 = r+span l)
    (low : 2^((n+t+8)/2+4) ≤ Fintype.card I) :
    Four (Fintype.card I * 2^(n+12+t+2)) := by
  obtain ⟨Q,hq,hc⟩ := prepare n t hn
  obtain ⟨D⟩ := fit H h size digits hr htotal low hc
  obtain ⟨δ,hδ,ha⟩ := place H h D.code hw ht
  let e := Long.swap n 12 t
  apply realize D Q.regular (E := Q.window.edges) Q.window.separate
    (Slice.binary _ inner_binary) (by rw [Window.edges,Slice.at_zero,inner_zero])
    e (Long.paired n 12 t) (Long.fixed n 12 t) hδ
  intro x hx
  obtain ⟨⟨a,z⟩,rfl⟩ := (together (n+12) t).surjective x
  have hnz : a ≠ zero t := by
    simpa only [together,Equiv.coe_fn_mk,parts_join] using ha _ hx
  have he := Q.clear hq a hnz z 0
  change (Seed.raw Q.window.final Q.window.edges (e (join a z))).matrix 0 0 = 0 at he
  rw [Seed.raw_diag,Int.cast_eq_zero] at he
  exact he

end JointLift
end A57.Witness
end
