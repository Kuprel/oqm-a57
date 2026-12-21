import A57.Spin.Scales

/-!
# Combining the Walsh and column requests in one disjoint family
-/
set_option autoImplicit false
noncomputable section
namespace A57.Spin
open Finset Matrix
open scoped Classical

open A57.Witness A57.Witness.Word A57.Witness.Double A57.Witness.Many
variable {t g l : ℕ}

abbrev Control (t : ℕ) := Option (Chunk ⊕ Port t)

theorem controls (hl : 40+2*t ≤ l) :
    ∃ e : Dir l → Control t, Function.Surjective e := by
  have hh : Fintype.card (Control t) ≤ Fintype.card (Dir l) := by
    simp only [Control,Chunk,Port,Dir,Fintype.card_option,Fintype.card_sum,
      Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]
    omega
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le hh
  exact ⟨Function.invFun f,Function.invFun_surjective f.injective⟩

namespace ArrayData
variable (A : ArrayData t g)

abbrev Tag := Probe g ⊕ (Σ j : Port t, Local A.G j × Position g)

def requests : A.Tag → Request g
  | .inl p => probe A.big p
  | .inr ⟨j,k⟩ => (A.page j).request k

theorem count : Fintype.card A.Tag ≤ 2^(4*g) := by
  have hg := A.big
  have ht := A.many
  have hu : g < 2^g := Nat.lt_pow_self (by decide)
  have hw : 40+2*t ≤ 2^(g+1) := by rw [pow_succ]; omega
  have hv : g+2 ≤ 2^(g+1) := by rw [pow_succ]; omega
  have h : (∑ j : Port t, A.G.h j.1 * (g+2)) ≤ (2*t)*(2^g*(g+2)) := by
    refine (sum_le_sum (fun j _ => Nat.mul_le_mul_right (g+2) (A.size j.1))).trans ?_
    simp only [sum_const,card_univ,Port,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,
      smul_eq_mul]
    rw [mul_comm t]
  simp only [Tag,Probe,Local,Position,Chunk,Fintype.card_sum,Fintype.card_sigma,
    Fintype.card_prod,Fintype.card_option,Fintype.card_fin,Fintype.card_bool]
  calc
    _ ≤ 40*(2+g) + (2*t)*(2^g*(g+2)) := Nat.add_le_add_left h _
    _ ≤ (40+2*t)*2^g*(g+2) := by
      have hb : 1 ≤ (2:ℕ)^g := by omega
      nlinarith [Nat.mul_le_mul_right (g+2) hb]
    _ ≤ (2^(g+1))*2^g*2^(g+1) := Nat.mul_le_mul (Nat.mul_le_mul_right _ hw) hv
    _ ≤ _ := by rw [← pow_add,← pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)

abbrev Table := Book A.requests

def table : A.Table := Classical.choice (fill _ (by have := A.big; omega) A.count)

def probes (B : A.Table) : Output (probe A.big) := B.output.pull Sum.inl

def assignment (B : A.Table) : A.Assignment :=
  fun j => B.output.pull (fun k => Sum.inr ⟨j,k⟩)

def correction (B : A.Table) (q : Space g) (x : A.G.Label) : Control t → ℤ
  | none => 0
  | some (.inl i) => Probe.record (A.probes B) q i
  | some (.inr j) => A.digitAt (A.assignment B) q x j

theorem correction_zero (B : A.Table) (i : Control t) :
    A.correction B (zero _) A.G.unit i = 0 := by
  rcases i with _|(_|_)
  · rfl
  · exact Probe.record_zero _ _
  · exact A.at_zero _ _

theorem correction_dvd (B : A.Table) (q : Space g) (x : A.G.Label) (i : Control t) :
    (2:ℤ)^(5*g) ∣ A.correction B q x i := by
  rcases i with _|(_|_)
  · exact dvd_zero _
  · exact Probe.record_dvd _ _ _
  · exact A.high_scale _ _ _ _

theorem correction_read (B : A.Table) {q r : Space g} {x y : A.G.Label}
    (he : ∀ i, |A.correction B q x i| = |A.correction B r y i|) : q = r ∧ x=y :=
  ⟨Probe.read (A.probes B) (fun i => he (some (.inl i))),
    A.resolution (A.assignment B) q r x y (fun j => he (some (.inr j)))⟩

end ArrayData

end A57.Spin
end
