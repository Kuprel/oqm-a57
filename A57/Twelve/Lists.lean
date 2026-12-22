import A57.Twelve.Code

/-!
# Integer checks for direct graphs and starting codes
-/
set_option autoImplicit false
noncomputable section
namespace A57.Twelve
open Finset Matrix
open scoped Classical

open SpectralMixing A57.Witness A57.Witness.Word A57.Witness.Double
open A57.TwoLayer
variable {X : Type} [Fintype X] [DecidableEq X]

open Code
variable {n : ℕ} (H : Hadamard X)

def baseTest (q : ℕ) (j : X) (L M R : Code n X) : Bool :=
  let f := amount q j L
  let g := amount q j M
  let d := fun u => wave q L u - wave q R u
  let keys := fun u => TwoLayer.key (f u) (g u) (d u)
  decide (Legal L ∧ Legal M ∧ Legal R ∧ Loop L ∧ Loop R ∧
    (∀ u, g u%2=1 ∧ d u%2=1) ∧
    (∀ u v, keys u = keys v → u=v))

def seedTestAt (w : ℤ) (q : ℕ) (L M R : Code n X) : Bool :=
  let a := wave q L
  let b := wave q M
  let d := fun u => a u - wave q R u
  let keys := fun u => ((a u,b u),d u)
  decide (Legal L ∧ Legal M ∧ Legal R ∧ Loop L ∧ Loop M ∧ Loop R ∧
    (∀ u, a u%2=1 ∧ b u%2=1 ∧ (d u = 0 ∨ d u = w ∨ d u = -w) ∧ 2*|a u| < (2:ℤ)^n * (2*q)) ∧
    (∀ u v, keys u = keys v → u=v))

/-- The twelve-column tables use width six. -/
abbrev seedTest (q : ℕ) (L M R : Code n X) := seedTestAt 6 q L M R

theorem certified {L M R : Code n X} (h : baseTest H.q H.unit L M R = true) :
    Nonempty (Board (Word n × X)) := by
  simp only [baseTest,decide_eq_true_eq] at h
  obtain ⟨hl,hm,hr,hf,hc,ho,hu⟩ := h
  have bit (T : Code n X) (x y) : Bit (edges H T x y) := by
    unfold edges TwoLayer.indicator
    split <;> simp [Bit]
  exact ⟨{
    F := frame H n
    f := edges H L
    g := edges H M
    d := fun x y => edges H R x y-edges H L x y
    binary := fun x y => ⟨bit L x y,bit M x y,by simpa using bit R x y⟩
    loop := fun x => ⟨closed H hf x,by rw [closed H hf,closed H hc]; rfl⟩
    sym := ⟨edge_sym H L,edge_sym H M,diff_sym H L R⟩
    a := amount H.q H.unit L
    b := amount H.q H.unit M
    h := fun u => wave H.q L u-wave H.q R u
    action := ⟨action_edges H hl,action_edges H hm,action_diff H hl hr⟩
    odd := ho
    unique := fun _ _ => hu _ _
  }⟩

theorem preparedAt {w : ℤ} (hw : Wide w) {L M R : Code n X}
    (h : seedTestAt w H.q L M R = true) :
    Nonempty (Seed (Word n × X)) := by
  simp only [seedTestAt,decide_eq_true_eq] at h
  obtain ⟨hl,hm,hr,hf,hg,hc,ho,hu⟩ := h
  have sz : Fintype.card (Word n × X) = 2^n*(2*H.q) := by
    rw [Fintype.card_prod,Word.card,H.size]
  exact ⟨{
    F := frame H n
    S := raw H L
    T := raw H M
    D := fun x y => edges H R x y-edges H L x y
    signs := fun x y => ⟨Code.sign H hl x y,Code.sign H hm x y⟩
    sym := ⟨symmetric H L,symmetric H M,diff_sym H L R⟩
    toggle := toggle H hl
    loop := fun x => ⟨Code.diag H hf x,Code.diag H hg x,by rw [closed H hf,closed H hc]; rfl⟩
    a := wave H.q L
    b := wave H.q M
    h := fun u => wave H.q L u-wave H.q R u
    action := ⟨action H L,action H M,action_diff H hl hr⟩
    even := by rw [sz]; exact Even.mul_left ⟨H.q,by omega⟩ _
    width := w
    allowed := hw
    small := fun u => (ho u).2.2.1
    bound := fun u => by rw [sz]; exact_mod_cast (ho u).2.2.2
    odd := fun u => ⟨(ho u).1,(ho u).2.1⟩
    unique := fun _ _ => hu _ _
  }⟩

theorem prepared {L M R : Code n X} (h : seedTest H.q L M R = true) :
    Nonempty (Seed (Word n × X)) :=
  preparedAt H (w := 6) (by norm_num [Wide]) h

end A57.Twelve
end
