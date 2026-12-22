import A57.Twelve.Lists

/-!
# Checking distinct readings along a listed path

List every frequency once, in increasing order of its readings. One
comparison per frequency then shows that all readings differ. The
width of the starting code is a parameter here.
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

abbrev Triple := (ℤ × ℤ) × ℤ

def before (x y : Triple) : Bool :=
  decide (x.1.1 < y.1.1 ∨ (x.1.1 = y.1.1 ∧ (x.1.2 < y.1.2 ∨ (x.1.2 = y.1.2 ∧ x.2 < y.2))))

def rising : List Triple → Bool
  | [] => true
  | [_] => true
  | x :: y :: t => before x y && rising (y :: t)

theorem before_trans {x y z : Triple} (h : before x y = true) (k : before y z = true) :
    before x z = true := by
  simp only [before,decide_eq_true_eq] at *
  omega

theorem before_ne {x y : Triple} (h : before x y = true) : x ≠ y := by
  rintro rfl
  simp only [before,decide_eq_true_eq] at h
  omega

theorem rising_pairwise : ∀ l : List Triple, rising l = true →
    l.Pairwise (fun x y => before x y = true)
  | [], _ => List.Pairwise.nil
  | [_], _ => List.pairwise_singleton _ _
  | x :: y :: t, h => by
    simp only [rising,Bool.and_eq_true] at h
    have ih := rising_pairwise (y :: t) h.2
    refine List.Pairwise.cons ?_ ih
    intro z hz
    rcases List.mem_cons.mp hz with rfl|hz
    · exact h.1
    · exact before_trans h.1 (List.rel_of_pairwise_cons ih hz)

theorem rising_inj {α : Type} [Fintype α] [DecidableEq α] (f : α → Triple) (path : List α)
    (hl : path.length = Fintype.card α) (h : rising (path.map f) = true) :
    Function.Injective f := by
  have hn : (path.map f).Nodup :=
    (rising_pairwise _ h).imp (fun hxy => before_ne hxy)
  have hpn : path.Nodup := List.Nodup.of_map f hn
  have hall : ∀ u, u ∈ path := by
    intro u
    have hc : path.toFinset.card = Fintype.card α := by
      rw [List.toFinset_card_of_nodup hpn,hl]
    have hf := Finset.eq_univ_of_card _ hc
    exact List.mem_toFinset.mp (hf ▸ Finset.mem_univ u)
  intro u v e
  exact List.inj_on_of_nodup_map hn (hall u) (hall v) e

/-- The word with a given number, most significant bit first. -/
def word : (n : ℕ) → ℕ → Word n
  | 0, _ => Word.nil
  | m+1, i => Word.bit (i.testBit m) (word m i)

def unpack (n : ℕ) (path : List (ℕ × X)) : List (Word n × X) :=
  path.map fun p => (word n p.1,p.2)

def pathSeedTest (w : ℤ) (q : ℕ) (L M R : Code n X) (path : List (ℕ × X)) : Bool :=
  let a := wave q L
  let b := wave q M
  let d := fun u => a u - wave q R u
  decide (Legal L ∧ Legal M ∧ Legal R ∧ Loop L ∧ Loop M ∧ Loop R ∧
    (∀ u, a u%2=1 ∧ b u%2=1 ∧ (d u=0 ∨ d u=w ∨ d u= -w) ∧ 2*|a u| < (2:ℤ)^n * (2*q)) ∧
    (unpack n path).length = 2^n * (2*q)) &&
  rising ((unpack n path).map fun u => ((a u,b u),d u))

def pathBaseTest (q : ℕ) (j : X) (L M R : Code n X) (path : List (ℕ × X)) : Bool :=
  let f := amount q j L
  let g := amount q j M
  let d := fun u => wave q L u - wave q R u
  decide (Legal L ∧ Legal M ∧ Legal R ∧ Loop L ∧ Loop R ∧
    (∀ u, g u%2=1 ∧ d u%2=1) ∧
    (unpack n path).length = 2^n * (2*q)) &&
  rising ((unpack n path).map fun u => (TwoLayer.key (f u) (g u) (d u),(0:ℤ)))

theorem pathPrepared {w : ℤ} (hw : Wide w) {L M R : Code n X} {path : List (ℕ × X)}
    (h : pathSeedTest w H.q L M R path = true) : Nonempty (Seed (Word n × X)) := by
  simp only [pathSeedTest,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨hl,hm,hr,hf,hg,hc,ho,hp⟩,hk⟩ := h
  have sz : Fintype.card (Word n × X) = 2^n*(2*H.q) := by
    rw [Fintype.card_prod,Word.card,H.size]
  have hu := rising_inj _ (unpack n path) (hp.trans sz.symm) hk
  apply preparedAt H hw (L := L) (M := M) (R := R)
  simp only [seedTestAt, decide_eq_true_eq]
  exact ⟨hl, hm, hr, hf, hg, hc, ho, fun _ _ e => hu e⟩

theorem pathCertified {L M R : Code n X} {path : List (ℕ × X)}
    (h : pathBaseTest H.q H.unit L M R path = true) : Nonempty (Board (Word n × X)) := by
  simp only [pathBaseTest,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨hl,hm,hr,hf,hc,ho,hp⟩,hk⟩ := h
  have sz : Fintype.card (Word n × X) = 2^n*(2*H.q) := by
    rw [Fintype.card_prod,Word.card,H.size]
  have hu := rising_inj _ (unpack n path) (hp.trans sz.symm) hk
  apply certified H (L := L) (M := M) (R := R)
  simp only [baseTest, decide_eq_true_eq]
  exact ⟨hl, hm, hr, hf, hc, ho, fun _ _ e => hu (congrArg (fun k => (k, (0 : ℤ))) e)⟩

end A57.Twelve
end
