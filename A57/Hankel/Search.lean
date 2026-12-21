import A57.Hankel.Layouts

/-!
# Evaluate the residue count at the first nonsingular split

Try the most balanced lengths first. This keeps the rectangular search
for samples small when several choices are available. Only one search
for the supports is performed per word.
-/
set_option autoImplicit false
namespace A57.Hankel
open Matrix Finset A57.Boundary SpectralMixing.Layers.Exact
variable {V : Type*} [Fintype V] [LinearOrder V]

def splits (n : ℕ) : List ℕ :=
  (List.range (n+1)).mergeSort (fun i j => decide (max i (n-i) ≤ max j (n-j)))

def choose (e : V ≃ Fin (Fintype.card V)) (w : Word V) :=
  (splits (Fintype.card V)).find? (fun k => decide (exactDet (form w (layout e k) false) ≠ 0))

def run (e : V ≃ Fin (Fintype.card V)) (w : Word V) : ℕ :=
  match choose e w with
  | some k => count w (layout e k)
  | none => 0

theorem choose_some {e : V ≃ Fin (Fintype.card V)} {w : Word V} {k : ℕ}
    (hk : choose e w = some k) : (form w (layout e k) false).det ≠ 0 := by
  unfold choose at hk
  simpa [exactDet_eq] using List.find?_some hk

theorem choose_none {e : V ≃ Fin (Fintype.card V)} {w : Word V}
    (hz : choose e w = none) : top w = 0 := by
  by_contra h
  obtain ⟨k,hk,hd⟩ := short_pivot e (Nat.pos_of_ne_zero h)
  unfold choose at hz
  apply (List.find?_eq_none.mp hz) k
  · simpa [splits] using hk
  · simp [exactDet_eq,hd]

theorem run_eq (e : V ≃ Fin (Fintype.card V)) (w : Word V) : run e w = top w := by
  unfold run
  split
  next k hk => exact (at_pivot (choose_some hk)).symm
  next hz => exact (choose_none hz).symm

def index (n : ℕ) := finCongr (Fintype.card_fin n).symm

def evaluate {n : ℕ} (w : Word (Fin n)) := run (index n) w

def total (n : ℕ) := ∑ w : Word (Fin n), evaluate w

theorem evaluate_eq {n : ℕ} (w : Word (Fin n)) :
    evaluate w = Boundary.multiplicity w := (run_eq _ _).trans (top_eq w)

theorem total_eq (n : ℕ) : total n = Boundary.number (Fin n) :=
  sum_congr rfl fun w _ => evaluate_eq w

end A57.Hankel
