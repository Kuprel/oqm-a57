import A57.Boundary.Marked

/-!
# Integer tables with a one-step shift

Use all ordered pairs for which the first n walk columns at each mark
jointly span. A table contains the unordered rows, with one more time
step for each mark. The same definition applies to a shell, without
using its graph, a vertex labelling, or the time average.
-/
set_option autoImplicit false
noncomputable section
namespace A57.Boundary
open Matrix Finset SpectralMixing
open scoped Classical

abbrev Times (V : Type*) [Fintype V] := Bool × Fin (Fintype.card V + 1)
abbrev Table (V : Type*) [Fintype V] := Finset (Times V → ℕ)

namespace Views
variable {V : Type*} [Fintype V] {X Y : Type*}

def now (i : Probe V) : Times V := (i.1,i.2.castSucc)
def later (i : Probe V) : Times V := (i.1,i.2.succ)

def Spans (f : X → Times V → ℝ) : Prop :=
  ∀ h : X → ℝ, ∃ c : Probe V → ℝ, ∀ x, ∑ i, c i * f x (now i) = h x

theorem Spans.transfer {f : X → Times V → ℝ} {g : Y → Times V → ℝ}
    (s : Spans f) (e : X ≃ Y) (he : ∀ x, f x = g (e x)) : Spans g := by
  intro h
  obtain ⟨c,hc⟩ := s (fun x => h (e x))
  refine ⟨c,fun y => ?_⟩
  obtain ⟨x,rfl⟩ := e.surjective y
  rw [← he]
  exact hc x

theorem Spans.distinct {f : X → Times V → ℝ} (s : Spans f) :
    Function.Injective f := by
  intro x y h
  obtain ⟨c,hc⟩ := s (fun v => if x = v then 1 else 0)
  have hx := hc x
  rw [h,hc,if_pos rfl] at hx
  by_contra hn
  simp [hn] at hx

theorem Spans.test [Fintype X] {f : X → Times V → ℝ} (s : Spans f)
    (a b : X → ℝ) (h : ∀ i : Probe V, ∑ x, f x (now i) * a x = ∑ x, f x (now i) * b x) :
    a = b := by
  funext u
  obtain ⟨c,hc⟩ := s (fun x => if u = x then 1 else 0)
  have eval (z : X → ℝ) : ∑ i, c i * ∑ x, f x (now i) * z x = z u := by
    simp only [Finset.mul_sum,← mul_assoc]
    rw [sum_comm]
    simp [← Finset.sum_mul,hc]
  exact (eval a).symm.trans ((sum_congr rfl fun i _ => congrArg (c i * ·) (h i)).trans (eval b))

def table [Fintype X] (f : X → Times V → ℝ) : Table V :=
  univ.image fun x i => ⌊f x i⌋₊

def tables [Fintype X] (f : (Bool → X) → X → Times V → ℝ) : Finset (Table V) :=
  (univ.filter fun p => Spans (f p)).image fun p => table (f p)

theorem mem [Fintype X] {f : (Bool → X) → X → Times V → ℝ} {t : Table V} :
    t ∈ tables f ↔ ∃ p, Spans (f p) ∧ table (f p) = t := by
  simp [tables]

theorem transfer [Fintype X] [Fintype Y] (f : (Bool → X) → X → Times V → ℝ)
    (g : (Bool → Y) → Y → Times V → ℝ) (e : X ≃ Y)
    (he : ∀ p x, f p x = g (e ∘ p) (e x)) : tables f ⊆ tables g := by
  intro t ht
  obtain ⟨p,s,rfl⟩ := mem.mp ht
  refine mem.mpr ⟨e ∘ p,s.transfer e (he p),?_⟩
  ext r
  simp only [table,mem_image,mem_univ,true_and]
  constructor
  · rintro ⟨y,rfl⟩
    obtain ⟨x,rfl⟩ := e.surjective y
    exact ⟨x,by rw [he]⟩
  · rintro ⟨x,rfl⟩
    exact ⟨e x,by rw [he]⟩

theorem change [Fintype X] [Fintype Y] (f : (Bool → X) → X → Times V → ℝ)
    (g : (Bool → Y) → Y → Times V → ℝ) (e : X ≃ Y)
    (he : ∀ p x, f p x = g (e ∘ p) (e x)) : tables f = tables g := by
  refine Subset.antisymm (transfer f g e he) (transfer g f e.symm ?_)
  intro p y
  rw [he]
  simp [Function.comp_def]

/-- A fixed way to number integer tables, used only to pick a representative. -/
def numbering (V : Type*) [Fintype V] : Table V ↪ ℕ :=
  let _ := Encodable.ofCountable (Table V)
  Encodable.encode' _

def least (s : Finset (Table V)) : Table V :=
  if hs : s.Nonempty then (s.exists_min_image (numbering V) hs).choose else ∅

theorem least_spec {s : Finset (Table V)} (hs : s.Nonempty) :
    least s ∈ s ∧ ∀ t ∈ s, numbering V (least s) ≤ numbering V t := by
  rw [least,dif_pos hs]
  exact (s.exists_min_image _ hs).choose_spec

end Views
end A57.Boundary
end
