import A57.Search.Forks

/-!
# The bound of six choices per coordinate

A collision of two ordered pairs of signs has six possible patterns at
each coordinate. Applying the common-neighbour estimate to the relation
between two blocks, then to two pairs of blocks, yields a saving over
using just one block.
-/

set_option autoImplicit false
noncomputable section
namespace A57.Search
open Finset

def value (b : Bool) : ℤ := if b then 1 else -1
def diff (a b : Bool) := value a - value b

abbrev Pattern := {p : (Bool × Bool) × (Bool × Bool) //
  diff p.1.1 p.1.2 = diff p.2.1 p.2.2}

theorem pattern_count : Fintype.card Pattern = 6 := by decide

open scoped Classical
variable {E I J L M Y : Type*}

def Pairs (x : E → I → Bool) (q : E → J → Bool) (z : E → Y) : Prop :=
  ∀ a b c d, z a = z b → z c = z d → q a = q c → q b = q d →
    ∀ i, diff (x a i) (x b i) = diff (x c i) (x d i)

def both {A B : Type*} (x : E → A) (y : E → B) (a : E) := (x a,y a)

variable [Fintype E] [Fintype I] [Fintype J] [Fintype L] [Fintype M]

theorem pattern_bound {Y : Type*} (x : E → (I → Bool) × (I → Bool)) (z : E → Y)
    (h : ∀ a b, z a = z b → ∀ i, diff ((x a).1 i) ((x a).2 i) = diff ((x b).1 i) ((x b).2 i)) :
    (forks x z).card ≤ 6 ^ Fintype.card I := by
  let f (p : ↥(forks x z)) (i : I) : Pattern := by
    refine ⟨((p.val.1.1 i,p.val.1.2 i),(p.val.2.1 i,p.val.2.2 i)),?_⟩
    obtain ⟨a,b,ha,hb,he⟩ := mem_forks.mp p.property
    rw [← ha,← hb]
    exact h a b he i
  have hi : Function.Injective f := by
    intro p q he
    have ht (i : I) := congrArg Subtype.val (congrFun he i)
    change ∀ i, ((p.val.1.1 i,p.val.1.2 i),(p.val.2.1 i,p.val.2.2 i)) =
      ((q.val.1.1 i,q.val.1.2 i),(q.val.2.1 i,q.val.2.2 i)) at ht
    simp only [Prod.mk.injEq] at ht
    exact Subtype.ext (Prod.ext
      (Prod.ext (funext fun i => (ht i).1.1) (funext fun i => (ht i).1.2))
      (Prod.ext (funext fun i => (ht i).2.1) (funext fun i => (ht i).2.2)))
  simpa only [Fintype.card_coe,Fintype.card_fun,pattern_count] using
    Fintype.card_le_of_injective f hi

theorem pair_bound (x : E → I → Bool) (y : E → J → Bool) (z : E → Y)
    (hx : Pairs x y z) (hy : Pairs y x z) :
    2 * (forks (both x y) z).card ≤ 6 ^ Fintype.card I + 6 ^ Fintype.card J := by
  let T := forks (both x y) z
  let f (p : ↥T) := (p.val.1.1,p.val.2.1)
  let g (p : ↥T) := (p.val.1.2,p.val.2.2)
  have hi (p q : ↥T) (hf : f p = f q) (hg : g p = g q) : p = q := by
    apply Subtype.ext
    simp only [f,g,Prod.mk.injEq] at hf hg
    exact Prod.ext (Prod.ext hf.1 hg.1) (Prod.ext hf.2 hg.2)
  have hc := count_forks f g hi
  rw [Fintype.card_coe] at hc
  apply hc.trans
  apply Nat.add_le_add
  · apply pattern_bound
    intro p q he i
    obtain ⟨a,b,ha,hb,h0⟩ := mem_forks.mp p.property
    obtain ⟨c,d,hc,hd,h1⟩ := mem_forks.mp q.property
    simp only [f,g,← ha,← hb,← hc,← hd,both,Prod.mk.injEq] at he ⊢
    exact hx a b c d h0 h1 he.1 he.2 i
  · apply pattern_bound
    intro p q he i
    obtain ⟨a,b,ha,hb,h0⟩ := mem_forks.mp p.property
    obtain ⟨c,d,hc,hd,h1⟩ := mem_forks.mp q.property
    simp only [f,g,← ha,← hb,← hc,← hd,both,Prod.mk.injEq] at he ⊢
    exact hy a b c d h0 h1 he.1 he.2 i

theorem four_bound (x : E → I → Bool) (y : E → J → Bool)
    (z : E → L → Bool) (w : E → M → Bool)
    (hi : ∀ a b, x a = x b → y a = y b → z a = z b → w a = w b → a = b)
    (hx : Pairs x y (both z w)) (hy : Pairs y x (both z w))
    (hz : Pairs z w (both x y)) (hw : Pairs w z (both x y))
    {r : ℕ} (h1 : Fintype.card I = r) (h2 : Fintype.card J = r)
    (h3 : Fintype.card L = r) (h4 : Fintype.card M = r) :
    Fintype.card E ≤ 6^r := by
  have h := count_forks (both x y) (both z w) (fun a b u v =>
    hi a b (congrArg Prod.fst u) (congrArg Prod.snd u) (congrArg Prod.fst v)
      (congrArg Prod.snd v))
  have ha := pair_bound _ _ _ hx hy
  have hb := pair_bound _ _ _ hz hw
  rw [h1,h2] at ha
  rw [h3,h4] at hb
  omega

end A57.Search
end
