import A57.TwoLayer.Edges

/-!
# Closing a starting table with one new bit

In the second block the two tables change places. The first table gets
the block 2I - T and the second gets S - 2I. With s the sign of the new
frequency, the half-eigenvalues become a - s(b-1) and b + s(a-1). The
last reversal is the identity in the second block of the difference
table. The key gives the second entry only up to sign. The odd shifts
exclude the wrong sign, so the blocks are distinct for every table.
-/
set_option autoImplicit false
noncomputable section
namespace A57.TwoLayer
open Finset Matrix
open scoped Classical

open SpectralMixing A57.Witness A57.Witness.Word A57.Witness.Double
variable {X : Type} [Fintype X] [DecidableEq X]

open A57.Witness.Signals

abbrev Coin := Word 1

def side (c : Bool) : Coin := bit c nil

theorem sides (w : Coin) : ∃ c, w = side c := by
  cases w with | bit c w =>
    cases w
    exact ⟨c,rfl⟩

theorem coin_sum (f : Coin → ℤ) (c : Bool) :
    fourier f (side c) = f (side false) + pm c*f (side true) := by
  simp only [side,Word.split]
  simp only [fourier,sum_zero,char]
  cases c <;> simp [sign,pm]

/-- Coefficients of the first table, the second table and the identity
in the two blocks of the folded first table. -/
def foldS : Coin → ℤ × ℤ × ℤ
  | bit c nil => if c then (0,-1,2) else (1,0,0)

/-- The same coefficients for the folded second table. -/
def foldT : Coin → ℤ × ℤ × ℤ
  | bit c nil => if c then (1,0,-2) else (0,1,0)

def blend (k : ℤ × ℤ × ℤ) (S T : Table X) : Table X :=
  fun x y => k.1*S x y+k.2.1*T x y+(if x=y then k.2.2 else 0)

def foldA : Bool → ℤ → ℤ → ℤ
  | false, x, y => x-y+1
  | true, x, y => x+y-1

def foldB : Bool → ℤ → ℤ → ℤ
  | false, x, y => y+x-1
  | true, x, y => y-x+1

def halfA (a b : X → ℤ) : Coin × X → ℤ
  | (bit c nil,u) => foldA c (a u) (b u)

def halfB (a b : X → ℤ) : Coin × X → ℤ
  | (bit c nil,u) => foldB c (a u) (b u)

omit [Fintype X] [DecidableEq X] in
@[simp] theorem halfA_side (a b : X → ℤ) (c : Bool) (u : X) :
    halfA a b (side c,u) = foldA c (a u) (b u) := rfl

omit [Fintype X] [DecidableEq X] in
@[simp] theorem halfB_side (a b : X → ℤ) (c : Bool) (u : X) :
    halfB a b (side c,u) = foldB c (a u) (b u) := rfl

theorem foldS_sum (c : Bool) (x y : ℤ) :
    fourier (fun z => (foldS z).1*(2*x)+(foldS z).2.1*(2*y)+(foldS z).2.2) (side c) =
      2*foldA c x y := by
  rw [coin_sum]
  cases c <;> simp [foldS,side,foldA,pm] <;> ring

theorem foldT_sum (c : Bool) (x y : ℤ) :
    fourier (fun z => (foldT z).1*(2*x)+(foldT z).2.1*(2*y)+(foldT z).2.2) (side c) =
      2*foldB c x y := by
  rw [coin_sum]
  cases c <;> simp [foldT,side,foldB,pm] <;> ring

variable {F : Frame X} {S T : Table X} {a b : X → ℤ}

theorem Reads.blend (hS : Reads F S (fun u => 2*a u)) (hT : Reads F T (fun u => 2*b u))
    (k : ℤ × ℤ × ℤ) :
    Reads F (A57.TwoLayer.blend k S T) (fun u => k.1*(2*a u)+k.2.1*(2*b u)+k.2.2) :=
  ((hS.scale k.1).plus (hT.scale k.2.1)).plus (Reads.diagonal F k.2.2)

theorem Reads.foldedS (hS : Reads F S (fun u => 2*a u)) (hT : Reads F T (fun u => 2*b u)) :
    Reads (F.extend 1) (shift fun z => A57.TwoLayer.blend (foldS z) S T)
      (fun u => 2*halfA a b u) := by
  refine (Reads.shifted (fun z => A57.TwoLayer.blend (foldS z) S T)
    (fun z u => (foldS z).1*(2*a u)+(foldS z).2.1*(2*b u)+(foldS z).2.2)
    (fun z => hS.blend hT (foldS z))).congr ?_
  rintro ⟨w,u⟩
  obtain ⟨c,rfl⟩ := sides w
  exact foldS_sum c (a u) (b u)

theorem Reads.foldedT (hS : Reads F S (fun u => 2*a u)) (hT : Reads F T (fun u => 2*b u)) :
    Reads (F.extend 1) (shift fun z => A57.TwoLayer.blend (foldT z) S T)
      (fun u => 2*halfB a b u) := by
  refine (Reads.shifted (fun z => A57.TwoLayer.blend (foldT z) S T)
    (fun z u => (foldT z).1*(2*a u)+(foldT z).2.1*(2*b u)+(foldT z).2.2)
    (fun z => hS.blend hT (foldT z))).congr ?_
  rintro ⟨w,u⟩
  obtain ⟨c,rfl⟩ := sides w
  exact foldT_sum c (a u) (b u)

theorem side_value (c : Bool) : char (side c) (side true) = pm c := by
  cases c <;> decide

theorem flips (w : Coin) : Possible (char w (side true)) := by
  obtain ⟨c,rfl⟩ := sides w
  rw [side_value]
  cases c <;> simp [Possible,pm]

def foldBoost (F : Frame X) (u : Coin × X) : ℤ :=
  if u=(F.extend 1).origin then (Fintype.card X:ℤ) else 0

theorem two_card (X : Type) [Fintype X] :
    Fintype.card (Coin × X) = 2*Fintype.card X := by
  rw [Fintype.card_prod,Word.card]
  rfl

theorem Reads.indicate1 {S : Table (Coin × X)} {a : Coin × X → ℤ}
    (h : Reads (F.extend 1) S (fun u => 2*a u)) (hs : ∀ x y, |S x y| = 1) :
    Reads (F.extend 1) (fun x y => indicator (S x y)) (fun u => foldBoost F u - a u) := by
  refine Reads.indicator_of_size (Fintype.card X : ℤ) ?_ h hs
  rw [two_card, Nat.cast_mul, Nat.cast_ofNat]

omit [Fintype X] in
theorem blend_sym (hS : Sym S) (hT : Sym T) (k : ℤ × ℤ × ℤ) : Sym (blend k S T) := by
  intro x y
  simp only [blend,hS x y,hT x y,eq_comm (a := x) (b := y)]

omit [Fintype X] in
theorem foldS_abs (hs : ∀ x y, |S x y| = 1 ∧ |T x y| = 1)
    (hl : ∀ x, S x x = 1 ∧ T x x = 1) (z : Coin) (x y : X) :
    |blend (foldS z) S T x y| = 1 := by
  obtain ⟨c,rfl⟩ := sides z
  have h1 := (hs x y).1
  have h2 := (hs x y).2
  by_cases e : x = y
  · subst y
    cases c <;> simp [blend,foldS,side,(hl x).1,(hl x).2]
  · cases c <;> simp [blend,foldS,side,e,h1,h2]

omit [Fintype X] in
theorem foldT_abs (hs : ∀ x y, |S x y| = 1 ∧ |T x y| = 1)
    (hl : ∀ x, S x x = 1 ∧ T x x = 1) (z : Coin) (x y : X) :
    |blend (foldT z) S T x y| = 1 := by
  obtain ⟨c,rfl⟩ := sides z
  have h1 := (hs x y).1
  have h2 := (hs x y).2
  by_cases e : x = y
  · subst y
    cases c <;> simp [blend,foldT,side,(hl x).1,(hl x).2]
  · cases c <;> simp [blend,foldT,side,e,h1,h2]

namespace Seed
variable (P : Seed X)

def foldedS : Table (Coin × X) := shift fun z => blend (foldS z) P.S P.T
def foldedT : Table (Coin × X) := shift fun z => blend (foldT z) P.S P.T
def foldDiff (x y : Coin × X) : ℤ := shift (carry P.D) x y + shift (deltaAt (side true)) x y

theorem folded_signs (x y : Coin × X) : |P.foldedS x y| = 1 ∧ |P.foldedT x y| = 1 :=
  ⟨foldS_abs P.signs (fun x => ⟨(P.loop x).1,(P.loop x).2.1⟩) _ _ _,
   foldT_abs P.signs (fun x => ⟨(P.loop x).1,(P.loop x).2.1⟩) _ _ _⟩

theorem folded_loop (x : Coin × X) : P.foldedS x x = 1 := by
  have hp : foldS (Word.zero 1) = (1,0,0) := rfl
  simp [foldedS,shift,blend,hp,(P.loop _).1]

theorem folded_sym : Sym P.foldedS ∧ Sym P.foldedT :=
  ⟨Sym.shifted fun _ => blend_sym P.sym.1 P.sym.2.1 _,
   Sym.shifted fun _ => blend_sym P.sym.1 P.sym.2.1 _⟩

theorem foldDiff_loop (x : Coin × X) : P.foldDiff x x = 0 := by
  have hn : Word.zero 1 ≠ side true := by decide
  simp [foldDiff,shift,carry,deltaAt,hn,(P.loop _).2.2]

theorem foldDiff_toggle (x y : Coin × X) :
    P.foldDiff x y = 0 ∨ P.foldDiff x y = P.foldedS x y := by
  by_cases e : x.2=y.2 ∧ Word.add x.1 y.1=side true
  · obtain ⟨he,hw⟩ := e
    have hp : foldS (side true) = (0,-1,2) := rfl
    have hz : side true ≠ Word.zero 1 := by decide
    right
    simp [foldDiff,foldedS,shift,carry,blend,deltaAt,hw,he,hp,hz,(P.loop _).2.1]
  · have hd : shift (deltaAt (side true)) x y = 0 := by
      by_cases he : x.2=y.2
      · have hn : Word.add x.1 y.1 ≠ side true := fun r => e ⟨he,r⟩
        simp [shift,deltaAt,hn]
      · simp [shift,deltaAt,he]
    have hc : P.foldDiff x y = shift (carry P.D) x y := by
      simp [foldDiff,hd]
    rw [hc]
    by_cases ez : Word.add x.1 y.1 = Word.zero 1
    · have hp : foldS (Word.zero 1) = (1,0,0) := rfl
      simpa [foldedS,shift,carry,blend,ez,hp] using P.toggle x.2 y.2
    · simp [shift,carry,ez]

theorem foldDiff_sym : Sym P.foldDiff := by
  intro x y
  simp only [foldDiff,shift,carry,deltaAt,P.sym.2.2 x.2 y.2,Word.comm x.1 y.1,
    eq_comm (a:=x.2) (b:=y.2)]

def foldFirst (u : Coin × X) := foldBoost P.F u - halfA P.a P.b u
def foldSecond (u : Coin × X) := foldBoost P.F u - halfB P.a P.b u
def foldGap (u : Coin × X) := P.h u.2 + char u.1 (side true)

theorem foldBoost_even (u : Coin × X) : foldBoost P.F u%2=0 := by
  obtain ⟨t,ht⟩ := P.even
  unfold foldBoost
  split_ifs <;> omega

theorem foldBoost_cases (c : Bool) (x : X) :
    foldBoost P.F (side c,x) = 0 ∨
      (foldBoost P.F (side c,x) = (Fintype.card X:ℤ) ∧ c = false ∧ x = P.F.origin) := by
  unfold foldBoost
  split_ifs with h
  · have h1 : side c = Word.zero 1 := congrArg Prod.fst h
    have h2 : x = P.F.origin := congrArg Prod.snd h
    refine Or.inr ⟨rfl,?_,h2⟩
    cases c
    · rfl
    · exact absurd h1 (by decide)
  · exact Or.inl rfl

theorem half_odd (u : Coin × X) :
    halfA P.a P.b u%2=1 ∧ halfB P.a P.b u%2=1 := by
  obtain ⟨w,x⟩ := u
  obtain ⟨c,rfl⟩ := sides w
  have h := P.odd x
  rw [halfA_side,halfB_side]
  cases c <;> simp only [foldA,foldB] <;> omega

theorem odd_fold (u : Coin × X) :
    P.foldFirst u%2=1 ∧ P.foldSecond u%2=1 ∧ P.foldGap u%2=1 := by
  have hh := (range P.allowed (P.small u.2) (flips u.1)).1
  have hm := P.foldBoost_even u
  have ho := P.half_odd u
  unfold foldFirst foldSecond foldGap
  omega

/-- With the new bit known, the two entries of the key return the two
old half-eigenvalues. A wrong sign of the second entry would make an
even number equal to an odd one. The origin differs from every other
frequency by the size of the label set. -/
theorem fold_core {c : Bool} {x y : X}
    (ha : P.foldFirst (side c,x) = P.foldFirst (side c,y))
    (hb : P.foldSecond (side c,x) = P.foldSecond (side c,y) ∨ P.foldSecond (side c,x) = -P.foldSecond (side c,y)) :
    P.a x = P.a y ∧ P.b x = P.b y := by
  have ox := P.odd x
  have oy := P.odd y
  have bx := P.bound x
  have bz := P.bound y
  have ax := abs_le.mp (le_refl |P.a x|)
  have ay := abs_le.mp (le_refl |P.a y|)
  obtain ⟨t,ht⟩ := P.even
  simp only [foldFirst,foldSecond,halfA_side,halfB_side] at ha hb
  rcases P.foldBoost_cases c x with tx|⟨tx,hc,hx⟩
  · rcases P.foldBoost_cases c y with ty|⟨ty,hc,hy⟩
    · rw [tx,ty] at ha hb
      cases c <;> simp only [foldA,foldB] at ha hb <;> omega
    · subst hc
      rw [tx,ty] at ha hb
      simp only [foldA,foldB] at ha hb
      omega
  · rcases P.foldBoost_cases c y with ty|⟨ty,_,hy⟩
    · subst hc
      rw [tx,ty] at ha hb
      simp only [foldA,foldB] at ha hb
      omega
    · rw [hx,hy]
      exact ⟨rfl,rfl⟩

theorem fold_injective : Function.Injective
    fun u => TwoLayer.key (P.foldFirst u) (P.foldSecond u) (P.foldGap u) := by
  rintro ⟨z,x⟩ ⟨w,y⟩ h
  obtain ⟨c,rfl⟩ := sides z
  obtain ⟨e,rfl⟩ := sides w
  obtain ⟨ha,hb,hd,hp⟩ := open_key P.allowed
    (P.odd_fold (side c,x)).1 (P.odd_fold (side c,x)).2.1 (P.small x) (flips (side c))
    (P.odd_fold (side e,y)).1 (P.odd_fold (side e,y)).2.1 (P.small y) (flips (side e)) h
  rw [side_value,side_value] at hp
  have hc : c = e := by
    cases c <;> cases e <;> first | rfl | exact absurd hp (by decide)
  subst hc
  obtain ⟨h1,h2⟩ := P.fold_core ha hb
  exact Prod.ext rfl (P.unique (Prod.ext (Prod.ext h1 h2) hd))

/-- The graph on four copies of the labels. -/
def fold : Board (Coin × X) where
  F := P.F.extend 1
  f x y := indicator (P.foldedS x y)
  g x y := indicator (P.foldedT x y)
  d := P.foldDiff
  binary x y := ⟨by unfold indicator; split <;> simp [Bit],
    by unfold indicator; split <;> simp [Bit],
    TwoLayer.binary (P.folded_signs x y).1 (P.foldDiff_toggle x y)⟩
  loop x := ⟨by simp [indicator,P.folded_loop x],P.foldDiff_loop x⟩
  sym := ⟨fun x y => congrArg indicator (P.folded_sym.1 x y),
    fun x y => congrArg indicator (P.folded_sym.2 x y),P.foldDiff_sym⟩
  a := P.foldFirst
  b := P.foldSecond
  h := P.foldGap
  action := ⟨Reads.indicate1 (F:=P.F) (P.action.1.foldedS P.action.2.1)
      (fun x y => (P.folded_signs x y).1),
    Reads.indicate1 (F:=P.F) (P.action.1.foldedT P.action.2.1)
      (fun x y => (P.folded_signs x y).2),
    (Reads.carry (n := 1) P.action.2.2).plus (Reads.tip P.F (side true))⟩
  odd u := (P.odd_fold u).2
  unique := P.fold_injective

end Seed

end A57.TwoLayer
end
