import Witness.ShortBase

/-!
# Unused coordinates of the short construction

The first three or four bits are the initial step. No displacement is
used inside a part on any of the skipped pairs. We may put any number
of these free bits first, including an odd number.
-/
set_option autoImplicit false
noncomputable section
namespace A57.Witness.Short.Start
open Word Signals
variable {n t : ℕ}

def Free (n t : ℕ) (P : Start (n+t)) :=
  ∀ a b c, (parts n t (P.place a b c)).1 = zero t

theorem enough (n t : ℕ) (hn : 4 ≤ n) : ∃ P, Free n t P := by
  induction t using Nat.twoStepInduction with
  | zero =>
    obtain ⟨P⟩ := available n (by omega)
    exact ⟨P,fun _ _ _ => rfl⟩
  | one =>
    obtain ⟨m,rfl⟩ : ∃ m, n = m+1 := ⟨n-1,by omega⟩
    obtain ⟨P⟩ := available m (by omega)
    exact ⟨P.skip,fun _ _ _ => rfl⟩
  | more t ih _ =>
    obtain ⟨P,h⟩ := ih
    refine ⟨P.skip,?_⟩
    intro a b c
    simp only [skip,parts,zero,h a b c]

variable (P : Start (n+t))

theorem free_window (h : Free n t P) (a : Bool) (x y : Word 4) :
    (parts n t (parts (n+t) 6 (P.window.place a x y)).2).1 = zero t := by
  cases x
  rename_i _ x
  cases x
  rename_i _ x
  cases x
  rename_i _ x
  cases x
  rename_i b x
  cases x
  cases y
  rename_i _ y
  cases y
  rename_i _ y
  cases y
  rename_i _ y
  cases y
  rename_i c y
  cases y
  exact h a b c

theorem free_inner (h : Free n t P) (w : Word 15) :
    (parts n t (parts (n+t) 12 ((P.window.view.prepend 4).place w)).2).1 = zero t := by
  obtain ⟨⟨p,q⟩,rfl⟩ := (together 11 4).surjective w
  obtain ⟨a,c,b,x,y,rfl⟩ := packets q
  simp only [together,Equiv.coe_fn_mk,Slice.prepend,parts_join,Window.view,Window.embed_at]
  have eq := Long.drop_join (n := n+t) (m := 8) p
    (bit a (bit (b ^^ top x) (P.window.place c x y)))
  change (parts (n+t) 12 (@join (n+t+8) 4 p (bit a (bit (b ^^ top x) (P.window.place c x y))))).2 = _ at eq
  rw [eq]
  exact P.free_window h c x y

theorem clear (h : Free n t P) (a : Word t) (ha : a ≠ zero t)
    (x : Word (n+12)) (i : Part) :
    (Long.reorder (s := 12) (n := n) (t := t) P.base).raw (join a x) i i = 0 := by
  obtain ⟨⟨b,z⟩,rfl⟩ := (together n 12).surjective x
  change P.base.raw (Long.swap n 12 t (join a (join b z))) i i = 0
  rw [Long.moved]
  have he (w : Word 15) : (P.window.view.prepend 4).place w ≠ join b (join a z) := by
    intro e
    have H := P.free_inner h w
    rw [e,parts_join] at H
    exact ha (by simpa using H)
  change (Seed.raw P.window.final P.window.edges (@join (n+t) 12 b (join a z))).matrix i i = 0
  rw [Seed.raw_diag,Window.edges,Slice.outside _ _ _ he,Int.cast_zero]

theorem supply (w t : ℕ) (h : 16 ≤ w) : ∃ B, Long.supply w t B := by
  obtain ⟨n,rfl⟩ : ∃ n, w = n+12 := ⟨w-12,by omega⟩
  obtain ⟨Q,hq⟩ := enough n t (by omega)
  exact ⟨Long.reorder (s := 12) Q.base,Q.distinct.comp (Long.swap n 12 t).injective,Q.clear hq⟩

end A57.Witness.Short.Start
end
