import Witness.Long
import Witness.Orders

/-!
# Putting the unused coordinates first

Permute whole groups of coordinates in both domains of the transform.
The construction needs only the number of available addresses.
-/
set_option autoImplicit false
noncomputable section
namespace A57.Witness.Long
open Word Finset
variable {n t s : ℕ}

def rotate (n s t : ℕ) (x : Word (n+s+t)) : Word (n+t+s) :=
  let p := parts (n+s) t x
  let q := parts n s p.2
  join q.1 (join p.1 q.2)

theorem inverse (n s t : ℕ) (x : Word (n+s+t)) :
    rotate n t s (rotate n s t x) = x := by
  simp only [rotate,parts_join,whole]

def swap (n s t : ℕ) : Word (n+s+t) ≃ Word (n+t+s) where
  toFun := rotate n s t
  invFun := rotate n t s
  left_inv := inverse _ _ _
  right_inv := inverse _ _ _

theorem moved (a : Word t) (b : Word s) (x : Word n) :
    swap n s t (join a (join b x)) = join b (join a x) := by
  simp [swap,rotate]

theorem fixed (n s t : ℕ) : swap n s t (zero (n+s+t)) = zero (n+t+s) := by
  simp only [swap,Equiv.coe_fn_mk,rotate,parts_zero,Signals.join_zero]

theorem paired (n s t : ℕ) (u x : Word (n+s+t)) :
    char (swap n s t u) (swap n s t x) = char u x := by
  obtain ⟨⟨a,y⟩,rfl⟩ := (together (n+s) t).surjective x
  obtain ⟨⟨b,z⟩,rfl⟩ := (together n s).surjective y
  change char (swap n s t u) (swap n s t (join a (join b z))) = char u (join a (join b z))
  rw [moved,char_join,char_join,char_join,char_join]
  simp only [swap,Equiv.coe_fn_mk,rotate,parts_join]
  ring

def reorder (B : Base (n+t+s)) : Base (n+s+t) where
  raw x := B.raw (swap n s t x)
  binary _ := B.binary _
  symmetric _ := B.symmetric _
  loopless i := by rw [fixed,B.loopless]
  spectrum u := B.spectrum (swap n s t u)
  equation u i j := by
    rw [← B.equation,← Equiv.sum_comp (swap n s t)
      (fun x => (char (swap n s t u) x:ℝ) * B.raw x i j)]
    simp only [paired]
  good _ := B.good _

theorem outside (B : Base (n+t+22)) (h : ready B) (hn : 0 < n)
    (a : Word t) (ha : a ≠ zero t) (x : Word (n+22)) (i : Part) :
    (reorder (s := 22) (n := n) (t := t) B).raw (join a x) i i = 0 := by
  obtain ⟨⟨b,z⟩,rfl⟩ := (together n 22).surjective x
  change B.raw (swap n 22 t (join a (join b z))) i i = 0
  rw [moved]
  apply h.2
  rw [parts_join]
  exact fun e => ha (no_prefix a z hn e)

def supply (w t : ℕ) (B : Base (w+t)) : Prop :=
  (Function.Injective fun u => (B.spectrum u).residue 256) ∧
  ∀ a : Word t, a ≠ zero t → ∀ x i, B.raw (join a x) i i = 0

theorem reservoir (n t k : ℕ) (hn : 0 < n) (he : Signals.inner k = n+t) :
    ∃ B, supply (n+22) t B := by
  have hc : ∃ B : Base (n+t+22), ready B := he ▸ constructed k
  obtain ⟨B,h⟩ := hc
  exact ⟨reorder (s := 22) B,h.1.comp (swap n 22 t).injective,outside B h hn⟩

theorem available (w t k : ℕ) (hw : 23 ≤ w) (he : 25+2*k = w+t) :
    ∃ B, supply w t B := by
  obtain ⟨n,rfl⟩ : ∃ n, w = n+22 := ⟨w-22,by omega⟩
  exact reservoir n t k (by omega) (by unfold Signals.inner; omega)

end A57.Witness.Long
end
