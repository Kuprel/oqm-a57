import Witness.ShortCode
import Witness.Normalized
import Witness.Powers

/-!
# The base on any number of bits from fifteen onwards

The cross signs and the fifteen-bit internal connection set determine
both the graph and the blocks. Each address above the retained pairs
will remain available for a change in the order.
-/
set_option autoImplicit false
noncomputable section
namespace A57.Witness.Short.Start
open Word Signals
variable {n : ℕ} (P : Start n)

def window : Window (n+6) 3 := P.begin.more.more.more

theorem regular : Seed.Normalized P.window.final := by
  refine ⟨Pair.parity _ _,P.window.origin_final,?_⟩
  have h := Pair.growth _ true (Pair.growth _ false (Pair.growth _ false
    (Pair.growth _ false P.bounded)))
  refine ⟨_,h,?_⟩
  have hn := P.positive
  have he : n+6+2+3 = n-1+12 := by omega
  rw [he,pow_add]
  have : (0:ℤ) < 2^(n-1) := by positivity
  norm_num
  linarith

def base : Base (n+12) where
  raw x := (Seed.raw P.window.final P.window.edges x).matrix
  binary x := Seed.raw_binary _ (Slice.binary _ inner_binary) x
  symmetric _ := Seed.symmetric _
  loopless i := by
    rw [Seed.raw_diag,Window.edges,Slice.at_zero,inner_zero,Int.cast_zero]
  spectrum u := Seed.spectrum P.window.final P.window.edges
    (parts (n+8) 4 u).1 (parts (n+8) 4 u).2
  equation u i j := by
    obtain ⟨⟨p,q⟩,rfl⟩ := (together (n+8) 4).surjective u
    simpa only [together,Equiv.coe_fn_mk,parts_join] using!
      Seed.equation P.window.final P.window.edges p q i j
  good u := (P.regular.agreement _ _ _).good

theorem distinct : Function.Injective fun u => (P.base.spectrum u).residue 256 := by
  intro x y he
  obtain ⟨⟨p,q⟩,rfl⟩ := (together (n+8) 4).surjective x
  obtain ⟨⟨p',q'⟩,rfl⟩ := (together (n+8) 4).surjective y
  obtain ⟨hs,hm,ho⟩ := P.regular.read P.window.edges p p' q q' (by
    simpa only [base,together,Equiv.coe_fn_mk,parts_join] using he)
  obtain ⟨rfl,rfl⟩ := P.window.separate p p' q q' hs hm ho
  rfl

theorem available (n : ℕ) (h : 3 ≤ n) : Nonempty (Start n) := by
  obtain ⟨k,rfl⟩ : ∃ k, n = 3+k := ⟨n-3,by omega⟩
  clear h
  induction k using Nat.twoStepInduction with
  | zero => exact ⟨singleStart⟩
  | one => exact ⟨doubleStart⟩
  | more k ih _ =>
    obtain ⟨Q⟩ := ih
    exact ⟨Q.skip⟩

theorem powers (k : ℕ) (hk : 17 ≤ k) : Four (2^k) := by
  obtain ⟨Q⟩ := available (k-14) (by omega)
  rw [show k = k-14+12+2 by omega]
  exact Q.base.four Q.distinct

end A57.Witness.Short.Start
end
