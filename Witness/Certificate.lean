import Witness.Packed

/-!
# Certifying all the blocks with a bounded computation

A successful leaf sets one bit determined by the centered quartic and its
translation. The tag function is arbitrary. Overlap or any failed check
returns zero. Success proves injectivity of the quartic data, regardless
of how the tags were chosen.
-/
set_option autoImplicit false
namespace A57.Witness
open Word
variable {n : ℕ}

def collect (tag : Block.Key → ℕ) : {n : ℕ} → (Word n → Block) → ℕ
  | 0, f => leaf tag (f .nil)
  | _+1, f =>
    combine (collect tag (fun x => f (.bit false x))) (collect tag (fun x => f (.bit true x)))

theorem combine_ne {a b : ℕ} (h : combine a b ≠ 0) :
    (a ≠ 0 ∧ b ≠ 0 ∧ a &&& b = 0) ∧ combine a b = a ||| b := by
  unfold combine at *
  split at h
  · rename_i hs
    exact ⟨hs, if_pos hs⟩
  · exact (h rfl).elim

theorem collect_sound (t : Block.Key → ℕ) (f : Word n → Block) (h : collect t f ≠ 0) :
    (∀ x, (f x).Good) ∧ Function.Injective (fun x => (f x).key) ∧
    ∀ x, Nat.testBit (collect t f) (t (f x).key) = true := by
  induction n with
  | zero =>
    have hg : (f nil).Good := by
      by_contra hb
      exact h (by simp [collect,leaf,hb])
    refine ⟨fun x => by cases x; exact hg,?_,?_⟩
    · intro x y _
      cases x; cases y; rfl
    · intro x
      cases x
      simp [collect,leaf,hg,Nat.shiftLeft_eq]
  | succ n ih =>
    let g := fun x : Word n => f (.bit false x)
    let k := fun x : Word n => f (.bit true x)
    obtain ⟨⟨ha,hb,hd⟩,hu⟩ := combine_ne (a := collect t g) (b := collect t k) h
    obtain ⟨ag,ai,atg⟩ := ih g ha
    obtain ⟨bg,bi,btg⟩ := ih k hb
    have diff (x y : Word n) (he : (g x).key = (k y).key) : False := by
      have he' := atg x
      rw [he] at he'
      have hz := congrArg (fun w => Nat.testBit w (t (k y).key)) hd
      simp [Nat.testBit_and,he',btg y] at hz
    refine ⟨?_,?_,?_⟩
    · intro u
      cases u
      rename_i b x
      cases b
      · exact ag x
      · exact bg x
    · intro u v he
      cases u
      rename_i b x
      cases v
      rename_i c y
      cases b <;> cases c
      · exact congrArg (bit false) (ai he)
      · exact (diff x y he).elim
      · exact (diff y x he.symm).elim
      · exact congrArg (bit true) (bi he)
    · change collect t f = collect t g ||| collect t k at hu
      intro x
      rw [hu,Nat.testBit_or]
      cases x with
      | bit b x =>
        cases b
        · exact Bool.or_eq_true_iff.mpr (Or.inl (atg x))
        · exact Bool.or_eq_true_iff.mpr (Or.inr (btg x))

theorem split_pack {f : Word (n+1) → ℤ} (h : InRange f) :
    (pack f).toNat % base n = (pack fun x => f (.bit false x)).toNat ∧
    (pack f).toNat / base n = (pack fun x => f (.bit true x)).toNat := by
  let a := pack fun x => f (.bit false x)
  let b := pack fun x => f (.bit true x)
  have ha : 0 ≤ a ∧ a < (base n : ℤ) := pack_bounds (h.branch false)
  have hb : 0 ≤ b ∧ b < (base n : ℤ) := pack_bounds (h.branch true)
  have h0 : (pack f).toNat = a.toNat + b.toNat * base n := by
    apply Nat.cast_injective (R := ℤ)
    rw [Int.toNat_of_nonneg (pack_bounds h).1,Nat.cast_add,Nat.cast_mul,
      Int.toNat_of_nonneg ha.1,Int.toNat_of_nonneg hb.1]
    rfl
  have hl : a.toNat < base n := by omega
  rw [h0,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt hl,
    Nat.add_mul_div_right _ _ (radix_pos n),Nat.div_eq_of_lt hl,zero_add]
  exact ⟨rfl,rfl⟩

theorem inspect_correct (t : Block.Key → ℕ) (a b c d e : Word n → ℤ)
    (ha : InRange a) (hb : InRange b) (hc : InRange c) (hd : InRange d) (he : InRange e) :
    inspect t n (pack a).toNat (pack b).toNat (pack c).toNat (pack d).toNat (pack e).toNat =
      collect t (fun x => readBlock (a x) (b x) (c x) (d x) (e x)) := by
  induction n with
  | zero =>
    simp only [inspect,pack,collect,Int.toNat_of_nonneg (ha _).1,Int.toNat_of_nonneg (hb _).1,
      Int.toNat_of_nonneg (hc _).1,Int.toNat_of_nonneg (hd _).1,Int.toNat_of_nonneg (he _).1]
  | succ n ih =>
    rw [inspect,collect]
    simp only [(split_pack ha).1,(split_pack hb).1,(split_pack hc).1,(split_pack hd).1,
      (split_pack he).1,(split_pack ha).2,(split_pack hb).2,(split_pack hc).2,
      (split_pack hd).2,(split_pack he).2]
    rw [ih _ _ _ _ _ (ha.branch false) (hb.branch false) (hc.branch false) (hd.branch false)
      (he.branch false),ih _ _ _ _ _ (ha.branch true) (hb.branch true) (hc.branch true)
      (hd.branch true) (he.branch true)]

namespace Masks
variable (m : Masks)
abbrev Point := Word 15

def atPoint (x : Point) : Block := ⟨binary m.a x,binary m.b x,binary m.c x,binary m.d x,binary m.e x⟩

def spectrum (u : Point) : Block :=
  ⟨fourier (binary m.a) u, fourier (binary m.b) u, fourier (binary m.c) u,
    fourier (binary m.d) u, fourier (binary m.e) u⟩

theorem verify_sound (t : Block.Key → ℕ) (h : m.verify t ≠ 0) :
    (∀ u, (m.spectrum u).Good) ∧ Function.Injective (fun u => (m.spectrum u).key) := by
  have hp (z : ℕ) : fft 15 z = (pack (digits z : Point → ℤ)).toNat := by
    rw [← fft_correct z (le_refl 15),Int.toNat_natCast]
  unfold verify at h
  rw [hp,hp,hp,hp,hp,inspect_correct t _ _ _ _ _ (digits_range _ (le_refl 15))
    (digits_range _ (le_refl 15)) (digits_range _ (le_refl 15))
    (digits_range _ (le_refl 15)) (digits_range _ (le_refl 15))] at h
  have he (u : Point) (z : ℕ) : digits z u - 32768 = fourier (binary z) u := by
    unfold digits
    norm_num
  simp only [readBlock,he] at h
  have s := collect_sound t m.spectrum h
  exact ⟨s.1,s.2.1⟩

end Masks
end A57.Witness
