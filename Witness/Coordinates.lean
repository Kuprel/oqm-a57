import Witness.Exchange

/-!
# Embedding the eleven coordinates

Three address bits precede the two four-bit words. The first bit
of the key is toggled by the last reversal bit.
-/
set_option autoImplicit false
namespace A57.Witness.Short
open Word Signals
variable {n : ℕ}

def top : Word 4 → Bool
  | bit a _ => a

def packet (a c b : Bool) (x y : Word 4) : Word 11 :=
  bit a (bit c (bit b (join x y)))

theorem packets (w : Word 11) : ∃ a c b x y, w = packet a c b x y := by
  cases w
  rename_i a w
  cases w
  rename_i c w
  cases w
  rename_i b w
  exact ⟨a,c,b,(parts 4 4 w).1,(parts 4 4 w).2,by rw [packet,whole]⟩

theorem toggle_dual (b v : Bool) (k x : Word 4) :
    sign b (v ^^ top x) * char k x = sign b v * char (toggle b k) x := by
  cases k
  rename_i s k
  cases x
  rename_i t x
  simp only [top,toggle,char]
  cases b <;> cases v <;> cases s <;> cases t <;> simp [sign]

namespace Window
variable (W : Window n 3)

def embed : Word 11 → Word (n+2)
  | bit a (bit c (bit b w)) =>
    bit a (bit (b ^^ top (parts 4 4 w).1) (W.place c (parts 4 4 w).1 (parts 4 4 w).2))

theorem embed_at (a c b : Bool) (x y : Word 4) :
    W.embed (packet a c b x y) = bit a (bit (b ^^ top x) (W.place c x y)) := by
  simp only [embed,packet,parts_join]

def view : Slice 11 (n+2) where
  place := W.embed
  read | bit a (bit b q) => packet a (W.anchor q) b (toggle b (W.key q)) (W.low q)
  inj := by
    intro u v h
    obtain ⟨a,c,b,x,y,rfl⟩ := packets u
    obtain ⟨d,f,e,z,t,rfl⟩ := packets v
    rw [W.embed_at,W.embed_at] at h
    obtain ⟨rfl,h₁⟩ := Word.bit.inj h
    obtain ⟨he,h₂⟩ := Word.bit.inj h₁
    obtain ⟨rfl,rfl,rfl⟩ := W.injective _ _ _ _ _ _ h₂
    have hb : b = e := by cases h : top x <;> simp [h] at he <;> exact he
    rw [hb]
  origin := by
    change W.embed (packet false false false (zero 4) (zero 4)) = _
    rw [W.embed_at,W.at_zero]
    rfl
  dual u w := by
    obtain ⟨a,c,b,x,y,rfl⟩ := packets w
    cases u
    rename_i i u
    cases u
    rename_i j q
    rw [W.embed_at]
    change char (bit i (bit j q)) _ =
      char (packet i (W.anchor q) j (toggle j (W.key q)) (W.low q)) (packet a c b x y)
    simp only [packet,char,char_join,parts_join,W.dual]
    have h := toggle_dual j b (W.key q) x
    linear_combination sign i a * sign (W.anchor q) c * char (W.low q) y * h

end Window
end A57.Witness.Short
