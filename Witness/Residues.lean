import Witness.Degree

/-! The same residue tests work at every frequency, including zero. -/
set_option autoImplicit false
noncomputable section
namespace A57.Witness

private theorem exclude {d c m : ℕ} (hd : 0 < d) (hm : m % d = c)
    (h : ∀ k : Fin d, k.val*k.val % d ≠ c) : ¬IsSquare (m:ℚ) := by
  rw [Rat.isSquare_natCast_iff]
  rintro ⟨u,rfl⟩
  apply h ⟨u % d,Nat.mod_lt _ hd⟩
  exact (Nat.mul_mod u u d).symm.trans hm

private theorem mod16 : ∀ k : Fin 16, k.val*k.val % 16 ≠ 8 := by decide +kernel

set_option maxHeartbeats 1000000 in
private theorem mod512 : ∀ k : Fin 512, k.val*k.val % 512 ≠ 320 := by decide +kernel

namespace Block
variable {B F : Block}

theorem Good.nonsquare (h : B.Good) : NonSquares B.mass B.area := by
  obtain ⟨_,_,hp,hm,hd⟩ := h
  have he : 2*B.area ≤ B.mass := by omega
  have he' : 4*B.area^2 ≤ B.mass^2 := by
    simpa [mul_pow] using Nat.pow_le_pow_left he 2
  constructor
  · simpa using exclude (by decide) hp mod16
  · simpa [Nat.cast_sub he] using exclude (by decide) hm mod16
  · simpa [Nat.cast_sub he'] using exclude (by decide) hd mod512

/-- The intrinsic block requirements. Multiplying all cross entries
by two preserves these even though it changes the numerical residues. -/
structure Valid (B : Block) : Prop where
  profile : B.b^2-B.c^2 = 3*(B.a^2-B.d^2)
  nonzero : B.a^2 ≠ B.d^2
  nonsquare : NonSquares B.mass B.area

theorem Good.valid (h : B.Good) : B.Valid := ⟨h.1,h.2.1,h.nonsquare⟩

open Polynomial

def polynomial (B : Block) := poly B.e B.mass B.area

theorem key_of_poly (hp : B.polynomial = F.polynomial) : B.key = F.key := by
  have he := congrArg (fun p : ℚ[X] => p.coeff 3) hp
  have hs := congrArg (fun p : ℚ[X] => p.coeff 2) hp
  have ht := congrArg (fun p : ℚ[X] => p.coeff 0) hp
  simp only [polynomial,poly,coeff_add,coeff_C_mul,coeff_X_pow,coeff_C,coeff_X] at he hs ht
  norm_num at he hs ht
  have he' : B.e = F.e := he
  rw [he'] at hs ht
  have hs' : B.mass = F.mass := by exact_mod_cast (show (B.mass:ℚ) = F.mass by linarith)
  rw [hs'] at ht
  have ht' : B.area = F.area := by
    have hh : B.area^2 = F.area^2 :=
      by exact_mod_cast (show (B.area:ℚ)^2 = (F.area:ℚ)^2 by linarith)
    nlinarith
  simp only [key,he',hs',ht']

end Block
end A57.Witness
end
