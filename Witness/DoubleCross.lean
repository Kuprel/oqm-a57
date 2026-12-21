import Witness.Block

/-!
# Doubling the four cross entries preserves the nonsquare tests
-/
set_option autoImplicit false
noncomputable section
namespace A57.Witness
namespace JointLift

/-- Keep the diagonal fixed and multiply only the cross-part entries. -/
def twice (B : Block) : Block := ⟨2*B.a,2*B.b,2*B.c,2*B.d,B.e⟩

theorem twice_mass (B : Block) : (twice B).mass = 4 * B.mass := by
  simp [Block.mass,twice,Int.natAbs_mul]
  ring

theorem twice_area (B : Block) : (twice B).area = 4 * B.area := by
  simp only [Block.area,twice]
  rw [show 2*B.a*(2*B.d)-2*B.b*(2*B.c) = 4*(B.a*B.d-B.b*B.c) by ring,Int.natAbs_mul]
  rfl

theorem twice_valid {B : Block} (h : B.Good) : (twice B).Valid := by
  obtain ⟨hp,hn,hs⟩ := h.valid
  constructor
  · simp only [twice,mul_pow]
    linarith
  · simp only [twice,mul_pow]
    intro he
    exact hn (by linarith)
  · rw [twice_mass,twice_area]
    push_cast
    constructor
    · rintro ⟨q,hq⟩
      exact hs.plus ⟨q/2,by linarith⟩
    · rintro ⟨q,hq⟩
      exact hs.minus ⟨q/2,by linarith⟩
    · rintro ⟨q,hq⟩
      exact hs.disc ⟨q/4,by linarith⟩

theorem twice_key {A B : Block} (he : (twice A).key = (twice B).key) :
    A.key = B.key := by
  simp only [Block.key,twice_mass,twice_area,Prod.mk.injEq] at he ⊢
  exact ⟨he.1,by omega⟩

end JointLift
end A57.Witness
end
