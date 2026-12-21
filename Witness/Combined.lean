import Witness.Panels
import Witness.Inside
import Witness.Registers

/-!
# Joint separation of the frequency and the column
-/
set_option autoImplicit false
noncomputable section
namespace A57.Witness
open Word Finset
namespace JointLift
variable {n b l t : ℕ}

open Signals Seed
variable {I : Type} [Fintype I] [DecidableEq I] {H : Hadamard I} {P : Pair n}

/-- The hypothesis met by the short window. -/
def Separates (P : Pair n) (E : Word (n+4) → ℤ) :=
  ∀ p p' q q', 256 ∣ fourier E (join p q) - fourier E (join p' q') →
    unordered (P.val q) (P.val q') → (p = p' → ordered (P.val q) (P.val q')) →
    p = p' ∧ q = q'

theorem read_both (D : Packet H P b) (hp : Normalized P) {E : Word (n+4) → ℤ}
    (sep : Separates P E) {δ : Displacements t H} (reg : Register δ D.code)
    (e : Word t ≃ Word (n+4)) {u v : Word t} {p p' : Word 4} {q q' : Word n}
    (hu : e u = join p q) (hv : e v = join p' q') (i j : I)
    (hk : (twice (D.channels.localBlock p q i (fourier E (e u) + δ.offset u i))).key =
      (twice (D.channels.localBlock p' q' j (fourier E (e v) + δ.offset v j))).key) :
    u = v ∧ i = j := by
  have h := twice_key hk
  have hs : fourier E (e u) + δ.offset u i = fourier E (e v) + δ.offset v j := congrArg Prod.fst h
  have hc := (D.channels.agreement hp p q i (fourier E (e u)+δ.offset u i)).read
    (D.channels.agreement hp p' q' j (fourier E (e v)+δ.offset v j))
    (congrArg (fun k : Block.Key => k.2.1) h) (congrArg (fun k : Block.Key => k.2.2) h)
  obtain ⟨hm,ho⟩ := D.channels.read hp (Prod.ext hc.1 hc.2)
  have hd : 256 ∣ fourier E (join p q) - fourier E (join p' q') := by
    rw [← hu,← hv]
    have := reg.scale u i
    have := reg.scale v j
    omega
  obtain ⟨rfl,rfl⟩ := sep p p' q q' hd hm (fun h => (ho h).1)
  obtain rfl := e.injective (hu.trans hv.symm)
  refine ⟨rfl,?_⟩
  rcases reg.read u i j (add_left_cancel hs) with eq|⟨hi,hj,he⟩
  · exact eq
  · exact D.identify q i j hi hj he (ho rfl).2

theorem realize (D : Packet H P b) (hp : Normalized P) {E : Word (n+4) → ℤ}
    (sep : Separates P E) (hb : Pivots.Binary E) (hz : E (zero _) = 0)
    (e : Word t ≃ Word (n+4)) (he : ∀ u x, char (e u) (e x) = char u x)
    (he0 : e (zero _) = zero _)
    {δ : Displacements t H} (reg : Register δ D.code) (clear : ∀ x, δ.which x ≠ none → E (e x) = 0) :
    Four (Fintype.card I * 2^(t+2)) := by
  obtain ⟨A,hA⟩ := D.channels.crossings
  obtain ⟨B,h0,hB⟩ := inside δ (E := E ∘ e) (fun _ => hb _) (by simp [he0,hz]) clear
  let C := A.move e
  have eq (u : Word t) (p : Word 4) (q : Word n) (hu : e u = join p q) (i : I) :
      C.spectrum B (u,i) = twice (D.channels.localBlock p q i (fourier E (e u) + δ.offset u i)) := by
    have ht : fourier (E ∘ e) u = fourier E (e u) := by
      rw [fourier,fourier,← Equiv.sum_comp e (fun x => char (e u) x * E x)]
      simp only [Function.comp_apply,he]
    unfold C Crossings.spectrum
    rw [A.moved e he,hB,ht]
    exact (congrArg (fun x => A.block x i (fourier E (e u) + δ.offset u i)) hu).trans (hA _ _ _ _)
  apply C.graph_four B h0
  · rintro ⟨u,i⟩
    obtain ⟨⟨p,q⟩,hu⟩ := (together n 4).surjective (e u)
    rw [eq u p q hu.symm]
    exact twice_valid (D.channels.agreement hp _ _ _ _).good
  · rintro ⟨u,i⟩ ⟨v,j⟩ h
    obtain ⟨⟨p,q⟩,hu⟩ := (together n 4).surjective (e u)
    obtain ⟨⟨p',q'⟩,hv⟩ := (together n 4).surjective (e v)
    change (C.spectrum B (u,i)).key = (C.spectrum B (v,j)).key at h
    rw [eq u p q hu.symm,eq v p' q' hv.symm] at h
    obtain ⟨rfl,rfl⟩ := read_both D hp sep reg e (p := p) (q := q) (p' := p') (q' := q')
      hu.symm hv.symm i j h
    rfl

end JointLift
end A57.Witness
end
