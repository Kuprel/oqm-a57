import Witness.Paths
import Witness.Combined

/-!
# Injectivity of the quartic keys across all three routes
-/
set_option autoImplicit false
noncomputable section
namespace A57.Witness
open Word Finset JointLift
namespace Many
variable {r u g m n b t : ℕ}

variable {K : Type} [Fintype K] [DecidableEq K]

open Signals Seed
namespace Paths
variable {G : Grid K} (L : Paths G r b)

variable [Nonempty K] {P : Pair n} {A : Pairing G P}

theorem read_both (hp : Normalized P) {E : Word (n+4) → ℤ}
    (sep : Separates P E) (D : L.E.Book t) (res : L.Resolves A)
    (e : Word (Route.Book.width b+t) ≃ Word (n+4)) {u v : Word (Route.Book.width b+t)} {p p' : Word 4} {q q' : Word n}
    (hu : e u = join p q) (hv : e v = join p' q') (i j : G.Label)
    (hk : (twice (A.localBlock p q i (fourier E (e u) + D.shift u i))).key =
      (twice (A.localBlock p' q' j (fourier E (e v) + D.shift v j))).key) :
    u = v ∧ i = j := by
  have h := twice_key hk
  have hs : fourier E (e u) + D.shift u i = fourier E (e v) + D.shift v j := congrArg Prod.fst h
  have hc := (A.agreement hp p q i (fourier E (e u)+D.shift u i)).read
    (A.agreement hp p' q' j (fourier E (e v)+D.shift v j))
    (congrArg (fun k : Block.Key => k.2.1) h) (congrArg (fun k : Block.Key => k.2.2) h)
  obtain ⟨hm,ho⟩ := A.read hp (Prod.ext hc.1 hc.2)
  have hd : 256 ∣ fourier E (join p q) - fourier E (join p' q') := by
    rw [← hu,← hv]
    have := D.divisible u i
    have := D.divisible v j
    omega
  obtain ⟨rfl,rfl⟩ := sep p p' q q' hd hm (fun h => (ho h).1)
  obtain rfl := e.injective (hu.trans hv.symm)
  refine ⟨rfl,?_⟩
  exact res q i j (D.distinguish L.first L.empty u (add_left_cancel hs)) (ho rfl).2

theorem realize (hp : Normalized P) {E : Word (n+4) → ℤ}
    (sep : Separates P E) (hb : Pivots.Binary E) (hz : E (zero _) = 0)
    (e : Word (Route.Book.width b+t) ≃ Word (n+4)) (he : ∀ u x, char (e u) (e x) = char u x)
    (he0 : e (zero _) = zero _)
    (D : L.E.Book t) (res : L.Resolves A) (clear : ∀ x, (parts (Route.Book.width b) t x).1 ≠ zero _ → E (e x) = 0) :
    Four (G.volume univ * 2^(Route.Book.width b+t+2)) := by
  obtain ⟨A',hA⟩ := A.crossings
  obtain ⟨B,h0,hB⟩ := D.internal (E := E ∘ e) (fun _ => hb _) (by simp [he0,hz]) clear
  let C := A'.move e
  have eq (u : Word (Route.Book.width b+t)) (p : Word 4) (q : Word n) (hu : e u = join p q) (i : G.Label) :
      C.spectrum B (u,i) = twice (A.localBlock p q i (fourier E (e u) + D.shift u i)) := by
    have ht : fourier (E ∘ e) u = fourier E (e u) := by
      rw [fourier,fourier,← Equiv.sum_comp e (fun x => char (e u) x * E x)]
      simp only [Function.comp_apply,he]
    unfold C Crossings.spectrum
    rw [A'.moved e he,hB,ht]
    exact (congrArg (fun x => A'.block x i (fourier E (e u) + D.shift u i)) hu).trans (hA _ _ _ _)
  rw [← G.cardinal]
  apply C.graph_four B h0
  · rintro ⟨u,i⟩
    obtain ⟨⟨p,q⟩,hu⟩ := (together n 4).surjective (e u)
    rw [eq u p q hu.symm]
    exact twice_valid (A.agreement hp _ _ _ _).good
  · rintro ⟨u,i⟩ ⟨v,j⟩ h
    obtain ⟨⟨p,q⟩,hu⟩ := (together n 4).surjective (e u)
    obtain ⟨⟨p',q'⟩,hv⟩ := (together n 4).surjective (e v)
    change (C.spectrum B (u,i)).key = (C.spectrum B (v,j)).key at h
    rw [eq u p q hu.symm,eq v p' q' hv.symm] at h
    obtain ⟨rfl,rfl⟩ := L.read_both hp sep D res e (p := p) (q := q) (p' := p') (q' := q')
      hu.symm hv.symm i j h
    rfl

end Paths

end Many
end A57.Witness
end
