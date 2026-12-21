import Witness.Bands
import Witness.Adjusted

/-!
# Binary connections for the two modified signals
-/
set_option autoImplicit false
noncomputable section
namespace A57.Witness
open Word Finset
namespace JointLift
variable {n b l t : ℕ}

open Matrix Signals Seed
variable {I : Type} [Fintype I] [DecidableEq I] {H : Hadamard I}

def select (f : Word 4 → ℤ) (J L : Word n → I) (x : Word (n+4)) : I :=
  if f (parts n 4 x).1 = 0 then L (parts n 4 x).2 else J (parts n 4 x).2

omit [Fintype I] in
theorem restrict_mix (f g : Word 4 → ℤ) (hf : ∀ p, f p = 0 ∨ g p = 0)
    (S T : Word n → ℤ) (J L : Word n → I) (s : ℤ) (i : I) :
    track (mix f g S T s) (select f J L) i =
    mix f g (track S J i) (track T L i) s := by
  funext x
  let p := (parts n 4 x).1
  let z := (parts n 4 x).2
  change (if (if f p = 0 then L z else J z) = i then f p * S z + s*g p * T z else 0) =
    f p * (if J z = i then S z else 0) + s*g p*(if L z = i then T z else 0)
  by_cases h : f p = 0
  · by_cases e : L z = i <;> simp [h,e]
  · by_cases e : J z = i <;> simp [h,e,(hf p).resolve_left h]

theorem combined {F : Word n → ℤ} {J : Word n → I}
    (hs : ∀ z, |F z| = 1) (hj : ∀ z, J z ≠ H.unit) :
    ∃ B : Band H n, ∀ i x, B.coeff i x =
      (if i = H.unit then (H.q:ℤ) else 0) + F x - H.q * track F J i x := by
  let B : Band H n := {
    raw := fun x => complement H (J x) (F x)
    binary := fun x i j => bits H _ i j (hs x)
    symmetric := by
      intro x i j
      simp only [complement,of_apply]
      rw [H.symmetric _ j]
      simp only [eq_comm (a := i)]
    coeff := fun i x => (if i = H.unit then (H.q:ℤ) else 0) + F x - H.q * track F J i x
    action := fun x i j => response (hj x) i j (F x) }
  exact ⟨B,fun _ _ => rfl⟩

theorem weighted {F : Word n → ℤ} {J : Word n → I} {B : Band H n}
    (hc : ∀ i x, B.coeff i x = (if i = H.unit then (H.q:ℤ) else 0) +
      F x - H.q * track F J i x) (u : Word n) (i : I) :
    B.value u i = (if u = zero _ ∧ i = H.unit then (H.q:ℤ)*2^n else 0) +
      fourier F u - H.q * weight F J i u := by
  have ht : ∑ x, char u x = if u = zero _ then 2^n else 0 := by
    simpa [Word.at_zero] using Word.orthogonal u (zero _)
  simp only [Band.value,weight,fourier,hc,mul_sub,mul_add,sum_sub_distrib,sum_add_distrib,
    ← sum_mul,mul_left_comm (char _ _) (↑H.q),← mul_sum,ht]
  by_cases hu : u = zero _
  · by_cases hi : i = H.unit <;> simp [hu,hi]
    ring
  · simp [hu]

open scoped Classical

theorem materialize {K : ℤ} (hk : (H.q:ℤ) = 2*K) (f g : Word 4 → ℤ)
    (hf : ∀ p, f p = 0 ∨ g p = 0) (S T : Word n → ℤ) (J L : Word n → I)
    (hj : ∀ z, J z ≠ H.unit) (hl : ∀ z, L z ≠ H.unit)
    (X Y : Word n → ℤ) (hX : ∀ q, fourier S q = 2 * X q) (hY : ∀ q, fourier T q = 2 * Y q)
    (s : ℤ) (hs : ∀ z, |mix f g S T s z| = 1) :
    ∃ B : Band H (n+4), ∀ p q i, B.value (join p q) i =
      2*((if Channels.center H p q i then K * 2^(n+4) else 0) +
        fourier f p * (X q - K * weight S J i q) + s * fourier g p * (Y q - K * weight T L i q)) := by
  have hn : ∀ x, select f J L x ≠ H.unit := by
    intro x
    unfold select
    split
    · exact hl _
    · exact hj _
  obtain ⟨B,hB⟩ := combined hs hn
  refine ⟨B,fun p q i => ?_⟩
  have he : join p q = zero (n+4) ∧ i = H.unit ↔ Channels.center H p q i := by
    constructor
    · rintro ⟨h,hi⟩
      have eq := congrArg (parts n 4) h
      simp only [parts_join,parts_zero,Prod.mk.injEq] at eq
      exact ⟨eq.1,eq.2,hi⟩
    · rintro ⟨rfl,rfl,rfl⟩
      exact ⟨join_zero _ _,rfl⟩
  rw [weighted hB]
  simp only [he]
  rw [sum_mix,weight,restrict_mix f g hf,sum_mix,hX,hY,hk]
  unfold weight
  split <;> ring

end JointLift
end A57.Witness
end
