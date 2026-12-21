import Witness.PrimeSets

/-!
# Producing distinct graph orders by varying independent prime factors
-/
set_option autoImplicit false
noncomputable section
namespace A57.Witness
open Word Finset JointLift
namespace Many
variable {r u g m n b t : ℕ}

variable {K : Type} [Fintype K]

def Factors (K : Type) [Fintype K] (g n : ℕ) : Prop :=
  ∀ p : K → ℕ, (∀ i, Odd (p i)) → (∀ i, p i ≤ 2^g) →
    ∃ s : ℕ, (∏ i, p i) * 2^s ≤ 2^n ∧ Four ((∏ i, p i)*2^s)

def Count (n a : ℕ) : Prop :=
  ∃ s : Finset ℕ, 2^a ≤ s.card ∧ ∀ x ∈ s, x ≤ 2^n ∧ Four x

theorem pick {Q : Type} (p : K × Q ↪ ℕ) (hp : ∀ z, Nat.Prime (p z))
    (ho : ∀ z, p z ≠ 2) (f : (K → Q) → ℕ) :
    Function.Injective fun a => (∏ i, p (i,a i))*2^(f a) := by
  intro x y he
  funext i
  have hd : p (i,x i) ∣ (∏ j, p (j,x j))*2^(f x) :=
    dvd_mul_of_dvd_left (dvd_prod_of_mem (fun j => p (j,x j)) (mem_univ i)) _
  dsimp only at he
  rw [he] at hd
  rcases (hp _).dvd_mul.mp hd with h|h
  · obtain ⟨j,_,hj⟩ := ((hp _).prime.dvd_finsetProd_iff _).mp h
    have hij := p.injective ((Nat.prime_dvd_prime_iff_eq (hp _) (hp _)).mp hj)
    have h₁ : i = j := congrArg Prod.fst hij
    subst j
    exact congrArg Prod.snd hij
  · exact (ho _ ((Nat.prime_dvd_prime_iff_eq (hp _) Nat.prime_two).mp
      ((hp _).dvd_of_dvd_pow h))).elim

theorem accumulate (h : Factors K g n) (hg : 3 ≤ g) (hu : 4 ≤ u) (hle : u ≤ g)
    (big : 2*g*(Fintype.card K+1) ≤ u*u) :
    Count n ((g-u)*Fintype.card K) := by
  classical
  let Q := Fin (2^(g-u))
  let U := (primes (2^g)).erase 2
  obtain ⟨e⟩ : Nonempty (K × Q ↪ ↥U) :=
    Function.Embedding.nonempty_of_card_le (by
      rw [Fintype.card_coe,Fintype.card_prod,Fintype.card_fin]
      exact plenty hg hu hle big)
  let p := e.trans (Function.Embedding.subtype (· ∈ U))
  have hn (z) : p z ≠ 2 := (mem_erase.mp (e z).property).1
  have hp (z) : Nat.Prime (p z) := (mem_filter.mp (mem_erase.mp (e z).property).2).2
  have hb (z) : p z ≤ 2^g := Nat.le_of_lt_succ
    (mem_range.mp (mem_filter.mp (mem_erase.mp (e z).property).2).1)
  choose s hs using fun a : K → Q => h (fun i => p (i,a i))
    (fun _ => (hp _).odd_of_ne_two (hn _)) (fun _ => hb _)
  let f := fun a : K → Q => (∏ i, p (i,a i))*2^(s a)
  refine ⟨univ.image f,?_,?_⟩
  · unfold f
    rw [card_image_of_injective _ (pick p hp hn s),card_univ,Fintype.card_fun]
    simp only [Q,Fintype.card_fin,pow_mul,le_refl]
  · intro x hx
    obtain ⟨a,_,rfl⟩ := mem_image.mp hx
    exact hs a

end Many
end A57.Witness
end
