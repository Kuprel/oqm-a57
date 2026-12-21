import Witness.Decoded

/-!
# Four-part base graphs with unused coordinates

In the first k+1 pairs of spatial bits every internal edge has zero
displacement. These 2k+2 positions will be available for the Hadamard
addresses. The cross edges impose no constraints on those addresses.
-/
set_option autoImplicit false
noncomputable section
namespace A57.Witness
open Word Signals

namespace Long
variable {n t : ℕ}

def spare : {n : ℕ} → Word n → Prop
  | _, nil => True
  | _, bit _ nil => True
  | _, bit a (bit b x) => a = false ∧ spare (bit b x)

theorem free (a : Bool) (j : ℕ) : spare (join (zero j) (bit0 a)) := by
  induction j with
  | zero => exact True.intro
  | succ j ih =>
    have help {m : ℕ} (x : Word (1+m)) (hx : spare x) : spare (bit false x) := by
      cases m with
      | zero => cases x; exact ⟨rfl,hx⟩
      | succ l => cases x; exact ⟨rfl,hx⟩
    exact help _ ih

theorem no_prefix (a : Word t) (x : Word n) (hn : 0 < n) (h : spare (join a x)) :
    a = zero t := by
  induction a with
  | nil => rfl
  | @bit t b a ih =>
    have help {m : ℕ} (y : Word m) (hm : 0 < m) (hy : spare (bit b y)) :
        b = false ∧ spare y := by
      cases y
      · omega
      · exact hy
    obtain ⟨rfl,he⟩ := help (join a x) (by omega) h
    rw [ih he,zero]

theorem skip_bit (n m : ℕ) (a : Bool) (x : Word (n+m)) :
    (parts n (m+1) (bit a x)).2 = (parts n m x).2 := by rw [parts]

theorem drop_join {m : ℕ} (p : Word t) (x : Word (n+m)) :
    (parts n (m+t) (cast (congrArg Word (Nat.add_assoc n m t)) (join p x))).2 =
      (parts n m x).2 := by
  induction p with
  | nil => rfl
  | @bit t a p ih =>
    have c {r s : ℕ} (h : r = s) (w : Word r) :
        cast (congrArg Word (congrArg Nat.succ h)) (bit a w) =
          bit a (cast (congrArg Word h) w) := by subst s; rfl
    rw [join,show Nat.add_assoc n m (t+1) = congrArg Nat.succ (Nat.add_assoc n m t) from rfl,
      c (Nat.add_assoc n m t)]
    exact (skip_bit n (m+t) a _).trans ih

theorem skip (k j : ℕ) (c : Bool) (z : Word j) :
    (parts (inner k) (2*j)
      (cast (congrArg Word (show inner (k+j) = inner k + 2*j by unfold Signals.inner; omega))
        (place k c z))).2 = join (zero (2+2*k)) (bit0 c) := by
  induction z with
  | nil => rfl
  | @bit j b z ih =>
    have h : inner (k+j) = inner k + 2*j := by unfold Signals.inner; omega
    have cc {r s : ℕ} (e : r = s) (w : Word r) :
        cast (congrArg Word (congrArg (· + 2) e)) (bit b (bit b w)) =
          bit b (bit b (cast (congrArg Word e) w)) := by subst s; rfl
    change (parts (inner k) (2*j+2)
      (cast (congrArg Word (congrArg (· + 2) h))
        (bit b (bit b (place k c z))))).2 = _
    rw [cc h]
    exact (skip_bit (inner k) (2*j+1) b _).trans ((skip_bit (inner k) (2*j) b _).trans ih)

theorem unused (k : ℕ) (y : Word 15) :
    spare (parts (inner k) 22 ((view k).place y)).2 := by
  obtain ⟨⟨p,z⟩,rfl⟩ := (together 11 4).surjective y
  change spare (parts (inner k) 22 ((view k).place (join p z))).2
  simp only [view,Slice.prepend,parts_join]
  have e := drop_join (n := inner k) (m := 18) p ((group k).place z)
  change (parts (inner k) 22 (@join (Signals.length k) 4 p ((group k).place z))).2 = _ at e
  rw [e]
  cases z
  rename_i a z
  cases z
  rename_i c z
  cases z
  rename_i b z
  change spare (parts (inner k) 16 (place k c z)).2
  have hz := skip k 8 c z
  change (parts (inner k) 16 (place k c z)).2 = _ at hz
  rw [hz]
  exact free _ _

def ready (B : Base (n+22)) : Prop :=
  (Function.Injective fun u => (B.spectrum u).residue 256) ∧
  ∀ x, ¬ spare (parts n 22 x).2 → ∀ i, B.raw x i i = 0

def base (k : ℕ) {f : Word 15 → ℤ} (hf : Pivots.Address 6 f) : Base (space k) where
  raw x := (Seed.raw (complete k) ((view k).carry f) x).matrix
  binary x := Seed.raw_binary _ ((view k).binary hf.binary) x
  symmetric _ := Seed.symmetric _
  loopless i := by rw [Seed.raw_diag,Slice.at_zero,hf.avoids,Int.cast_zero]
  spectrum u := Seed.spectrum (complete k) ((view k).carry f)
    (parts (Signals.length k) 4 u).1 (parts (Signals.length k) 4 u).2
  equation u i j := by
    obtain ⟨⟨p,q⟩,rfl⟩ := (together (Signals.length k) 4).surjective u
    simpa only [together,Equiv.coe_fn_mk,parts_join] using!
      Seed.equation (complete k) ((view k).carry f) p q i j
  good u := (Seed.agreement k _ _ _).good

theorem constructed (k : ℕ) : ∃ B : Base (inner k+22), ready B := by
  obtain ⟨f,hf⟩ := Pivots.make 6 (by decide)
  refine ⟨base k hf,?_,?_⟩
  · intro x y he
    obtain ⟨⟨p,q⟩,rfl⟩ := (together (Signals.length k) 4).surjective x
    obtain ⟨⟨p',q'⟩,rfl⟩ := (together (Signals.length k) 4).surjective y
    have h := Seed.distinct k hf p p' q q' (by
      simpa only [base,together,Equiv.coe_fn_mk,parts_join] using he)
    rw [h.1,h.2]
  · intro x h i
    have hout := (view k).outside f x (fun y he => h (he ▸ unused k y))
    change (Seed.raw (complete k) ((view k).carry f) x).matrix i i = _
    rw [Seed.raw_diag,hout,Int.cast_zero]

end Long
end A57.Witness
end
