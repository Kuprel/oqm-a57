import Witness.Reversal
import Witness.Slices

/-!
# The fifteen coordinates of the internal connection

Eight XORs, the final pair, and the initial bit account for eleven
coordinates. The four seed coordinates are adjoined in the next step.
-/
set_option autoImplicit false
namespace A57.Witness.Signals
open Word
variable {k j n : ℕ}

abbrev inner (k : ℕ) := 1+(2+2*k)

def track (k : ℕ) : (j : ℕ) → Word (inner (k+j)) → Word j
  | 0, _ => nil
  | j+1, bit a (bit b u) => bit (a ^^ b) (track k j u)

def place (k : ℕ) (c : Bool) : {j : ℕ} → Word j → Word (inner (k+j))
  | _, nil => join (zero (2+2*k)) (bit0 c)
  | _, bit d z => bit d (bit d (place k c z))

theorem track_eq (k j : ℕ) (u v : Word (inner (k+j)))
    (h : related ((early (k+j)).val u) ((early (k+j)).val v)) :
    track k j u = track k j v := by
  induction j with
  | zero => rfl
  | succ j ih =>
    change Word (inner (k+j)+2) at u v
    cases u
    rename_i a u
    cases u
    rename_i b u
    cases v
    rename_i c v
    cases v
    rename_i d v
    obtain ⟨e,hr⟩ := back (x := (early (k+j)).val u) (y := (early (k+j)).val v)
      (early_odd _ _) (early_odd _ _) a b c d h
    exact congrArg₂ bit e (ih u v hr)

theorem bottom (n : ℕ) (u : Word (1+n)) (c : Bool) :
    char u (join (zero n) (bit0 c)) = sign (@tail n u) c := by
  induction n with
  | zero =>
    cases u with
    | bit a x => cases x; simp [join,zero,bit0,char,tail]
  | succ n ih =>
    cases u with
    | bit a x => simp [zero,join,char,ih,tail,sign]

theorem place_dual (k j : ℕ) (u : Word (inner (k+j))) (c : Bool) (z : Word j) :
    char u (place k c z) =
      sign (@tail (2+2*(k+j)) u) c * char (track k j u) z := by
  induction z with
  | nil =>
    change char u (join (zero (2+2*k)) (bit0 c)) = sign _ c * char nil nil
    rw [char,mul_one]
    exact bottom (2+2*k) u c
  | @bit j d z ih =>
    change Word (inner (k+j)+2) at u
    cases u
    rename_i a u
    cases u
    rename_i b u
    have e : sign a d * sign b d = sign (a ^^ b) d := by
      cases a <;> cases b <;> cases d <;> decide
    change char (bit a (bit b u)) (bit d (bit d (place k c z))) =
      sign (@tail (2+2*(k+j)) u) c * char (bit (a ^^ b) (track k j u)) (bit d z)
    rw [char,char,char,ih,← mul_assoc (sign a d),e]
    ring

theorem place_inj {c d : Bool} {z w : Word j} (h : place k c z = place k d w) :
    c = d ∧ z = w := by
  induction z with
  | nil =>
    cases w
    have e := congrArg (parts 1 (2+2*k)) h
    simp [place,bit0] at e
    exact ⟨e,rfl⟩
  | bit a z ih =>
    cases w with
    | bit b w =>
      obtain ⟨rfl,h⟩ := Word.bit.inj h
      obtain ⟨he,hz⟩ := ih (Word.bit.inj h).2
      exact ⟨he,congrArg _ hz⟩

theorem join_zero (n t : ℕ) : join (zero t) (zero n) = zero (n+t) := by
  have e := whole (zero (n+t)) (n := n) (t := t)
  simpa only [parts_zero] using e

theorem place_zero (k j : ℕ) : place k false (zero j) = zero (inner (k+j)) := by
  induction j with
  | zero => exact join_zero 1 _
  | succ j ih =>
    change bit false (bit false (place k false (zero j))) = bit false (bit false (zero _))
    rw [ih]

def group (k : ℕ) : Slice 11 (length k) where
  place
    | bit a (bit c (bit b z)) => bit a (bit b (place k c z))
  read
    | bit a (bit b u) => bit a (bit (@tail (2+2*(k+8)) u) (bit b (track k 8 u)))
  inj := by
    intro x y h
    cases x
    rename_i a x
    cases x
    rename_i c x
    cases x
    rename_i b x
    cases y
    rename_i d y
    cases y
    rename_i f y
    cases y
    rename_i e y
    obtain ⟨rfl,h₁⟩ := Word.bit.inj h
    obtain ⟨rfl,h₂⟩ := Word.bit.inj h₁
    obtain ⟨rfl,rfl⟩ := place_inj h₂
    rfl
  origin := by
    change bit false (bit false (place k false (zero 8))) = bit false (bit false (zero _))
    rw [place_zero]
  dual u x := by
    cases x
    rename_i a x
    cases x
    rename_i c x
    cases x
    rename_i b z
    cases u
    rename_i f u
    cases u
    rename_i g u
    change char (bit f (bit g u)) (bit a (bit b (place k c z))) =
      char (bit f (bit (@tail (2+2*(k+8)) u) (bit g (track k 8 u)))) (bit a (bit c (bit b z)))
    rw [char,char,char,char,char,place_dual]
    ring

abbrev space (k : ℕ) := length k + 4

def view (k : ℕ) : Slice 15 (space k) := (group k).prepend 4

theorem view_join (k : ℕ) (p : Word 4) (q : Word (length k)) :
    (view k).read (join p q) = join p ((group k).read q) := by
  simp [view,Slice.prepend]

theorem rest_join (p : Word 4) (a c b : Bool) (z : Word 8) :
    @Pivots.low 6 (@join 11 4 p (bit a (bit c (bit b z)))) = b ∧
    @Pivots.rest 6 (@join 11 4 p (bit a (bit c (bit b z)))) = z := by
  cases p
  rename_i _ p
  cases p
  rename_i _ p
  cases p
  rename_i _ p
  cases p
  rename_i _ p
  cases p
  exact ⟨rfl,rfl⟩

/-- Frequency separation after the pair of radicands has been recovered. -/
theorem separate (k : ℕ) {f : Word 15 → ℤ} (hf : Pivots.Address 6 f)
    (p p' : Word 4) (q q' : Word (length k))
    (hs : 256 ∣ fourier ((view k).carry f) (join p q) -
      fourier ((view k).carry f) (join p' q'))
    (hm : unordered ((complete k).val q) ((complete k).val q'))
    (ho : p = p' → ordered ((complete k).val q) ((complete k).val q')) :
    p = p' ∧ q = q' := by
  rw [Slice.transform,Slice.transform,view_join,view_join] at hs
  obtain ⟨hb,recov⟩ := hf.recover _ _ hs
  cases q
  rename_i a u
  cases u
  rename_i b u
  cases q'
  rename_i c v
  cases v
  rename_i d v
  let x := @tail (2+2*(k+8)) u
  let y := @tail (2+2*(k+8)) v
  have e := rest_join p a x b (track k 8 u)
  have g := rest_join p' c y d (track k 8 v)
  have be : b = d := e.1.symm.trans (hb.trans g.1)
  subst d
  have hu := early_odd (k+8) u
  have hv := early_odd (k+8) v
  have htr := track_eq k 8 u v
    (last_back (x := (early (k+8)).val u) (y := (early (k+8)).val v) hu hv a b c hm)
  have h := congrArg (parts 11 4) (recov (e.2.trans (htr.trans g.2.symm)))
  simp only [parts_join,Prod.mk.injEq] at h
  obtain ⟨rfl,h⟩ := h
  have eq : bit a (bit x (bit b (track k 8 u))) = bit c (bit y (bit b (track k 8 v))) := h
  obtain ⟨rfl,he⟩ := Word.bit.inj eq
  have hxy : x = y := (Word.bit.inj he).1
  have uv := early_exact (k+8) (u := u) (v := v) hxy
    (last_exact (x := (early (k+8)).val u) (y := (early (k+8)).val v) hu hv a b (ho rfl))
  rw [uv]
  exact ⟨rfl,rfl⟩

end A57.Witness.Signals
