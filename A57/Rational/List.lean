import A57.Rational.Stream

/-!
# The complete rational listing

Each nonempty family is returned with a rational key encoding its
column lines. Repetitions across the outer search are harmless.
The last theorem is the equality with the arithmetic classification,
valid for every finite vertex set.
-/
set_option autoImplicit false
namespace A57.Compute
open A57.Search SpectralMixing SpectralMixing.Layers SpectralMixing.Layers.Exact
open Matrix Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {K : ℕ}

abbrev Record (V : Type*) := Matrix V V ℚ × Finset (Matrix V V ℚ)

def records (V : Type*) [Fintype V] [DecidableEq V] (K : ℕ) : Multiset (Record V) :=
  if 2 ≤ Fintype.card V then
    ((stream V K).map fun Z => (Z,family Z)).filter fun r => r.2.Nonempty
  else 0

def listAll (V : Type*) [Fintype V] [DecidableEq V] (K : ℕ) : Multiset (Matrix V V ℚ) :=
  (records V K).bind fun r => r.2.val

theorem mem_records {Z : Matrix V V ℚ} {T : Finset (Matrix V V ℚ)} :
    (Z,T) ∈ records V K ↔
      2 ≤ Fintype.card V ∧ Z ∈ keys V K ∧ T = family Z ∧ T.Nonempty := by
  rw [records]
  split
  · rename_i hn
    simp only [hn,true_and,Multiset.mem_filter,Multiset.mem_map,Prod.mk.injEq,
      ← stream_eq,Multiset.mem_toFinset]
    constructor
    · rintro ⟨⟨U,hu,rfl,rfl⟩,ht⟩
      exact ⟨hu,rfl,ht⟩
    · rintro ⟨h,rfl,he⟩
      exact ⟨⟨Z,h,rfl,rfl⟩,he⟩
  · simp [*]

theorem mem_listAll (X : Matrix V V ℚ) :
    X ∈ listAll V K ↔ 2 ≤ Fintype.card V ∧ ∃ Z ∈ keys V K, X ∈ family Z := by
  rw [listAll,Multiset.mem_bind]
  constructor
  · rintro ⟨⟨Z,T⟩,h,hX⟩
    obtain ⟨hn,hZ,rfl,_⟩ := mem_records.mp h
    exact ⟨hn,Z,hZ,mem_val.mp hX⟩
  · rintro ⟨hn,Z,hZ,hX⟩
    exact ⟨(Z,family Z),mem_records.mpr ⟨hn,hZ,rfl,⟨X,hX⟩⟩,mem_val.mpr hX⟩

noncomputable section
open scoped Classical

theorem record_key {Z : Matrix V V ℚ} {T : Finset (Matrix V V ℚ)} (h : (Z,T) ∈ records V K) :
    Nonempty (Key (liftMatrix Z)) ∧
      ∀ a : Key (liftMatrix Z), T.image liftMatrix = Order.matrices a.orth := by
  obtain ⟨hn,_,rfl,he⟩ := mem_records.mp h
  let _ : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  refine ⟨?_,fun a => by rw [family_eq,extract_eq a,Key.family]⟩
  have hx := (family_nonempty Z).mp he
  by_contra hh
  rw [extract,dif_neg hh] at hx
  exact not_nonempty_empty hx

theorem order_of_occurs (G : SimpleGraph V) [DecidableRel G.Adj] (hr : (timeAverage G).rank = 2) :
    2 ≤ Fintype.card V := hr ▸ (timeAverage G).rank_le_card_width

theorem frames (hK : 245760 ≤ K) (Q : Matrix V V ℝ) :
    (∃ Z T, (Z,T) ∈ records V K ∧ ∃ a : Key (liftMatrix Z), a.Q = Q) ↔
      ∃ (G : SimpleGraph V) (D : Modes (G.adjMatrix ℝ)),
        G.Connected ∧ (timeAverage G).rank = 2 ∧ D.Split ∧ D.Q = Q := by
  constructor
  · rintro ⟨Z,T,h,a,rfl⟩
    obtain ⟨X,hX⟩ := (mem_records.mp h).2.2.2
    have hh := mem_image_of_mem liftMatrix hX
    rw [(record_key h).2 a,Order.list_outputs] at hh
    obtain ⟨G,D,_,hc,hr,hs,he⟩ := hh
    exact ⟨G,D,hc,hr,hs,he⟩
  · rintro ⟨G,D,hc,hr,hs,rfl⟩
    have hn := order_of_occurs G hr
    let _ := hc.nonempty
    have hp := (Order.coefficient_test D.Q D.cols).mpr ⟨G,D,hc,hr,hs,rfl⟩
    obtain ⟨Y,hY,a,ha,hh⟩ := (keys_iff hn hK _ D.cols).mpr hp
    rw [← keys_eq V K] at hY
    obtain ⟨Z,hZ,rfl⟩ := mem_image.mp hY
    exact ⟨Z,_,mem_records.mpr ⟨hn,hZ,rfl,(family_nonempty _).mpr hh⟩,a,ha⟩

theorem listed_eq (V : Type*) [Fintype V] [DecidableEq V] (hK : 245760 ≤ K) :
    ((listAll V K).map liftMatrix).toFinset = Order.emit V := by
  ext M
  by_cases hn : 2 ≤ Fintype.card V
  · let _ : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    rw [← generates hn hK,outputs,← keys_eq,image_biUnion]
    simp only [Multiset.mem_toFinset,Multiset.mem_map,mem_listAll,hn,true_and,mem_biUnion,
      ← family_eq,mem_image]
    constructor
    · rintro ⟨X,⟨Z,hZ,hX⟩,rfl⟩
      exact ⟨Z,hZ,X,hX,rfl⟩
    · rintro ⟨Z,hZ,X,hX,rfl⟩
      exact ⟨X,⟨Z,hZ,hX⟩,rfl⟩
  · rw [Order.all_graphs]
    constructor
    · intro h
      obtain ⟨X,hX,_⟩ := Multiset.mem_map.mp (Multiset.mem_toFinset.mp h)
      exact (hn ((mem_listAll _).mp hX).1).elim
    · rintro ⟨G,_,_,hr⟩
      exact (hn (order_of_occurs G hr)).elim

end
end A57.Compute
