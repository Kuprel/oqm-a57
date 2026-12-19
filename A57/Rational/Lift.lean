import A57.Rational.Grid

/-!
# Correctness of the rational implementation of the mesh

Truncation commutes with the prefix recursion, including the zero
convention and the early-column cut. Rounding agrees even on ties.
-/
set_option autoImplicit false
namespace A57.Compute
open A57.Search Finset Matrix SpectralMixing.Layers.Exact

variable {V : Type*} [Fintype V] {K : ℕ}

def cut (x : Word V) : Signs V := fun i => x i.val

theorem cut_update (x : Word V) {j : ℕ} (hj : j < Fintype.card V) (y : V → Bool) :
    Function.update (cut x) ⟨j,hj⟩ y = cut (Function.update x j y) := by
  ext i v
  simp only [cut,Function.update_apply,Fin.ext_iff]

theorem scale_cast (n k : ℕ) : (scaleQ n k : ℝ) = scale n k := by
  simp [scaleQ,scale]

theorem tol_cast (n k : ℕ) : (tol n k : ℝ) = tolerance n k := by
  simp [tol,scale_cast,tolerance]

theorem mag_cast (p : Param V K) (k i : ℕ) (v : V) :
    (magQ p k i v : ℝ) = (setup p k).m i v := by
  have h : (rawQ p i v : ℝ) = raw p i v := by
    unfold rawQ raw
    split <;> simp [mag]
  simp only [setup,magQ,trim,← h,← scale_cast,Rat.cast_lt]
  split <;> simp

theorem energy_cast (p : Param V K) (i : Index V) :
    (energyQ p i : ℝ) = energy p i := by
  simp [energyQ,energy]

theorem weight_eq (p : Param V K) (k : ℕ) : weight p k = (setup p k).total := by
  unfold weight Plan.total band
  refine sum_congr rfl fun i _ => congrArg Finset.card (filter_congr fun v _ => ?_)
  change _ ↔ (setup p k).m i v ≠ 0 ∧ (setup p k).m i v < scale _ _
  rw [← mag_cast,← scale_cast,Rat.cast_lt,Rat.cast_ne_zero]

theorem entry_cast (p : Param V K) (k : ℕ) (x : Word V) (i : ℕ)
    (hi : i < Fintype.card V) (v : V) :
    (entry p k (cut x) i v : ℝ) = (setup p k).col x i v := by
  simp [entry,hi,cut,mag_cast,Plan.col,signAt]

theorem good_iff (p : Param V K) (k : ℕ) {j : ℕ} (hj : j ≤ Fintype.card V) (x : Word V) :
    GoodQ p k j (cut x) ↔ (setup p k).Good j x := by
  unfold GoodQ
  simp only [mem_range]
  have hz (i : ℕ) (hi : i < j) (v : V) :
      (magQ p k i v = 0 → (if h : i < Fintype.card V then cut x ⟨i,h⟩ v else true) = true) ↔
      ((setup p k).m i v = 0 → x i v = true) := by
    rw [dif_pos (hi.trans_le hj),← mag_cast,Rat.cast_eq_zero]
    rfl
  have hu (i : ℕ) (hi : i < j) (v : V) :
      |entry p k (cut x) i v| ≤ 1 ↔ |(setup p k).col x i v| ≤ 1 := by
    rw [← entry_cast _ _ _ _ (hi.trans_le hj)]
    norm_cast
  have he (i : ℕ) (hi : i < j) (v : V) :
      (Fintype.card V:ℚ)*(entry p k (cut x) i v)^2 ≤ 4 ↔
      (Fintype.card V:ℝ)*((setup p k).col x i v)^2 ≤ 4 := by
    rw [← entry_cast _ _ _ _ (hi.trans_le hj)]
    norm_cast
  have hg (i : ℕ) (hi : i < j) (l : ℕ) (hl : l < j) :
      |(∑ v, entry p k (cut x) i v * entry p k (cut x) l v) -
        if i = l then 1 else 0| ≤ tol (Fintype.card V) k ↔
      |(∑ v, (setup p k).col x i v * (setup p k).col x l v) -
        if i = l then 1 else 0| ≤ (setup p k).ε := by
    simp only [← entry_cast _ _ _ _ (hi.trans_le hj),← entry_cast _ _ _ _ (hl.trans_le hj)]
    change _ ↔ _ ≤ tolerance _ _
    rw [← tol_cast]
    split <;> norm_cast
  constructor
  · rintro ⟨a,b,c,d⟩
    exact ⟨fun i hi v => (hz i hi v).mp (a i hi v),fun i hi v => (hu i hi v).mp (b i hi v),
      fun i hi h v => (he i hi v).mp (c i hi h v),fun i hi l hl => (hg i hi l hl).mp (d i hi l hl)⟩
  · intro h
    exact ⟨fun i hi v => (hz i hi v).mpr (h.zero i hi v),fun i hi v => (hu i hi v).mpr (h.unit i hi v),
      fun i hi e v => (he i hi v).mpr (h.early i hi e v),
      fun i hi l hl => (hg i hi l hl).mpr (h.gram i hi l hl)⟩

theorem round_cast (x : ℚ) : round x = round (x:ℝ) := by
  rw [round_eq,round_eq,eq_comm,Int.floor_eq_iff]
  have h := Int.floor_eq_iff.mp (rfl : ⌊x + 1/2⌋ = ⌊x + 1/2⌋)
  have a := (Rat.cast_le (K := ℝ)).mpr h.1
  have b := (Rat.cast_lt (K := ℝ)).mpr h.2
  push_cast at a b
  exact ⟨a,b⟩

theorem read_cast (p : Param V K) (k : ℕ) (x : Word V) :
    liftMatrix (readKey p k (cut x)) = recover p k x := by
  ext u v
  have he : (signedSum p k (cut x) u v : ℝ) = approx p k x u v := by
    unfold signedSum approx
    rw [Rat.cast_sum]
    refine sum_congr rfl fun i _ => ?_
    simp only [Rat.cast_mul,entry_cast p k x i.val i.isLt,energy_cast]
  simp only [liftMatrix,map_apply,Rat.coe_castHom,readKey,of_apply,
    Rat.cast_intCast,round_cast,he,recover]

variable [DecidableEq V]
open scoped Classical

theorem steps_eq (p : Param V K) (k : ℕ) {j : ℕ} (hj : j ≤ Fintype.card V) :
    steps p k j = ((setup p k).prefixes j).image cut := by
  induction j with
  | zero => simp [steps,Plan.prefixes]; rfl
  | succ j ih =>
    rw [steps,dif_pos (show j < Fintype.card V from hj),ih (by omega),image_biUnion,Plan.prefixes,biUnion_image]
    refine biUnion_congr rfl fun x _ => ?_
    rw [image_image]
    have eq : (fun y : V → Bool => Function.update (cut x) ⟨j,hj⟩ y) =
        cut ∘ Function.update x j := funext (cut_update x hj)
    rw [← eq]
    apply congrArg (Finset.image _)
    ext y
    simp only [Plan.children,mem_filter,mem_univ,true_and,cut_update _ (show j < Fintype.card V from hj),good_iff p k hj]

theorem segment_eq (p : Param V K) (k : ℕ) :
    (segment p k).image liftMatrix = batch p k := by
  rw [segment,weight_eq,batch,Plan.sparse]
  split
  · rw [steps_eq p k le_rfl,image_image,image_image]
    exact image_congr fun x _ => read_cast p k x
  · simp

theorem keys_eq (V : Type*) [Fintype V] [DecidableEq V] (K : ℕ) :
    (keys V K).image liftMatrix = search V K := by
  rw [keys,search,biUnion_image]
  ext M
  simp only [mem_biUnion,mem_univ,true_and,biUnion_image,segment_eq]

theorem card_keys (V : Type*) [Fintype V] [DecidableEq V] (K : ℕ) :
    (keys V K).card ≤ trials V K := by
  rw [← card_image_of_injective _ lift_injective,keys_eq]
  exact search_card V K

end A57.Compute
