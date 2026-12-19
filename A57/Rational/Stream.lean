import A57.Rational.Extract

/-!
# Listing without global duplicate removal

The executable prefix search concatenates children of distinct parents
directly. They cannot collide. Equal keys from different parameter or
sign choices are allowed to recur. Extraction can be run separately for
each occurrence, so no linear scan of a global output table is needed.
-/

set_option autoImplicit false
namespace A57.Compute
open A57.Search SpectralMixing.Layers.Exact Matrix Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {K : ℕ}

def next (p : Param V K) (k : ℕ) (i : Index V) (x : Signs V) :=
  (univ.filter fun y => GoodQ p k (i.val+1) (Function.update x i y)).image
    (Function.update x i)

def walk (p : Param V K) (k : ℕ) : ℕ → Multiset (Signs V)
  | 0 => {fun _ _ => true}
  | j+1 =>
    if h : j < Fintype.card V then
      (walk p k j).bind fun x => (next p k ⟨j,h⟩ x).val
    else 0

def leaves (p : Param V K) (k : ℕ) :=
  if 245760 * weight p k ≤ Fintype.card V * Fintype.card V then
    (walk p k (Fintype.card V)).map (readKey p k) else 0

def stream (V : Type*) [Fintype V] [DecidableEq V] (K : ℕ) :=
  (univ : Finset (Param V K)).val.bind fun p => (range K).val.bind (leaves p)

theorem tail_true (p : Param V K) (k : ℕ) {j : ℕ} {x : Signs V} (hx : x ∈ steps p k j)
    (i : Index V) (hi : j ≤ i.val) : x i = fun _ => true := by
  induction j generalizing x with
  | zero =>
    rw [steps,mem_singleton] at hx
    rw [hx]
  | succ j ih =>
    rw [steps,dif_pos (show j < Fintype.card V by omega)] at hx
    obtain ⟨z,hz,he⟩ := mem_biUnion.mp hx
    obtain ⟨y,_,rfl⟩ := mem_image.mp he
    rw [Function.update_of_ne (fun e => by have h := congrArg Fin.val e; dsimp at h; omega)]
    exact ih hz (by omega)

theorem separate_next (p : Param V K) (k : ℕ) (i : Index V)
    {x y : Signs V} (hx : x ∈ steps p k i.val) (hy : y ∈ steps p k i.val)
    (hne : x ≠ y) : Disjoint (next p k i x).val (next p k i y).val := by
  apply Multiset.disjoint_left.mpr
  intro z hz he
  obtain ⟨u,_,rfl⟩ := mem_image.mp (mem_val.mp hz)
  obtain ⟨w,_,eq⟩ := mem_image.mp (mem_val.mp he)
  apply hne
  funext j
  by_cases e : j = i
  · rw [e,tail_true p k hx i le_rfl,tail_true p k hy i le_rfl]
  · simpa only [Function.update_of_ne e] using (congrFun eq j).symm

theorem walk_eq (p : Param V K) (k j : ℕ) :
    walk p k j = (steps p k j).val := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [walk,steps]
    split
    · rename_i hj
      rw [ih]
      let f := fun x => (next p k ⟨j,hj⟩ x).val
      have hd : ((steps p k j).val.bind f).Nodup := by
        rw [Multiset.nodup_bind]
        refine ⟨fun x _ => (next p k ⟨j,hj⟩ x).nodup,
          (steps p k j).nodup.pairwise fun x hx y hy hn => ?_⟩
        exact separate_next p k ⟨j,hj⟩ (mem_val.mp hx) (mem_val.mp hy) hn
      have he : ((steps p k j).val.bind f).toFinset =
          (steps p k j).biUnion (next p k ⟨j,hj⟩) := by
        ext x
        simp only [Multiset.mem_toFinset,Multiset.mem_bind,f,mem_val,mem_biUnion]
      have eq := congrArg Finset.val he
      rw [Multiset.toFinset_val,Multiset.dedup_eq_self.mpr hd] at eq
      exact eq
    · rfl

theorem leaves_eq (p : Param V K) (k : ℕ) :
    (leaves p k).toFinset = segment p k := by
  rw [leaves,segment]
  split
  · rw [walk_eq,Multiset.toFinset_map]
    simp
  · simp

theorem stream_eq (V : Type*) [Fintype V] [DecidableEq V] (K : ℕ) :
    (stream V K).toFinset = keys V K := by
  ext Z
  simp only [stream,keys,Multiset.mem_toFinset,Multiset.mem_bind,
    mem_val,mem_biUnion,← leaves_eq]

end A57.Compute
