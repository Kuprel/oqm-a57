import A57
import Mathlib.Combinatorics.SimpleGraph.Diam
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Average mixing on primitive distance-regular graphs

The full-rank statement was previously claimed by Jaime Nistal in December 2026.
We prove it via an explicit sum of centered ball outer products, using the
distance relations directly. See the manuscript for the source and derivation.
-/

set_option autoImplicit false

/-! Commuting matrices detect the row relations of the average-state Gram factor. -/
noncomputable section
namespace A57.Modes
open Matrix Finset
variable {V : Type*} [Fintype V] [DecidableEq V] {A : Matrix V V ℝ} (D : Modes A)

def Relation (z : V → ℝ) : Prop := D.featureᵀ *ᵥ z = 0

theorem total {z : V → ℝ} (hz : D.Relation z) : ∑ x, z x = 0 := by
  calc
    _ = ∑ x, (∑ i, D.feature x (i,i)) * z x := by
      refine sum_congr rfl fun x _ => ?_
      have h : (∑ i, D.feature x (i,i)) = 1 := D.mass_one x
      rw [h,one_mul]
    _ = 0 := by
      simp only [sum_mul]
      rw [sum_comm]
      exact sum_eq_zero fun i _ => congrFun hz (i,i)

theorem diagonal_zero {z : V → ℝ} (hz : D.Relation z)
    (K : Matrix V V ℝ) (hK : A * K = K * A) : ∑ x, K x x * z x = 0 := by
  let B := D.Qᵀ * K * D.Q
  have hB : diagonal D.energy * B = B * diagonal D.energy := by
    rw [D.decomp] at hK
    have h := congrArg (fun T => D.Qᵀ * T * D.Q) hK
    simp only [← Matrix.mul_assoc, D.cols, one_mul] at h
    simpa only [B, Matrix.mul_assoc, D.cols, Matrix.mul_one] using h
  have hdiag (x : V) : K x x = ∑ ij : V × V, D.feature x ij * B ij.1 ij.2 := by
    have he : D.Q * B * D.Qᵀ = K := by
      unfold B
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, D.rows, one_mul,
        Matrix.mul_assoc, D.rows, Matrix.mul_one]
    conv_lhs => rw [← he, Matrix.mul_assoc]
    simp only [mul_apply, transpose_apply, Fintype.sum_prod_type, Finset.mul_sum]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    by_cases h : D.energy i = D.energy j
    · simp only [feature, of_apply, if_pos h]
      ring
    · have e := congrArg (fun T : Matrix V V ℝ => T i j) hB
      simp only [diagonal_mul, mul_diagonal] at e
      have hb : B i j = 0 := (mul_eq_zero.mp
        (show (D.energy i - D.energy j) * B i j = 0 by linear_combination e)).resolve_left
          (sub_ne_zero.mpr h)
      simp [hb]
  simp only [hdiag, sum_mul]
  rw [sum_comm]
  refine sum_eq_zero fun ij _ => ?_
  calc
    _ = (∑ x, D.feature x ij * z x) * B ij.1 ij.2 := by
      rw [sum_mul]
      exact sum_congr rfl fun x _ => by ring
    _ = 0 := by
      have h : ∑ x, D.feature x ij * z x = 0 := congrFun hz ij
      rw [h,zero_mul]

theorem full_of_no_relation (h : ∀ z, D.Relation z → z = 0) :
    D.mixing.rank = Fintype.card V := by
  have hi : Function.Injective D.featureᵀ.mulVecLin :=
    LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr h)
  rw [D.mixing_rank, ← Matrix.rank_transpose, Matrix.rank,
    LinearMap.finrank_range_of_inj hi, Module.finrank_pi]
end A57.Modes
end

/-! A telescoping identity on the distance levels. -/
noncomputable section
namespace A57.Radial
open Finset

def shell (r i : ℕ) : ℝ := if i = r then 1 else 0
def ball (r i : ℕ) : ℝ := if i ≤ r then 1 else 0

def center (k : ℕ → ℝ) (n : ℝ) (r i : ℕ) : ℝ :=
  ball r i - (∑ t ∈ range (r+1), k t) / n

theorem shell_sum {i D : ℕ} (hi : i ≤ D) :
    ∑ r ∈ range (D+1), shell r i = 1 := by
  simp [shell, Nat.lt_succ_of_le hi]

theorem parts (D : ℕ) (f g : ℕ → ℝ) :
    ∑ r ∈ range D, (f r - f (r+1)) * g r =
       (∑ r ∈ range (D+1), f r * (g r - if r = 0 then 0 else g (r-1))) - f D * g D := by
  induction D with
  | zero => simp
  | succ D ih =>
    rw [sum_range_succ, ih, sum_range_succ _ (D+1)]
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    ring

theorem delta_center (k : ℕ → ℝ) (n : ℝ) (r j : ℕ) :
    center k n r j - (if r = 0 then 0 else center k n (r-1) j) =
      shell r j - k r / n := by
  cases r with
  | zero => simp [center,ball,shell]
  | succ r =>
    simp only [center, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel,
      sum_range_succ _ (r+1), add_div, ball, shell]
    split_ifs <;> first | omega | ring

theorem telescope {D i j : ℕ} {k : ℕ → ℝ} {n : ℝ} (hi : i ≤ D) (hj : j ≤ D)
    (hk : k i ≠ 0) (ht : ∑ r ∈ range (D+1), k r = n) (hn : n ≠ 0) :
    ∑ r ∈ range D, (shell r i / k r - shell (r+1) i / k (r+1)) * center k n r j =
      shell i j / k i - 1 / n := by
  have he : center k n D j = 0 := by simp [center,ball,hj,ht,hn]
  rw [parts D (fun r => shell r i / k r) (fun r => center k n r j), he,
      mul_zero, sub_zero]
  simp only [delta_center]
  rw [sum_eq_single_of_mem i (mem_range.mpr (Nat.lt_succ_of_le hi))]
  · rw [show shell i i = 1 by simp [shell]]
    field_simp
  · intro a _ ha
    simp [shell, Ne.symm ha]

theorem center_sq (k : ℕ → ℝ) (n : ℝ) {D r : ℕ} (hr : r < D) (i j : ℕ) :
    center k n r i ^ 2 - center k n r j ^ 2 =
      (center k n r i - center k n r j) * (center k n r 0 + center k n r D) := by
  simp only [center,ball, Nat.zero_le, not_le.mpr hr, ↓reduceIte]
  split_ifs <;> ring
end A57.Radial
end

/-! Graph definitions use actual shortest-path distances and ordinary intersection numbers. -/
noncomputable section
namespace A57
open Matrix Finset Radial
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

/-- All intersection numbers depend only on the two radii and the separation.
The real-valued sums here count vertices by their 0-1 indicators. -/
def Intersections (p : ℕ → ℕ → ℕ → ℝ) : Prop :=
  ∀ (x y : V) (i j : ℕ),
    ∑ z, shell i (G.dist x z) * shell j (G.dist y z) = p i j (G.dist x y)

def DistanceRegular : Prop := G.Connected ∧ ∃ p, Intersections G p

def distanceGraph (r : ℕ) : SimpleGraph V where
  Adj x y := x ≠ y ∧ G.dist x y = r
  symm := by
    constructor
    rintro x y ⟨hne, he⟩
    exact ⟨Ne.symm hne, G.dist_comm.trans he⟩
  loopless := by
    constructor
    exact fun x h => h.1 rfl

/-- Primitivity of the distance scheme, including every nonzero distance. -/
def Primitive : Prop := ∀ r, 0 < r → r ≤ G.diam → (distanceGraph G r).Connected

omit [Fintype V] in
theorem propagate {S : Type*} (hc : G.Connected) (f : V → S)
    (he : ∀ x y, G.Adj x y → f x = f y) (x y : V) : f x = f y := by
  obtain ⟨w⟩ := hc x y
  induction w with
  | nil => rfl
  | cons h _ ih => exact (he _ _ h).trans ih

namespace Intersections
variable {G} {p : ℕ → ℕ → ℕ → ℝ}

def size (p : ℕ → ℕ → ℕ → ℝ) (r : ℕ) := p r r 0
def weight (p : ℕ → ℕ → ℕ → ℝ) (r : ℕ) := size p r * p (r+1) 1 r

theorem volume (hp : Intersections G p) (x : V) (r : ℕ) :
    ∑ z, shell r (G.dist x z) = size p r := by
  have h := hp x x r r
  rw [SimpleGraph.dist_self] at h
  refine Eq.trans (sum_congr rfl fun z _ => ?_) h
  simp [shell]

theorem zero_size (hp : Intersections G p) (hc : G.Connected) : size p 0 = 1 := by
  obtain ⟨x⟩ := hc.nonempty
  rw [← hp.volume x]
  rw [sum_eq_single_of_mem x (mem_univ x)]
  · simp [shell]
  · intro y _ h
    exact if_neg (mt hc.dist_eq_zero_iff.mp (Ne.symm h))

theorem le_diam (hc : G.Connected) (x y : V) : G.dist x y ≤ G.diam :=
  have := hc.nonempty
  G.dist_le_diam (SimpleGraph.connected_iff_ediam_ne_top.mp hc)

theorem total_size (hp : Intersections G p) (hc : G.Connected) :
    ∑ r ∈ range (G.diam+1), size p r = (Fintype.card V : ℝ) := by
  obtain ⟨x⟩ := hc.nonempty
  simp only [← hp.volume x]
  rw [sum_comm]
  simp only [shell_sum (le_diam hc x _)]
  simp

theorem realized (hp : Intersections G p) {x y z : V} {i j : ℕ}
    (hi : G.dist x z = i) (hj : G.dist y z = j) : 0 < p i j (G.dist x y) := by
  rw [← hp x y i j]
  apply sum_pos'
  · intro a _
    unfold shell
    split_ifs <;> norm_num
  · exact ⟨z, mem_univ _, by simp [shell, hi, hj]⟩

theorem size_pos (hp : Intersections G p) {x y : V} {r : ℕ}
    (he : G.dist x y = r) : 0 < size p r := by
  simpa [size] using hp.realized he he

omit [Fintype V] in
theorem boundary (hc : G.Connected) {r : ℕ} (hr : r < G.diam) :
    ∃ x y z, G.dist x y = r ∧ G.dist x z = r+1 ∧ G.Adj y z := by
  have := hc.nonempty
  obtain ⟨x,z,hz⟩ := G.exists_dist_eq_diam
  by_contra! h
  have eq : ∀ u v, G.Adj u v → (G.dist x u ≤ r) = (G.dist x v ≤ r) := by
    intro u v huv
    have hdiff := huv.diff_dist_adj (u := x)
    apply propext
    constructor
    · intro hu
      by_contra hv
      exact h x u v (by omega) (by omega) huv
    · intro hv
      by_contra hu
      exact h x v u (by omega) (by omega) huv.symm
  have e := propagate G hc (fun v => G.dist x v ≤ r) eq x z
  simp [hz,hr.not_ge] at e

theorem weight_pos (hp : Intersections G p) (hc : G.Connected)
    {r : ℕ} (hr : r < G.diam) : 0 < weight p r := by
  obtain ⟨x,y,z,hxy,hxz,hyz⟩ := boundary hc hr
  have ht := hp.realized hxz (SimpleGraph.dist_eq_one_iff_adj.mpr hyz)
  rw [hxy] at ht
  exact mul_pos (hp.size_pos hxy) ht

theorem all_pos (hp : Intersections G p) (hc : G.Connected) {r : ℕ}
    (hr : r ≤ G.diam) : 0 < size p r := by
  rcases hr.eq_or_lt with h|h
  · have := hc.nonempty
    obtain ⟨x,y,he⟩ := G.exists_dist_eq_diam
    exact hp.size_pos (he.trans h.symm)
  · obtain ⟨x,y,_,he,_⟩ := boundary hc h
    exact hp.size_pos he

end Intersections
end A57
end

/-! The Laplacian of a ball is supported on the two shells along its boundary. -/
noncomputable section
namespace A57.Intersections
open Matrix Finset Radial
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

def lap (f : V → ℝ) (u : V) : ℝ :=
  ∑ v, shell 1 (G.dist u v) * (f u - f v)

def cut {V : Type*} [Fintype V] (p : ℕ → ℕ → ℕ → ℝ) (r i : ℕ) : ℝ :=
  center (size p) (Fintype.card V) r i

variable {G} {p : ℕ → ℕ → ℕ → ℝ}

theorem lap_total (f : V → ℝ) : ∑ u, lap G f u = 0 := by
  unfold lap
  simp only [mul_sub, sum_sub_distrib]
  apply sub_eq_zero.mpr
  rw [sum_comm]
  refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
  rw [G.dist_comm]

omit [Fintype V] in
theorem crossing (x u v : V) (r : ℕ) :
    shell 1 (G.dist u v) * (ball r (G.dist x u) - ball r (G.dist x v)) =
    shell r (G.dist x u) * (shell (r+1) (G.dist x v) * shell 1 (G.dist u v)) -
    shell (r+1) (G.dist x u) * (shell r (G.dist x v) * shell 1 (G.dist u v)) := by
  by_cases h : G.dist u v = 1
  · have hd := (SimpleGraph.dist_eq_one_iff_adj.mp h).diff_dist_adj (u := x)
    simp only [shell,ball,h,↓reduceIte,mul_one,one_mul]
    split_ifs <;> first | omega | norm_num
  · simp [shell,h]

theorem lap_ball (hp : Intersections G p) (x u : V) (r : ℕ) :
    lap G (fun v => ball r (G.dist x v)) u =
      shell r (G.dist x u) * p (r+1) 1 r -
      shell (r+1) (G.dist x u) * p r 1 (r+1) := by
  unfold lap
  simp only [crossing, sum_sub_distrib, ← Finset.mul_sum, hp x u]
  unfold shell
  split_ifs <;> simp_all only [zero_mul]

theorem balance (hp : Intersections G p) (x : V) (r : ℕ) :
    weight p r = size p (r+1) * p r 1 (r+1) := by
  have h := lap_total (G := G) (fun v => ball r (G.dist x v))
  simp only [hp.lap_ball, sum_sub_distrib, ← sum_mul, hp.volume] at h
  exact sub_eq_zero.mp h

theorem flux (hp : Intersections G p) (hc : G.Connected) (x u : V) {r : ℕ} (hr : r < G.diam) :
    lap G (fun v => cut (V := V) p r (G.dist x v)) u / weight p r =
      shell r (G.dist x u) / size p r - shell (r+1) (G.dist x u) / size p (r+1) := by
  have h : lap G (fun v => cut (V := V) p r (G.dist x v)) u =
      lap G (fun v => ball r (G.dist x v)) u := by
    unfold lap cut center
    simp only [sub_sub_sub_cancel_right]
  rw [h,hp.lap_ball, div_eq_iff (hp.weight_pos hc hr).ne', sub_mul]
  congr 1
  · rw [weight, ← mul_assoc, div_mul_cancel₀ _ (hp.all_pos hc hr.le).ne']
  · rw [hp.balance x, ← mul_assoc, div_mul_cancel₀ _ (hp.all_pos hc hr).ne']

end A57.Intersections
end

/-! Centered ball indicators give an explicit Green matrix at each vertex. -/
noncomputable section
namespace A57.Intersections
open Matrix Finset Radial
variable {V : Type*} [Fintype V] (G : SimpleGraph V) (p : ℕ → ℕ → ℕ → ℝ)

def green (i j : ℕ) : ℝ :=
  ∑ r ∈ range G.diam, (cut (V := V) p r i * cut (V := V) p r j) / weight p r

def witness (x : V) : Matrix V V ℝ :=
  Matrix.of fun u v => green G p (G.dist x u) (G.dist x v)

theorem green_symm (i j : ℕ) : green G p i j = green G p j i := by
  unfold green
  exact sum_congr rfl fun _ _ => by rw [mul_comm]

variable {G p}

theorem green_lap (hp : Intersections G p) (hc : G.Connected)
    (x u : V) {j : ℕ} (hj : j ≤ G.diam) :
    lap G (fun v => green G p (G.dist x v) j) u =
      shell j (G.dist x u) / size p j - 1 / (Fintype.card V : ℝ) := by
  have := hc.nonempty
  have hn : (Fintype.card V : ℝ) ≠ 0 := by positivity
  have hi := le_diam hc x u
  calc
    _ = ∑ r ∈ range G.diam, (lap G (fun v => cut (V := V) p r (G.dist x v)) u /
        weight p r) * cut (V := V) p r j := by
      simp only [lap, green, ← sum_sub_distrib, Finset.mul_sum, sum_div, sum_mul]
      rw [sum_comm]
      exact sum_congr rfl fun r _ => sum_congr rfl fun v _ => by ring
    _ = shell (G.dist x u) j / size p (G.dist x u) - 1 / (Fintype.card V : ℝ) := by
      refine Eq.trans (sum_congr rfl fun r hr => ?_)
        (telescope hi hj (hp.all_pos hc hi).ne' (hp.total_size hc) hn)
      rw [hp.flux hc x u (mem_range.mp hr)]
      rfl
    _ = _ := by
      by_cases he : G.dist x u = j
      · rw [he]
      · simp [shell,he,Ne.symm he]

theorem green_diff (G : SimpleGraph V) (p : ℕ → ℕ → ℕ → ℝ) (i j : ℕ) :
    green G p i i - green G p j j =
    (green G p i 0 - green G p j 0) + (green G p i G.diam - green G p j G.diam) := by
  simp only [green, ← sum_sub_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun r hr => ?_
  have h := center_sq (size p) (Fintype.card V) (mem_range.mp hr) i j
  unfold cut
  rw [← sub_div, ← sub_div, ← sub_div, ← add_div]
  congr 1
  linear_combination h

theorem diagonal_lap (hp : Intersections G p) (hc : G.Connected) (x u : V) :
    lap G (fun v => witness G p v x x) u =
      shell 0 (G.dist x u) + shell G.diam (G.dist x u) / size p G.diam -
      2 / (Fintype.card V : ℝ) := by
  calc
    _ = lap G (fun v => green G p (G.dist x v) 0) u +
        lap G (fun v => green G p (G.dist x v) G.diam) u := by
      unfold lap
      rw [← sum_add_distrib]
      refine sum_congr rfl fun v _ => ?_
      simp only [witness, of_apply, G.dist_comm (u := u) (v := x),
        G.dist_comm (u := v) (v := x), green_diff, mul_add]
    _ = _ := by
      rw [hp.green_lap hc x u (Nat.zero_le _), hp.green_lap hc x u le_rfl, hp.zero_size hc]
      ring

variable [DecidableRel G.Adj]

theorem lap_column (hp : Intersections G p) (K : Matrix V V ℝ) (u v : V) :
    lap G (fun a => K a v) u = size p 1 * K u v - (G.adjMatrix ℝ * K) u v := by
  simp only [lap, mul_sub, sum_sub_distrib, ← sum_mul, hp.volume, mul_apply]
  simp [SimpleGraph.adjMatrix_apply,shell]

theorem commutes (hp : Intersections G p) (hc : G.Connected) (x : V) :
    G.adjMatrix ℝ * witness G p x = witness G p x * G.adjMatrix ℝ := by
  let K := witness G p x
  have he (u v : V) : size p 1 * K u v - (G.adjMatrix ℝ * K) u v =
      shell (G.dist x v) (G.dist x u) / size p (G.dist x v) - 1 / (Fintype.card V : ℝ) :=
    (hp.lap_column K u v).symm.trans (hp.green_lap hc x u (le_diam hc x v))
  have hs (u v : V) : K u v = K v u := green_symm G p _ _
  ext u v
  change (G.adjMatrix ℝ * K) u v = (K * G.adjMatrix ℝ) u v
  have htrans : (K * G.adjMatrix ℝ) u v = (G.adjMatrix ℝ * K) v u := by
    rw [mul_apply,mul_apply]
    refine sum_congr rfl fun i _ => ?_
    rw [hs u i,mul_comm]
    exact congrArg (fun t => t * K i u) (G.isSymm_adjMatrix.apply v i)
  rw [htrans]
  have h := he u v
  have h' := he v u
  rw [hs u v] at h
  by_cases hd : G.dist x u = G.dist x v
  · rw [hd] at h h'
    exact sub_right_inj.mp (h.trans h'.symm)
  · simp only [shell, if_neg hd, if_neg (Ne.symm hd), zero_div] at h h'
    exact sub_right_inj.mp (h.trans h'.symm)

end A57.Intersections
end

/-! Every row relation alternates along the maximum-distance edges. -/
noncomputable section
namespace A57.Intersections
open Matrix Finset Radial
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {p : ℕ → ℕ → ℕ → ℝ}
    [DecidableRel G.Adj] [DecidableEq V] {D : Modes (G.adjMatrix ℝ)} {z : V → ℝ}

theorem endpoint (hp : Intersections G p) (hc : G.Connected)
    (hz : D.Relation z) (u : V) :
    ∑ x, shell G.diam (G.dist u x) * (z u + z x) = 0 := by
  have hw (a : V) : ∑ x, witness G p a x x * z x = 0 :=
    D.diagonal_zero hz _ (hp.commutes hc a)
  have hs : ∑ x, lap G (fun v => witness G p v x x) u * z x = 0 := by
    unfold lap
    simp only [sum_mul]
    rw [sum_comm]
    refine sum_eq_zero fun v _ => ?_
    simp only [mul_assoc, ← Finset.mul_sum, sub_mul, sum_sub_distrib, hw, sub_self, mul_zero]
  have hzero : ∑ x, shell 0 (G.dist x u) * z x = z u := by
    rw [sum_eq_single_of_mem u (mem_univ u)]
    · simp [shell]
    · intro v _ h
      have he : G.dist v u ≠ 0 := mt hc.dist_eq_zero_iff.mp h
      simp [shell, he]
  have ht := D.total hz
  simp only [hp.diagonal_lap hc, sub_mul, add_mul, sum_sub_distrib,
    sum_add_distrib, hzero, ← Finset.mul_sum, ht, mul_zero, sub_zero] at hs
  have hpos := (hp.all_pos hc (le_refl G.diam)).ne'
  have he : ∑ x, shell G.diam (G.dist x u) / size p G.diam * z x =
      (∑ x, shell G.diam (G.dist u x) * z x) / size p G.diam := by
    rw [sum_div]
    refine sum_congr rfl fun x _ => ?_
    rw [G.dist_comm, div_mul_eq_mul_div]
  rw [he, add_comm, ← eq_neg_iff_add_eq_zero, div_eq_iff hpos] at hs
  simp only [mul_add, sum_add_distrib, ← sum_mul, hp.volume, hs]
  ring

theorem alternates (hp : Intersections G p) (hc : G.Connected)
    (hz : D.Relation z) (u v : V) (h : G.dist u v = G.diam) : z u + z v = 0 := by
  let E (a b : V) := shell G.diam (G.dist a b) * (z a + z b) ^ 2
  have nn (a b : V) : 0 ≤ E a b := by
    unfold E shell
    split_ifs <;> simp [sq_nonneg]
  have aux : ∑ a, ∑ b, shell G.diam (G.dist a b) * (z a + z b) * z a = 0 := by
    simp only [← sum_mul, hp.endpoint hc hz, zero_mul, sum_const_zero]
  have ht : ∑ a, ∑ b, E a b = 0 := by
    have splitE (a b : V) : E a b =
        shell G.diam (G.dist a b) * (z a + z b) * z a +
        shell G.diam (G.dist b a) * (z b + z a) * z b := by
      unfold E
      rw [G.dist_comm]
      ring
    simp only [splitE, sum_add_distrib]
    rw [aux, zero_add, sum_comm, aux]
  have hv := (sum_eq_zero_iff_of_nonneg
    (fun a _ => sum_nonneg (fun b _ => nn a b))).mp ht u (mem_univ u)
  have he := (sum_eq_zero_iff_of_nonneg (fun b _ => nn u b)).mp hv v (mem_univ v)
  simpa [E,shell,h] using he

end A57.Intersections
end

/-! Primitivity rules out a nonzero alternating vector, except at order two. -/
noncomputable section
namespace A57
open Matrix Finset Radial Intersections
variable {V : Type*} [Fintype V] {G : SimpleGraph V}

/-- A connected graph on more than two vertices has two distinct vertices
with a common neighbor. -/
theorem fork (hc : G.Connected) (hn : 2 < Fintype.card V) :
    ∃ a b t, a ≠ b ∧ G.Adj a t ∧ G.Adj b t := by
  obtain ⟨u,v,w,huv,huw,hvw⟩ := Fintype.two_lt_card_iff.mp hn
  obtain ⟨t, ht⟩ := (hc u v).nonempty_neighborSet_left huv
  change G.Adj u t at ht
  by_contra! h
  have uniq (a b x : V) (ha : G.Adj a x) (hb : G.Adj b x) : a = b := by
    by_contra hab
    exact h a b x hab ha hb
  let P (a : V) := a = u ∨ a = t
  have step (a b : V) (e : G.Adj a b) : P a → P b := by
    rintro (rfl|rfl)
    · exact Or.inr (uniq _ _ _ e.symm ht.symm)
    · exact Or.inl (uniq _ _ _ e.symm ht)
  have allP (a : V) : P a := by
    rw [← propagate G hc P (fun i j e => propext ⟨step i j e,step j i e.symm⟩) u a]
    exact Or.inl rfl
  exact hvw (((allP v).resolve_left (Ne.symm huv)).trans
    ((allP w).resolve_left (Ne.symm huw)).symm)

theorem no_alternation (hG : DistanceRegular G) (hP : Primitive G)
    (hn : Fintype.card V ≠ 2) (z : V → ℝ)
    (ha : ∀ u v, G.dist u v = G.diam → z u + z v = 0) : z = 0 := by
  obtain ⟨hc,p,hp⟩ := hG
  rcases le_or_gt (Fintype.card V) 1 with h|h
  · have := Fintype.card_le_one_iff_subsingleton.mp h
    have hd : G.diam = 0 := SimpleGraph.diam_eq_zero.mpr (.inr ‹_›)
    funext u
    have hh := ha u u (by simp [hd])
    simpa using show z u = 0 by linarith
  have := Fintype.one_lt_card_iff_nontrivial.mp h
  have hd := Nat.pos_of_ne_zero (SimpleGraph.connected_iff_diam_ne_zero.mp hc)
  obtain ⟨a,b,t,hab,hat,hbt⟩ := fork (hP G.diam hd le_rfl) (by omega)
  have pos : 0 < p G.diam G.diam (G.dist a b) := hp.realized hat.2 hbt.2
  have eq (x y : V) (he : (distanceGraph G (G.dist a b)).Adj x y) : z x = z y := by
    have ex : ∃ w, G.dist x w = G.diam ∧ G.dist y w = G.diam := by
      by_contra! hnone
      have hz : p G.diam G.diam (G.dist x y) = 0 := by
        rw [← hp x y]
        refine sum_eq_zero fun w _ => ?_
        by_cases hw : G.dist x w = G.diam
        · simp [shell, hnone w hw]
        · simp [shell, hw]
      rw [he.2] at hz
      exact pos.ne' hz
    obtain ⟨w,hx,hy⟩ := ex
    exact (eq_neg_iff_add_eq_zero.mpr (ha x w hx)).trans
      (eq_neg_iff_add_eq_zero.mpr (ha y w hy)).symm
  have all_eq := propagate _ (hP _ (hc.pos_dist_of_ne hab) (le_diam hc a b)) z eq
  funext x
  change z x = 0
  linarith [all_eq x a, all_eq x t, ha a t hat.2]

variable (G) [DecidableRel G.Adj] [DecidableEq V]

/-- A57, full rank for primitive distance-regular graphs of every order except two. -/
theorem primitive_full_rank (hG : DistanceRegular G) (hP : Primitive G)
    (hn : Fintype.card V ≠ 2) : (averageMixing G).rank = Fintype.card V := by
  apply (modes (adjacency_hermitian G)).full_of_no_relation
  intro z hz
  obtain ⟨_,p,hp⟩ := hG
  exact no_alternation ⟨‹G.Connected›,p,hp⟩ hP hn z (hp.alternates ‹G.Connected› hz)

/-- The unique connected two-vertex graph has rank one, even if called primitive. -/
theorem order_two (hc : G.Connected) (hn : Fintype.card V = 2) :
    (averageMixing G).rank = 1 := by
  have := Fintype.one_lt_card_iff_nontrivial.mp (show 1 < Fintype.card V by omega)
  obtain ⟨a,b,hab⟩ := exists_pair_ne V
  have all_ab (v : V) : v = a ∨ v = b := by
    by_contra! h
    have := Fintype.two_lt_card_iff.mpr ⟨v,a,b,h.1,h.2,hab⟩
    omega
  have e : G.Adj a b := by
    obtain ⟨u,hu⟩ := (hc a b).nonempty_neighborSet_left hab
    change G.Adj a u at hu
    rwa [← (all_ab u).resolve_left hu.ne.symm]
  let D := modes (adjacency_hermitian G)
  have hs : D.feature.row a = D.feature.row b := by
    apply (D.swap_iff a b).mp
    refine ⟨fun k => if k = 1 then 1 else 0, ?_, ?_⟩ <;> intro v <;>
      rcases all_ab v with rfl|rfl <;>
      simp [hn,SimpleGraph.adjMatrix_apply,one_apply,hab, Ne.symm hab, e,e.symm]
  have hr : Set.range D.feature.row = {D.feature.row a} := by
    ext y
    constructor
    · rintro ⟨v,rfl⟩
      rcases all_ab v with rfl|rfl
      · rfl
      · exact hs.symm
    · rintro rfl
      exact Set.mem_range_self _
  have hne : D.feature.row a ≠ 0 := by
    intro h
    have h1 := D.mass_one a
    simp [h] at h1
  change D.mixing.rank = 1
  rw [D.mixing_rank, rank_eq_finrank_span_row, hr, finrank_span_singleton hne]

/-- Both directions and the small-order convention in one statement. -/
theorem primitive_rank (hG : DistanceRegular G) (hP : Primitive G) :
    (averageMixing G).rank = if Fintype.card V = 2 then 1 else Fintype.card V := by
  split
  · exact order_two G hG.1 ‹_›
  · exact primitive_full_rank G hG hP ‹_›

end A57
end
