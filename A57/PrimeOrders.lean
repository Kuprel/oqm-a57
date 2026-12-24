import A57.Gap.Compression

/-!
# Two states and four times a prime

Write g for the greatest common divisor of the two class sizes. At one
vertex Bessel's inequality bounds the cross coefficients of orthogonal
irrational modes. Each coefficient is a nonzero multiple of a class
size divided by g, so at most g squared over four modes are balanced
and orthogonal. The other eigenvalues are integers, and the energy
bound leaves no room for them when g is four and the order exceeds twenty.

At order twenty both inequalities are tight. Equality in Bessel's inequality
on each class hides every integer mode from the cross edges, so an integer
mode seen by a class has that class's diagonal coefficient as its energy.
Those energies have one parity, and on the smaller class only three sign
vectors remain for the other integer modes. Seven distinct energies of one
parity exceed the energy bound.
-/
set_option autoImplicit false
noncomputable section
namespace A57
open Matrix Finset SpectralMixing A57.Order
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj] {D : Modes (G.adjMatrix ℝ)}

namespace Signs

namespace Sides
variable (S : Sides D) {i j k f : V}

/-- A balanced family of irrational modes, orthogonal on the second class. -/
structure Family (S : Sides D) (Z : Finset V) : Prop where
  odd : ∀ i ∈ Z, ¬ whole (D.energy i)
  zero : ∀ i ∈ Z, ∑ u, S.part i true u = 0
  perp : ∀ i ∈ Z, ∀ j ∈ Z, i ≠ j → S.part i true ⬝ᵥ S.part j true = 0

theorem Family.bessel {S : Sides D} {Z : Finset V} (F : S.Family Z) :
    4 * ∑ i ∈ Z, (S.block i false true : ℝ)^2 ≤ (S.size true : ℝ)^2 := by
  let w := S.rep false
  let q : ℝ := S.size true
  let o : V → ℝ := fun v => if S.side v = true then 1 else 0
  let r : V → ℝ := fun v => G.adjMatrix ℝ v w * o v
  let c : V → ℝ := fun i => S.block i false true * S.sign i w
  let y : V → ℝ := fun v => ∑ i ∈ Z, c i * S.part i true v
  let ρ := ∑ v, r v
  have cs (i : V) : c i ^ 2 = (S.block i false true : ℝ)^2 := by
    simp only [c,mul_pow,S.sq,mul_one]
  have hr (v : V) : r v ^ 2 = r v := by
    by_cases a : G.Adj v w <;> by_cases b : S.side v = true <;>
      simp [r,o,SimpleGraph.adjMatrix_apply,a,b]
  have hro (v : V) : r v * o v = r v := by
    by_cases b : S.side v = true <;> simp [r,o,b]
  have hoo (v : V) : o v ^ 2 = o v := by
    by_cases b : S.side v = true <;> simp [o,b]
  have ho : ∑ v, o v = q := by simp only [o,sum_boole,q,size,level]
  have hop (i v : V) : S.part i true v * o v = S.part i true v := by
    by_cases b : S.side v = true <;> simp [part,o,b]
  have hrt (i : V) (hi : i ∈ Z) : ∑ v, r v * S.part i true v = c i := by
    have h := S.plane (F.odd i hi) w true
    have hw : S.side w = false := S.chosen false
    have e1 : S.part i false w = S.sign i w := by simp [part,hw]
    have e2 : S.part i true w = 0 := by simp [part,hw]
    rw [e1,e2,mul_zero,add_zero] at h
    refine Eq.trans (sum_congr rfl fun v _ => ?_) h
    simp only [r]
    rw [mul_assoc,mul_comm (o v),hop]
  have hry : ∑ v, r v * y v = ∑ i ∈ Z, c i ^ 2 := by
    simp only [y,Finset.mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun i hi => ?_
    calc _ = c i * ∑ v, r v * S.part i true v := by
          rw [Finset.mul_sum]
          exact sum_congr rfl fun v _ => by ring
      _ = _ := by rw [hrt i hi]; ring
  have hoy : ∑ v, o v * y v = 0 := by
    simp only [y,Finset.mul_sum]
    rw [sum_comm]
    refine sum_eq_zero fun i hi => ?_
    have h := F.zero i hi
    calc _ = c i * ∑ v, S.part i true v := by
          rw [Finset.mul_sum]
          exact sum_congr rfl fun v _ => by linear_combination c i * hop i v
      _ = 0 := by rw [h,mul_zero]
  have hyy : ∑ v, y v ^ 2 = q * ∑ i ∈ Z, c i ^ 2 := by
    have e (v : V) : y v ^ 2 = ∑ i ∈ Z, ∑ j ∈ Z,
        c i * c j * (S.part i true v * S.part j true v) := by
      simp only [y,pow_two,Finset.sum_mul_sum]
      exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
    simp only [e]
    rw [sum_comm,Finset.mul_sum]
    refine sum_congr rfl fun i hi => ?_
    rw [sum_comm,sum_eq_single_of_mem i hi]
    · rw [← Finset.mul_sum]
      have h := S.part_norm i true
      simp only [dotProduct] at h
      rw [h]
      ring
    · intro j hj hn
      rw [← Finset.mul_sum]
      have h := F.perp i hi j hj hn.symm
      unfold dotProduct at h
      rw [h,mul_zero]
  have hz : 0 ≤ ∑ v, (q * r v - ρ * o v - y v)^2 := sum_nonneg fun _ _ => sq_nonneg _
  have expand (v : V) : (q * r v - ρ * o v - y v)^2 =
      q^2 * r v + ρ^2 * o v + y v ^ 2 - 2*q*ρ*r v - 2*q*(r v * y v) + 2*ρ*(o v * y v) := by
    linear_combination q^2 * hr v + ρ^2 * hoo v - 2*q*ρ*hro v
  simp only [expand,sum_add_distrib,sum_sub_distrib,← Finset.mul_sum,ho,hry,hoy,hyy] at hz
  change 0 ≤ q^2*ρ + ρ^2*q + q * ∑ i ∈ Z, c i ^ 2 - 2*q*ρ*ρ - 2*q*∑ i ∈ Z, c i ^ 2 + 2*ρ*0 at hz
  have hq : 0 < q := Nat.cast_pos.mpr (S.size_pos true)
  have hs : ∑ i ∈ Z, c i ^ 2 ≤ q*ρ - ρ^2 := by
    have : 0 ≤ q * (q*ρ - ρ^2 - ∑ i ∈ Z, c i ^ 2) := by linarith
    linarith [nonneg_of_mul_nonneg_right this hq]
  simp only [cs] at hs
  change _ ≤ q^2
  nlinarith [sq_nonneg (q-2*ρ)]

/-- A cross coefficient of an irrational mode is a nonzero multiple of the
second class size divided by the greatest common divisor. -/
theorem block_bound (hi : ¬ whole (D.energy i)) {m : ℕ}
    (hm : S.size true = Nat.gcd (S.size false) (S.size true) * m) :
    (m : ℝ)^2 ≤ (S.block i false true : ℝ)^2 := by
  set p := S.size false
  set q := S.size true with hq
  have h0 : 0 < q := S.size_pos true
  have hg : 0 < Nat.gcd p q := Nat.gcd_pos_of_pos_right p h0
  have hc := S.cross hi
  have hd : (m : ℤ) ∣ S.block i false true := by
    have hqd : (q : ℤ) ∣ p * S.block i false true := ⟨_,hc⟩
    have hn : q ∣ p * (S.block i false true).natAbs := by
      have := Int.natAbs_dvd_natAbs.mpr hqd
      simpa [Int.natAbs_mul] using this
    have h2 : q ∣ Nat.gcd p q * (S.block i false true).natAbs := by
      have := Nat.dvd_gcd hn (Dvd.intro _ rfl : q ∣ q * (S.block i false true).natAbs)
      rwa [Nat.gcd_mul_right] at this
    have h4 : Nat.gcd p q * m ∣ Nat.gcd p q * (S.block i false true).natAbs := by
      rw [← hm]; exact h2
    exact Int.natCast_dvd.mpr (Nat.dvd_of_mul_dvd_mul_left hg h4)
  have ha := Int.le_of_dvd (abs_pos.mpr (S.cross_ne hi).1) ((dvd_abs _ _).mpr hd)
  rw [← sq_abs (S.block i false true : ℝ)]
  exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast ha) 2

/-- At most g squared over four modes in one family. -/
theorem Family.few {S : Sides D} {Z : Finset V} (F : S.Family Z) :
    4 * Z.card ≤ (Nat.gcd (S.size false) (S.size true))^2 := by
  set p := S.size false
  set q := S.size true with hq
  have h0 : 0 < q := S.size_pos true
  have hg : 0 < Nat.gcd p q := Nat.gcd_pos_of_pos_right p h0
  obtain ⟨m,hm⟩ := Nat.gcd_dvd_right p q
  have low (i : V) (hi : i ∈ Z) : (m : ℝ)^2 ≤ (S.block i false true : ℝ)^2 :=
    S.block_bound (F.odd i hi) hm
  have hb := F.bessel
  have hs : (Z.card : ℝ) * (m : ℝ)^2 ≤ ∑ i ∈ Z, (S.block i false true : ℝ)^2 := by
    rw [← nsmul_eq_mul]
    exact card_nsmul_le_sum Z _ _ low
  have hm0 : 0 < m := Nat.pos_of_ne_zero fun e => by rw [e,mul_zero] at hm; omega
  have hf : 4 * (Z.card : ℝ) * (m : ℝ)^2 ≤ ((Nat.gcd p q : ℕ) : ℝ)^2 * (m : ℝ)^2 := by
    have : (q : ℝ) = (Nat.gcd p q : ℕ) * (m : ℝ) := by exact_mod_cast hm
    rw [← mul_pow,← this]
    linarith
  have := le_of_mul_le_mul_right hf (by positivity)
  exact_mod_cast this

include S in
theorem fixed_partner (hi : ¬ whole (D.energy i)) : D.energy i ≠ S.partner i := by
  intro h
  unfold partner at h
  apply S.not_rational hi (((S.block i false false : ℚ) + S.block i true true)/2)
  push_cast
  linarith

/-- The modes left after removing the positive one and its partner. -/
def rest (f : V) := (irrational D f).filter fun i => D.energy i ≠ S.partner f

theorem rest_odd (hi : i ∈ S.rest f) : ¬ whole (D.energy i) :=
  (mem_filter.mp (mem_filter.mp hi).1).2

theorem rest_zero (hp : Positive D f) (hi : i ∈ S.rest f) (b : Bool) :
    ∑ u, S.part i b u = 0 :=
  S.balanced hp (S.rest_odd hi) (mem_erase.mp (mem_filter.mp (mem_filter.mp hi).1).1).1
    (mem_filter.mp hi).2 b

/-- Two modes on the same side of their partners are orthogonal on each class. -/
theorem same_half (hi : ¬ whole (D.energy i)) (hj : ¬ whole (D.energy j)) (hne : i ≠ j)
    (h : (D.energy i < S.partner i ∧ D.energy j < S.partner j) ∨
      (S.partner i < D.energy i ∧ S.partner j < D.energy j)) (b : Bool) :
    S.part i b ⬝ᵥ S.part j b = 0 := by
  have he : D.energy j ≠ D.energy i := fun e => hne (unique S.split S.rank hj i e).symm
  by_cases e : D.energy j = S.partner i
  · have hn : D.energy i ≠ S.partner j := by
      intro g
      rcases h with h|h <;> linarith [h.1,h.2]
    rw [dotProduct_comm]
    exact S.orthogonal hj he.symm hn b (S.sees hi b)
  · exact S.orthogonal hi he e b (S.sees hj b)

theorem irrational_few (hp : Positive D f) : (irrational D f).card ≤
    2 * ((Nat.gcd (S.size false) (S.size true))^2 / 4) + 1 := by
  have h0 : (irrational D f).card ≤ (S.rest f).card + 1 :=
    S.avoid _ (fun _ h => (mem_filter.mp h).2) _
  have low : S.Family ((S.rest f).filter fun i => D.energy i < S.partner i) :=
    ⟨fun i hi => S.rest_odd (mem_filter.mp hi).1,
      fun i hi => S.rest_zero hp (mem_filter.mp hi).1 true,
      fun i hi j hj hne => S.same_half (S.rest_odd (mem_filter.mp hi).1)
        (S.rest_odd (mem_filter.mp hj).1) hne
        (Or.inl ⟨(mem_filter.mp hi).2,(mem_filter.mp hj).2⟩) true⟩
  have high : S.Family ((S.rest f).filter fun i => ¬ D.energy i < S.partner i) := by
    have gt (i : V) (hi : i ∈ (S.rest f).filter fun i => ¬ D.energy i < S.partner i) :
        S.partner i < D.energy i :=
      lt_of_le_of_ne (not_lt.mp (mem_filter.mp hi).2)
        (S.fixed_partner (S.rest_odd (mem_filter.mp hi).1)).symm
    exact ⟨fun i hi => S.rest_odd (mem_filter.mp hi).1,
      fun i hi => S.rest_zero hp (mem_filter.mp hi).1 true,
      fun i hi j hj hne => S.same_half (S.rest_odd (mem_filter.mp hi).1)
        (S.rest_odd (mem_filter.mp hj).1) hne (Or.inr ⟨gt i hi,gt j hj⟩) true⟩
  have h1 := low.few
  have h2 := high.few
  have h3 := card_filter_add_card_filter_not (s := S.rest f) (fun i => D.energy i < S.partner i)
  omega

include S in
/-- The integer modes satisfy the energy bound. -/
theorem integer_bound (hp : Positive D f) : ∃ s : ℕ,
    s + (irrational D f).card + 1 = Fintype.card V ∧
      (s : ℝ) * ((s : ℝ)^2-1) ≤ 3 * (Fintype.card V * (Fintype.card V - 1 : ℝ)) := by
  let s := (univ.erase f).filter fun j => whole (D.energy j)
  obtain ⟨P,hinj⟩ := S.colors
  have he := two_lists s D.energy P (fun j hj => (mem_filter.mp hj).2)
    (fun u hu v hv => hinj u v (mem_filter.mp hu).2 (mem_filter.mp hv).2)
  have hb : (∑ j ∈ s, cost (D.energy j)) ≤ (Fintype.card V : ℝ) * (Fintype.card V - 1 : ℝ) :=
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => sq_nonneg _)).trans
      (budget D hp)
  have hc : s.card + (irrational D f).card = Fintype.card V - 1 := by
    rw [← card_univ,← card_erase_of_mem (mem_univ f)]
    exact card_filter_add_card_filter_not _
  have h0 : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨f⟩
  exact ⟨s.card,by omega,he.trans (by linarith)⟩

/-- The same two classes with their labels exchanged. -/
def swap : Sides D where
  split := S.split
  rank := S.rank
  side u := !S.side u
  rep b := S.rep (!b)
  chosen b := by simp [S.chosen]
  same u v := by simpa using S.same u v

theorem swap_amp (i : V) (b : Bool) : S.swap.amp i b = S.amp i (!b) := rfl

theorem swap_sign (i u : V) : S.swap.sign i u = S.sign i u := by
  simp only [sign,swap_amp]
  simp [swap]

theorem swap_part (i : V) (b : Bool) : S.swap.part i b = S.part i (!b) := by
  funext u
  simp only [part,swap_sign]
  simp only [swap]
  cases b <;> simp

theorem swap_block (i : V) (a b : Bool) : S.swap.block i a b = S.block i (!a) (!b) := by
  simp only [block,coeff,swap_sign]
  simp only [swap]
  refine sum_congr rfl fun v _ => ?_
  cases b <;> simp

theorem swap_size (b : Bool) : S.swap.size b = S.size (!b) := by
  simp only [size,level]
  simp only [swap]
  congr 1
  ext u
  cases b <;> simp

theorem other_amp {b : Bool} (h : S.amp j (!b) = 0) : S.amp j b ≠ 0 := by
  cases b
  · exact (S.nonzero j).resolve_right (by simpa using h)
  · exact (S.nonzero j).resolve_left (by simpa using h)

/-- Two modes carried by the same class are orthogonal there. -/
theorem lone_dot {b : Bool} (hj : S.amp j (!b) = 0) (hk : S.amp k (!b) = 0) (hne : j ≠ k) :
    S.part j b ⬝ᵥ S.part k b = 0 := by
  have e := congrFun (congrFun D.cols j) k
  rw [mul_apply,one_apply,if_neg hne] at e
  apply mul_left_cancel₀ (mul_ne_zero (S.other_amp hj) (S.other_amp hk))
  rw [mul_zero,← e,dotProduct,Finset.mul_sum]
  refine sum_congr rfl fun u _ => ?_
  rw [transpose_apply,S.decompose j u,S.decompose k u]
  cases b
  · simp only [Bool.not_false] at hj hk
    rw [hj,hk]
    ring
  · simp only [Bool.not_true] at hj hk
    rw [hj,hk]
    ring

/-- At most as many orthogonal sign vectors as vertices fit on one class. -/
theorem card_orthogonal (b : Bool) (Z : Finset V)
    (h : ∀ i ∈ Z, ∀ j ∈ Z, i ≠ j → S.part i b ⬝ᵥ S.part j b = 0) :
    Z.card ≤ S.size b := by
  let u := S.rep b
  let y : V → ℝ := fun v => ∑ i ∈ Z, (S.sign i u : ℝ) * S.part i b v
  have hu : y u = Z.card := by
    rw [card_eq_sum_ones,Nat.cast_sum]
    refine sum_congr rfl fun i _ => ?_
    simp only [part,u,S.chosen,if_true]
    rw [← _root_.sq,S.sq,Nat.cast_one]
  have hyy : ∑ v, y v ^ 2 = ∑ _i ∈ Z, (S.size b : ℝ) := by
    have e (v : V) : y v ^ 2 = ∑ i ∈ Z, ∑ k ∈ Z,
        (S.sign i u : ℝ) * S.sign k u * (S.part i b v * S.part k b v) := by
      simp only [y,pow_two,Finset.sum_mul_sum]
      exact sum_congr rfl fun i _ => sum_congr rfl fun k _ => by ring
    simp only [e]
    rw [sum_comm]
    refine sum_congr rfl fun i hi => ?_
    rw [sum_comm,sum_eq_single_of_mem i hi]
    · rw [← Finset.mul_sum]
      have hn := S.part_norm i b
      simp only [dotProduct] at hn
      rw [hn,← _root_.sq,S.sq,one_mul]
    · intro k hk hne
      rw [← Finset.mul_sum]
      have hz := h i hi k hk hne.symm
      unfold dotProduct at hz
      rw [hz,mul_zero]
  have hs : y u ^ 2 ≤ ∑ v, y v ^ 2 :=
    single_le_sum (f := fun v => y v ^ 2) (fun _ _ => sq_nonneg _) (mem_univ u)
  rw [hu,hyy,sum_const,nsmul_eq_mul] at hs
  by_contra hc
  push Not at hc
  have hc' : (S.size b : ℝ) < Z.card := by exact_mod_cast hc
  have h0 : (0 : ℝ) ≤ S.size b := by positivity
  nlinarith

/-- If Bessel's inequality is an equality, every sign vector orthogonal to the
constants and to the family has zero cross coefficient at the first representative. -/
theorem Family.exact {S : Sides D} {Z : Finset V} (F : S.Family Z)
    (ht : (S.size true : ℝ)^2 ≤ 4 * ∑ i ∈ Z, (S.block i false true : ℝ)^2) {j : V}
    (hz : ∑ u, S.part j true u = 0) (hp : ∀ i ∈ Z, S.part i true ⬝ᵥ S.part j true = 0) :
    S.block j false true = 0 := by
  let w := S.rep false
  let q : ℝ := S.size true
  let o : V → ℝ := fun v => if S.side v = true then 1 else 0
  let r : V → ℝ := fun v => G.adjMatrix ℝ v w * o v
  let c : V → ℝ := fun i => S.block i false true * S.sign i w
  let y : V → ℝ := fun v => ∑ i ∈ Z, c i * S.part i true v
  let ρ := ∑ v, r v
  have cs (i : V) : c i ^ 2 = (S.block i false true : ℝ)^2 := by
    simp only [c,mul_pow,S.sq,mul_one]
  have hr (v : V) : r v ^ 2 = r v := by
    by_cases a : G.Adj v w <;> by_cases b : S.side v = true <;>
      simp [r,o,SimpleGraph.adjMatrix_apply,a,b]
  have hro (v : V) : r v * o v = r v := by
    by_cases b : S.side v = true <;> simp [r,o,b]
  have hoo (v : V) : o v ^ 2 = o v := by
    by_cases b : S.side v = true <;> simp [o,b]
  have ho : ∑ v, o v = q := by simp only [o,sum_boole,q,size,level]
  have hop (i v : V) : S.part i true v * o v = S.part i true v := by
    by_cases b : S.side v = true <;> simp [part,o,b]
  have hrt (i : V) (hi : i ∈ Z) : ∑ v, r v * S.part i true v = c i := by
    have h := S.plane (F.odd i hi) w true
    have hw : S.side w = false := S.chosen false
    have e1 : S.part i false w = S.sign i w := by simp [part,hw]
    have e2 : S.part i true w = 0 := by simp [part,hw]
    rw [e1,e2,mul_zero,add_zero] at h
    refine Eq.trans (sum_congr rfl fun v _ => ?_) h
    simp only [r]
    rw [mul_assoc,mul_comm (o v),hop]
  have hry : ∑ v, r v * y v = ∑ i ∈ Z, c i ^ 2 := by
    simp only [y,Finset.mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun i hi => ?_
    calc _ = c i * ∑ v, r v * S.part i true v := by
          rw [Finset.mul_sum]
          exact sum_congr rfl fun v _ => by ring
      _ = _ := by rw [hrt i hi]; ring
  have hoy : ∑ v, o v * y v = 0 := by
    simp only [y,Finset.mul_sum]
    rw [sum_comm]
    refine sum_eq_zero fun i hi => ?_
    have h := F.zero i hi
    calc _ = c i * ∑ v, S.part i true v := by
          rw [Finset.mul_sum]
          exact sum_congr rfl fun v _ => by linear_combination c i * hop i v
      _ = 0 := by rw [h,mul_zero]
  have hyy : ∑ v, y v ^ 2 = q * ∑ i ∈ Z, c i ^ 2 := by
    have e (v : V) : y v ^ 2 = ∑ i ∈ Z, ∑ j ∈ Z,
        c i * c j * (S.part i true v * S.part j true v) := by
      simp only [y,pow_two,Finset.sum_mul_sum]
      exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
    simp only [e]
    rw [sum_comm,Finset.mul_sum]
    refine sum_congr rfl fun i hi => ?_
    rw [sum_comm,sum_eq_single_of_mem i hi]
    · rw [← Finset.mul_sum]
      have h := S.part_norm i true
      simp only [dotProduct] at h
      rw [h]
      ring
    · intro j hj hn
      rw [← Finset.mul_sum]
      have h := F.perp i hi j hj hn.symm
      unfold dotProduct at h
      rw [h,mul_zero]
  have expand (v : V) : (q * r v - ρ * o v - y v)^2 =
      q^2 * r v + ρ^2 * o v + y v ^ 2 - 2*q*ρ*r v - 2*q*(r v * y v) + 2*ρ*(o v * y v) := by
    linear_combination q^2 * hr v + ρ^2 * hoo v - 2*q*ρ*hro v
  have hE : ∑ v, (q * r v - ρ * o v - y v)^2 = q * (q*ρ - ρ^2 - ∑ i ∈ Z, c i ^ 2) := by
    simp only [expand,sum_add_distrib,sum_sub_distrib,← Finset.mul_sum,ho,hry,hoy,hyy]
    change q^2*ρ + ρ^2*q + q * ∑ i ∈ Z, c i ^ 2 - 2*q*ρ*ρ - 2*q*∑ i ∈ Z, c i ^ 2 + 2*ρ*0 = _
    ring
  have hq : 0 < q := Nat.cast_pos.mpr (S.size_pos true)
  have hnn : 0 ≤ ∑ v, (q * r v - ρ * o v - y v)^2 := sum_nonneg fun _ _ => sq_nonneg _
  have hcs : ∑ i ∈ Z, c i ^ 2 = ∑ i ∈ Z, (S.block i false true : ℝ)^2 := sum_congr rfl fun i _ => cs i
  have hle : ∑ i ∈ Z, c i ^ 2 ≤ q*ρ - ρ^2 := by
    rw [hE] at hnn
    by_contra hc
    push Not at hc
    nlinarith
  have h0 : ∑ v, (q * r v - ρ * o v - y v)^2 = 0 := by
    rw [hE]
    have : q*ρ - ρ^2 - ∑ i ∈ Z, c i ^ 2 = 0 := by
      rw [hcs] at hle ⊢
      change q^2 ≤ _ at ht
      nlinarith [sq_nonneg (q-2*ρ)]
    rw [this,mul_zero]
  have hv (v : V) : q * r v = ρ * o v + y v := by
    have h1 := (sum_eq_zero_iff_of_nonneg (fun v _ => sq_nonneg _)).mp h0 v (mem_univ v)
    have h2 := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h1
    linarith
  have hx : ∑ v, r v * S.part j true v = 0 := by
    have h1 : ∑ v, S.part j true v * o v = 0 := by simp only [hop]; exact hz
    have h2 : ∑ v, y v * S.part j true v = 0 := by
      simp only [y,Finset.sum_mul]
      rw [sum_comm]
      refine sum_eq_zero fun i hi => ?_
      have h := hp i hi
      unfold dotProduct at h
      calc _ = c i * ∑ v, S.part i true v * S.part j true v := by
            rw [Finset.mul_sum]; exact sum_congr rfl fun v _ => by ring
        _ = 0 := by rw [h,mul_zero]
    have h3 : q * ∑ v, r v * S.part j true v =
        ρ * ∑ v, S.part j true v * o v + ∑ v, y v * S.part j true v := by
      rw [Finset.mul_sum,Finset.mul_sum,← sum_add_distrib]
      refine sum_congr rfl fun v _ => ?_
      linear_combination S.part j true v * hv v
    rw [h1,h2,mul_zero,add_zero] at h3
    exact (mul_eq_zero.mp h3).resolve_left hq.ne'
  have ha := S.apply_part j w true
  have hl : ∑ v, G.adjMatrix ℝ v w * S.part j true v = ∑ v, r v * S.part j true v := by
    refine sum_congr rfl fun v _ => ?_
    simp only [r]
    rw [mul_assoc,mul_comm (o v),hop]
  rw [hl,hx] at ha
  have hs : (S.sign j w : ℝ) ≠ 0 := by rcases S.one j w with h|h <;> simp [h]
  have := (mul_eq_zero.mp ha.symm).resolve_left hs
  exact_mod_cast this

set_option maxHeartbeats 400000 in
/-- At order twenty two states leave too many integer energies of one parity. -/
theorem twenty (hp : Positive D f) (hn : Fintype.card V = 20)
    (h4 : 4 ∣ S.size false) (h5 : 4 ∣ S.size true) : False := by
  have hs := S.sizes
  rw [hn] at hs
  have p0 := S.size_pos false
  have q0 := S.size_pos true
  have hg : Nat.gcd (S.size false) (S.size true) = 4 := by
    obtain ⟨a,ha⟩ := h4
    obtain ⟨b,hb⟩ := h5
    rw [ha,hb]
    rcases (by omega : (a = 1 ∧ b = 4) ∨ (a = 2 ∧ b = 3) ∨ (a = 3 ∧ b = 2) ∨ (a = 4 ∧ b = 1))
      with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> norm_num
  obtain ⟨s,h1,h2⟩ := S.integer_bound hp
  have hirr := S.irrational_few hp
  rw [hg] at hirr
  norm_num at hirr
  rw [hn] at h1 h2
  have hs10 : s ≤ 10 := by
    by_contra hc
    push Not at hc
    have h11 : (11:ℝ) ≤ s := by exact_mod_cast hc
    push_cast at h2
    nlinarith [mul_nonneg (sub_nonneg.mpr h11) (by positivity : (0:ℝ) ≤ (s:ℝ)^2 + 11*s + 120)]
  set ints := (univ.erase f).filter fun j => whole (D.energy j) with hints
  have hcount : ints.card + (irrational D f).card = 19 := by
    have := card_filter_add_card_filter_not (s := univ.erase f) (fun j => whole (D.energy j))
    rw [card_erase_of_mem (mem_univ f),card_univ,hn] at this
    exact this
  set low := (S.rest f).filter fun i => D.energy i < S.partner i with hlowd
  set high := (S.rest f).filter fun i => ¬ D.energy i < S.partner i with hhighd
  have lowO (b : Bool) : ∀ i ∈ low, ∀ k ∈ low, i ≠ k → S.part i b ⬝ᵥ S.part k b = 0 :=
    fun i hi k hk hne => S.same_half (S.rest_odd (mem_filter.mp hi).1)
      (S.rest_odd (mem_filter.mp hk).1) hne
      (Or.inl ⟨(mem_filter.mp hi).2,(mem_filter.mp hk).2⟩) b
  have lowF : S.Family low := ⟨fun i hi => S.rest_odd (mem_filter.mp hi).1,
    fun i hi => S.rest_zero hp (mem_filter.mp hi).1 true,lowO true⟩
  have highF : S.Family high := by
    have gt (i : V) (hi : i ∈ high) : S.partner i < D.energy i :=
      lt_of_le_of_ne (not_lt.mp (mem_filter.mp hi).2)
        (S.fixed_partner (S.rest_odd (mem_filter.mp hi).1)).symm
    exact ⟨fun i hi => S.rest_odd (mem_filter.mp hi).1,
      fun i hi => S.rest_zero hp (mem_filter.mp hi).1 true,
      fun i hi j hj hne => S.same_half (S.rest_odd (mem_filter.mp hi).1)
        (S.rest_odd (mem_filter.mp hj).1) hne (Or.inr ⟨gt i hi,gt j hj⟩) true⟩
  have hl := lowF.few
  have hh := highF.few
  rw [hg] at hl hh
  norm_num at hl hh
  have h0 : (irrational D f).card ≤ (S.rest f).card + 1 :=
    S.avoid _ (fun _ h => (mem_filter.mp h).2) _
  have h3 : low.card + high.card = (S.rest f).card := card_filter_add_card_filter_not _
  have hlow : low.card = 4 := by omega
  have hI : (irrational D f).card = 9 := by omega
  have hrest : (S.rest f).card = 8 := by omega
  have hf : ¬ whole (D.energy f) := by
    obtain ⟨k,hk,he⟩ : ∃ k ∈ irrational D f, D.energy k = S.partner f := by
      by_contra hno
      push Not at hno
      have e : S.rest f = irrational D f := filter_true_of_mem hno
      have := congrArg card e
      omega
    rintro ⟨z,hz⟩
    apply (mem_filter.mp hk).2
    refine ⟨S.block f false false + S.block f true true - z,?_⟩
    rw [he]
    unfold partner
    push_cast
    linarith
  have intW (j : V) (hj : j ∈ ints) : whole (D.energy j) := (mem_filter.mp hj).2
  have intF (j : V) (hj : j ∈ ints) : j ≠ f := (mem_erase.mp (mem_filter.mp hj).1).1
  have sumf (b : Bool) (j : V) : ∑ u, S.part j b u = S.part f b ⬝ᵥ S.part j b := by
    rw [dotProduct]
    refine sum_congr rfl fun u _ => ?_
    by_cases e : S.side u = b <;> simp [part,e,S.positive_sign hp]
  have ne_irr (j i : V) (hj : whole (D.energy j)) (hi : ¬ whole (D.energy i)) :
      D.energy j ≠ D.energy i := fun e => hi (by rw [← e]; exact hj)
  have ne_par (j i : V) (hj : whole (D.energy j)) (hi : ¬ whole (D.energy i)) :
      D.energy j ≠ S.partner i := fun e => S.other hi (by rw [← e]; exact hj)
  have intZ (j : V) (hj : j ∈ ints) (b : Bool) (hb : S.amp j b ≠ 0) :
      ∑ u, S.part j b u = 0 := by
    rw [sumf]
    exact S.orthogonal hf (ne_irr j f (intW j hj) hf) (ne_par j f (intW j hj) hf) b hb
  have intL (j : V) (hj : j ∈ ints) (b : Bool) (hb : S.amp j b ≠ 0) (i : V) (hi : i ∈ low) :
      S.part i b ⬝ᵥ S.part j b = 0 := by
    have hio := S.rest_odd (mem_filter.mp hi).1
    exact S.orthogonal hio (ne_irr j i (intW j hj) hio) (ne_par j i (intW j hj) hio) b hb
  have tight (T : Sides D) (hgT : Nat.gcd (T.size false) (T.size true) = 4)
      (h4T : 4 ∣ T.size true) :
      (T.size true : ℝ)^2 ≤ 4 * ∑ i ∈ low, (T.block i false true : ℝ)^2 := by
    obtain ⟨m,hm⟩ := h4T
    have hb : ∀ i ∈ low, (m : ℝ)^2 ≤ (T.block i false true : ℝ)^2 := fun i hi =>
      T.block_bound (S.rest_odd (mem_filter.mp hi).1) (by rw [hgT]; exact hm)
    have hsum := card_nsmul_le_sum low _ _ hb
    rw [hlow,nsmul_eq_mul] at hsum
    rw [hm]
    push_cast at hsum ⊢
    linarith
  have lowS : S.swap.Family low := ⟨fun i hi => S.rest_odd (mem_filter.mp hi).1,
    fun i hi => by rw [swap_part]; exact S.rest_zero hp (mem_filter.mp hi).1 false,
    fun i hi k hk hne => by rw [swap_part,swap_part]; exact lowO false i hi k hk hne⟩
  have tS := tight S hg h5
  have tW := tight S.swap
    (by simp only [swap_size,Bool.not_false,Bool.not_true]; rw [Nat.gcd_comm]; exact hg)
    (by simp only [swap_size,Bool.not_true]; exact h4)
  have energy (j : V) (hj : j ∈ ints) (b : Bool) (hb : S.amp j b ≠ 0) :
      D.energy j = S.block j b b := by
    by_cases h0 : S.amp j (!b) = 0
    · exact (S.internal j b h0).1
    have hx : S.block j b (!b) = 0 := by
      cases b
      · exact lowF.exact tS (intZ j hj true h0) (fun i hi => intL j hj true h0 i hi)
      · have h := lowS.exact tW (j := j) (by rw [swap_part]; exact intZ j hj false h0)
          (fun i hi => by rw [swap_part,swap_part]; exact intL j hj false h0 i hi)
        rwa [swap_block] at h
    have h := S.on_rep j b
    cases b
    · simp only [Bool.not_false] at hx
      rw [hx,Int.cast_zero,zero_mul,add_zero] at h
      exact mul_right_cancel₀ hb h
    · simp only [Bool.not_true] at hx
      rw [hx,Int.cast_zero,zero_mul,zero_add] at h
      exact mul_right_cancel₀ hb h
  set J := fun b : Bool => ints.filter fun j => S.amp j b ≠ 0 with hJd
  set N := fun b : Bool => ints.filter fun j => S.amp j b = 0 with hNd
  have budgetJ (b : Bool) : ∑ j ∈ J b, cost (D.energy j) ≤ 20 * 19 := by
    have hb := budget D hp
    rw [hn] at hb
    have hsub : J b ⊆ univ.erase f := fun j hj => (mem_filter.mp (mem_filter.mp hj).1).1
    calc _ ≤ ∑ j ∈ univ.erase f, cost (D.energy j) :=
          sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg _)
      _ ≤ _ := by norm_num at hb ⊢; linarith
  have costJ (b : Bool) : (J b).card ≤ 6 := by
    have hw : ∀ j ∈ J b, whole (D.energy j) := fun j hj => intW j (mem_filter.mp hj).1
    have hinj : Set.InjOn (cost ∘ D.energy) (J b : Set V) := by
      intro j hj k hk e
      have hj' := mem_filter.mp (mem_coe.mp hj)
      have hk' := mem_filter.mp (mem_coe.mp hk)
      have ej := energy j hj'.1 b hj'.2
      have ek := energy k hk'.1 b hk'.2
      simp only [Function.comp_apply,ej,ek] at e
      have hv := same_value e (S.parity j k (S.rep b) b)
      by_contra hne
      have he : D.energy j = D.energy k := by rw [ej,ek,hv]
      exact mul_ne_zero hj'.2 hk'.2 (S.split j k hne he (S.rep b))
    have hl := one_list (J b) D.energy hw hinj
    have hb := budgetJ b
    by_contra hc
    push Not at hc
    have h7 : (7:ℝ) ≤ (J b).card := by exact_mod_cast hc
    unfold threshold at hl
    have e : ((J b).card : ℝ)*(4*((J b).card : ℝ)^2-1) - 1365 =
        (((J b).card : ℝ)-7)*(4*((J b).card : ℝ)^2+28*(J b).card+195) := by ring
    have hpos := mul_nonneg (sub_nonneg.mpr h7)
      (by positivity : (0:ℝ) ≤ 4*((J b).card : ℝ)^2 + 28*(J b).card + 195)
    linarith
  have dimN (c : Bool) : 5 + (N (!c)).card ≤ S.size c := by
    have hfl : f ∉ low := fun h =>
      (mem_erase.mp (mem_filter.mp (mem_filter.mp (mem_filter.mp h).1).1).1).1 rfl
    have hfN : f ∉ N (!c) := fun h => intF f (mem_filter.mp h).1 rfl
    have hdis : Disjoint low (N (!c)) := by
      rw [disjoint_left]
      intro j hj hjN
      exact S.rest_odd (mem_filter.mp hj).1 (intW j (mem_filter.mp hjN).1)
    have amp_c (j : V) (hj : j ∈ N (!c)) : S.amp j c ≠ 0 := S.other_amp (mem_filter.mp hj).2
    have pf (j : V) (hj : j ∈ low ∪ N (!c)) : S.part f c ⬝ᵥ S.part j c = 0 := by
      rw [← sumf]
      rcases mem_union.mp hj with h|h
      · exact S.rest_zero hp (mem_filter.mp h).1 c
      · exact intZ j (mem_filter.mp h).1 c (amp_c j h)
    have pp (i : V) (hi : i ∈ low ∪ N (!c)) (j : V) (hj : j ∈ low ∪ N (!c)) (hne : i ≠ j) :
        S.part i c ⬝ᵥ S.part j c = 0 := by
      rcases mem_union.mp hi with hi|hi <;> rcases mem_union.mp hj with hj|hj
      · exact lowO c i hi j hj hne
      · exact intL j (mem_filter.mp hj).1 c (amp_c j hj) i hi
      · rw [dotProduct_comm]; exact intL i (mem_filter.mp hi).1 c (amp_c i hi) j hj
      · exact S.lone_dot (mem_filter.mp hi).2 (mem_filter.mp hj).2 hne
    have horth : ∀ i ∈ insert f (low ∪ N (!c)), ∀ j ∈ insert f (low ∪ N (!c)), i ≠ j →
        S.part i c ⬝ᵥ S.part j c = 0 := by
      intro i hi j hj hne
      rcases mem_insert.mp hi with rfl|hi <;> rcases mem_insert.mp hj with rfl|hj
      · exact absurd rfl hne
      · exact pf j hj
      · rw [dotProduct_comm]; exact pf i hi
      · exact pp i hi j hj hne
    have hz := S.card_orthogonal c _ horth
    rw [card_insert_of_notMem (fun h => (mem_union.mp h).elim hfl hfN),card_union_of_disjoint hdis,hlow] at hz
    omega
  have hJN (b : Bool) : (J b).card + (N b).card = ints.card := by
    rw [add_comm]; exact card_filter_add_card_filter_not _
  have d1 := dimN false
  have d2 := dimN true
  have c1 := costJ false
  have c2 := costJ true
  have e1 := hJN false
  have e2 := hJN true
  simp only [Bool.not_false,Bool.not_true] at d1 d2
  omega

end Sides

/-- The classes of u and v are the two state classes, with sizes p and q. For
g = gcd(p,q) some s satisfies n ≤ s+2+2⌊g²/4⌋ and s(s²-1) ≤ 3n(n-1). In the proof s
counts the integer eigenvalues other than the largest. -/
theorem two_state_sizes (hc : G.Connected) (hr : (timeAverage G).rank = 2)
    (hn : 11 ≤ Fintype.card V) (ht : (univ.image (timeAverage G).row).card ≤ 2) :
    ∃ p q s : ℕ, (∃ u v, (timeAverage G).row u ≠ (timeAverage G).row v ∧
        (univ.filter fun w => (timeAverage G).row w = (timeAverage G).row u).card = p ∧
        (univ.filter fun w => (timeAverage G).row w = (timeAverage G).row v).card = q) ∧
      0 < p ∧ 0 < q ∧ 4 ∣ p ∧ 4 ∣ q ∧ p+q = Fintype.card V ∧
      Fintype.card V ≤ s + 2 + 2 * ((Nat.gcd p q)^2 / 4) ∧
      s * (s^2-1) ≤ 3 * (Fintype.card V * (Fintype.card V - 1)) := by
  let _ := hc.nonempty
  rw [timeAverage_eq] at hr
  obtain ⟨D,hs,hd⟩ := (modes (adjacency_hermitian G)).exists_split hr
  rw [actual D] at ht ⊢
  obtain ⟨S⟩ := sides hs hd ht
  obtain ⟨i,j,P⟩ := S.patterns hc hn
  obtain ⟨f,hf⟩ := D.connected_column hc
  obtain ⟨s,h1,h2⟩ := S.integer_bound hf
  have h3 := S.irrational_few hf
  have hv (b : Bool) : (univ.filter fun w =>
      D.mixing.row w = D.mixing.row (S.rep b)).card = S.size b := by
    refine congrArg card (ext fun w => ?_)
    simp only [mem_filter,mem_univ,true_and,S.mem,← S.same,S.chosen]
  refine ⟨S.size false,S.size true,s,⟨S.rep false,S.rep true,?_,hv false,hv true⟩,
    S.size_pos false,S.size_pos true,P.divisible _,P.divisible _,S.sizes,by omega,?_⟩
  · rw [ne_eq,← S.same,S.chosen,S.chosen]
    exact Bool.false_ne_true
  rcases Nat.eq_zero_or_pos s with h|h
  · simp [h]
  · have a : 1 ≤ s^2 := Nat.one_le_pow _ _ h
    have b : 1 ≤ Fintype.card V := by omega
    apply (Nat.cast_le (α := ℝ)).mp
    push_cast [Nat.cast_sub a,Nat.cast_sub b]
    exact h2

/-- Order twenty also needs at least three states. -/
theorem twenty_order (hn : Fintype.card V = 20) (hc : G.Connected)
    (hr : (timeAverage G).rank = 2) : 3 ≤ (univ.image (timeAverage G).row).card := by
  by_contra! ht
  let _ := hc.nonempty
  rw [timeAverage_eq] at hr
  obtain ⟨D,hs,hd⟩ := (modes (adjacency_hermitian G)).exists_split hr
  rw [actual D] at ht
  obtain ⟨S⟩ := sides hs hd (by omega)
  obtain ⟨i,j,P⟩ := S.patterns hc (by omega)
  obtain ⟨f,hf⟩ := D.connected_column hc
  exact S.twenty hf hn (P.divisible _) (P.divisible _)

end Signs

/-- Two states never occur at four times a prime from 20 onwards. -/
theorem prime_order {r : ℕ} (hp : r.Prime) (h5 : 5 ≤ r) (hn : Fintype.card V = 4*r)
    (hc : G.Connected) (hr : (timeAverage G).rank = 2) :
    3 ≤ (univ.image (timeAverage G).row).card := by
  obtain rfl|h7 : r = 5 ∨ 7 ≤ r := by
    rcases (by omega : r = 5 ∨ r = 6 ∨ 7 ≤ r) with h|rfl|h
    · exact Or.inl h
    · exact absurd (hp.eq_one_or_self_of_dvd 2 (by norm_num)) (by norm_num)
    · exact Or.inr h
  · exact Signs.twenty_order hn hc hr
  by_contra! ht
  obtain ⟨p,q,s,_,hp0,hq0,⟨a,rfl⟩,⟨b,rfl⟩,hs,hk,he⟩ :=
    Signs.two_state_sizes hc hr (by omega) (by omega : _ ≤ 2)
  have hab : a+b = r := by omega
  have hg : Nat.gcd a b = 1 := by
    have hd : Nat.gcd a b ∣ r := hab ▸ dvd_add (Nat.gcd_dvd_left a b) (Nat.gcd_dvd_right a b)
    rcases (Nat.dvd_prime hp).mp hd with h|h
    · exact h
    · have := Nat.le_of_dvd (by omega) (Nat.gcd_dvd_left a b)
      omega
  rw [Nat.gcd_mul_left,hg] at hk
  norm_num at hk
  rw [hn] at hk he
  have h1 : 4*r-10 ≤ s := by omega
  obtain ⟨t,rfl⟩ : ∃ t, s = t+18 := ⟨s-18,by omega⟩
  have h2 : 4*r ≤ t+28 := by omega
  have h3 : 4*r*(4*r-1) ≤ (t+28)*(t+27) := Nat.mul_le_mul h2 (by omega)
  have h4 : (t+18)*((t+18)^2-1) = t^3+54*t^2+971*t+5814 := by
    have : (t+18)^2-1 = t^2+36*t+323 := by
      have : (t+18)^2 = t^2+36*t+323+1 := by ring
      omega
    rw [this]; ring
  rw [h4] at he
  nlinarith [sq_nonneg t,Nat.zero_le (t^3)]

end A57
end
