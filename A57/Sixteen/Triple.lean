import A57.Sixteen.Rows
import A57.Sixteen.Blocks

/-!
# Three vertices of a class whose size is four modulo eight

Three rows of signs agree in a quarter of the columns. When this
number is odd, the number of edges among three vertices of the class
has the parity of the diagonal block. The graph inside the class is
then a union of at most two cliques or a complete bipartite graph, and
all but two columns have the same diagonal block.
-/
set_option autoImplicit false
noncomputable section
namespace A57.Signs.Sides
open Matrix Finset SpectralMixing A57.Order
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj] {D : Modes (G.adjMatrix ℝ)} (S : Sides D)
  (hw : ∀ i, ¬ whole (D.energy i)) {b : Bool} (hm : (S.level b).card % 8 = 4)
include hw hm

theorem triple_parity (k : V) {u v w : V} (hu : S.side u = b) (hv : S.side v = b)
    (hx : S.side w = b) (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) :
    Even (link G u v + link G u w + link G v w - S.block k b b) := by
  have key : ∑ i ∈ S.below, (S.block i b b - S.block k b b) *
      ((1 + S.sign i u * S.sign i v) * (1 + S.sign i u * S.sign i w)) =
      ((S.level b).card : ℤ) * (link G u v + link G u w + link G v w - S.block k b b) := by
    have e : ∀ i ∈ S.below, (S.block i b b - S.block k b b) *
        ((1 + S.sign i u * S.sign i v) * (1 + S.sign i u * S.sign i w)) =
        S.block i b b * (S.sign i u * S.sign i u) + S.block i b b * (S.sign i u * S.sign i v)
        + S.block i b b * (S.sign i u * S.sign i w) + S.block i b b * (S.sign i v * S.sign i w)
        - S.block k b b * (S.sign i u * S.sign i u) - S.block k b b * (S.sign i u * S.sign i v)
        - S.block k b b * (S.sign i u * S.sign i w)
        - S.block k b b * (S.sign i v * S.sign i w) := by
      intro i _
      have hs : S.sign i u * S.sign i u = 1 := by rcases S.one i u with a|a <;> simp [a]
      linear_combination
        (-(S.block i b b - S.block k b b) * (1 - S.sign i v * S.sign i w)) * hs
    have a1 := S.spectral_int hw hu hu
    have a2 := S.spectral_int hw hu hv
    have a3 := S.spectral_int hw hu hx
    have a4 := S.spectral_int hw hv hx
    have b1 := S.rows_int hw hu hu
    have b2 := S.rows_int hw hu hv
    have b3 := S.rows_int hw hu hx
    have b4 := S.rows_int hw hv hx
    rw [if_pos rfl] at b1
    rw [if_neg (Ne.symm huv)] at b2
    rw [if_neg (Ne.symm huw)] at b3
    rw [if_neg (Ne.symm hvw)] at b4
    rw [link_self,mul_zero] at a1
    rw [sum_congr rfl e]
    simp only [sum_add_distrib,sum_sub_distrib,← Finset.mul_sum]
    linear_combination a1 + a2 + a3 + a4 - S.block k b b * b1 - S.block k b b * b2
      - S.block k b b * b3 - S.block k b b * b4
  have d : (8 : ℤ) ∣ ∑ i ∈ S.below, (S.block i b b - S.block k b b) *
      ((1 + S.sign i u * S.sign i v) * (1 + S.sign i u * S.sign i w)) := by
    refine dvd_sum fun i _ => ?_
    obtain ⟨c,hc⟩ := S.parity i k (S.rep b) b
    have hc' : S.block i b b - S.block k b b = c + c := hc
    rw [hc']
    obtain ⟨t, ht⟩ := four_dvd_agreement (S.one i u) (S.one i v) (S.one i w)
    rw [ht]
    exact ⟨c * t, by ring⟩
  rw [key] at d
  obtain ⟨q,hq⟩ : ∃ q : ℤ, ((S.level b).card : ℤ) = 8 * q + 4 :=
    ⟨(((S.level b).card / 8 : ℕ) : ℤ),by omega⟩
  rw [hq] at d
  have d2 : (8 : ℤ) ∣ 4 * (link G u v + link G u w + link G v w - S.block k b b) := by
    have e : (8 * q + 4) * (link G u v + link G u w + link G v w - S.block k b b) =
        8 * (q * (link G u v + link G u w + link G v w - S.block k b b)) +
        4 * (link G u v + link G u w + link G v w - S.block k b b) := by ring
    rw [e] at d
    exact (dvd_add_right (dvd_mul_right 8 _)).mp d
  rw [Int.even_iff]
  omega

/-- A column off the common value has equal signs at two vertices of
the class that are linked like the parity of the diagonal block. -/
theorem flat (k i : V) {v w : V} (hv : S.side v = b) (hx : S.side w = b) (hne : v ≠ w)
    (hl : link G v w = S.block k b b % 2)
    (hi : S.block i b b ≠ -(S.block k b b % 2)) : S.sign i v = S.sign i w := by
  let f : V → V → ℤ := fun y z => if G.Adj z y ∧ S.side z = b then S.sign i z else 0
  have row : ∀ y, S.side y = b → S.sign i y * S.block i b b = ∑ z, f y z := by
    intro y hy
    have h := S.constant (hw i) y b
    rw [hy] at h
    rw [← h]
    unfold coeff
    rw [Finset.mul_sum]
    refine sum_congr rfl fun z _ => ?_
    simp only [f]
    by_cases c : G.Adj z y ∧ S.side z = b
    · rw [if_pos c,if_pos c,← mul_assoc]
      have hs : S.sign i y * S.sign i y = 1 := by rcases S.one i y with a|a <;> simp [a]
      rw [hs,one_mul]
    · rw [if_neg c,if_neg c,mul_zero]
  have pt : ∀ z, f v z - f w z =
      (if z = w then link G v w * S.sign i w else 0) -
        (if z = v then link G v w * S.sign i v else 0) := by
    intro z
    have q : G.Adj w v ↔ G.Adj v w := G.adj_comm w v
    by_cases h1 : z = v
    · rw [h1]
      by_cases p : G.Adj v w <;> simp [f,link,hv,hne,p]
    · by_cases h2 : z = w
      · rw [h2]
        by_cases p : G.Adj v w <;> simp [f,link,hx,hne.symm,q,p]
      · have e : f v z = f w z := by
          simp only [f]
          by_cases hs : S.side z = b
          · have t := S.triple_parity hw hm k hv hx hs hne (Ne.symm h1) (Ne.symm h2)
            rw [Int.even_iff] at t
            have e1 : link G v z = link G w z := by
              rcases link_cases (G := G) v z with a|a <;>
                rcases link_cases (G := G) w z with c|c <;> omega
            unfold link at e1
            have q1 : G.Adj z v ↔ G.Adj v z := G.adj_comm z v
            have q2 : G.Adj z w ↔ G.Adj w z := G.adj_comm z w
            by_cases p : G.Adj v z <;> by_cases r : G.Adj w z <;>
              simp [p,r] at e1 <;> simp [q1,q2,p,r,hs]
          · have n1 : ¬(G.Adj z v ∧ S.side z = b) := fun c => hs c.2
            have n2 : ¬(G.Adj z w ∧ S.side z = b) := fun c => hs c.2
            rw [if_neg n1,if_neg n2]
        rw [e,sub_self,if_neg h2,if_neg h1,sub_zero]
  have hd : ∑ z, f v z - ∑ z, f w z = link G v w * (S.sign i w - S.sign i v) := by
    rw [← sum_sub_distrib,sum_congr rfl fun z _ => pt z]
    simp only [sum_sub_distrib,sum_ite_eq',mem_univ,if_true]
    ring
  have r1 := row v hv
  have r2 := row w hx
  have hz : (S.block i b b + link G v w) * (S.sign i v - S.sign i w) = 0 := by
    linear_combination r1 - r2 + hd
  rcases mul_eq_zero.mp hz with h|h
  · exact absurd (by rw [← hl]; linarith) hi
  · exact sub_eq_zero.mp h

theorem near (k c : V) (hc : S.block c b b ≠ -(S.block k b b % 2)) {v : V}
    (hv : S.side v = b) (hne : v ≠ S.rep b)
    (hl : link G (S.rep b) v = S.block k b b % 2) : S.sign c v = S.sign c (S.rep b) :=
  (S.flat hw hm k c (S.chosen b) hv (Ne.symm hne) hl hc).symm

theorem far (k c : V) (hc : S.block c b b ≠ -(S.block k b b % 2)) {v v' : V}
    (hv : S.side v = b) (hv' : S.side v' = b) (hne : v ≠ S.rep b) (hne' : v' ≠ S.rep b)
    (hl : link G (S.rep b) v ≠ S.block k b b % 2)
    (hl' : link G (S.rep b) v' ≠ S.block k b b % 2) : S.sign c v = S.sign c v' := by
  by_cases e : v = v'
  · rw [e]
  · have t := S.triple_parity hw hm k (S.chosen b) hv hv' (Ne.symm hne) (Ne.symm hne') e
    rw [Int.even_iff] at t
    have hl2 : link G v v' = S.block k b b % 2 := by
      rcases link_cases (G := G) (S.rep b) v with a|a <;>
        rcases link_cases (G := G) (S.rep b) v' with c'|c' <;>
        rcases link_cases (G := G) v v' with d|d <;> omega
    exact S.flat hw hm k c hv hv' e hl2 hc

omit hm in
theorem opposite (b : Bool) {c c' : V} (hc : c ∈ S.below) (hc' : c' ∈ S.below) (hne : c ≠ c') :
    ∃ z, S.side z = b ∧
      S.sign c z * S.sign c' z ≠ S.sign c (S.rep b) * S.sign c' (S.rep b) := by
  by_contra hcon
  push Not at hcon
  have h1 : ∑ z, S.part c b z * S.part c' b z = 0 := S.below_orthogonal hw b c hc c' hc' hne
  have h2 : ∀ z, S.part c b z * S.part c' b z =
      if S.side z = b then ((S.sign c z * S.sign c' z : ℤ) : ℝ) else 0 := by
    intro z
    by_cases h : S.side z = b
    · rw [S.part_on c h,S.part_on c' h,if_pos h,Int.cast_mul]
    · rw [S.part_off c h,if_neg h,zero_mul]
  simp only [h2] at h1
  rw [← sum_filter] at h1
  have hz : ∑ z ∈ S.level b, S.sign c z * S.sign c' z = 0 := by
    unfold level
    exact_mod_cast h1
  rw [sum_congr rfl fun z hz' => hcon z ((S.mem z b).mp hz'),sum_const,nsmul_eq_mul] at hz
  rcases mul_eq_zero.mp hz with h|h
  · have hmem : S.rep b ∈ S.level b := (S.mem _ _).mpr (S.chosen b)
    have hpos : (S.level b).card ≠ 0 := card_ne_zero.mpr ⟨_,hmem⟩
    exact hpos (by exact_mod_cast h)
  · rcases S.one c (S.rep b) with a|a <;> rcases S.one c' (S.rep b) with a'|a' <;>
      simp [a,a'] at h

theorem few (k : V) :
    (S.below.filter fun i => S.block i b b ≠ -(S.block k b b % 2)).card ≤ 2 := by
  by_contra hcon
  obtain ⟨i,j,l,hi,hj,hl,hij,hil,hjl⟩ := two_lt_card_iff.mp (not_le.mp hcon)
  obtain ⟨hi,gi⟩ := mem_filter.mp hi
  obtain ⟨hj,gj⟩ := mem_filter.mp hj
  obtain ⟨hl,gl⟩ := mem_filter.mp hl
  have key : ∀ c c', c ∈ S.below → c' ∈ S.below → c ≠ c' →
      S.block c b b ≠ -(S.block k b b % 2) → S.block c' b b ≠ -(S.block k b b % 2) →
      ∃ z, S.side z = b ∧ z ≠ S.rep b ∧ link G (S.rep b) z ≠ S.block k b b % 2 ∧
        S.sign c z * S.sign c' z ≠ S.sign c (S.rep b) * S.sign c' (S.rep b) := by
    intro c c' hc hc' hne gc gc'
    obtain ⟨z,hz,hp⟩ := S.opposite hw b hc hc' hne
    have hzr : z ≠ S.rep b := by
      intro e
      rw [e] at hp
      exact hp rfl
    refine ⟨z,hz,hzr,fun hl => hp ?_,hp⟩
    rw [S.near hw hm k c gc hz hzr hl,S.near hw hm k c' gc' hz hzr hl]
  obtain ⟨z1,h1,n1,f1,p1⟩ := key i j hi hj hij gi gj
  obtain ⟨z2,h2,n2,f2,p2⟩ := key j l hj hl hjl gj gl
  obtain ⟨z3,h3,n3,f3,p3⟩ := key i l hi hl hil gi gl
  rw [S.far hw hm k j gj h2 h1 n2 n1 f2 f1,S.far hw hm k l gl h2 h1 n2 n1 f2 f1] at p2
  rw [S.far hw hm k i gi h3 h1 n3 n1 f3 f1,S.far hw hm k l gl h3 h1 n3 n1 f3 f1] at p3
  rcases S.one i z1 with a|a <;> rcases S.one j z1 with a'|a' <;>
    rcases S.one l z1 with a''|a'' <;> rcases S.one i (S.rep b) with c|c <;>
    rcases S.one j (S.rep b) with c'|c' <;> rcases S.one l (S.rep b) with c''|c'' <;>
    rw [a,a',c,c'] at p1 <;> rw [a',a'',c',c''] at p2 <;> rw [a,a'',c,c''] at p3 <;> omega

end A57.Signs.Sides
end
