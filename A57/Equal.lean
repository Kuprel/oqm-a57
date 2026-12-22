import A57.Equal.Planes

/-!
# Two states have equal classes up to order 128

Let the classes have sizes p < q, both divisible by four. The modes other
than the positive one and its conjugate cost at most n(n-1) in total.
With r planes there are at least n-2-2r integer modes and r < p. For
every such case up to order 128 the integer modes and the cheapest r
distinct planes together cost more. With a repeated eigenvalue the
earlier bound for unequal classes applies. Hence the classes are equal
and the order is divisible by eight.
-/
set_option autoImplicit false
noncomputable section
namespace A57
open Matrix Finset SpectralMixing A57.Order A57.Equal
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj] {D : Modes (G.adjMatrix ℝ)}
namespace Signs
namespace Sides
variable (S : Sides D) {f : V}

/-- Simple spectrum and a smaller first class are impossible up to order 128. -/
theorem unequal_simple (hc : G.Connected) (hp : Positive D f) (hs : ¬ Repeats D)
    (hn : 11 ≤ Fintype.card V) (hN : Fintype.card V ≤ 128)
    (hlt : S.size false < S.size true) : False := by
  obtain ⟨i,j,P⟩ := S.patterns hc hn
  have hsz := S.sizes
  have hr : (S.planes f).card < S.size false := by
    have := S.planes_few hp false
    omega
  have hl := S.singles_many (f := f)
  have hsl : S.size false + S.size true - 2 - 2*(S.planes f).card ≤ (S.singles f).card := by
    omega
  have n1 : 1 ≤ S.size false + S.size true := by omega
  have hb := S.kept_budget hp
  rw [← hsz] at hb
  have h2 := S.singles_two (f := f)
  have hJ := cube_le one_pos hsl
  have hi : S.index = ratio (S.size false) (S.size true) := rfl
  rcases settle (p := S.size false) (q := S.size true) (P.divisible _) (P.divisible _)
    (S.size_pos false) hlt (by omega) hr with hcr|⟨w,hw,e1,e2,hsame,hdiff⟩
  · have h3 : ((S.planes f).card : ℝ) * (2 + 8 * (S.index : ℝ)) ≤
        ∑ i ∈ S.planes f, (cost (D.energy i) + cost (D.energy (S.mate i))) := by
      rw [← nsmul_eq_mul]
      exact card_nsmul_le_sum _ _ _ (fun i hi => S.plane_floor hi)
    have hcr' := (Nat.cast_lt (α := ℝ)).mpr hcr
    rw [hi] at h3
    push_cast [Nat.cast_sub n1] at hcr' hb hJ
    linarith
  · have hloss := S.plane_loss (f := f) w.T
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul,hi,← e1,← e2,row_loss hw] at hloss
    by_cases he : S.block f false false % 2 = S.block f true true % 2
    · have hH := cube_le (k := 4) (by norm_num) hsl
      have h1 := S.singles_one (fun x y e => by_contra fun hne => hs ⟨x,y,hne,e⟩) he
      have hfa := (Nat.cast_lt (α := ℝ)).mpr hsame
      rw [if_pos he] at hloss
      unfold threshold at h1
      push_cast [Nat.cast_sub n1] at hfa hb hH
      linarith
    · have hfa := (Nat.cast_lt (α := ℝ)).mpr hdiff
      rw [if_neg he] at hloss
      push_cast [Nat.cast_sub n1] at hfa hb hJ
      linarith

/-- The two classes have the same size up to order 128. -/
theorem equal_sizes (hc : G.Connected) (hn : 11 ≤ Fintype.card V)
    (hN : Fintype.card V ≤ 128) : S.size false = S.size true := by
  obtain ⟨f,hp⟩ := D.connected_column hc
  by_contra he
  by_cases hr : Repeats D
  · exact S.unequal_gap hp hr he (Or.inr (by omega)) hN
  · rcases lt_or_gt_of_ne he with h|h
    · exact S.unequal_simple hc hp hr hn hN h
    · exact S.swap.unequal_simple hc hp hr hn hN (by simpa [swap_size] using h)

end Sides

/-- Two states from order 11 through 128 split the vertices into two classes
of the same size, which is divisible by four. -/
theorem two_state_equal (hc : G.Connected) (hr : (timeAverage G).rank = 2)
    (hn : 11 ≤ Fintype.card V) (hN : Fintype.card V ≤ 128)
    (ht : (univ.image (timeAverage G).row).card ≤ 2) :
    ∃ m : ℕ, 4 ∣ m ∧ Fintype.card V = 2*m ∧ ∀ v,
      (univ.filter fun u => (timeAverage G).row u = (timeAverage G).row v).card = m := by
  let _ := hc.nonempty
  rw [timeAverage_eq] at hr
  obtain ⟨D,hs,hd⟩ := (modes (adjacency_hermitian G)).exists_split hr
  rw [actual D] at ht ⊢
  obtain ⟨S⟩ := sides hs hd ht
  obtain ⟨i,j,P⟩ := S.patterns hc hn
  have he := S.equal_sizes hc hn hN
  have hsz := S.sizes
  refine ⟨S.size false,P.divisible _,by omega,fun v => ?_⟩
  have hv : (univ.filter fun u => D.mixing.row u = D.mixing.row v) = S.level (S.side v) := by
    ext u
    simp only [mem_filter,mem_univ,true_and,S.mem,S.same]
  rw [hv]
  cases h : S.side v
  · rfl
  · exact he.symm

end Signs

/-- From order 11 through 128, an order not divisible by eight needs three states. -/
theorem eight_or_three (hn : 11 ≤ Fintype.card V) (hN : Fintype.card V ≤ 128)
    (h8 : ¬ 8 ∣ Fintype.card V) (hc : G.Connected) (hr : (timeAverage G).rank = 2) :
    3 ≤ (univ.image (timeAverage G).row).card := by
  by_contra! ht
  obtain ⟨m,⟨k,rfl⟩,hm,_⟩ := Signs.two_state_equal hc hr hn hN (by omega)
  exact h8 ⟨k,by omega⟩

end A57
end
