import A57.Peak.Exclude

/-!
# Equal-state classes when the eigenvalue degree bound is attained
-/
set_option autoImplicit false
noncomputable section
namespace A57
open Matrix Finset SpectralMixing A57.Order A57.Order.RootCode Peak
open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem strict_degree (hc : G.Connected) (hr : (timeAverage G).rank = 2)
    {r : ℝ} (he : r ∈ _root_.spectrum ℝ (G.adjMatrix ℝ)) :
    (minpoly ℚ r).natDegree < Fintype.card V := by
  by_contra! hn
  have hi := (eigenvalue_degree hc hr he).1
  have hd := minpoly.dvd ℚ r (rational_charpoly_root he)
  have hh := Polynomial.eq_of_monic_of_dvd_of_natDegree_le
    (minpoly.monic hi) (G.adjMatrix ℚ).charpoly_monic hd (by
      rwa [charpoly_natDegree_eq_dim])
  exact reducible hc hr (hh.symm ▸ minpoly.irreducible hi)

theorem full_degree_even (hc : G.Connected) (hr : (timeAverage G).rank = 2)
    (hs : 2 < (univ.image (timeAverage G).row).card)
    {r : ℝ} (he : r ∈ _root_.spectrum ℝ (G.adjMatrix ℝ))
    (hd : (minpoly ℚ r).natDegree = (univ.image (timeAverage G).row).card) :
    Even (Fintype.card V) ∧
    ∀ u, Even ((univ.filter fun v => (timeAverage G).row v = (timeAverage G).row u).card) := by
  have hn := strict_degree hc hr he
  rw [hd] at hn
  obtain ⟨p,hp⟩ := choose_code hc hr
  let C := Packet.code p
  let z := Packet.value p
  have hz : C.Keep z := Packet.keep p
  have h : C.read z = G.adjMatrix ℝ := hp
  let D : Modes (G.adjMatrix ℝ) :=
    ⟨z,C.frame,C.orthogonal,mul_eq_one_comm.mp C.orthogonal,h.symm.trans (C.read_eq z)⟩
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly,← Polynomial.mem_roots
    (G.adjMatrix ℝ).charpoly_monic.ne_zero,D.roots_modes] at he
  obtain ⟨i,_,rfl⟩ := Multiset.mem_map.mp he
  rw [count_rows hz h] at hs hn hd
  have hit : Hits hz i := (energy_degree hz i).symm.trans hd
  have hem := even_level hz hit hs hn
  refine ⟨?_,fun u => ?_⟩
  · rw [← size_sum hz]
    exact even_sum _ fun t _ => hem t
  · have ht : (univ.filter fun v => (timeAverage G).row v = (timeAverage G).row u) =
        group hz (index hz u) := by
      ext v
      rw [Peak.member,mem_filter,rows_iff hz h,Subtype.ext_iff]
      exact and_iff_right (mem_univ v)
    rw [ht]
    exact hem (index hz u)

theorem odd_degree (hc : G.Connected) (hr : (timeAverage G).rank = 2)
    (hs : 2 < (univ.image (timeAverage G).row).card)
    (ho : Odd (Fintype.card V))
    {r : ℝ} (he : r ∈ _root_.spectrum ℝ (G.adjMatrix ℝ)) :
    (minpoly ℚ r).natDegree < (univ.image (timeAverage G).row).card :=
  lt_of_le_of_ne (eigenvalue_degree hc hr he).2 fun hd =>
    Nat.not_even_iff_odd.mpr ho (full_degree_even hc hr hs he hd).1

end A57
end
