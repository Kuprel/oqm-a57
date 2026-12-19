import A57.Search.Separator

/-!
# Recovering all the frames

An integer key is a matrix with simple spectrum. Its column lines,
and hence the family obtained by the marked lattice construction,
are independent of the diagonalization. The search lists a key of
every occurring frame with no assumptions on its multiplicities.
-/
set_option autoImplicit false
noncomputable section
namespace A57.Search
open Finset Matrix SpectralMixing SpectralMixing.Layers A57.Order
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V] {K : ℕ}

structure Key (Z : Matrix V V ℝ) where
  Q : Matrix V V ℝ
  orth : Qᵀ*Q = 1
  y : V → ℝ
  simple : Function.Injective y
  eqn : Z = form Q y

namespace Key
variable {Z : Matrix V V ℝ} (a b : Key Z)

def family := matrices a.orth

theorem lines :
    ∃ π : Equiv.Perm V, ∀ i u v, a.Q u i * a.Q v i = b.Q u (π i) * b.Q v (π i) := by
  let D : Modes Z := ⟨a.y,a.Q,a.orth,mul_eq_one_comm.mp a.orth,a.eqn⟩
  let F : Modes Z := ⟨b.y,b.Q,b.orth,mul_eq_one_comm.mp b.orth,b.eqn⟩
  have hs : D.Split := fun _ _ hn he => (hn (a.simple he)).elim
  have ht : F.Split := fun _ _ hn he => (hn (b.simple he)).elim
  obtain ⟨π,hπ⟩ := hs.unique ht
  exact ⟨π,fun i => (hπ i).2⟩

theorem family_le : a.family ⊆ b.family := by
  intro M hm
  obtain ⟨G,D,rfl,hc,hr,hs,he⟩ := (list_outputs a.orth M).mp hm
  obtain ⟨π,hπ⟩ := a.lines b
  let w := D.energy ∘ π.symm
  have hd : G.adjMatrix ℝ = form b.Q w := by
    have eq : G.adjMatrix ℝ = form a.Q D.energy := he ▸
      (show G.adjMatrix ℝ = form D.Q D.energy from D.decomp)
    rw [eq]
    ext u v
    rw [SpectralMixing.Layers.entry,SpectralMixing.Layers.entry,
      ← Equiv.sum_comp π (fun i => b.Q u i*w i*b.Q v i)]
    refine sum_congr rfl fun i _ => ?_
    simp only [w,Function.comp_apply,Equiv.symm_apply_apply]
    linear_combination D.energy i * hπ i u v
  let F : Modes (G.adjMatrix ℝ) :=
    ⟨w,b.Q,b.orth,mul_eq_one_comm.mp b.orth,hd⟩
  apply (list_outputs b.orth _).mpr
  refine ⟨G,F,rfl,hc,hr,?_,rfl⟩
  intro i j hn ht u
  obtain ⟨i,rfl⟩ := π.surjective i
  obtain ⟨j,rfl⟩ := π.surjective j
  change w (π i) = w (π j) at ht
  simp only [w,Function.comp_apply,Equiv.symm_apply_apply] at ht
  have hh := hs i j (mt (congrArg π) hn) ht u
  rw [he] at hh
  change b.Q u (π i)*b.Q u (π j) = 0
  have e : (b.Q u (π i)*b.Q u (π j))^2 = 0 := by
    rw [mul_pow,sq,sq,← hπ,← hπ,mul_mul_mul_comm,hh,zero_mul]
  exact sq_eq_zero_iff.mp e

theorem family_eq : a.family = b.family := Subset.antisymm (a.family_le b) (b.family_le a)

end Key

def extract (Z : Matrix V V ℝ) : Finset (Matrix V V ℝ) :=
  if h : Nonempty (Key Z) then (Classical.choice h).family else ∅

theorem extract_eq {Z : Matrix V V ℝ} (a : Key Z) : extract Z = a.family := by
  rw [extract,dif_pos (show Nonempty (Key Z) from ⟨a⟩)]
  exact Key.family_eq _ _

def profile (C : RootCode V) : Profile V where
  Q := C.frame
  cols := C.orthogonal
  l := C.a
  r := C.b
  t u := (C.interpolate u).choose
  segment u := ⟨(C.interpolate u).choose_spec.1,(C.interpolate u).choose_spec.2.1⟩
  line u i := by
    simp only [RootCode.frame,of_apply,mul_pow]
    linear_combination (C.p i)^2 * (C.interpolate u).choose_spec.2.2 i

variable (hn : 2 ≤ Fintype.card V) (hK : 245760 ≤ K)

include hn hK in
theorem has_key {C : RootCode V} {z : V → ℝ} (hz : C.Keep z) :
    ∃ Z ∈ search V K, ∃ a : Key Z, a.Q = C.frame := by
  exact ⟨_,(profile C).listed hn hK (RootCode.shifted_bound hz hn) (RootCode.shifted_whole hz),
    ⟨C.frame,C.orthogonal,_,RootCode.shifted_injective hz,rfl⟩,rfl⟩

include hn hK in
theorem keys_iff (Q : Matrix V V ℝ) (hq : Qᵀ*Q = 1) :
    (∃ Z ∈ search V K, ∃ a : Key Z, a.Q = Q ∧ (extract Z).Nonempty) ↔
      Shape Q ∧ (geometry hq).Nonzero (difference Q) := by
  rw [coefficient_test]
  constructor
  · rintro ⟨Z,hZ,a,rfl,h⟩
    rw [extract_eq a] at h
    obtain ⟨M,hm⟩ := h
    obtain ⟨G,D,_,hc,hr,hs,he⟩ := (list_outputs a.orth M).mp hm
    exact ⟨G,D,hc,hr,hs,he⟩
  · intro h
    obtain ⟨E,hE,rfl⟩ := (basis_criterion Q).mpr h
    have hp : E.code.Pass := E.code.obstruction_iff.mp (mem_filter.mp hE).2
    obtain ⟨z,hz⟩ := E.code.pass_iff.mp hp
    obtain ⟨Z,hZ,a,ha⟩ := has_key hn hK hz
    refine ⟨Z,hZ,a,ha,?_⟩
    rw [extract_eq a,Key.family,← card_pos,count_exact,count_positive]
    rw [ha]
    exact h

def outputs (V : Type*) [Fintype V] [DecidableEq V] (K : ℕ) :=
  (search V K).biUnion extract

include hn hK in
theorem generates : outputs V K = emit V := by
  ext M
  constructor
  · intro h
    obtain ⟨Z,_,hm⟩ := mem_biUnion.mp h
    rw [extract] at hm
    split at hm
    · rename_i he
      obtain ⟨G,D,he,hc,hr,_⟩ := (list_outputs (Classical.choice he).orth M).mp hm
      exact (all_graphs M).mpr ⟨G,he,hc,hr⟩
    · exact (notMem_empty _ hm).elim
  · intro h
    obtain ⟨p,hp⟩ := (Packet.matrices M).mpr h
    obtain ⟨Z,hZ,a,ha⟩ := has_key hn hK (Packet.keep p)
    refine mem_biUnion.mpr ⟨Z,hZ,?_⟩
    rw [extract_eq a,Key.family,list_outputs,ha]
    exact (list_outputs (Packet.code p).orthogonal M).mp
      (mem_image.mpr ⟨_,(mem_family _ _).mpr (((Packet.code p).keep_iff _).mp (Packet.keep p)),
        ((Packet.code p).read_eq (Packet.value p)).symm.trans hp⟩)

end A57.Search
end
