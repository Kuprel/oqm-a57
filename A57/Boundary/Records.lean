import A57.Boundary.Endpoint

/-!
# A finite alphabet before any lattice choices

There are at most 18 n entries in the boundary record. Each is a
nonnegative integer at most n^(k+2). The record determines the data
up to the finite choices proved in Moments.
-/
set_option autoImplicit false
noncomputable section
namespace A57.Boundary
open Matrix Finset SpectralMixing
open scoped Classical
variable {V : Type*} [Fintype V]

abbrev Word (V : Type*) [Fintype V] :=
  (k : Index V) → Port → Port → Fin (Fintype.card V ^ (k.val + 2) + 1)

def decode (w : Word V) (k : Index V) (p q : Port) : ℝ := (w k p q).val

namespace Data
variable (D : Data V)

def Bounded : Prop := ∃ w : Word V, D.record = decode w

theorem equal {D F : Data V} (hz : D.z = F.z) (hp : ∀ p, D.port p = F.port p) :
    D = F := by
  have ha : D.a = F.a := hp (some false)
  have hb : D.b = F.b := hp (some true)
  have hj : D.j = F.j := hp none
  cases D
  cases F
  simp only at hz ha hb hj
  subst_vars
  rfl

theorem sign_code {D F : Data V} (h : D.record = F.record) :
    ∃ c : V → V × Bool, ∀ i, D.z i = F.z (c i).1 ∧
      ∀ p, D.port p i = (if (c i).2 then 1 else -1) * F.port p (c i).1 := by
  obtain ⟨e,he⟩ := determination h
  choose s hs hp using fun i => (he i).2
  refine ⟨fun i => (e i,decide (s i = 1)),fun i => ⟨(he i).1,fun p => ?_⟩⟩
  have hor : s i = 1 ∨ s i = -1 := by
    have : (s i - 1)*(s i + 1) = 0 := by nlinarith [hs i]
    exact (mul_eq_zero.mp this).imp sub_eq_zero.mp eq_neg_of_add_eq_zero_left
  rcases hor with h1 | h1 <;> norm_num [hp,h1]

theorem fiber_finite (w : Word V) : {D : Data V | D.record = decode w}.Finite := by
  let S := {D : Data V | D.record = decode w}
  rcases S.eq_empty_or_nonempty with h|⟨F,hF⟩
  · change S.Finite
    rw [h]
    exact Set.finite_empty
  change F.record = decode w at hF
  choose c hc using fun D : S => sign_code
    ((show D.val.record = decode w from D.property).trans hF.symm)
  apply Set.finite_coe_iff.mp
  apply Finite.of_injective c
  intro D E he
  refine Subtype.ext (equal (funext fun i => ?_) (fun p => funext fun i => ?_))
  · rw [(hc D i).1,(hc E i).1,he]
  · rw [(hc D i).2,(hc E i).2,he]

theorem bounded_finite (V : Type*) [Fintype V] : {D : Data V | D.Bounded}.Finite := by
  rw [show {D : Data V | D.Bounded} = ⋃ w : Word V, {D : Data V | D.record = decode w} by
    ext D; simp [Bounded]]
  exact Set.finite_iUnion fiber_finite

def list (V : Type*) [Fintype V] : Finset (Data V) := (bounded_finite V).toFinset

theorem in_list : D ∈ list V ↔ D.Bounded := Set.Finite.mem_toFinset _

end Data

namespace Extension
variable {D : Data V} (E : Extension D) (e : V ≃ ↥E.shell)

def block : Port → Finset V
  | none => univ
  | some false => {e.symm E.left}
  | some true => {e.symm E.right}

theorem port_sum [DecidableEq V] (p : Port) :
    D.port p = ∑ u ∈ E.block e p, (e u).val := by
  rcases p with _|(_|_)
  · exact (E.total e).symm
  · simp [block,Data.port,Data.mark,left]
  · simp [block,Data.port,Data.mark,right]

theorem walks [DecidableEq V] [DecidableRel (E.graph e).Adj] (k : ℕ) (p q : Port) :
    D.moment k p q = ∑ u ∈ E.block e p, ∑ v ∈ E.block e q,
      ((E.graph e).adjMatrix ℝ ^ k) u v := by
  rw [Data.moment,E.port_sum e p,E.port_sum e q,sum_dotProduct,Finset.mul_sum]
  refine sum_congr rfl fun u _ => ?_
  rw [dotProduct_sum]
  refine sum_congr rfl fun v _ => ?_
  rw [(E.modes e).power_entry]
  simp only [dotProduct,Pi.mul_apply,Pi.pow_apply,modes,frame,of_apply,mul_assoc]

include e in
theorem bounded [DecidableEq V] : D.Bounded := by
  let G := E.graph e
  let n := Fintype.card V
  have hx (k : Index V) (p q : Port) :
      ∃ a : ℕ, a ≤ n^(k.val+2) ∧ D.record k p q = a := by
    choose d hd he using Alphabet.power_bound G k.val
    let S := E.block e p
    let T := E.block e q
    refine ⟨∑ u ∈ S, ∑ v ∈ T, d u v,?_,?_⟩
    · calc
        _ ≤ S.card * (T.card * n^k.val) := by
          simp only [← smul_eq_mul]
          refine sum_le_card_nsmul _ _ _ fun u _ => ?_
          exact sum_le_card_nsmul _ _ _ fun v _ => hd u v
        _ ≤ n * (n * n^k.val) := Nat.mul_le_mul (card_le_univ _)
          (Nat.mul_le_mul_right _ (card_le_univ _))
        _ = n^(k.val+2) := by ring
    · rw [Data.record,E.walks]
      change (∑ u ∈ S, ∑ v ∈ T, (G.adjMatrix ℝ ^ k.val) u v) = _
      simp only [he,Nat.cast_sum]
  choose d hd he using hx
  exact ⟨fun k p q => ⟨d k p q,Nat.lt_succ_of_le (hd k p q)⟩,
    funext fun k => funext fun p => funext fun q => he k p q⟩

end Extension
end A57.Boundary
end
