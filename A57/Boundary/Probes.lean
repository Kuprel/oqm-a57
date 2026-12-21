import A57.Boundary.Moments

/-!
# Two marked vertex walks span the entire space

Given a slot, select a mark seeing it. Interpolation isolates just
that slot among the visible energies. This gives real spanning and
also makes the two lists of integer moments separating coordinates.
-/
set_option autoImplicit false
noncomputable section
namespace A57.Boundary
open Matrix Finset A57.Order
open scoped Classical
variable {V : Type*} [Fintype V]

abbrev Probe (V : Type*) [Fintype V] := Bool × Fin (Fintype.card V)

namespace Data
variable (D : Data V)

def probe (i : Probe V) : V → ℝ := D.z ^ i.2.val * D.mark i.1

def sample (x : V → ℝ) (i : Probe V) := D.probe i ⬝ᵥ x

theorem isolate (i : V) : ∃ c : Probe V → ℝ,
    ∀ l : V, ∑ t, c t * D.probe t l = if i = l then 1 else 0 := by
  obtain ⟨b,hb⟩ := D.seen i
  let f := fun r : ℝ => if r = D.z i then (D.mark b i)⁻¹ else 0
  obtain ⟨c,hc⟩ := interpolation (univ.image D.z) _ D.pos card_image_le f
  refine ⟨fun p => if p.1 = b then c p.2.val else 0,fun l => ?_⟩
  rw [Fintype.sum_prod_type]
  simp only [ite_mul,zero_mul,sum_ite_irrel,sum_const_zero,sum_ite_eq',mem_univ,↓reduceIte,
    probe,Pi.mul_apply,Pi.pow_apply,← mul_assoc,← Finset.sum_mul]
  have he := hc _ (mem_image_of_mem D.z (mem_univ l))
  rw [Fin.sum_univ_eq_sum_range (fun k => c k * D.z l ^ k),he]
  by_cases hli : i = l
  · subst l
    simp [f,hb]
  by_cases h : D.z l = D.z i
  · have h0 : D.mark b l = 0 := by
      by_contra hn
      exact hli (D.unique b h.symm hb hn)
    simp [h0,hli]
  · simp [f,h,hli]

theorem spanning (x : V → ℝ) : ∃ c : Probe V → ℝ, ∑ t, c t • D.probe t = x := by
  choose c hc using D.isolate
  refine ⟨fun t => ∑ i, x i * c i t,?_⟩
  funext l
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_mul,mul_assoc]
  rw [sum_comm]
  simp [← Finset.mul_sum,hc]

theorem separates : Function.Injective D.sample := by
  intro x y h
  obtain ⟨c,hc⟩ := D.spanning (x-y)
  apply sub_eq_zero.mp
  apply dotProduct_self_eq_zero.mp
  conv_lhs => lhs; rw [← hc]
  rw [sum_dotProduct]
  refine sum_eq_zero fun i _ => ?_
  rw [smul_dotProduct,dotProduct_sub,show D.probe i ⬝ᵥ x = D.probe i ⬝ᵥ y from congrFun h i,
    sub_self,smul_zero]

def walks : AddSubgroup (V → ℝ) :=
  AddSubgroup.closure {x | ∃ (p : Port) (k : ℕ), x = D.z ^ k * D.port p}

theorem power_mem (p : Port) (k : ℕ) : D.z ^ k * D.port p ∈ D.walks :=
  AddSubgroup.subset_closure ⟨p,k,rfl⟩

theorem port_mem (p : Port) : D.port p ∈ D.walks := by
  simpa using D.power_mem p 0

theorem probe_mem (i : Probe V) : D.probe i ∈ D.walks := D.power_mem (some i.1) i.2.val

theorem shift_mem {x : V → ℝ} (hx : x ∈ D.walks) : D.z * x ∈ D.walks := by
  change x ∈ AddSubgroup.closure _ at hx
  induction hx using AddSubgroup.closure_induction with
  | mem x hx =>
    obtain ⟨p,k,rfl⟩ := hx
    rw [← mul_assoc,← pow_succ']
    exact D.power_mem p (k+1)
  | zero => rw [mul_zero]; exact D.walks.zero_mem
  | add x y _ _ hx hy => rw [mul_add]; exact D.walks.add_mem hx hy
  | neg x _ hx => rw [mul_neg]; exact D.walks.neg_mem hx

def dual : AddSubgroup (V → ℝ) where
  carrier := {x | ∀ w ∈ D.walks, whole (w ⬝ᵥ x)}
  zero_mem' := fun _ _ => ⟨0,by simp⟩
  add_mem' := by
    intro x y hx hy w hw
    rw [dotProduct_add]
    exact whole_add (hx w hw) (hy w hw)
  neg_mem' := by
    intro x hx w hw
    rw [dotProduct_neg]
    exact whole_neg (hx w hw)

theorem dual_stable {x : V → ℝ} (hx : x ∈ D.dual) : D.z*x ∈ D.dual := by
  intro w hw
  have e : w ⬝ᵥ (D.z*x) = (D.z*w) ⬝ᵥ x := by
    simp only [dotProduct,Pi.mul_apply]
    exact sum_congr rfl fun _ _ => by ring
  rw [e]
  exact hx _ (D.shift_mem hw)

theorem integral_sample {x : V → ℝ} (hx : x ∈ D.dual) (i : Probe V) :
    whole (D.sample x i) := hx _ (D.probe_mem i)

end Data

namespace Extension
variable {D : Data V} (E : Extension D)

theorem contains : D.walks ≤ E.L := by
  apply (AddSubgroup.closure_le _).mpr
  rintro _ ⟨p,k,rfl⟩
  change D.z ^ k * D.port p ∈ E.L
  induction k with
  | zero =>
    rw [pow_zero,one_mul]
    rcases p with _|(_|_)
    · exact E.j_mem
    · exact E.a_mem
    · exact E.b_mem
  | succ k ih =>
    rw [pow_succ',mul_assoc]
    exact E.stable _ ih

theorem in_dual : E.L ≤ D.dual :=
  fun _ hx _ hw => E.integral _ (E.contains hw) _ hx

include E in
theorem walk_integral : D.walks ≤ D.dual := E.contains.trans E.in_dual

end Extension
end A57.Boundary
end
