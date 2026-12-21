import A57.Boundary.Rigidity
import A57.Boundary.Records

/-!
# The choice of spectral coordinates is immaterial

A single representative of a moment word suffices. The same labelled,
marked outputs are obtained in any realization of that word.
-/
set_option autoImplicit false
noncomputable section
namespace A57.Boundary
open Matrix Finset
open scoped Classical
variable {V : Type*} [Fintype V] {D F : Data V}

structure Motion (D F : Data V) where
  move : (V → ℝ) →+ (V → ℝ)
  injective : Function.Injective move
  port : ∀ p, move (D.port p) = F.port p
  shift : ∀ x, move (D.z * x) = F.z * move x
  dot : ∀ x y, move x ⬝ᵥ move y = x ⬝ᵥ y
  profile : ∀ x, D.Profile x → F.Profile (move x)

theorem motion (h : D.record = F.record) : Nonempty (Motion D F) := by
  obtain ⟨π,hπ⟩ := Data.determination h.symm
  choose s hs hp using fun i => (hπ i).2
  let f : (V → ℝ) →+ (V → ℝ) := {
    toFun x i := s i * x (π i)
    map_zero' := by funext i; simp
    map_add' x y := by funext i; simp [mul_add] }
  have preserve (x y : V → ℝ) : f x ⬝ᵥ f y = x ⬝ᵥ y := by
    unfold dotProduct
    rw [← Equiv.sum_comp π (fun i => x i * y i)]
    refine sum_congr rfl fun i _ => ?_
    change s i * x (π i) * (s i * y (π i)) = _
    rw [mul_mul_mul_comm,← sq,hs,one_mul]
  have ha (i : V) : F.a i = s i * D.a (π i) := hp i (some false)
  have hb (i : V) : F.b i = s i * D.b (π i) := hp i (some true)
  refine ⟨f,?_,fun p => funext fun i => (hp i p).symm,?_,preserve,?_⟩
  · intro x y he
    apply sub_eq_zero.mp
    apply dotProduct_self_eq_zero.mp
    rw [← preserve,map_sub,he,sub_self,zero_dotProduct]
  · intro x
    funext i
    change s i * (D.z (π i) * x (π i)) = F.z i * (s i * x (π i))
    rw [(hπ i).1,mul_left_comm]
  · rintro x ⟨t,hl,hr,ht,hx⟩
    refine ⟨t,hl,hr,ht.imp_left ?_,fun i => ?_⟩
    · intro hi i j hij
      exact π.injective (hi (((hπ i).1.symm.trans hij).trans (hπ j).1))
    · change (s i * x (π i))^2 = _
      rw [ha,hb,mul_pow,mul_pow,mul_pow,hs,one_mul,one_mul,one_mul,hx]

namespace Motion
variable (m : Motion D F) (E : Extension D)

def push : Extension F where
  L := E.L.map m.move
  a_mem := ⟨D.a,E.a_mem,m.port (some false)⟩
  b_mem := ⟨D.b,E.b_mem,m.port (some true)⟩
  j_mem := ⟨D.j,E.j_mem,m.port none⟩
  stable := by
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨D.z*x,E.stable x hx,m.shift x⟩
  integral := by
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    rw [m.dot]
    exact E.integral _ hx _ hy

def send (x : ↥E.shell) : ↥(m.push E).shell := by
  refine ⟨m.move x.val,⟨x.val,x.property.1,rfl⟩,?_,?_,m.profile _ x.property.2.2.2⟩
  · rw [m.dot]
    exact x.property.2.1
  · rw [← show m.move D.j = F.j from m.port none,m.dot]
    exact x.property.2.2.1

variable [DecidableEq V] (e : V ≃ ↥E.shell)

def transfer : V ≃ ↥(m.push E).shell := by
  let _ := Fintype.ofFinite ↥(m.push E).shell
  let f : V → ↥(m.push E).shell := fun v => m.send E (e v)
  have hin : Function.Injective f :=
    fun _ _ he => e.injective (Subtype.ext (m.injective (congrArg Subtype.val he)))
  have eq := le_antisymm (Fintype.card_le_of_injective f hin)
    (by simpa only [Nat.card_eq_fintype_card] using (m.push E).capacity)
  exact Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hin,eq⟩)

theorem matrix : (m.push E).matrix (m.transfer E e) = E.matrix e := by
  ext u v
  rw [Extension.entry,Extension.entry]
  change m.move (e u).val ⬝ᵥ (F.z * m.move (e v).val) = _
  rw [← m.shift,m.dot]

omit [DecidableEq V] in
theorem label : (m.push E).label (m.transfer E e) = E.label e := by
  funext b
  apply (m.transfer E e).injective
  apply Subtype.ext
  rw [Extension.at_label]
  change F.mark b = m.move (e (E.label e b)).val
  rw [E.at_label]
  exact (m.port (some b)).symm

end Motion
end A57.Boundary
end
