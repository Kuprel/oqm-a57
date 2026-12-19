import A57.Symmetry

/-!
# Rational descent in the split coordinates

Inside the real coordinate algebra, call a multiplier rational when its
action on the vertex lattice has rational coefficients. Pull a Q-linear
retraction of the real numbers back to this algebra, using the bounded
integral span theorem. The retraction respects multiplication by rational
elements. It fixes the projection invisible at the first endpoint, by
idempotence and trace. This recovers rationality of every normalized root
itself, even when an endpoint misses some components.
-/

set_option autoImplicit false
noncomputable section
namespace A57.Order
open Matrix Finset SpectralMixing SpectralMixing.Layers
open scoped Classical

def rat (x : ℝ) : Prop := ∃ q : ℚ, x = (q : ℝ)

theorem rat_zero : rat 0 := ⟨0,by simp⟩
theorem rat_one : rat 1 := ⟨1,by simp⟩

theorem rat.add {a b : ℝ} (ha : rat a) (hb : rat b) : rat (a+b) := by
  obtain ⟨x,rfl⟩ := ha
  obtain ⟨y,rfl⟩ := hb
  exact ⟨x+y,by simp⟩

theorem rat.sub {a b : ℝ} (ha : rat a) (hb : rat b) : rat (a-b) := by
  obtain ⟨x,rfl⟩ := ha
  obtain ⟨y,rfl⟩ := hb
  exact ⟨x-y,by simp⟩

theorem rat.mul {a b : ℝ} (ha : rat a) (hb : rat b) : rat (a*b) := by
  obtain ⟨x,rfl⟩ := ha
  obtain ⟨y,rfl⟩ := hb
  exact ⟨x*y,by simp⟩

theorem rat.div {a b : ℝ} (ha : rat a) (hb : rat b) : rat (a/b) := by
  obtain ⟨x,rfl⟩ := ha
  obtain ⟨y,rfl⟩ := hb
  exact ⟨x/y,by simp⟩

theorem rat.sum {V : Type*} [Fintype V] {x : V → ℝ} (hx : ∀ i, rat (x i)) :
    rat (∑ i, x i) := by
  unfold rat at hx
  choose c hc using hx
  exact ⟨∑ i, c i,by simp [hc]⟩

structure Retraction where
  f : Module.Dual ℚ ℝ
  one : f 1 = 1

namespace Retraction
variable (F : Retraction)

def act (x : ℝ) : ℝ := F.f x

theorem fix {x : ℝ} (hx : rat x) : F.act x = x := by
  obtain ⟨a,rfl⟩ := hx
  have he : F.f (a : ℝ) = a := by
    calc
      F.f (a : ℝ) = F.f (a • (1 : ℝ)) := by rw [Rat.smul_def,mul_one]
      _ = a := by rw [map_smul,F.one,smul_eq_mul,mul_one]
  simp [act,he]

theorem mul {x y : ℝ} (hy : rat y) : F.act (x*y) = F.act x * y := by
  obtain ⟨a,rfl⟩ := hy
  unfold act
  rw [mul_comm x,← Rat.smul_def,map_smul,smul_eq_mul,Rat.cast_mul,mul_comm]

theorem sum {V : Type*} [Fintype V] (x : V → ℝ) :
    F.act (∑ i, x i) = ∑ i, F.act (x i) := by
  simp [act]

end Retraction

namespace RootCode
variable {V : Type*} [Fintype V] [DecidableEq V] (C : RootCode V) (z : V → ℝ)

def Defined : Prop := ∀ u v, rat (C.read z u v)

theorem read_injective : Function.Injective C.read := by
  intro x y h
  apply form_injective C.orthogonal
  rw [← C.read_eq,← C.read_eq,h]

theorem read_one : C.read 1 = 1 := by
  rw [C.read_eq]
  change C.frame * diagonal (fun _ => 1) * C.frameᵀ = _
  rw [diagonal_one,mul_one]
  exact mul_eq_one_comm.mp C.orthogonal

theorem read_add (w : V → ℝ) : C.read (z+w) = C.read z + C.read w := by
  rw [C.read_eq,C.read_eq,C.read_eq,map_add]

theorem read_sub (w : V → ℝ) : C.read (z-w) = C.read z - C.read w := by
  rw [C.read_eq,C.read_eq,C.read_eq,map_sub]

theorem read_mul (w : V → ℝ) : C.read (z*w) = C.read z * C.read w := by
  rw [C.read_eq,C.read_eq,C.read_eq]
  change C.frame * diagonal (z*w) * C.frameᵀ =
    (C.frame * diagonal z * C.frameᵀ) * (C.frame * diagonal w * C.frameᵀ)
  simp only [Matrix.mul_assoc,← Matrix.mul_assoc C.frameᵀ C.frame,C.orthogonal,Matrix.one_mul,
      ← Matrix.mul_assoc (diagonal z) (diagonal w),diagonal_mul_diagonal]
  rfl

theorem read_trace : (C.read z).trace = ∑ i, z i := by
  rw [C.read_eq]
  change trace (C.frame * diagonal z * C.frameᵀ) = _
  rw [trace_mul_comm,← Matrix.mul_assoc,C.orthogonal,one_mul,trace_diagonal]

/-- The selected family supplies a rational basis for the entire algebra. -/
theorem rational_space (h : C.Keep z) : space C.frame ∈ spaces V := by
  have hh := (C.keep_iff z).mp h
  obtain ⟨s,hs,he⟩ := hh.2.1
  exact mem_spaces (bounded_basis (hq := C.orthogonal)
    ⟨hh.1,s,hs,by rw [he]; exact hh.2.2⟩)

theorem choose_retraction (h : C.Keep z) : Nonempty Retraction := by
  obtain ⟨a,b,hl⟩ := C.shape.line
  obtain ⟨T,hT,_⟩ := (full_space C.orthogonal).coordinates hl (C.rational_space z h)
  exact ⟨⟨hT.project,hT.project_one⟩⟩

variable {C z} {x y : V → ℝ}
omit [DecidableEq V] in
theorem column_iff {u v : V} :
    (∀ i, C.read x i u = C.read y i v) ↔ x*C.point u = y*C.point v := by
  constructor
  · intro he
    classical
    funext j
    rw [← expand_of_matrix C.nz C.orthogonal (x := C.point) (fun _ _ => rfl)
           (x*C.point u) j,← expand_of_matrix C.nz C.orthogonal (x := C.point) (fun _ _ => rfl)
           (y*C.point v) j]
    exact sum_congr rfl fun i _ => congrArg (fun a : ℝ => a*C.point i j) (he i)
  · intro he i
    change pairing C.p (C.point i) (x*C.point u) = pairing C.p (C.point i) (y*C.point v)
    rw [he]

theorem defined_one (C : RootCode V) : C.Defined 1 := by
  intro i j
  rw [C.read_one,Matrix.one_apply]
  split
  · exact rat_one
  · exact rat_zero

theorem Defined.add (hx : C.Defined x) (hy : C.Defined y) : C.Defined (x+y) := by
  intro i j
  rw [C.read_add,Matrix.add_apply]
  exact (hx i j).add (hy i j)

theorem Defined.sub (hx : C.Defined x) (hy : C.Defined y) : C.Defined (x-y) := by
  intro i j
  rw [C.read_sub,Matrix.sub_apply]
  exact (hx i j).sub (hy i j)

theorem Defined.mul (hx : C.Defined x) (hy : C.Defined y) : C.Defined (x*y) := by
  intro i j
  rw [C.read_mul,Matrix.mul_apply]
  exact rat.sum (fun k => (hx i k).mul (hy k j))

def Projects (F : Retraction) (C : RootCode V) (x y : V → ℝ) : Prop :=
  ∀ u v, C.read y u v = F.act (C.read x u v)

theorem project_exists (h : C.Keep z) (F : Retraction) (x : V → ℝ) :
    ∃ y, Projects F C x y := by
  have hm : C.read x ∈ space C.frame := ⟨x,(C.read_eq x).symm⟩
  obtain ⟨y,hy⟩ := project_space F.f (C.rational_space z h) hm
  refine ⟨y,fun u v => ?_⟩
  rw [C.read_eq,hy]
  rfl

variable {F : Retraction} {w : V → ℝ}
omit [DecidableEq V] in
theorem Projects.defined (h : Projects F C x y) : C.Defined y :=
  fun i j => ⟨_,h i j⟩

theorem Projects.mul (h : Projects F C x y) (hw : C.Defined w) :
    Projects F C (x*w) (y*w) := by
  intro i j
  rw [C.read_mul,C.read_mul,Matrix.mul_apply,Matrix.mul_apply,F.sum]
  refine sum_congr rfl fun k _ => ?_
  rw [F.mul (hw _ _),h]

theorem Projects.eq (h : Projects F C x y) (hx : C.Defined x) : y = x := by
  apply C.read_injective
  ext i j
  rw [h,F.fix (hx i j)]

theorem Projects.trace (h : Projects F C x y) :
    ∑ i, y i = F.act (∑ i, x i) := by
  rw [← C.read_trace y,← C.read_trace x,Matrix.trace,Matrix.trace,F.sum]
  exact sum_congr rfl fun i _ => h i i

omit [DecidableEq V] in
theorem Projects.column {u v : V} (h : Projects F C x y) (hw : C.Defined w)
    (he : x*C.point u = w*C.point v) : y*C.point u = w*C.point v := by
  apply column_iff.mp
  intro i
  rw [h,column_iff.mpr he i,F.fix (hw _ _)]

def missing (C : RootCode V) : V → ℝ := 1 - C.point C.a

omit [DecidableEq V] in
theorem missing_at (C : RootCode V) (i : V) :
    C.missing i = 1 ∧ C.point C.a i = 0 ∧ C.point C.b i = 1 ∨
    C.missing i = 0 ∧ C.point C.a i = 1 := by
  rcases C.pivot i with h|⟨h,hb⟩
  · exact Or.inr (by simp [missing,h])
  · exact Or.inl (by simp [missing,h,hb])

theorem missing_defined (h : C.Keep z) : C.Defined C.missing := by
  obtain ⟨F⟩ := C.choose_retraction _ h
  obtain ⟨y,hy⟩ := project_exists h F C.missing
  have hm : C.missing * C.point C.a = 0 * C.point C.a := by
    funext i
    rcases C.missing_at i with hh|hh <;> simp [hh.1,hh.2]
  have hz : C.Defined 0 := sub_self (1 : V → ℝ) ▸ (C.defined_one.sub C.defined_one)
  have he : C.missing * y = y := by
    have zero := hy.column hz hm
    rw [zero_mul] at zero
    funext i
    have hi : y i*C.point C.a i = 0 := congrFun zero i
    rcases C.missing_at i with hh|hh
    · simp [hh.1]
    · simp [hh.1]
      simpa [hh.2] using hi.symm
  have idemp : y*y = y := by
    have hp := hy.mul hy.defined
    rw [he] at hp
    exact hp.eq hy.defined
  have le (i : V) : y i ≤ C.missing i := by
    have eq : y i*y i = y i := congrFun idemp i
    rcases C.missing_at i with hh|hh
    · rw [hh.1]
      rcases (equal_iff _).mp (by rw [sq,eq] : y i = y i^2) with hy|hy <;> simp [hy]
    · have hi : C.missing i*y i = y i := congrFun he i
      rw [hh.1,zero_mul] at hi
      rw [hh.1,← hi]
  have tr : (∑ i, y i) = ∑ i, C.missing i := by
    rw [hy.trace,F.fix]
    refine rat.sum fun i => ?_
    rcases C.missing_at i with hh|hh <;> rw [hh.1]
    · exact rat_one
    · exact rat_zero
  have eq : y = C.missing := by
    funext i
    exact (sum_eq_sum_iff_of_le (fun j _ => le j)).mp tr i (mem_univ _)
  rw [← eq]
  exact hy.defined

/-- The ratios at both endpoints give rational multipliers. -/
theorem point_defined (h : C.Keep z) (u : V) : C.Defined (C.point u) := by
  obtain ⟨F⟩ := C.choose_retraction _ h
  obtain ⟨y,hy⟩ := project_exists h F (C.point u)
  have hp := missing_defined h
  have ha : C.Defined (C.point C.a) := by
    have h1 := C.defined_one.sub hp
    rwa [missing,sub_sub_cancel] at h1
  have hc := hy.column (v := u) (u := C.a) ha (mul_comm _ _)
  have hed : C.point u*C.missing*C.point C.b = C.missing*C.point u := by
    funext i
    rcases C.missing_at i with hh|hh
    · simp [hh.1,hh.2.2]
    · simp [hh.1]
  have hd := (hy.mul hp).column hp hed
  have eq : y = C.point u := by
    funext i
    have hi := congrFun hc i
    have hj := congrFun hd i
    rcases C.missing_at i with hh|hh
    · simpa [hh.1,hh.2.2] using hj
    · simpa [hh.2] using hi
  rw [← eq]
  exact hy.defined

end RootCode
end A57.Order
end
