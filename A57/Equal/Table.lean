import A57.Gap.Ratio

/-!
# A finite certificate for two unequal classes

A noninteger plane has two diagonal coefficients x,y and a cross product
equal to the reduced product u of the class sizes times a positive square.
Its two energies are the roots of an irreducible quadratic and cost
(2x+1)² + (2y+1)² + 8uh². For a threshold T the table lists every such
quadratic of cost below T once. Any number r of distinct planes then
costs at least rT minus the total discount of the table. Seventeen pairs
of class sizes up to order 128 need this count. All other cases follow
from the least possible cost of a plane.
-/
set_option autoImplicit false
namespace A57.Equal
open A57.Signs (ratio)

/-- The integer with the given remainder modulo two and cost (2k+1)². -/
def height (k : ℕ) (a : ℤ) : ℤ := if (k:ℤ) % 2 = a then k else -1 - k

def fare (u i j h : ℕ) : ℕ := (2*i+1)^2 + (2*j+1)^2 + 8*u*h^2

/-- Trace and determinant of the quadratic with diagonals of heights i,j. -/
def entry (u : ℕ) (a b : ℤ) (i j h : ℕ) : ℤ × ℤ :=
  (height i a + height j b,height i a * height j b - (u:ℤ)*(h:ℤ)^2)

def disc (e : ℤ × ℤ) : ℕ := (e.1^2 - 4*e.2).toNat

/-- The cost of the two roots. -/
def price (e : ℤ × ℤ) : ℕ := ((2*e.1+1)^2 + 1 - 8*e.2).toNat

/-- Every irreducible quadratic of cost below T, for diagonals with remainders a,b. -/
def table (u : ℕ) (a b : ℤ) (T : ℕ) : List (ℤ × ℤ) :=
  ((List.range (Nat.sqrt (T/(8*u)))).flatMap fun h =>
    (List.range ((Nat.sqrt T+1)/2)).flatMap fun i =>
      (List.range ((Nat.sqrt T+1)/2)).filterMap fun j =>
        if fare u i j (h+1) < T ∧ Nat.sqrt (disc (entry u a b i j (h+1))) ^ 2 ≠
            disc (entry u a b i j (h+1))
        then some (entry u a b i j (h+1)) else none).eraseDups

def loss (u : ℕ) (a b : ℤ) (T : ℕ) : ℕ := ((table u a b T).map fun e => T - price e).sum

/-- Class sizes, a threshold and the discounts for diagonals of equal
and of different parity. -/
structure Row where
  p : ℕ
  q : ℕ
  T : ℕ
  same : ℕ
  diff : ℕ

def rows : List Row := [
  ⟨4,8,42,48,8⟩, ⟨8,12,114,280,160⟩, ⟨8,16,74,224,128⟩, ⟨12,24,90,376,264⟩,
  ⟨16,24,194,1256,832⟩, ⟨16,32,106,568,456⟩, ⟨24,32,242,968,1280⟩, ⟨24,36,226,1880,1408⟩,
  ⟨20,40,122,816,720⟩, ⟨24,48,146,1264,1216⟩, ⟨32,48,274,3168,2656⟩, ⟨36,48,330,2424,3696⟩,
  ⟨36,60,290,1192,2824⟩, ⟨40,60,322,4904,4352⟩, ⟨48,60,450,4224,5952⟩, ⟨48,64,402,4152,6480⟩,
  ⟨48,72,354,6304,5712⟩]

set_option maxHeartbeats 5000000 in
theorem exact_rows : ∀ w ∈ rows, ∀ a ∈ [(0:ℤ),1], ∀ b ∈ [(0:ℤ),1],
    loss (ratio w.p w.q) a b w.T = if a = b then w.same else w.diff := by decide +kernel

theorem row_loss {w : Row} (hw : w ∈ rows) (x y : ℤ) :
    loss (ratio w.p w.q) (x % 2) (y % 2) w.T = if x % 2 = y % 2 then w.same else w.diff := by
  have hx := Int.emod_two_eq_zero_or_one x
  have hy := Int.emod_two_eq_zero_or_one y
  exact exact_rows w hw _ (by simpa using hx) _ (by simpa using hy)

/-- Three times the least cost of s distinct integer energies, with k = 4
when all have one parity and k = 1 otherwise. -/
def cube (k s : ℕ) := s*(k*s^2-1)

/-- With r planes the integer modes and the planes cost more than n(n-1),
by the least cost of a plane or by the row of the pair. -/
def Settled (p q r : ℕ) : Prop :=
  3*((p+q)*(p+q-1)) < cube 1 (p+q-2-2*r) + 3*(r*(2+8*ratio p q)) ∨
  ∃ w ∈ rows, w.p = p ∧ w.q = q ∧
    3*((p+q)*(p+q-1)) + 3*w.same < cube 4 (p+q-2-2*r) + 3*(r*w.T) ∧
    3*((p+q)*(p+q-1)) + 3*w.diff < cube 1 (p+q-2-2*r) + 3*(r*w.T)

instance (p q r : ℕ) : Decidable (Settled p q r) := by delta Settled; infer_instance

set_option maxHeartbeats 5000000 in
theorem margins : ∀ b < 33, ∀ a < b, 0 < a → a + b ≤ 32 → ∀ r < 4*a,
    Settled (4*a) (4*b) r := by decide +kernel

/-- Every case up to order 128 is settled. -/
theorem settle {p q r : ℕ} (hp : 4 ∣ p) (hq : 4 ∣ q) (h0 : 0 < p) (hlt : p < q)
    (hN : p+q ≤ 128) (hr : r < p) : Settled p q r := by
  obtain ⟨a,rfl⟩ := hp
  obtain ⟨b,rfl⟩ := hq
  exact margins b (by omega) a (by omega) (by omega) (by omega) r hr

theorem cube_le {k m s : ℕ} (hk : 0 < k) (h : m ≤ s) :
    (cube k m : ℝ) ≤ (s:ℝ)*((k:ℝ)*(s:ℝ)^2-1) := by
  have hm : cube k m ≤ cube k s :=
    Nat.mul_le_mul h (Nat.sub_le_sub_right (Nat.mul_le_mul_left k (Nat.pow_le_pow_left h 2)) 1)
  refine (Nat.cast_le.mpr hm).trans (le_of_eq ?_)
  rcases Nat.eq_zero_or_pos s with rfl|hs
  · simp [cube]
  · rw [cube,Nat.cast_mul,Nat.cast_sub (Nat.mul_pos hk (pow_pos hs 2))]
    push_cast
    rfl

theorem height_spec (x : ℤ) :
    ∃ k : ℕ, height k (x % 2) = x ∧ ((2*k+1 : ℕ) : ℤ)^2 = (2*x+1)^2 := by
  obtain ⟨k,hk⟩ : ∃ k : ℕ, x = k ∨ x = -1 - (k:ℤ) := ⟨(2*x+1).natAbs/2,by omega⟩
  refine ⟨k,?_,by rcases hk with rfl|rfl <;> push_cast <;> ring⟩
  unfold height
  split_ifs <;> omega

theorem price_eq (u k : ℕ) (x y : ℤ) : (price (x+y,x*y - (u:ℤ)*(k:ℤ)^2) : ℤ) =
    (2*x+1)^2 + (2*y+1)^2 + 8*(u:ℤ)*(k:ℤ)^2 := by
  have h : (2*(x+y)+1)^2 + 1 - 8*(x*y - (u:ℤ)*(k:ℤ)^2) =
      (2*x+1)^2 + (2*y+1)^2 + 8*(u:ℤ)*(k:ℤ)^2 := by ring
  have h0 : (0:ℤ) ≤ (2*(x+y)+1)^2 + 1 - 8*(x*y - (u:ℤ)*(k:ℤ)^2) := by rw [h]; positivity
  rw [← h]
  exact Int.toNat_of_nonneg h0

/-- An irreducible quadratic of cost below the threshold is in the table. -/
theorem in_table {u T k : ℕ} (hu : 0 < u) {x y : ℤ} (hk : 0 < k)
    (hT : (2*x+1)^2 + (2*y+1)^2 + 8*(u:ℤ)*(k:ℤ)^2 < T)
    (hns : ∀ m : ℕ, (m:ℤ)^2 ≠ (x-y)^2 + 4*(u:ℤ)*(k:ℤ)^2) :
    (x+y,x*y - (u:ℤ)*(k:ℤ)^2) ∈ table u (x % 2) (y % 2) T := by
  obtain ⟨i,hi,hi'⟩ := height_spec x
  obtain ⟨j,hj,hj'⟩ := height_spec y
  obtain ⟨h,rfl⟩ : ∃ h, k = h+1 := ⟨k-1,by omega⟩
  have hf : fare u i j (h+1) < T := by
    have : ((fare u i j (h+1) : ℕ) : ℤ) < T := by
      rw [fare]
      push_cast at hi' hj' hT ⊢
      rw [hi',hj']
      exact hT
    exact_mod_cast this
  have he : entry u (x % 2) (y % 2) i j (h+1) = (x+y,x*y - (u:ℤ)*((h+1 : ℕ):ℤ)^2) := by
    rw [entry,hi,hj]
  have hd : (disc (x+y,x*y - (u:ℤ)*((h+1 : ℕ):ℤ)^2) : ℤ) =
      (x-y)^2 + 4*(u:ℤ)*((h+1 : ℕ):ℤ)^2 := by
    have e : (x+y)^2 - 4*(x*y - (u:ℤ)*((h+1 : ℕ):ℤ)^2) =
        (x-y)^2 + 4*(u:ℤ)*((h+1 : ℕ):ℤ)^2 := by ring
    have e0 : (0:ℤ) ≤ (x+y)^2 - 4*(x*y - (u:ℤ)*((h+1 : ℕ):ℤ)^2) := by rw [e]; positivity
    rw [← e]
    exact Int.toNat_of_nonneg e0
  have b1 : 8*u*(h+1)^2 < T := by unfold fare at hf; omega
  have r1 : h < Nat.sqrt (T/(8*u)) := Nat.le_sqrt.mpr (by
    rw [Nat.le_div_iff_mul_le (by omega)]
    nlinarith)
  have r2 : i < (Nat.sqrt T+1)/2 := by
    have : 2*i+1 ≤ Nat.sqrt T := Nat.le_sqrt.mpr (by unfold fare at hf; nlinarith)
    omega
  have r3 : j < (Nat.sqrt T+1)/2 := by
    have : 2*j+1 ≤ Nat.sqrt T := Nat.le_sqrt.mpr (by unfold fare at hf; nlinarith)
    omega
  rw [table,List.mem_eraseDups]
  refine List.mem_flatMap.mpr ⟨h,List.mem_range.mpr r1,
    List.mem_flatMap.mpr ⟨i,List.mem_range.mpr r2,
      List.mem_filterMap.mpr ⟨j,List.mem_range.mpr r3,?_⟩⟩⟩
  rw [he,if_pos]
  refine ⟨hf,fun e => hns (Nat.sqrt (disc (x+y,x*y - (u:ℤ)*((h+1 : ℕ):ℤ)^2))) ?_⟩
  rw [← hd]
  exact_mod_cast e

end A57.Equal
