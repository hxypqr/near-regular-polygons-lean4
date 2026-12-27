import Polygon.OrbitWordCircuit
import Polygon.CompressionArms

/-! Horizontal coordinates of physical vertices have a common
denominator sin(π/n). Vertical coordinates are in the trace field.
The same statement holds after every actual side reflection. -/

noncomputable section
namespace Polygon.Transfer.Shear
open Real Unfolding OrbitMark

variable {n : ℕ} {s t : ℝ}

def Angular (n : ℕ) (t : ℝ) :=
  cos t ∈ ground n ∧ sin t / sin (π/n) ∈ ground n

lemma Angular.zero (n : ℕ) : Angular n 0 := by simp [Angular]
lemma Angular.pi (n : ℕ) : Angular n π := by simp [Angular]
lemma Angular.theta (hn : 3 ≤ n) : Angular n (π/n) := by
  exact ⟨cos_mem _,by rw [div_self (Unfolding.sin_pos hn).ne'];simp⟩

lemma Angular.neg (hs : Angular n s) : Angular n (-s) := by
  rw [Angular,cos_neg,sin_neg,neg_div]
  exact ⟨hs.1,(ground n).neg_mem hs.2⟩

lemma Angular.add (hn : 3 ≤ n) (hs : Angular n s) (ht : Angular n t) : Angular n (s+t) := by
  have hh : sin s * sin t ∈ ground n := by
    have he := (ground n).mul_mem ((ground n).mul_mem hs.2 ht.2) (sin_sq_mem (cos_mem n))
    have h := (Unfolding.sin_pos hn).ne'
    convert! he using 1
    field_simp
  rw [Angular,cos_add,sin_add,add_div,mul_div_right_comm]
  exact ⟨(ground n).sub_mem ((ground n).mul_mem hs.1 ht.1) hh,
    (ground n).add_mem ((ground n).mul_mem hs.2 ht.1)
      (by rw [mul_div_assoc]; exact (ground n).mul_mem hs.1 ht.2)⟩

lemma Angular.sub (hn : 3 ≤ n) (hs : Angular n s) (ht : Angular n t) : Angular n (s-t) := by
  rw [sub_eq_add_neg]
  exact hs.add hn ht.neg

lemma Angular.nat (hn : 3 ≤ n) (hs : Angular n s) (m : ℕ) : Angular n (m*s) := by
  induction m with
  | zero => simpa using Angular.zero n
  | succ m ih =>
    rw [Nat.cast_succ,add_mul,one_mul]
    exact ih.add hn hs

lemma Angular.int (hn : 3 ≤ n) (hs : Angular n s) (m : ℤ) : Angular n (m*s) := by
  cases m with
  | ofNat m => simpa using hs.nat hn m
  | negSucc m => simpa only [Int.cast_negSucc,neg_mul,Nat.cast_succ] using (hs.nat hn (m+1)).neg

lemma Angular.corner (hn : 3 ≤ n) : Angular n (wedge n) := by
  rw [wedge,mul_div_assoc,two_mul]
  exact (Angular.pi n).sub hn ((Angular.theta hn).add hn (Angular.theta hn))

def Point (n : ℕ) (p : Plane) :=
  sin (π/n)*p 0 ∈ ground n ∧ p 1 ∈ ground n

variable {p q : Plane}

lemma Point.origin (n : ℕ) : Point n 0 := by simp [Point]
lemma Point.add (hp : Point n p) (hq : Point n q) : Point n (p+q) := by
  simp only [Point,PiLp.add_apply,mul_add]
  exact ⟨(ground n).add_mem hp.1 hq.1,(ground n).add_mem hp.2 hq.2⟩

lemma Point.sub (hp : Point n p) (hq : Point n q) : Point n (p-q) := by
  simp only [Point,PiLp.sub_apply,mul_sub]
  exact ⟨(ground n).sub_mem hp.1 hq.1,(ground n).sub_mem hp.2 hq.2⟩

lemma Point.smul (hp : Point n p) (hs : s ∈ ground n) : Point n (s • p) := by
  simp only [Point,PiLp.smul_apply,smul_eq_mul,mul_left_comm (sin (π/n)) s]
  exact ⟨(ground n).mul_mem hs hp.1,(ground n).mul_mem hs hp.2⟩

lemma Point.dot (hn : 3 ≤ n) (hp : Point n p) (hq : Point n q) : inner ℝ p q ∈ ground n := by
  have hx : (p 0) * (q 0) ∈ ground n := by
    have he := (ground n).div_mem ((ground n).mul_mem hp.1 hq.1) (sin_sq_mem (cos_mem n))
    have h := (Unfolding.sin_pos hn).ne'
    convert! he using 1
    field_simp
  simp only [PiLp.inner_apply,Fin.sum_univ_two,Real.inner_apply]
  exact (ground n).add_mem hx ((ground n).mul_mem hp.2 hq.2)

lemma Point.square (hn : 3 ≤ n) (hp : Point n p) : ‖p‖^2 ∈ ground n := by
  rw [← real_inner_self_eq_norm_sq]
  exact hp.dot hn hp

lemma vertex_mem (hn : 3 ≤ n) (i : Fin n) : Point n (vertex n i) := by
  have he : Angular n (angle i) := by
    rw [show angle i = (i.val:ℝ) * (π/n + π/n) by unfold angle; ring]
    exact ((Angular.theta hn).add hn (Angular.theta hn)).nat hn i.val
  have hs := (Unfolding.sin_pos hn).ne'
  rw [vertex_coords]
  simp only [Point,Matrix.cons_val_zero,Matrix.cons_val_one,radius]
  constructor
  · convert! (ground n).div_mem he.1 (by norm_num : (2:ℝ) ∈ ground n) using 1
    field_simp
  convert! (ground n).div_mem he.2 (by norm_num : (2:ℝ) ∈ ground n) using 1
  field_simp

variable [NeZero n]

lemma side_mem (hn : 3 ≤ n) (i : Fin n) : Point n (side i) :=
  (vertex_mem hn (i+1)).sub (vertex_mem hn i)

omit [NeZero n] in
lemma point_zero (i : Fin n) : point i 0 = vertex n i := by simp [point]

lemma Point.reflect (hn : 3 ≤ n) (hp : Point n p) (i : Fin n) :
    Point n (reflectSide i 0 p) := by
  have hv := vertex_mem hn i
  have hs := side_mem hn i
  rw [reflectSide,point_zero,movedSide_zero]
  exact (hv.add (hs.smul ((ground n).div_mem ((ground n).mul_mem (by norm_num)
    (hs.dot hn (hp.sub hv))) (hs.square hn)))).sub (hp.sub hv)

lemma unfold_mem (hn : 3 ≤ n) (j : Fin n) (w : List (Fin n)) :
    Point n (unfolded j w 0) := by
  induction w with
  | nil => rw [unfolded,point_zero]; exact vertex_mem hn _
  | cons i w ih => exact ih.reflect hn i

lemma outgoing_mem (hn : 3 ≤ n) (p : Leg n) : Point n (outgoing p) := by
  rw [outgoing,point_zero]
  exact (unfold_mem hn _ _).sub (vertex_mem hn _)

lemma incoming_mem (hn : 3 ≤ n) (p : Leg n) : Point n (incoming p) := by
  rw [incoming,point_zero]
  exact (unfold_mem hn _ _).sub (vertex_mem hn _)

theorem length_square (hn : 3 ≤ n) (p : Leg n) : p.length 0 ^ 2 ∈ ground n :=
  (outgoing_mem hn p).square hn

end Polygon.Transfer.Shear
