import Polygon.OrbitArmInterceptFrame

/-! # Signed midpoint recurrence at every row in both arms -/
noncomputable section
namespace Polygon.Transfer.Shear.Core.Arms
open Real OrbitMark
open scoped Fin.CommRing
variable {n h k d : ℕ} {e b : Plane} {S o T Z : ℝ}

def loc (b e : Plane) (S T Z : ℝ) := b + T • e + (S*Z) • J e

def ray (e : Plane) (S l X : ℝ) := X • (l • e + S • J e)

private lemma trig {x : ℝ} (hd : 2*d = h+k) :
    sin (h*x) + sin (k*x) = 2 * sin (d*x) * cos ((h:ℝ)*x-d*x) ∧
    cos (k*x) - cos (h*x) = 2 * sin (d*x) * sin ((h:ℝ)*x-d*x) := by
  have hk : (k:ℝ) = 2*d-h := by
    have he : (2:ℝ)*d = h+k := by exact_mod_cast hd
    linarith
  generalize hy : (h:ℝ)*x-d*x = y
  have hh : (h:ℝ)*x = d*x+y := by linarith
  have ht : (k:ℝ)*x = d*x-y := by rw [hk]; linarith
  rw [hh,ht,sin_add,sin_sub,cos_add,cos_sub]
  constructor <;> ring

lemma turn_parity (e : Plane) (ho : o = 1 ∨ o = -1) (x : ℝ) :
    turn (o*x) e = cos x • e + (o*sin x) • J e := by
  rcases ho with rfl|rfl <;> simp [turn,rot_apply]

lemma jump_trig (hn : 5 ≤ n) (h : ℕ) :
    C n * (co n h - co n (h+2)) = w n h + w n (h+2) := by
  have he := trig (x := Twist.angle n) (h := h+2) (k := h) (d := h+1) (by omega)
  rw [show ((h+2:ℕ):ℝ)*Twist.angle n-((h+1:ℕ):ℝ)*Twist.angle n = Twist.angle n by
    push_cast;ring] at he
  rw [C,co,co,w,w,he.2,add_comm (sin _) (sin _),he.1,cot_eq_cos_div_sin]
  have hs := (Twist.trig_pos hn).1.ne'
  field_simp

variable [NeZero n] {p : List (Fin n)} {i : Fin n}

structure Pose (b e : Plane) (S : ℝ) (p : List (Fin n)) (i : Fin n) (h : ℕ)
    (o T Z : ℝ) : Prop where
  sign : parity p = o
  heading : frame p (OrbitMark.side i) = turn (o * (h*Twist.angle n)) e
  position : develop p (mid i) = loc b e S (T + C n*w n h/2) (Z + w n h/2)

lemma Pose.orientation (a : Pose b e S p i h o T Z) : o = 1 ∨ o = -1 :=
  a.sign ▸ parity_sign p

lemma Pose.displacement (hn : 5 ≤ n) (a : Pose b e S p i h o T Z) (hd : 2*d = h+k) :
    develop (p ++ [i]) (mid (i+(d:Fin n))) - develop p (mid i) =
      (C n * (w n h+w n k)/2) • e + (o*C n*(co n k-co n h)/2) • J e := by
  rw [mid_step hn,a.heading,a.sign,turn_comp,
    show -o * (d*Twist.angle n) + o * (h*Twist.angle n) =
      o * ((h:ℝ)*Twist.angle n - d*Twist.angle n) by ring,turn_parity e a.orientation]
  obtain ⟨hx,hy⟩ := trig (x := Twist.angle n) hd
  simp only [w,co,hx,hy]
  module

lemma Pose.next (hn : 5 ≤ n) (a : Pose b e S p i h o T Z) (hd : 2*d = h+k) {z : ℝ}
    (hz : o*C n*(co n k-co n h) = S * (2*z + w n k - w n h)) :
    Pose b e S (p ++ [i]) (i+(d:Fin n)) k (-o) (T + C n*w n h) (Z + z) := by
  refine ⟨by rw [parity_snoc,a.sign],?_,?_⟩
  · rw [side_n hn,frame_turn,parity_snoc,frame_side,a.heading,a.sign,turn_comp]
    have he : (2:ℝ)*d = h+k := by exact_mod_cast hd
    rw [he,show -o * (((h:ℝ)+k)*Twist.angle n)+o*(h*Twist.angle n) =
      -o*(k*Twist.angle n) by ring]
  · have hh := a.displacement hn hd
    rw [hz,a.position] at hh
    rw [sub_eq_iff_eq_add.mp hh]
    unfold loc
    module

lemma Pose.same (hn : 5 ≤ n) (a : Pose b e S p i h o T Z) :
    Pose b e S (p ++ [i]) (i+(h:Fin n)) h (-o) (T + C n*w n h) Z := by
  simpa only [add_zero] using a.next hn (d:=h) (k:=h) (z:=0) (by omega) (by ring)

def Jump (h k : ℕ) (S o : ℝ) : Prop :=
  (h = k+2 ∧ o = S) ∨ (k = h+2 ∧ o = -S)

lemma Pose.jump (hn : 5 ≤ n) (a : Pose b e S p i h o T Z) (hd : 2*d = h+k)
    (hj : Jump h k S o) :
    Pose b e S (p ++ [i]) (i+(d:Fin n)) k (-o) (T + C n*w n h) (Z + w n h) := by
  apply a.next hn hd
  rcases hj with ⟨hh,ho⟩|⟨hh,ho⟩ <;> rw [hh,ho]
  · linear_combination S * jump_trig hn k
  · linear_combination S * jump_trig hn h

end Polygon.Transfer.Shear.Core.Arms
