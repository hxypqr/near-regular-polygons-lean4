import Polygon.OrbitShearRecutAdjacency
import Polygon.OrbitShearReadArithmetic

/-! # Selecting a genuine first wall hit from a trajectory inside a room -/
noncomputable section
namespace Polygon.Transfer.Shear.Axis.Strips.Scan
open Real OrbitMark Billiard Transfer.Ray RegularTiles
variable {n j : ℕ} [NeZero n] {a : Bool} {F : Room} {K : Body}
    {x y d u s : ℝ}

def margin (n j : ℕ) (a : Bool) (d : ℝ) :=
  radius (half n j a) (half n j (!a)) d

def start (F : Room) (n j : ℕ) (d u : ℝ) := F.locate (d*width n j) u

lemma wall_normal (hn : 5 ≤ n) (H : Arena (0 : space n) K)
    (h : Has n j a F) (hs : switch s) :
    ∃ i : Fin n, 0 < s * face 0 i F.Y ∧ ∀ r, face 0 i (F.wall n j a s r) = 1 := by
  obtain ⟨i,he⟩ := h.neighbor_wall hn hs
  have hi (r) (hr : 0 < r) (ht : r < 1) := H.hit_eq (he r hr ht).2
  have h₀ := hi (1/3) (by norm_num) (by norm_num)
  have h₁ := hi (2/3) (by norm_num) (by norm_num)
  rw [Room.wall_endpoints,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul] at h₀ h₁
  have hl : face 0 i (F.locate 0 (s*half n j a)) = 1 := by linarith
  have hr : face 0 i (F.locate (width n j) (s*half n j (!a))) = 1 := by linarith
  refine ⟨i,?_,fun r => ?_⟩
  · have hne := h.across_active hn hl hr
    have hpos : 0 < half n j a + half n j (!a) := by
      rw [half_sum,cylinder]
      exact half_pos (mul_pos (Twist.trig_pos hn).2.2.2 h.positive)
    have hu := (H.inside _).mp (h.left_mem hn H (u := 0)
      (by rw [abs_zero];exact half_ge_zero hn h.1 _)) i
    have hv := (H.inside _).mp (h.right_mem hn H (u := 0)
      (by rw [abs_zero];exact half_ge_zero hn h.1 _)) i
    rw [Room.face_eval] at hl hr hu hv
    have hz : 0 ≤ (half n j a + half n j (!a))*(s*face 0 i F.Y) := by linarith
    refine (nonneg_of_mul_nonneg_right hz hpos).lt_of_ne ?_
    apply Ne.symm
    exact mul_ne_zero (by rcases hs with rfl|rfl <;> norm_num) hne
  · rw [Room.wall_endpoints,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,hl,hr]
    ring

def time (n j : ℕ) (x d : ℝ) := (1-d)*(width n j/x)

lemma arrive (F : Room) (n j : ℕ) (hx : 0 < x) (u d y : ℝ) :
    line (start F n j d u) (F.speed x y) (time n j x d) =
      F.locate (width n j) (u + time n j x d * y) := by
  rw [start,Room.travel]
  congr 1
  unfold time
  rw [duration hx]
  ring

lemma strict_margin (hn : 5 ≤ n) (H : Arena (0 : space n) K)
    (h : Has n j a F) (hx : 0 < x) (hd : d < 1)
    (hu : |u| ≤ margin n j a d) (hs : switch s)
    {q : Plane} {t : ℝ} {l : List (Fin n)}
    (ht : Trip 0 K q (start F n j d u) (F.speed x y) t l)
    (hv : half n j (!a) < s*(u + time n j x d*y)) :
    s*u < margin n j a d := by
  have he : s*u ≤ margin n j a d := by
    apply le_trans (le_abs_self _)
    rwa [abs_mul,hs.abs,one_mul]
  refine he.lt_of_ne fun e => ?_
  obtain ⟨i,hi,hh⟩ := wall_normal hn H h hs
  have ha : start F n j d u = F.wall n j a s d := by
    unfold start Room.wall
    congr 1
    change u = s*margin n j a d
    rw [← e]
    rcases hs with rfl|rfl <;> ring
  obtain ⟨r,hr,hi'⟩ := Trip.enters ht
  have h₀ := (H.strict _).mp hi' i
  rw [line,map_add,map_smul,smul_eq_mul,ha,hh] at h₀
  have hy : face 0 i (F.speed x y) < 0 := neg_of_mul_neg_right
    (by linarith : r*face 0 i (F.speed x y)<0) hr.le
  have hw := h.positive
  have hn' : 0 < time n j x d := mul_pos (sub_pos.mpr hd) (div_pos hw hx)
  have hl : face 0 i (line (start F n j d u) (F.speed x y) (time n j x d)) < 1 := by
    rw [line,map_add,map_smul,smul_eq_mul,ha,hh]
    linarith [mul_neg_of_pos_of_neg hn' hy]
  rw [arrive _ _ _ hx,Room.face_eval] at hl
  have hw₁ := hh 1
  rw [Room.wall,one_mul,sub_self,zero_mul,one_mul,zero_add,Room.face_eval] at hw₁
  have hp := mul_pos (sub_pos.mpr hv) hi
  rcases hs with rfl|rfl <;> linarith

end Polygon.Transfer.Shear.Axis.Strips.Scan

