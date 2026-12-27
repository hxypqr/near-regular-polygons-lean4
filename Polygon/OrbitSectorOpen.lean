import Polygon.CornerRateKernelTheorem

/-! # An infinite sector and exhaustion by bounded convex bodies -/

noncomputable section
namespace Polygon
namespace CornerRate.Sector
open Real MeasureTheory Filter Topology Set Metric Tangential Construction Kernel
attribute [local instance] Construction.realSpace Construction.realBorel pathSpace pathBorel

def cone (δ : ℝ) : Set Plane := {z | face 0 z < 0} ∩ {z | face δ z < 0}

def point (a u : ℝ) := xy (-(sqrt u * sin a)) (-(sqrt u * cos a))

lemma face_point (a u δ : ℝ) : face δ (point a u) = -(sqrt u * sin (δ+a)) := by
  simp [point,face,xy_zero,xy_one,sin_add]
  ring

lemma point_continuous : Continuous (fun p : ℝ × ℝ => point p.1 p.2) := by
  unfold point xy; fun_prop

lemma point_norm (a : ℝ) {u : ℝ} (hu : 0 ≤ u) : ‖point a u‖^2 = u := by
  rw [← real_inner_self_eq_norm_sq,point,xy_inner,xy_zero,xy_one]
  linear_combination (sqrt u)^2 * (sin_sq_add_cos_sq a) + sq_sqrt hu

variable {δ s t : ℝ}

lemma point_mem (hd : δ ∈ Ioo 0 π) {a u : ℝ} (ha : a ∈ Ioo 0 (π-δ)) (hu : 0 < u) :
    point a u ∈ cone δ := by
  have hp := sqrt_pos_of_pos hu
  have hm := sin_pos_of_pos_of_lt_pi ha.1 (by linarith [ha.2,hd.1])
  have hn := sin_pos_of_pos_of_lt_pi (show 0 < δ+a by linarith [hd.1,ha.1])
    (by linarith [ha.2])
  simp only [cone,mem_inter_iff,mem_setOf_eq,face_point,zero_add,neg_lt_zero]
  exact ⟨mul_pos hp hm,mul_pos hp hn⟩

lemma cone_open (δ : ℝ) : IsOpen (cone δ) :=
  (isOpen_lt (face 0).continuous_of_finiteDimensional continuous_const).inter
    (isOpen_lt (face δ).continuous_of_finiteDimensional continuous_const)

lemma cone_convex (δ : ℝ) : Convex ℝ (cone δ) :=
  (convex_halfSpace_lt (face 0).isLinear 0).inter (convex_halfSpace_lt (face δ).isLinear 0)

def patch (δ : ℝ) (n : ℕ) := cone δ ∩ ball (0:Plane) ((n:ℝ)+2)

lemma patch_open (δ : ℝ) (n : ℕ) : IsOpen (patch δ n) := (cone_open δ).inter isOpen_ball

lemma patch_convex (δ : ℝ) (n : ℕ) : Convex ℝ (patch δ n) :=
  (cone_convex δ).inter (convex_ball _ _)

lemma patch_inside (hd : δ ∈ Ioo 0 π) (n : ℕ) : (interior (patch δ n)).Nonempty := by
  rw [(patch_open δ n).interior_eq]
  refine ⟨point ((π-δ)/2) 1, point_mem hd
    ⟨by linarith [hd.2],by linarith [hd.2]⟩ zero_lt_one,?_⟩
  rw [mem_ball,dist_zero_right]
  nlinarith [point_norm ((π-δ)/2) zero_le_one, Nat.cast_nonneg (α:=ℝ) n]

def trunc (hd : δ ∈ Ioo 0 π) (n : ℕ) : Body where
  pts := closure (patch δ n)
  compact := (isCompact_closedBall (0:Plane) ((n:ℝ)+2)).of_isClosed_subset
    isClosed_closure (closure_minimal (fun _ h => ball_subset_closedBall h.2) isClosed_closedBall)
  convex := (patch_convex δ n).closure
  inside := (patch_inside hd n).mono (interior_mono subset_closure)

lemma trunc_interior (hd : δ ∈ Ioo 0 π) (n : ℕ) :
    interior (trunc hd n).pts = patch δ n :=
  ((patch_convex δ n).interior_closure_eq_interior_of_nonempty_interior
    (patch_inside hd n)).trans (patch_open δ n).interior_eq

def walk (t : ℝ) (x y : Plane) (p : Pair) (u : T) :=
  x + u.val • (y-x) + sqrt (2*t) • pin (planar p) u

def stays (δ t : ℝ) (x y : Plane) := {p : Pair | ∀ u, walk t x y p u ∈ cone δ}

def kernel (δ t : ℝ) (x y : Plane) := gauss t x y * standard.real (stays δ t x y)

lemma event_trunc (hd : δ ∈ Ioo 0 π) (t : ℝ) (x y : Plane) (n : ℕ) :
    survives (trunc hd n) t x y = {p : Pair | ∀ u, walk t x y p u ∈ patch δ n} := by
  simp only [survives,trunc_interior,walk]

lemma nested (hd : δ ∈ Ioo 0 π) (t : ℝ) (x y : Plane) :
    Monotone fun n => survives (trunc hd n) t x y := by
  intro i j hij
  simp only [event_trunc]
  intro p hp u
  exact ⟨(hp u).1, ball_subset_ball (by gcongr : (i:ℝ)+2 ≤ (j:ℝ)+2) (hp u).2⟩

lemma union_stays (hd : δ ∈ Ioo 0 π) (t : ℝ) (x y : Plane) :
    (⋃ n, survives (trunc hd n) t x y) = stays δ t x y := by
  simp_rw [event_trunc]
  ext p
  rw [mem_iUnion]
  constructor
  · rintro ⟨n,h⟩ u
    exact (h u).1
  intro h
  have hc : Continuous (walk t x y p) := by unfold walk; fun_prop
  obtain ⟨r,hr⟩ := (isCompact_range hc).isBounded.subset_ball 0
  obtain ⟨n,hn⟩ := exists_nat_gt r
  exact ⟨n,fun u => ⟨h u,ball_subset_ball (by linarith : r ≤ (n:ℝ)+2)
    (hr (mem_range_self u))⟩⟩

lemma kernel_limit (hd : δ ∈ Ioo 0 π) (t : ℝ) (x y : Plane) :
    Tendsto (fun n => killed (trunc hd n) t x y) atTop (𝓝 (kernel δ t x y)) := by
  haveI := standard_raw.gaussian.isProbabilityMeasure
  have he := tendsto_measure_iUnion_atTop (μ:=standard) (nested hd t x y)
  rw [union_stays hd t x y] at he
  exact ((ENNReal.tendsto_toReal (measure_ne_top _ _)).comp he).const_mul (gauss t x y)

end CornerRate.Sector
end Polygon
