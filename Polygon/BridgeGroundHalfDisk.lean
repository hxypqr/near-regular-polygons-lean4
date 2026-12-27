import Polygon.BridgeGroundFlat

/-! # Side-centered half disks fit both the boundary and every nearby interior ray -/

noncomputable section
namespace Polygon
namespace SideKernel.HalfDisk
open Capacity Set Real Filter Topology Contact Tangential Metric

variable {n : ℕ} [NeZero n] {K : Body} {s ρ : ℝ} {i : Fin n} (D : HalfDisk i s ρ)

def chart (D : HalfDisk i s ρ) : Bessel.Chart :=
  ⟨foot i s,CornerRate.normal i+π/2,ρ,1,D.radius,le_rfl,by norm_num⟩

def rayPoint (i : Fin n) (s r θ : ℝ) := foot i s + r • Bessel.ray (CornerRate.normal i+π/2+θ)

lemma ray_dot (hn : 3 ≤ n) (r θ : ℝ) :
    dot (normal n i) (rayPoint i s r θ) = apothem n - r * sin θ := by
  rw [rayPoint,map_add,map_smul,smul_eq_mul,foot_touch hn]
  change _ + r * dot (ray 1 (CornerRate.normal i)) _ = _
  rw [Corner.Model.eval_ray]
  ring

include D in
lemma ray_slack {r : ℝ} (hr : r ∈ Icc 0 ρ) (θ : ℝ) (j : Fin n) (hj : j ≠ i) :
    dot (normal n j) (rayPoint i s r θ) < apothem n := by
  apply D.slack _ _ j hj
  rw [mem_closedBall,rayPoint,dist_eq_norm,add_sub_cancel_left,norm_smul,
    Bessel.ray_unit,mul_one,Real.norm_of_nonneg hr.1]
  exact hr.2

include D in
lemma ray_inside (hn : 3 ≤ n) (hK : Regular n K) {r θ : ℝ}
    (hr : r ∈ Ioc 0 ρ) (ht : θ ∈ Ioo 0 π) : rayPoint i s r θ ∈ _root_.interior K.pts := by
  rw [Chord.inside hn hK]
  intro j
  change dot _ _ < _
  by_cases hj : j = i
  · rw [hj,ray_dot hn]
    exact sub_lt_self _ (mul_pos hr.1 (sin_pos_of_pos_of_lt_pi ht.1 ht.2))
  exact D.ray_slack ⟨hr.1.le,hr.2⟩ _ j hj

include D in
lemma ray_closed (hn : 3 ≤ n) {r θ : ℝ} (hr : r ∈ Icc 0 ρ) (ht : θ ∈ Icc 0 π) :
    rayPoint i s r θ ∈ region (normal n) (fun _ => apothem n) := by
  intro j
  by_cases hj : j = i
  · rw [hj,ray_dot hn]
    exact sub_le_self _ (mul_nonneg hr.1 (sin_nonneg_of_nonneg_of_le_pi ht.1 ht.2))
  exact (D.ray_slack hr _ j hj).le

lemma chart_point (r θ : ℝ) : D.chart.point r θ = rayPoint i s (ρ*r) θ := by
  simp [chart,Bessel.Chart.point,Bessel.Chart.angle,rayPoint]

lemma fits (hn : 3 ≤ n) (hK : Regular n K) : Corner.Fits K D.chart := by
  have hρ (r : ℝ) (hr : r ∈ Icc (0:ℝ) 1) : ρ*r ∈ Icc (0:ℝ) ρ :=
    ⟨mul_nonneg D.radius.le hr.1,mul_le_of_le_one_right D.radius.le hr.2⟩
  constructor
  · rintro _ ⟨_,⟨y,hy,rfl⟩,rfl⟩
    rw [D.chart.polar_point]
    have ht : y.2 ∈ Ioo 0 π := by simpa only [chart,div_one] using hy.2
    exact D.ray_inside hn hK ⟨hy.1.1,hy.1.2.le⟩ ht
  · rintro _ ⟨y,hy,rfl⟩
    change D.chart.point y.1 y.2 ∈ K.pts
    rw [Chord.reg hn hK,chart_point]
    exact D.ray_closed hn (hρ _ hy.1) hy.2
  · intro r hr
    rw [Chord.reg hn hK,chart_point]
    exact Corner.on_boundary (D.ray_closed hn (hρ _ hr) (left_mem_Icc.mpr pi_pos.le))
      (normal_unit i) (by rw [ray_dot hn,sin_zero,mul_zero,sub_zero])
  · intro r hr
    rw [Chord.reg hn hK,chart_point]
    exact Corner.on_boundary (D.ray_closed hn (hρ _ hr) (right_mem_Icc.mpr pi_pos.le))
      (normal_unit i) (by rw [ray_dot hn,sin_pi,mul_zero,sub_zero])
  · intro θ ht
    rw [chart_point,mul_one]
    exact D.ray_inside hn hK ⟨D.radius,le_rfl⟩ ht

lemma polar (hn : 3 ≤ n) (hK : Regular n K) {x : Plane} (hx : x ∈ _root_.interior K.pts) :
    0 < dist x D.chart.vertex ∧ ∃ θ ∈ Ioo 0 (π/D.chart.ν),
      x = D.chart.vertex + dist x D.chart.vertex • Bessel.ray (D.chart.β + θ) := by
  have hp : face (CornerRate.normal i) (x - foot i s) < 0 := by
    rw [← ray_inner,← dot_eval]
    change dot (normal n i) _ < _
    rw [map_sub,foot_touch hn]
    exact sub_neg.mpr ((Chord.inside hn hK x).mp hx i)
  obtain ⟨hd,θ,hθ,he⟩ := Corner.polar_half hp
  rw [dist_eq_norm,show D.chart.ν = 1 from rfl,div_one]
  exact ⟨hd,θ,hθ,sub_eq_iff_eq_add'.mp he⟩

end SideKernel.HalfDisk
end Polygon
