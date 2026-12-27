import Polygon.OrbitHexWaveRegionWall
import Polygon.BridgeGroundMirror

/-! The free-space and reflected Gaussian kernels in physical coordinates. -/
noncomputable section
namespace Polygon.Hexagon.Packet.Spectral.Region
open Real MeasureTheory Set CornerRate CornerRate.Construction Tangential Strict.Helm
open scoped RealInnerProductSpace
attribute [local instance] Construction.realSpace Construction.realBorel pathSpace pathBorel

def free : Region := ⟨univ,isClosed_univ,convex_univ,by simp⟩

lemma free_kernel (a : ℝ) (x y : Plane) : free.kernel a x y = Kernel.gauss a x y := by
  haveI := standard_raw.gaussian.isProbabilityMeasure
  have h : free.bridges a x y = univ := by ext; simp [bridges,free]
  rw [kernel,h,probReal_univ,mul_one]
  rfl

lemma outside_left (S : Region) (a : ℝ) {x : Plane} (hx : x ∉ interior S.pts) (y : Plane) :
    S.kernel a x y = 0 := by
  have h : S.bridges a x y =ᵐ[standard] (∅ : Set Construction.Pair) := by
    filter_upwards [(standardBrownian Kernel.heat_diagonal).wiener.start] with p hp
    change planar p Motion.startTime = 0 at hp
    apply propext
    refine iff_of_false (fun h => hx ?_) (notMem_empty p)
    have h' := h Motion.startTime
    simpa [pin,hp,show Motion.startTime.val = 0 from rfl] using h'
  rw [kernel,measureReal_congr h,measureReal_empty,mul_zero]

lemma outside_right (S : Region) (a : ℝ) (x : Plane) {y : Plane} (hy : y ∉ interior S.pts) :
    S.kernel a x y = 0 := by
  have h : S.bridges a x y = ∅ := by
    ext p
    refine iff_of_false (fun h => hy ?_) (notMem_empty p)
    have h' := h endpoint
    simpa [pin,show endpoint.val = 1 from rfl] using h'
  rw [kernel,h,measureReal_empty,mul_zero]

def reflect (θ b : ℝ) : Plane ≃ᵢ Plane :=
  wallEquiv (b • ray 1 θ) (ray_norm zero_le_one θ)

lemma reflect_sq (θ b : ℝ) (x y : Plane) :
    dist (reflect θ b x) y ^ 2 = dist x y ^ 2 + 4*(b-face θ x)*(b-face θ y) := by
  change dist (mirror (ray 1 θ) (b • ray 1 θ) x) y ^ 2 = _
  rw [mirror,dist_eq_norm,dist_eq_norm,sub_right_comm,norm_sub_sq_real,norm_smul,
    ray_norm zero_le_one,mul_one,Real.norm_eq_abs,sq_abs,real_inner_smul_right,
    real_inner_comm _ (x-y),inner_sub_right,offset,real_inner_smul_right,
    real_inner_self_eq_norm_sq,ray_norm zero_le_one,Contact.ray_inner,Contact.ray_inner]
  ring

theorem reflected_kernel {S : Region} {θ b a : ℝ} {x y : Plane}
    (hs : interior S.pts = {z | face θ z < b}) (ha : 0 < a)
    (hx : face θ x < b) (hy : face θ y < b) :
    S.kernel a x y = free.kernel a x y - free.kernel a (reflect θ b x) y := by
  rw [wall_kernel hs ha hx hy,free_kernel,free_kernel,Kernel.gauss,Kernel.gauss,
    reflect_sq,show -(dist x y ^ 2 + 4*(b-face θ x)*(b-face θ y))/(4*a) =
      -(dist x y)^2/(4*a) + -((b-face θ x)*(b-face θ y))/a by ring, exp_add]
  ring

end Polygon.Hexagon.Packet.Spectral.Region
