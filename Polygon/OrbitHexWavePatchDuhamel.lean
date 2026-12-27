import Polygon.OrbitHexWavePatchTest
import Polygon.OrbitHexWavePatchGrowth

/-! Scalar comparison with a mode of the second domain. The terminal
test is chosen to eliminate the displacement at the observation time. -/
noncomputable section
namespace Polygon.Hexagon.Packet.Energy.Patch
open Real Filter Topology MeasureTheory Capacity.Dirichlet Tail.Physical Spectral Set
open scoped RealInnerProductSpace

set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 900000

variable {K Q : Body} {χ : Plane → ℝ} (B : Multiplier χ)

def form (z : Sca) (i : ℕ) (Q : Body) :=
  ⟪z,B.scalar (embed Q (b Q i))⟫

lemma form_deriv {u : ℝ → H K} {z : H K} {t : ℝ} (hu : HasDerivAt u z t)
    (Q : Body) (i : ℕ) :
    HasDerivAt (fun x => form B (embed K (u x)) i Q) (form B (embed K z) i Q) t := by
  have hm := (through hu).inner ℝ (hasDerivAt_const t (B.scalar (embed Q (b Q i))))
  simp only [inner_zero_right,zero_add] at hm
  exact hm

def probe (u v : ℝ → H K) (Q : Body) (T : ℝ) (i : ℕ) (s : ℝ) :=
  cos ((T-s)*speed Q i) * form B (embed K (v s)) i Q -
    (sin ((T-s)*speed Q i) * speed Q i) * form B (embed K (u s)) i Q

variable (S : Shared K Q χ) {u v w : ℝ → H K} (W : Solution u v w)

include S W in
theorem probe_deriv (T : ℝ) (i : ℕ) (s : ℝ) :
    HasDerivAt (probe B u v Q T i)
      (cos ((T-s)*speed Q i) * defect B (u s) (b Q i)) s := by
  have he := ((hasDerivAt_id' s).const_sub T).mul_const (speed Q i)
  have hv := form_deriv B (W.acceleration s) Q i
  have hu := form_deriv B (W.velocity s) Q i
  have h := (he.cos.mul hv).sub ((he.sin.mul_const (speed Q i)).mul hu)
  have ha : form B (embed K (w s)) i Q +
      eigen Q i * form B (embed K (u s)) i Q = defect B (u s) (b Q i) :=
    mismatch B S W s i
  rw [← ha,← show speed Q i ^ 2 = eigen Q i from sq_sqrt (eigen_nonneg _ _)]
  convert h using 1 <;> first | rfl | ring

include S W in
theorem duhamel {T D : ℝ} (ht : 0 ≤ T) (hu : u 0 = 0) (i : ℕ)
    (hd : ∀ s ∈ Icc 0 T, |defect B (u s) (b Q i)| ≤ D) :
    |form B (embed K (v T)) i Q - cos (T*speed Q i) * form B (embed K (v 0)) i Q| ≤ D*T := by
  have h1 := probe_deriv B S W T i
  have hb (s : ℝ) (hs : s ∈ Icc 0 T) :
      ‖cos ((T-s)*speed Q i) * defect B (u s) (b Q i)‖ ≤ D := by
    rw [Real.norm_eq_abs,abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (abs_cos_le_one _)).trans (hd s hs)
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s _ => (h1 s).hasDerivWithinAt) hb (convex_Icc (0:ℝ) T)
    (show (0:ℝ) ∈ Icc 0 T from ⟨le_rfl,ht⟩) ⟨ht,le_rfl⟩
  have h₀ : form B (embed K (u 0)) i Q = 0 := by
    rw [hu,map_zero,form,inner_zero_left]
  simpa only [probe,h₀,mul_zero,sub_zero,sub_self,zero_mul,Real.cos_zero,Real.sin_zero,
    one_mul,Real.norm_eq_abs,abs_of_nonneg ht] using h

end Polygon.Hexagon.Packet.Energy.Patch
