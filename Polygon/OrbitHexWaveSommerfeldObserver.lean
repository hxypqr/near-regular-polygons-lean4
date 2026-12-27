import Polygon.OrbitHexWaveSommerfeldWave

/-! Every L² test function defines a bilinear spatial observation, with
no conjugation of the test in the resulting integral. The retarded
kernel can therefore be checked against products of two test functions. -/
noncomputable section
namespace Polygon.Hexagon.Packet.Spectral.Region
open Real Filter Topology Set MeasureTheory CornerRate.Angle.Sommerfeld

def observer (g : Ambient) : Ambient →L[ℂ] ℂ := innerSL ℂ (star g)

lemma observer_apply (g v : Ambient) : observer g v = ∫ x, g x * v x := by
  rw [observer,innerSL_apply_apply,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_star g] with x hx
  simp [RCLike.inner_apply,hx,mul_comm]

lemma observer_integrable (g v : Ambient) : Integrable (fun x => g x * v x) :=
  (Lp.memLp g).integrable_mul (Lp.memLp v)

variable (S : Region) {m : FilterMask} {r : ℝ} {c : Plane}

theorem anti_scalar (hm : m.InBall c r) (hr : 0 < r) (v : Ambient)
    (L : Ambient →L[ℂ] ℂ) {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun t => testing a t • L (anti (fun s => S.wave m s v) t)) (Ioi (0:ℝ)) ∧
    (∫ t in Ioi (0:ℝ), testing a t • L (anti (fun s => S.wave m s v) t)) =
      L (∫ t in Ioi (0:ℝ), testing a t • anti (fun s => S.wave m s v) t) := by
  have hi := S.anti_heat_integrable hm hr ha v
  let M := L.restrictScalars ℝ
  constructor
  · simpa only [IntegrableOn,Function.comp_def,map_smul] using! M.integrable_comp hi
  simpa only [Function.comp_def,map_smul] using! M.integral_comp_comm hi

theorem anti_pair (hm : m.InBall c r) (hr : 0 < r) (v g : Ambient)
    {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun t => testing a t •
      (∫ x, g x * anti (fun s => S.wave m s v) t x)) (Ioi (0:ℝ)) ∧
    (∫ t in Ioi (0:ℝ), testing a t • (∫ x, g x * anti (fun s => S.wave m s v) t x)) =
      ∫ x, g x * ∫ y, (S.kernel a x y:ℂ) * (m.multiplier v) y := by
  have h := S.anti_scalar hm hr v (observer g) ha
  simp_rw [observer_apply] at h
  refine ⟨h.1,h.2.trans (integral_congr_ae ?_)⟩
  filter_upwards [S.anti_heat_identity hm hr ha v] with x hx using congrArg (g x * ·) hx

end Polygon.Hexagon.Packet.Spectral.Region
