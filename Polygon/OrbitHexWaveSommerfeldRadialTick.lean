import Polygon.OrbitHexWaveSommerfeldRadialLocal
import Polygon.OrbitSpatialRadialWindow

/-! The elementary dilation average on [0,1] with its exact Jacobian,
in the same time coordinate as the two-leg radial phase. -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Real MeasureTheory Set Filter Topology Metric OrbitMark OrbitFactor Shear Shear.Billiard Angular
variable {n : ℕ} [NeZero n] {K : Body} {hn : 3 ≤ n} {hK : Regular n K}
    {p : Plane} {i : Fin n} {d r : ℝ}

open scoped ContDiff

namespace Radial

def tickWeight (hr : 0 < r) (t : ℝ) : ℂ :=
  Complex.ofReal (2*r * (weight hr (tick r t) * (exp (tick r t))^2))

lemma tickWeight_smooth (hr : 0 < r) : ContDiff ℝ ∞ (tickWeight hr) := by
  have hc := smooth hr
  exact Complex.ofRealCLM.contDiff.comp
    (show ContDiff ℝ ∞ (fun t => 2*r * (weight hr (tick r t) * (exp (tick r t))^2)) by
      unfold tick
      fun_prop)

lemma tickWeight_flat (hr : 0 < r) (t : ℝ) (ht : t ∈ ({0,1} : Set ℝ)) :
    tickWeight hr =ᶠ[𝓝 t] fun _ => 0 := by
  have hx : tick r t ∉ tsupport (weight hr) := by
    intro h
    obtain ⟨ha,hb⟩ := support_weight hr h
    simp only [mem_insert_iff,mem_singleton_iff] at ht
    unfold tick at ha hb
    rcases ht with rfl|rfl <;> linarith
  have hc : Continuous (tick r) := by unfold tick; fun_prop
  filter_upwards [(hc.tendsto t).eventually ((isClosed_tsupport _).isOpen_compl.mem_nhds hx)]
    with u hu
  have hz : weight hr (tick r u) = 0 := image_eq_zero_of_notMem_tsupport hu
  simp [tickWeight,hz]

lemma tick_integral (hr : 0 < r) (g : ℝ → ℂ) :
    (∫ u in Icc (-r) r, (weight hr u * (exp u)^2) • g u) =
      ∫ t in (0:ℝ)..1, tickWeight hr t * g (tick r t) := by
  let F (u : ℝ) := (weight hr u * (exp u)^2) • g u
  have he := intervalIntegral.smul_integral_comp_mul_sub (a:=0) (b:=1) F (2*r) r
  rw [show 2*r*0-r = -r by ring,show 2*r*1-r = r by ring,
    intervalIntegral.integral_of_le (by linarith : -r ≤ r),
    ← integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_smul] at he
  simpa only [F,tickWeight,tick,Complex.real_smul,Complex.ofReal_mul,mul_assoc] using he.symm

end Radial

theorem RadialPatch.tick_bound {δ : ℝ} (H : RadialPatch hn hK i p d δ)
    {z : space n} (hz : z ∈ closedBall 0 δ) (hr : 0 < r) (hrδ : r ≤ δ)
    {f : Plane → ℂ} (hf : IntegrableOn f (interior (body hn hK z).pts))
    (hs : Function.support f ⊆ closedBall p δ) {B : ℝ} (hB : 0 ≤ B)
    (he : ∀ y ∈ closedBall p d, y ∈ interior (body hn hK z).pts →
      ‖∫ t in (0:ℝ)..1, Radial.tickWeight hr t *
        f (Radial.point (point (i+1) z) y (Radial.tick r t))‖ ≤ B) :
    ‖∫ y in interior (body hn hK z).pts, f y‖ ≤ B * volume.real (closedBall p d) := by
  refine H.bound hz hr hrδ hf hs hB ?_
  intro y hy hy'
  rw [Radial.tick_integral hr (fun u => f (Radial.point (point (i+1) z) y u))]
  exact he y hy hy'

end Polygon.Transfer.NormalForm.Sectors

