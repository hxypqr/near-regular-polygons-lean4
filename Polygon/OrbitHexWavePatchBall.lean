import Polygon.OrbitHexWavePatchGeometry
import Polygon.OrbitHexWaveCosineTail

/-! Exact domain-independence in a common ball. Time truncation commutes
with the inclusions into the common ambient space of zero extensions. -/
noncomputable section
namespace Polygon.Hexagon.Packet.Spectral
open Real Filter Topology MeasureTheory Metric Set Tail Transfer

variable {K Q : Body} {c : Plane} {R r t δ : ℝ} {v : Mass K} {y : Mass Q}

def Agreement (K Q : Body) (c : Plane) (R : ℝ) : Prop :=
  ∀ x, dist x c < R → (x ∈ interior K.pts ↔ x ∈ interior Q.pts)

theorem Agreement.of_points
    (g : ∀ x, dist x c < R → (x ∈ K.pts ↔ x ∈ Q.pts)) :
    Agreement K Q c R := by
  intro x hx
  have he : K.pts =ᶠ[𝓝 x] Q.pts := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball.mpr hx)] with p hp using
      propext (g p (mem_ball.mp hp))
  rw [mem_interior_iff_mem_nhds,mem_interior_iff_mem_nhds]
  constructor
  · intro h
    filter_upwards [he.mem_iff,h] with p hp hp' using hp.mp hp'
  · intro h
    filter_upwards [he.mem_iff,h] with p hp hp' using hp.mpr hp'

def LocalData (v : Mass K) (c : Plane) (r : ℝ) : Prop :=
  ∀ᵐ x ∂volume, r < dist x c → v.val x = 0

theorem Agreement.cosine (g : Agreement K Q c R) (hr : 0 < r) (ht : r+|t| < R)
    (hv : LocalData v c r) (hy : y.val = v.val) :
    (doubleCos K t v).val = (doubleCos Q t y).val := by
  obtain ⟨d,hd,hd'⟩ := exists_between (show |t| < R-r by linarith)
  obtain ⟨χ,φ,S,P,hχ,hφ⟩ := Energy.Patch.geometry g hr ((abs_nonneg t).trans_lt hd)
    (show r+d < R by linarith)
  have hx : ∀ᵐ x ∂volume, 0 < φ x → v.val x = 0 := by
    filter_upwards [hv] with x hx hp
    exact hx (lt_of_not_ge fun hn => hp.not_ge (hφ x hn))
  have he := Energy.Patch.compare S P hχ hx hy hd
  change (1/2:ℂ) • (doubleCos K t v).val = (1/2:ℂ) • (doubleCos Q t y).val at he
  exact (smul_right_injective Ambient (by norm_num : (1/2:ℂ) ≠ 0)) he

theorem Agreement.localCos_eq (g : Agreement K Q c R) (hr : 0 < r)
    (ht : r + (|t|+δ) ≤ R) (hv : LocalData v c r) (hy : y.val = v.val)
    {C : Cutoff} (hc : Away C) (h : ℝ) :
    (localCos K hc t h δ v).val = (localCos Q hc t h δ y).val := by
  change (closed K).subtypeL (localCos K hc t h δ v) =
    (closed Q).subtypeL (localCos Q hc t h δ y)
  rw [localCos,localCos,superposition_apply,superposition_apply,
    ← (closed K).subtypeL.integral_comp_comm (density_integrable K hc t h v).integrableOn,
    ← (closed Q).subtypeL.integral_comp_comm (density_integrable Q hc t h y).integrableOn]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (near_measurable h δ)] with τ hτ
  have hu : r + |t + 2*π*h*τ| < R := by
    change |2*π*h*τ| < δ at hτ
    linarith [abs_add_le t (2*π*h*τ)]
  simp only [density,map_smul]
  exact congrArg (fun z : Ambient => signal hc τ • z) (g.cosine hr hu hv hy)

end Polygon.Hexagon.Packet.Spectral
