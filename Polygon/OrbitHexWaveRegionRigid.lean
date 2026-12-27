import Polygon.OrbitHexWaveRegionPull

/-! Exact equivariance for any congruence of the physical heat kernels.
Both endpoints, the data and the spatial mask are transported. -/
noncomputable section
namespace Polygon.Hexagon.Packet.Spectral.Region
open Real MeasureTheory Filter Set Tail Transfer Weierstrass

variable {S Q : Region} {m : FilterMask} {c : Plane} {r : ℝ}

def push (e : Plane ≃ᵢ Plane) (m : FilterMask) : FilterMask where
  f := m.f ∘ e.symm
  measurable := m.measurable.comp_quasiMeasurePreserving
    (preserving e.symm).quasiMeasurePreserving
  bounded := (preserving e.symm).quasiMeasurePreserving.ae m.bounded

lemma push_in (e : Plane ≃ᵢ Plane) (hm : m.InBall c r) :
    (push e m).InBall (e c) r := by
  filter_upwards [(preserving e.symm).quasiMeasurePreserving.ae hm] with x hx h
  apply hx
  rw [← e.dist_eq,e.apply_symm_apply]
  exact h

lemma push_apply (e : Plane ≃ᵢ Plane) (m : FilterMask) (v : Ambient) :
    ∀ᵐ x ∂volume, (push e m).multiplier (pull e.symm v) (e x) = m.multiplier v x := by
  filter_upwards [(preserving e).quasiMeasurePreserving.ae
    ((push e m).clip_ae (pull e.symm v)),m.clip_ae v,
    (preserving e).quasiMeasurePreserving.ae (pull_ae e.symm v)] with x hx hy hz
  change (push e m).clip (pull e.symm v) (e x) = m.clip v x
  rw [hx,hy,hz]
  simp [push]

theorem wave_rigid (e : Plane ≃ᵢ Plane)
    (he : ∀ a x y, S.kernel a x y = Q.kernel a (e x) (e y))
    (hm : m.InBall c r) (hr : 0 < r) (v : Ambient) (t : ℝ) :
    S.wave m t v = pull e (Q.wave (push e m) t (pull e.symm v)) := by
  let w := pull e.symm v
  let u := fun t => Q.wave (push e m) t w
  have hn := push_in e hm
  have hc : Continuous u := Q.wave_strong hn hr w
  have hb (s : ℝ) : ‖u s‖ ≤ 2*‖w‖ := Q.wave_bound hn hr s w
  suffices H : Response S.kernel m v (fun s => pull e (u s)) from
    congrFun ((S.response hm hr v).unique H) t
  refine ⟨(pull e).continuous.comp hc,fun s => by simp only [u,Q.wave_abs hn hr],
    ⟨2*‖w‖,fun s => (norm_pull e (u s)).trans_le (hb s)⟩,?_⟩
  intro a ha
  have hu : (∫ t, coeff a t • pull e (u t)) = pull e (∫ t, coeff a t • u t) := by
    simpa only [Function.comp_apply,map_smul] using
      (pull e).integral_comp_comm (signal_integrable hc hb ha)
  rw [hu]
  filter_upwards [pull_ae e (∫ t, coeff a t • u t),
    (preserving e).quasiMeasurePreserving.ae (Q.heat_identity hn hr ha w)] with x hx hy
  refine hx.trans (hy.trans ?_)
  rw [← (preserving e).integral_comp e.toHomeomorph.measurableEmbedding
    (fun z => (Q.kernel a (e x) z:ℂ) * (push e m).multiplier w z)]
  apply integral_congr_ae
  filter_upwards [push_apply e m v] with y h
  rw [he a x y]
  exact congrArg ((Q.kernel a (e x) (e y):ℂ) * ·) h

end Polygon.Hexagon.Packet.Spectral.Region
