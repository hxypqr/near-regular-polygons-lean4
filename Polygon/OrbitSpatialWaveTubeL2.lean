import Polygon.OrbitSpatialWaveTubeRepresentatives
import Polygon.OrbitSpatialWaveTubeCalculus

/-! # From bounded forcing on a small disk to ambient strong jets -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Coherent.Moving
open Tail Real Set MeasureTheory Filter Topology Metric Hexagon.Packet Hexagon.Packet.Spectral
open Hexagon.Packet.Spectral.Evolution Strict Transfer.Ray
open scoped ContDiff SchwartzMap


lemma disk_norm {f : Plane → ℂ} {x : Plane} {B : ℝ} (hB : 0 ≤ B)
    (hf : MemLp f 2 volume) (h : ∀ p, ‖f p‖ ≤ B)
    (hs : ∀ p ∉ closedBall x 1, f p = 0) :
    ‖hf.toLp f‖ ≤ B * √π := by
  let S := closedBall x 1
  have hm : MeasurableSet S := measurableSet_closedBall
  have hi : Integrable (S.indicator (fun _ : Plane => B^2)) volume :=
    (integrable_indicator_iff hm).mpr (integrableOn_const (isCompact_closedBall _ _).measure_ne_top)
  apply le_of_sq_le_sq _ (by positivity)
  rw [←real_inner_self_eq_norm_sq,L2.inner_def]
  refine (integral_mono_ae (L2.integrable_inner (hf.toLp f) (hf.toLp f)) hi ?_).trans_eq ?_
  · filter_upwards [hf.coeFn_toLp] with p hp
    rw [hp,real_inner_self_eq_norm_sq]
    by_cases hp' : p ∈ S
    · rw [indicator_of_mem hp']
      exact pow_le_pow_left₀ (norm_nonneg _) (h p) 2
    rw [indicator_of_notMem hp',hs p hp',norm_zero]
    norm_num
  rw [integral_indicator hm,setIntegral_const,smul_eq_mul,mul_pow,Real.sq_sqrt pi_pos.le]
  unfold S
  rw [Measure.real,EuclideanSpace.volume_closedBall_fin_two]
  simp [Real.pi_pos.le,mul_comm]

namespace Windowed
variable (w : Windowed) (d : Data) {t : ℝ}

lemma source_cont (ha : ContDiff ℝ ∞ (w.a t)) : Continuous (w.source d t) := by
  have hl : Continuous (lapC (w.a t)) :=
    (spatial_smooth (spatial_smooth ha _) _).continuous.add
      (spatial_smooth (spatial_smooth ha _) _).continuous
  have hb : Continuous (w.b t) := w.hb.comp (continuous_const.prodMk continuous_id)
  have hc : Continuous (w.c t) := w.hc.comp (continuous_const.prodMk continuous_id)
  have hu := d.smooth t
  have hx (i : Fin 2) := (spatial_smooth ha (axis i)).continuous.mul
    (spatial_smooth hu (axis i)).continuous
  exact (((hc.sub hl).mul hu.continuous).add
    ((continuous_const.mul hb).mul (d.dt.smooth t).continuous)).sub
    (continuous_const.mul ((hx 0).add (hx 1)))

theorem jet_of_source {x : Plane} {r B : ℝ}
    (ha : ContDiff ℝ ∞ (w.a t)) (hc : HasCompactSupport (w.a t))
    (hz : ∀ p ∉ ball x r, w.a t p = 0 ∧ w.b t p = 0)
    (hB : 0 ≤ B) (h : ∀ p, ‖w.source d t p‖ ≤ B)
    (hs : ∀ p ∉ closedBall x 1, w.source d t p = 0) :
    TubeJet (w.position d) (w.velocity d) t x r (B * √π) := by
  have hm : MemLp (w.source d t) 2 volume := (w.source_cont d ha).memLp_of_hasCompactSupport
    (HasCompactSupport.intro (isCompact_closedBall x 1) hs)
  let g : Ambient := hm.toLp _
  obtain ⟨h₁,h₂⟩ := w.derivatives d (w.position_ae d) (w.velocity_ae d) (w.acceleration_ae d) t
  refine ⟨w.pos d t,w.acceleration d t - g,g,ha.mul (d.smooth _),hc.mul_right,
    ?_,w.position_ae d t,?_,h₁,by rw [add_sub_cancel]; exact h₂,disk_norm hB hm h hs,?_⟩
  · intro p hp
    by_contra hn
    exact hp (show w.pos d t p = 0 by rw [pos,(hz _ hn).1,zero_mul])
  · filter_upwards [Lp.coeFn_sub (w.acceleration d t) g,w.acceleration_ae d t,
      hm.coeFn_toLp] with p hp he hg
    rw [hp,Pi.sub_apply,he,show g p = _ from hg,w.source_eq d ha]
  filter_upwards [w.velocity_ae d t] with p hp hn
  rw [hp,vel,(hz _ hn).1,(hz _ hn).2,zero_mul,zero_mul,add_zero]
end Windowed

end Polygon.Transfer.NormalForm.Sectors.Coherent.Moving

