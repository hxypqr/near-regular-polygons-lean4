import Polygon.OrbitSpatialWaveTubeFields

/-! # Canonical L² representatives of windowed waves -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Coherent.Moving
open Tail Real Set MeasureTheory Filter Topology Metric Hexagon.Packet Hexagon.Packet.Spectral
open Hexagon.Packet.Spectral.Evolution Strict Transfer.Ray
open scoped ContDiff SchwartzMap


namespace Windowed
variable (w : Windowed) (d : Data)

lemma support_time (s : ℝ) :
    ∃ K : Set Plane, IsCompact K ∧ ∀ x ∉ K, w.a s x = 0 ∧ w.b s x = 0 ∧ w.c s x = 0 := by
  obtain ⟨K,hK,h⟩ := w.local_support s
  exact ⟨K,hK,h s ⟨by linarith,by linarith⟩⟩

lemma pos_mem (s : ℝ) : MemLp (w.pos d s) 2 volume := by
  obtain ⟨K,hK,h⟩ := w.support_time s
  have ha : Continuous (w.a s) := w.ha.comp (continuous_const.prodMk continuous_id)
  have hh : Continuous (w.pos d s) := ha.mul (d.smooth s).continuous
  exact hh.memLp_of_hasCompactSupport
    (HasCompactSupport.intro hK (fun x hx => by simp [pos,(h x hx).1]))

lemma vel_mem (s : ℝ) : MemLp (w.vel d s) 2 volume := by
  obtain ⟨K,hK,h⟩ := w.support_time s
  have ha : Continuous (w.a s) := w.ha.comp (continuous_const.prodMk continuous_id)
  have hb : Continuous (w.b s) := w.hb.comp (continuous_const.prodMk continuous_id)
  have hh : Continuous (w.vel d s) :=
    (hb.mul (d.smooth s).continuous).add (ha.mul (d.dt.smooth s).continuous)
  exact hh.memLp_of_hasCompactSupport
    (HasCompactSupport.intro hK (fun x hx => by simp [vel,(h x hx).1,(h x hx).2.1]))

lemma acc_mem (s : ℝ) : MemLp (w.acc d s) 2 volume := by
  obtain ⟨K,hK,h⟩ := w.support_time s
  have ha : Continuous (w.a s) := w.ha.comp (continuous_const.prodMk continuous_id)
  have hb : Continuous (w.b s) := w.hb.comp (continuous_const.prodMk continuous_id)
  have hc : Continuous (w.c s) := w.hc.comp (continuous_const.prodMk continuous_id)
  have hh : Continuous (w.acc d s) :=
    ((hc.mul (d.smooth s).continuous).add
      ((continuous_const.mul hb).mul (d.dt.smooth s).continuous)).add
      (ha.mul (d.dt.dt.smooth s).continuous)
  exact hh.memLp_of_hasCompactSupport (HasCompactSupport.intro hK (fun x hx => by
    simp [acc,(h x hx).1,(h x hx).2.1,(h x hx).2.2]))

def position (s : ℝ) : Ambient := (w.pos_mem d s).toLp _
def velocity (s : ℝ) : Ambient := (w.vel_mem d s).toLp _
def acceleration (s : ℝ) : Ambient := (w.acc_mem d s).toLp _

lemma position_ae (s : ℝ) : ⇑(w.position d s) =ᵐ[volume] w.pos d s :=
  (w.pos_mem d s).coeFn_toLp
lemma velocity_ae (s : ℝ) : ⇑(w.velocity d s) =ᵐ[volume] w.vel d s :=
  (w.vel_mem d s).coeFn_toLp
lemma acceleration_ae (s : ℝ) : ⇑(w.acceleration d s) =ᵐ[volume] w.acc d s :=
  (w.acc_mem d s).coeFn_toLp

end Windowed

end Polygon.Transfer.NormalForm.Sectors.Coherent.Moving

