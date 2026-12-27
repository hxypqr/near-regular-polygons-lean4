import Polygon.OrbitWordParamConeTheorem
import Polygon.OrbitWordParamConeSmooth
import Polygon.OrbitHexWaveRegionCharts

/-! # Arbitrary-order reduction to true cosine waves on unbounded marked sectors -/

noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Real Filter Topology MeasureTheory Metric Set Tail Tail.Fan OrbitMark OrbitFactor
open Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Charts

variable {N k r m : ℕ} [NeZero N] [NeZero r] {R : Body} {C : Cutoff}
    {B : CircuitFamily N r k} {hn : 3 ≤ N} {hR : Regular N R} {hc : Away C}

def sector (v : Fin N → Plane) (i : Fin N) : Region :=
  Region.sides (OrientedHull.line v i) (OrientedHull.line v (i+1))

lemma sector_near {K : Body} {v : Fin N → Plane} {i : Fin N} {c : Plane} {r : ℝ}
    (he : K.pts = corner v i c r) : (sector v i).Near K c r := by
  intro x hx
  rw [he]
  exact ⟨fun h => h.2,fun h => ⟨mem_closedBall.mpr hx.le,h⟩⟩

namespace Setup

variable (S : Setup hn hR hc B)

def wedgeAt (z : space N) (i : Fin S.mesh.count) :=
  sector (displaced z) (S.mesh.edge i)

def piece (z : space N) (h : ℝ) (i : Fin S.mesh.count) :=
  (S.wedgeAt z i).window (S.mesh.m i) S.surrounds.away h S.radius S.time

def sumWaves (z : space N) (h : ℝ) : Operators Ambient := ∑ i, S.piece z h i

lemma maskBall (i : Fin S.mesh.count) : (S.mesh.m i).InBall (S.mesh.c i) S.radius :=
  S.valid.self_of_nhds.1 i

theorem piece_eq (z : space N) (h : ℝ) (i : Fin S.mesh.count) (x : Ambient) :
    S.piece z h i x = ∫ τ in near h S.radius, signal S.surrounds.away τ •
      (S.wedgeAt z i).wave (S.mesh.m i) (S.time + 2*π*h*τ) x :=
  (S.wedgeAt z i).window_formula (S.maskBall i) S.positive S.positive
    S.surrounds.away h S.time x

lemma piece_actual :
    ∀ᶠ z in 𝓝 (0 : space N), ∀ h i,
      S.piece z h i = padded (body hn hR z)
        (travel (body hn hR z) S.surrounds.away h S.radius S.time) * (S.mesh.m i).multiplier := by
  filter_upwards [S.valid] with z hv h i
  obtain ⟨Q,hQ,hg⟩ := hv.2.2 i
  have hu : S.radius + (|S.time|+S.radius) ≤ 3*S.radius := by linarith [S.short]
  rw [piece,wedgeAt,(sector_near hQ).window (S.maskBall i) S.positive S.positive hu
    S.surrounds.away h]
  exact (hg.padded_local (S.maskBall i) S.positive S.positive hu S.surrounds.away h).symm

theorem exact_windows :
    ∀ᶠ z in 𝓝 (0 : space N), ∀ h,
      S.sumWaves z h = padded (body hn hR z)
        (travel (body hn hR z) S.surrounds.away h S.radius S.time) := by
  filter_upwards [S.valid,S.piece_actual] with z hv he h
  rw [padded_resolve S.mesh.m hv.2.1,sumWaves]
  exact Finset.sum_congr rfl fun i _ => he h i

def sectorTrace (x : space N) (h s : ℝ) :=
  bandTrace (domain hn hR x h s) (adjusted B hc) h
    (restrictTo (domain hn hR x h s) (S.sumWaves (h • s • x) h ^ S.steps))

/-- Error after replacing an arbitrary marked trace by a power of actual unbounded
sector waves. Both the number of terms and the masks are independent of frequency. -/
theorem sector_estimate (x : space N) (q : ℝ) :
    OperatorError hn hR (adjusted B hc) x q
      (fun h s => B.unscaled C hn hR h (s • x) - S.sectorTrace x h s) := by
  obtain ⟨p,hp⟩ := exists_nat_gt (max 0 (q+2))
  have h₀ : 0 < (p:ℝ) := (le_max_left _ _).trans_lt hp
  obtain ⟨M,hM,he⟩ := rapid_local S.surrounds.away S.positive p
  have hz : Tendsto (fun h : ℝ => M*h^p) (𝓝[>] 0) (𝓝 0) := by
    have hm : Continuous (fun h : ℝ => M * h ^ p) := by fun_prop
    have hp' : p ≠ 0 := (show 0 < p by exact_mod_cast h₀).ne'
    simpa only [zero_pow hp',mul_zero] using
      (hm.continuousWithinAt (x:=0) (s:=Set.Ioi 0)).tendsto
  refine ⟨M*3^S.steps,?_⟩
  filter_upwards [Cone.along_arc x S.exact_windows,self_mem_nhdsWithin,
      hz.eventually (eventually_lt_nhds zero_lt_one),
      (eventually_lt_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds]
      with h ha hh hu hsmall s hs
  change 0 < h at hh
  let K := domain hn hR x h s
  let F := nested K S.band h S.time
  let G := travel K S.surrounds.away h S.radius S.time
  have hfg : ‖F - G‖ ≤ M * h^p := he K S.time h hh
  refine ⟨F^S.steps-G^S.steps,?_,?_⟩
  · rw [mul_right_comm M]
    refine (power_estimate (by positivity) hu.le (S.surrounds.nested_bound _ _ _) hfg _).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hM) (by positivity))
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge hh hsmall.le ((le_max_right _ _).trans hp.le)
  have h₁ := S.surrounds.resolve K h (List.replicate S.steps (singleStep S.time))
  rw [repeat_roll,repeat_time,S.elapsed] at h₁
  rw [bandTrace_sub K (adjusted B hc) hh,physical hn hR hc B]
  have h₂ : bandTrace K (adjusted B hc) h (F ^ S.steps) =
      bandTrace K (adjusted B hc) h (Hexagon.Packet.Spectral.U K B.L) := by
    unfold F bandTrace
    rw [h₁]
  have he' : S.sumWaves (h • s • x) h = padded K G := ha s hs h
  rw [h₂,sectorTrace,he',restrict_power]

end Setup
end Polygon.Transfer.NormalForm.Sectors
