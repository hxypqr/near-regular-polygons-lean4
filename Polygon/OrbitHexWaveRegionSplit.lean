import Polygon.OrbitHexWaveRegionLocal
import Polygon.OrbitHexWaveRegionCone

/-! A fixed choice of free, single-wall and vertex propagators on each
patch remains valid under all sufficiently small marked perturbations. -/
noncomputable section
namespace Polygon.Hexagon.Packet.Spectral.Region
open Real Filter Topology MeasureTheory Set Tail Transfer Tangential
open Tail.Fan OrbitMark OrbitFactor

def level (p : space 6) (i : Fin 6) := face (theta p i) (displaced p i)

def clearance (i : Fin 6) (c : Plane) (p : space 6) :=
  level p i - face (theta p i) c

lemma clearance_continuous (i : Fin 6) (c : Plane) : ContinuousAt (clearance i c) 0 := by
  have ht := theta_continuous (by decide : 3 ≤ 6) i
  unfold clearance
  simp only [level,face,LinearMap.coe_mk,AddHom.coe_mk,displaced]
  fun_prop

def splitWindow (p : space 6) (i : Fin 6) (c : Plane) (m : FilterMask)
    {D : Cutoff} (hD : Away D) (h ρ t : ℝ) : Operators Ambient :=
  if 3*ρ < clearance i c 0 then
    if 3*ρ < clearance (i+1) c 0 then free.window m hD h ρ t
    else imageWindow (theta p (i+1)) (level p (i+1)) m hD h ρ t
  else
    if 3*ρ < clearance (i+1) c 0 then imageWindow (theta p i) (level p i) m hD h ρ t
    else coneWindow p i m hD h ρ t

theorem split_eventually {m : FilterMask} {c : Plane} {ρ : ℝ} (i : Fin 6)
    (hm : m.InBall c ρ) (hρ : 0 < ρ) :
    ∀ᶠ p in 𝓝 (0 : space 6), ∀ {K : Body}, Tail.Fan.NormalData K p →
      ∀ {D : Cutoff} (hD : Away D) (h t : ℝ), |t| < ρ →
        splitWindow p i c m hD h ρ t = coneWindow p i m hD h ρ t := by
  have H (j : Fin 6) : ∀ᶠ p in 𝓝 (0 : space 6),
      3*ρ < clearance j c 0 → 3*ρ < clearance j c p := by
    by_cases hj : 3*ρ < clearance j c 0
    · filter_upwards [(clearance_continuous j c).eventually (lt_mem_nhds hj)] with p hp _
      exact hp
    exact Eventually.of_forall fun _ h => (hj h).elim
  filter_upwards [H i,H (i+1)] with p hi hj K N D hD h t ht
  have he (j : Fin 6) : level p j = CornerRate.support K.pts (theta p j) := (N.ends j).1
  have low (j : Fin 6) (hu : 3*ρ < clearance j c p) : ρ+(|t|+ρ) ≤ height K p j c := by
    rw [clearance,he] at hu
    unfold height
    linarith
  unfold splitWindow
  split_ifs with h₁ h₂ h₃
  · rw [← window_cone N i hm hρ hρ,sector_free N i hm hρ hρ (low i (hi h₁))
      (low (i+1) (hj h₂))]
  · rw [he,← window_cone N i hm hρ hρ,sector_right N i hm hρ hρ (low i (hi h₁))]
  · rw [he,← window_cone N i hm hρ hρ,sector_left N i hm hρ hρ (low (i+1) (hj h₃))]
  · rfl

end Polygon.Hexagon.Packet.Spectral.Region
