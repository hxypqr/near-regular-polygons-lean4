import Polygon.OrbitSpatialForcingView
import Polygon.OrbitSpatialForcingWall

/-! # The two initial errors measured entirely in the free plane -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Coherent.Moving
open Real Set MeasureTheory Filter Topology Hexagon.Packet Hexagon.Packet.Spectral
open Hexagon.Packet.Spectral.Evolution OrbitMark Metric Shear Shear.Billiard Shear.Billiard.Angular
open scoped ContDiff
variable {n : ℕ} [NeZero n] {z : space n} {K : Body} {p v x ξ y q e d : Plane}
    {s t T r R ε : ℝ} {c w l : List (Fin n)} {i j : Option (Fin n)}
    {u a : ℝ → Ambient} {f : Ambient}

open Tail
variable {C : Cutoff} {h : ℝ}

lemma wall_cauchy (H : Arena z K) (J : Lift z K x ξ c p v)
    (hi : diskChart z K p R i) (hc : Away C) (hh : 0 < h)
    (hjet : ∀ s : ℝ, |s| ≤ T → TubeJet u a s (center x ξ s) r ε) (hr : r + T ≤ R)
    (ht : 0 ≤ T) (b d : Ambient) :
    let M := massView K z c i
    let C₁ := planarFilter hc h T u
    let C₂ := (-Complex.I / (h:ℂ)) • planarFilter (momentum_away hc) h T u
    ‖M b - localCos K hc 0 h T (M (u 0))‖ ≤
      2*‖b-C₁‖ + signalMass hc * (4*T^2*ε) ∧
    ‖M d - localVelocity hc h T (M (u 0))‖ ≤
      2*‖d-C₂‖ + (1/h)*(signalMass (momentum_away hc) * (4*T^2*ε)) := by
  intro M C₁ C₂
  constructor
  · exact (norm_sub_le_norm_sub_add_norm_sub _ (M C₁) _).trans
      (add_le_add (massView_gap K z c i b C₁) (wall_filter H J hi hc h hjet hr ht))
  refine (norm_sub_le_norm_sub_add_norm_sub _ (M C₂) _).trans
    (add_le_add (massView_gap K z c i d C₂) ?_)
  unfold C₂
  rw [map_smul,localVelocity,← smul_sub,norm_smul,norm_div,norm_neg,
    Complex.norm_I,Complex.norm_real,Real.norm_of_nonneg hh.le]
  exact mul_le_mul_of_nonneg_left
    (wall_filter H J hi (momentum_away hc) h hjet hr ht) (by positivity)

end Polygon.Transfer.NormalForm.Sectors.Coherent.Moving
