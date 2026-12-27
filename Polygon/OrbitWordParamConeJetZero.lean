import Polygon.OrbitWordParamConeJetPath
import Polygon.OrbitRouteIsolation

/-! # The unperturbed reference domain, with no restriction on the time scale -/

noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Mesh
open Real Filter Topology Set Metric OrbitMark OrbitFactor Tail.Fan CornerRate MeasureTheory
open Cone Cone.Slab Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window
open scoped ContDiff
variable {N : ℕ} [NeZero N] {R : Body} {hn : 3 ≤ N} {hR : Regular N R}
    {L : ℝ} {P : Subdivision hn hR L} {Y : Mesh P} {S : Window.Schedule (P.n+1)}
    {w : Y.SlotWord S} {Z : Slab} {i : Fin (S.degree+1)}


variable {J : Finset (Fin (S.degree+1))}

theorem Shielded.leading_zero (H : Y.Shielded Z S w i) (hi : i ∉ J)
    {ε : ℝ} (hε : 0 < ε) (j : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ h : ℝ, 0 < h →
      ∀ (X : Fin (S.degree+1) → Plane) (l : Fin (S.degree+1) → Beam.Image)
        (p : ℝ), ε ≤ |p| →
      let E := Y.pathCorrection Z S w i J X l h p
      (∀ u ∈ interior R.pts, ∀ v ∈ interior R.pts,
        ContDiffAt ℝ ∞ E (0,u,v) ∧ ‖iteratedFDeriv ℝ j E (0,u,v)‖ ≤ M*h) ∧
      IntegrableOn (fun v => ‖iteratedFDeriv ℝ j E (0,v)‖) (Y.pairSamples S w i R) ∧
      (∫ v in Y.pairSamples S w i R, ‖iteratedFDeriv ℝ j E (0,v)‖) ≤ M*h := by
  have G := (Tail.Fan.normal_data hn hR).self_of_nhds
  rw [Shear.regular_zero hn hR] at G
  obtain ⟨A,hA,ha⟩ := H.spatial_tip hε j
  obtain ⟨B,hB,hb⟩ := H.integrated_tip hε j
  refine ⟨A+B,by positivity,fun h hh X l p hp => ?_⟩
  rw [pathCorrection_eq hi]
  obtain ⟨hc,hd⟩ := hb.self_of_nhds G h p (elapsed P S i) hh hp
  refine ⟨fun u hu v hv => ?_,hc,hd.trans
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hA) hh.le)⟩
  obtain ⟨he,hf⟩ := ha.self_of_nhds G u hu v hv h p (elapsed P S i) hh hp
  exact ⟨he,hf.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hB) hh.le)⟩

end Polygon.Transfer.NormalForm.Sectors.Mesh
