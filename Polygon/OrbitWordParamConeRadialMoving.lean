import Polygon.OrbitWordParamConeRadialParameters
import Polygon.OrbitSpatialRadialFlat

/-! # Moving reflected focus and moving cone center in one logarithmic integral -/

noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Real Filter Topology MeasureTheory Set Tail Tail.Fan OrbitMark OrbitFactor
open Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window Cone
open Cone.Slab.Slice Metric
open scoped ContDiff

variable {N : ℕ} [NeZero N] {R : Body} {hn : 3 ≤ N} {hR : Regular N R}
    {L r d : ℝ} {P : Subdivision hn hR L}
    {C D : Cutoff} {Y : Mesh P} {S : Window.Schedule (P.n+1)} {w : Y.SlotWord S}
    {i : Fin (S.degree+1)} {Z : Slab}
    {X : Fin (S.degree+1) → Plane} {l : Fin (S.degree+1) → Beam.Image}
    {J : Finset (Fin (S.degree+1))}

variable {j : Fin N} {ε δ : ℝ}

namespace Beam
open Shear Shear.Billiard Angular


theorem moving_flat (h₅ : 5 ≤ N) (j : Fin N) (l : List (Fin N))
    {a y b : Plane} (ha : a ≠ tip (j+1)) (hy : y ≠ tip (j+1))
    (hb : y ≠ Path.iso 0 l b)
    (hv : 0 < deriv (fun u : ℝ => broken (tip (j+1)) (Path.iso 0 l b)
      (y + u • unitDir (y-tip (j+1)))) 0) :
    ∃ e : ℝ, 0 < e ∧ ∀ d ε δ : ℝ, d ≤ e → ε ≤ e → ∀ hδ : 0 < δ, δ ≤ e →
    ∀ W V : Slab, cornerTime 0 j a y - d < W.lo → W.hi < cornerTime 0 j a y + d →
    ∀ f : Plane → ℂ, ContDiff ℝ ∞ f → HasCompactSupport f →
    ∀ k : ℕ, ∃ B : ℝ, 0 ≤ B ∧ ∀ h ∈ Ioc (0:ℝ) 1,
    ∀ z ∈ closedBall (0:space N) d, ∀ x ∈ closedBall a d,
    ∀ v ∈ closedBall y ε, ∀ w ∈ closedBall b d,
    ∀ p ∈ closedBall (1:ℝ) d, ∀ q ∈ closedBall (1:ℝ) d,
      Tail.Fan.delta z j ≤ π/2 ∧
      ∀ ξ ∈ Ioc (0:ℝ) (π/2), ∀ α ∈ Ioo (0:ℝ) (π-ξ), ∀ β ∈ Ioo (0:ℝ) (π-ξ),
      ∀ T T' : ℝ,
      ‖∫ t in (0:ℝ)..1, Radial.along hδ f (point (j+1) z) v t *
        W.radialPair ξ α β (Radial.radius δ (point (j+1) z) v t)
          (dist x (point (j+1) z)) h p T *
        V.planar (dist (Radial.point (point (j+1) z) v (Radial.tick δ t))
          (Path.iso z l w)) h q T'‖ ≤ B*h^k := by
  obtain ⟨η,hη,he⟩ := Radial.flat_response hy (dist_pos.mpr ha) hb hv
  obtain ⟨e,he₀,he₁,hf⟩ := focus_parameters h₅ j l a b hη
  refine ⟨e,he₀,fun d ε δ hd hε hδ hδ' W V hl hu f hs hk k => ?_⟩
  have ht : cornerTime 0 j a y = dist y (tip (j+1)) + dist a (tip (j+1)) := add_comm _ _
  rw [ht] at hl hu
  obtain ⟨B,hB,hk'⟩ := he δ hδ (hδ'.trans he₁) W V (by linarith) (by linarith) f hs hk k
  refine ⟨B,hB,fun h hh z hz x hx v hv w hw p hp q hq => ?_⟩
  obtain ⟨hz',hx',hw',hδ''⟩ := hf z (closedBall_subset_closedBall hd hz)
    x (closedBall_subset_closedBall hd hx) w (closedBall_subset_closedBall hd hw)
  exact ⟨hδ'',hk' h hh _ hz' _ (closedBall_subset_closedBall (hε.trans he₁) hv)
    _ hw' _ hx' _ (closedBall_subset_closedBall (hd.trans he₁) hp)
    _ (closedBall_subset_closedBall (hd.trans he₁) hq)⟩

end Beam
end Polygon.Transfer.NormalForm.Sectors
