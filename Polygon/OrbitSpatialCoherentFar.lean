import Polygon.OrbitSpatialCoherentNorm
import Polygon.OrbitSpatialSupportMask
import Polygon.OrbitSpatialFine

/-! # Packets centered outside a fixed ball vanish against every spatial mask -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Coherent
open MeasureTheory Set Filter Topology Real FourierTransform
open Hexagon.Packet Hexagon.Packet.Spectral
open scoped InnerProductSpace ComplexConjugate

open Tail
variable {N : ℕ} {A : Layout N} {R : ℝ}

def Enclosed (A : Layout N) (R : ℝ) := ∀ i, ∀ x ∈ A.supports i, ‖x‖ ≤ R

theorem enclosed (H : A.Smooth) : ∃ R : ℝ, 0 < R ∧ Enclosed A R := by
  have hc : IsCompact (⋃ i, A.supports i) := isCompact_iUnion (fun i => (H.support i).isCompact)
  obtain ⟨r,hr⟩ := hc.isBounded.subset_closedBall (0:Plane)
  refine ⟨max r 1,lt_of_lt_of_le zero_lt_one (le_max_right _ _),?_⟩
  intro i x hx
  have ht := Metric.mem_closedBall.mp (hr (mem_iUnion.mpr ⟨i,hx⟩))
  rw [dist_zero_right] at ht
  exact ht.trans (le_max_left ..)

lemma far_packet (G : Profile) (hg : Function.support G.g ⊆ Metric.ball 0 1)
    {h : ℝ} (hh : 0 < h) (hu : h ≤ 1) (he : Enclosed A R)
    {x : Plane} (hx : R+1 < ‖x‖) (ξ : Plane) (i : Fin A.count) (v : FilterMask) :
    (A.supportMask i).multiplier (v.multiplier ((G.dilate hh).scaled h x ξ)) = 0 := by
  let g := (G.dilate hh).scaled h x ξ
  change (A.supportMask i).clip (v.clip g) = 0
  apply Lp.ext
  filter_upwards [(A.supportMask i).clip_ae (v.clip g),v.clip_ae g,
    ((G.dilate hh).wave_mem x ((2*π*h)⁻¹ • ξ)).coeFn_toLp,Lp.coeFn_zero ℂ 2 (μ:=(volume : Measure Plane))]
    with z hz hv hp h₀
  rw [hz,hv,h₀]
  by_cases hs : z ∈ A.supports i
  · have hn : g z = 0 := by
      by_contra hn
      have ht := G.wave_local x ((2*π*h)⁻¹ • ξ) hh hg (fun h' => hn (hp.trans h'))
      have h₁ := Real.sqrt_le_one.mpr hu
      rw [dist_comm,dist_eq_norm] at ht
      linarith [he i z hs,norm_sub_norm_le x z]
    simp [hn]
  simp [Layout.supportMask,hs]

end Polygon.Transfer.NormalForm.Sectors.Coherent
