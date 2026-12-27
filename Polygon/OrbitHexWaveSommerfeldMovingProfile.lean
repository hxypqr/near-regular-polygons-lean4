import Polygon.OrbitHexWaveSommerfeldMovingSchwartz

/-! The moving envelopes form a bounded subset of Schwartz space. -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Coherent.Moving
open Real Filter Topology Set Metric MeasureTheory FourierTransform
open Transfer.Ray Hexagon.Packet Hexagon.Packet.Spectral
open scoped ContDiff InnerProductSpace ComplexConjugate SchwartzMap
variable {v u ξ η : Plane} {r R s t h : ℝ}


def Frame.envelope (a : Frame r R) (hr : 0 < r) (g : 𝓢(Plane, ℂ)) : 𝓢(Plane, ℂ) :=
  𝓕⁻ (a.cut hr (𝓕 g))

theorem cut_bounded (hr : 0 < r) (R : ℝ) (g : 𝓢(Plane, ℂ)) :
    Bornology.IsVonNBounded ℂ (Set.range (fun a : Frame r R => a.cut hr g)) := by
  apply (schwartz_withSeminorms ℂ Plane ℂ).isVonNBounded_iff_seminorm_bounded.mpr
  rintro ⟨l,k⟩
  obtain ⟨M,hM,h⟩ := cut_bound hr R g l k
  refine ⟨M+1,by positivity,?_⟩
  rintro _ ⟨a,rfl⟩
  exact lt_of_le_of_lt (SchwartzMap.seminorm_le_bound ℂ l k (a.cut hr g) hM (h a))
    (lt_add_one _)

theorem envelope_bounded (hr : 0 < r) (R : ℝ) (g : 𝓢(Plane, ℂ)) :
    Bornology.IsVonNBounded ℂ (Set.range (fun a : Frame r R => a.envelope hr g)) := by
  have hh := (cut_bounded hr R (𝓕 g)).image (fourierInvCLM ℂ 𝓢(Plane, ℂ))
  rw [← Set.range_comp] at hh
  exact hh

theorem envelope_bound (hr : 0 < r) (R : ℝ) (g : 𝓢(Plane, ℂ)) (l k : ℕ) :
    ∃ M : ℝ, 0 < M ∧ ∀ a : Frame r R, ∀ η : Plane,
      ‖η‖^l * ‖iteratedFDeriv ℝ k (a.envelope hr g) η‖ ≤ M := by
  obtain ⟨M,hM,h⟩ := (schwartz_withSeminorms ℂ Plane ℂ).isVonNBounded_iff_seminorm_bounded.mp
    (envelope_bounded hr R g) (l,k)
  exact ⟨M,hM,fun a η => (SchwartzMap.le_seminorm ℂ l k _ η).trans
    (h _ ⟨a,rfl⟩).le⟩

end Polygon.Transfer.NormalForm.Sectors.Coherent.Moving

