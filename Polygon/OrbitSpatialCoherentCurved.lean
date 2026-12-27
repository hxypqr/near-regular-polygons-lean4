import Polygon.OrbitSpatialCoherentModulation
import Polygon.OrbitSpatialCoherentLocal

/-! # Absorb the full nonlinear phase into the finite spatial derivative budget -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Coherent
open MeasureTheory Set Filter Topology Real FourierTransform
open Hexagon.Packet Hexagon.Packet.Spectral
open scoped InnerProductSpace ComplexConjugate


open Metric
open scoped ContDiff

lemma modulation_local {r : ℝ} (hr : 0 < r) (R : ℝ) (d : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p ∈ bounded r R, LocalJets (modulation p) d C := by
  choose M _ hM using modulation_jets hr R
  obtain ⟨C,hC⟩ := ((Set.finite_Iic d).image M).bddAbove
  refine ⟨max C 0,le_max_right _ _,fun p hp => ⟨?_,?_⟩⟩
  · intro x hx
    exact (modulation_smooth (regular_of_mem hr hp hx)).comp _
      (contDiffAt_const.prodMk contDiffAt_id)
  intro j hj x hx
  exact (hM j p hp x hx).trans ((hC ⟨j,hj,rfl⟩).trans (le_max_left _ _))

theorem curved_uniform {r : ℝ} (hr : 0 < r) (R : ℝ) (d : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (v : Plane) (t κ : ℝ), (v,t,κ) ∈ bounded r R →
    ∀ (a : Plane → ℂ) (M : ℝ), 0 ≤ M → BallJets a d M →
      Envelope (curved v t κ a) d (C*M) := by
  obtain ⟨L,hl,he⟩ := modulation_local hr R d
  refine ⟨volume.real disk * (2^d * L),mul_nonneg measureReal_nonneg (by positivity),?_⟩
  intro v t κ hv a M hm ha
  rw [mul_assoc (volume.real disk)]
  exact ((he (v,t,κ) hv).mul ha hl hm).envelope

end Polygon.Transfer.NormalForm.Sectors.Coherent
