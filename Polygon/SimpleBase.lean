import Polygon.StrictAverage
import Polygon.Index

/-! Components of the first spectral gap argument. -/
noncomputable section
namespace Polygon.Strict
open MeasureTheory Set Filter Topology
open scoped ContDiff

def LocalLogBound (K : Body) : Prop :=
  ∀ S : Set Plane, IsCompact S → S ⊆ interior K.pts →
    ∃ C : ℝ, ∀ (u : Plane → ℝ) (a : ℝ), Trials.Smooth u →
      tsupport u ⊆ interior K.pts → Trials.mass u = 1 → 0 < a → a ≤ 1 →
      Trials.energy u ≤ eigen K 0 + a^2 →
      (∫ x in S, ‖fderiv ℝ u x‖^2 / ((u x)^2 + a^2)) ≤ C

def crossing (K : Body) (z : Scalar) (h : Plane) : Set Plane :=
  {x | x ∈ interior K.pts ∧ x+h ∈ interior K.pts ∧ 0 < z x ∧ z (x+h) < 0}

def ChangingSequence (K : Body) : Prop :=
  ∃ (u : ℕ → Plane → ℝ) (a : ℕ → ℝ) (z : Scalar) (h : Plane),
    (∀ i, Trials.Smooth (u i)) ∧ (∀ i, tsupport (u i) ⊆ interior K.pts) ∧
    (∀ i, Trials.mass (u i) = 1) ∧ (∀ i, 0 < a i) ∧ (∀ i, a i ≤ 1) ∧
    Tendsto a atTop (𝓝 0) ∧ (∀ i, Trials.energy (u i) ≤ eigen K 0 + (a i)^2) ∧
    (∀ᵐ x ∂volume, Tendsto (fun i => u i x) atTop (𝓝 (z x))) ∧
    0 < volume (crossing K z h)

def CrossingEstimate (K : Body) : Prop :=
  ∀ (z : Scalar) (h : Plane), 0 < volume (crossing K z h) →
    ∃ A S : Set Plane, IsCompact A ∧ 0 < volume A ∧ A ⊆ crossing K z h ∧
      IsCompact S ∧ S ⊆ interior K.pts ∧
      ∀ g : Plane → ℝ, Trials.Smooth g →
        (∫ x in A, |g (x+h) - g x|) ≤
          ‖h‖ * (volume.real S + ∫ x in S, ‖fderiv ℝ g x‖^2)

end Polygon.Strict
