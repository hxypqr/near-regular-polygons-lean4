import Polygon.CapacityCornerChart
import Polygon.CapacityArcMidpoint

/-! Local Fourier hypotheses quantified on the reference arc.
A lower bound on the leading coefficient and all upper bounds
follow from the same arc traces. -/
noncomputable section
namespace Polygon.Capacity.Dirichlet
open Set Filter Real Expansion Arc
open scoped NNReal Topology

def firstBound (δ : ℝ) (L : ℝ≥0) : ℝ :=
  (δ/2 * (∫ t in (π/2 - width δ L)..(π/2 + width δ L), sin t))/π

lemma firstBound_pos {δ : ℝ} (hδ : 0 < δ) (L : ℝ≥0) : 0 < firstBound δ L := by
  obtain ⟨ha,hab,hb⟩ := width_pos hδ L
  exact div_pos (moment_pos ha hab hb (half_pos hδ)) pi_pos

def BoundedSeries (S : Expansion) (L : ℝ≥0) : Prop :=
  S.coeff 0 = 0 ∧ ∃ f, Arc.Matches S.arcCoeff f ∧ ∀ t ∈ Icc 0 π, |f t| ≤ L*π

def GroundSeries (T : Expansion) (δ : ℝ) (L : ℝ≥0) : Prop :=
  T.coeff 0 = 0 ∧ ∃ f, Arc.Matches T.arcCoeff f ∧ PositiveArc f δ L

variable {S T : Expansion} {δ ρ : ℝ} {L : ℝ≥0}

lemma BoundedSeries.bound (h : BoundedSeries S L) : ∀ j, |S.coeff j| ≤ 3*(L*π) := by
  obtain ⟨h₀,f,hm,hf⟩ := h
  rintro (_ | j)
  · rw [h₀,abs_zero]
    positivity
  exact S.coefficients hm hf j

lemma GroundSeries.bounds (h : GroundSeries T δ L) (hδ : 0 < δ) :
    (∀ j, |T.coeff j| ≤ 3*(L*π)) ∧ firstBound δ L ≤ T.coeff 1 := by
  obtain ⟨h₀,f,hm,hf⟩ := h
  obtain ⟨ha,hab,hb⟩ := width_pos hδ L
  refine ⟨BoundedSeries.bound ⟨h₀,f,hm,?_⟩,
    T.first_coefficient hm hf.nonneg ha hab hb (half_pos hδ) (hf.lower hδ)⟩
  intro t ht
  rw [abs_of_nonneg (hf.nonneg t ht)]
  exact hf.upper _ ht

variable {p : Plane} {u w : Plane → ℝ}

def SectorPatch (u w : Plane → ℝ) (p : Plane) (ρ δ : ℝ) (L : ℝ≥0) : Prop :=
  ∃ (S T : Expansion) (r θ : ℝ) (v : Plane) (x y : ℝ → Plane),
    BoundedSeries S L ∧ GroundSeries T δ L ∧ 0 < r ∧ r < ρ/2 ∧
    modulus ρ (3*(L*π)) * r ≤ firstBound δ L / 2 ∧ S.ν = T.ν ∧
    0 < θ ∧ θ < π/T.ν ∧ x r = p ∧ y θ = p ∧ ‖v‖ = 1 ∧
    HasDerivAt x v r ∧ HasDerivAt y (r • Side.turn v) θ ∧
    (∀ᶠ t in 𝓝 r, u (x t) = S.wave ρ t θ ∧ w (x t) = T.wave ρ t θ) ∧
    (∀ᶠ t in 𝓝 θ, u (y t) = S.wave ρ r t ∧ w (y t) = T.wave ρ r t)

theorem SectorPatch.chart (h : SectorPatch u w p ρ δ L) (hδ : 0 < δ) :
    CornerChart u w p ρ (3*(L*π)) (firstBound δ L) := by
  obtain ⟨S,T,r,θ,v,x,y,hS,hT,hh⟩ := h
  obtain ⟨ht,hc⟩ := hT.bounds hδ
  exact ⟨S,T,r,θ,v,x,y,hS.bound,ht,hc,hh⟩

end Polygon.Capacity.Dirichlet
