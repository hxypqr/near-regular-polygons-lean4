import Polygon.CapacityRegularChart
import Polygon.CapacitySectorPatch

/-! The moving eigenbasis is described by scalar representatives,
a nonzero ground state, and a cover by regular and sector patches.
The uniform Lipschitz estimates for quotients follow internally. -/
noncomputable section
namespace Polygon.Capacity.Dirichlet
open Filter Set MeasureTheory Real Expansion
open scoped Topology NNReal

attribute [local instance] separable

variable {A R : Body} {P K : ℕ → Body} {F : Family A R P K}

def patchBound (ρ δ c : ℝ) (L : ℝ≥0) : ℝ≥0 :=
  let C := 3*(L*π)
  let b := firstBound δ L
  max (regularBound c L) (8*(C+b/2)*modulus ρ C/b^2).toNNReal

lemma quotient_patch {u w : Plane → ℝ} {p : Plane} {ρ δ c : ℝ} {L : ℝ≥0}
    (hρ : 0 < ρ) (hδ : 0 < δ) (hc : 0 < c)
    (hp : RegularChart u w p c L ∨ SectorPatch u w p ρ δ L) :
    QuotientPatch u w p (patchBound ρ δ c L) := by
  rcases hp with hr | hs
  · obtain ⟨s,h,hl⟩ := hr.local_bound hc
    exact Or.inl ⟨s,h,hl.weaken (le_max_left ..)⟩
  refine Or.inr ⟨ρ,_,_,hρ,firstBound_pos hδ L,?_,hs.chart hδ⟩
  exact (Real.le_coe_toNNReal _).trans (NNReal.coe_le_coe.mpr (le_max_right ..))

structure SeriesModes (F : Family A R P K) where
  u : ℕ → ℕ → Plane → ℝ
  v : ℕ → Plane → ℝ
  represents : ∀ i j, ∀ᵐ p ∂volume, p ∈ interior (F.outer i).pts →
    inclusion A ((F.spaces.pair i).outerMode j) p = u i j p
  nonzero : ∀ i, ∀ p ∈ interior (F.outer i).pts, u i 0 p ≠ 0
  smooth : ∀ i j, ∀ p ∈ interior (F.outer i).pts, DifferentiableAt ℝ (u i j) p
  patches : ∀ j, ∃ (ρ δ c : ℝ) (L : ℝ≥0), 0 < ρ ∧ 0 < δ ∧ 0 < c ∧
    ∀ i, ∀ p ∈ interior (F.outer i).pts,
      RegularChart (u i j) (u i 0) p c L ∨ SectorPatch (u i j) (u i 0) p ρ δ L
  limit_nonzero : ∀ p ∈ interior R.pts, v 0 p ≠ 0
  converges : ∀ j, ∀ p ∈ interior R.pts, Tendsto (fun i => u i j p) atTop (𝓝 (v j p))

theorem SeriesModes.modes (M : SeriesModes F) :
    ∃ I : InteriorModes F, I.v = M.v ∧ I.u = M.u := by
  choose ρ δ c L hρ hδ hc h using M.patches
  let B := fun j => patchBound (ρ j) (δ j) (c j) (L j)
  exact ⟨InteriorModes.of_patches F M.u M.v (fun _ => B)
    (fun j => ⟨B j,Eventually.of_forall fun _ => le_rfl⟩)
    M.represents M.nonzero M.smooth
    (fun i j p hp => quotient_patch (hρ j) (hδ j) (hc j) (h j i p hp))
    M.limit_nonzero M.converges,rfl,rfl⟩

end Polygon.Capacity.Dirichlet
