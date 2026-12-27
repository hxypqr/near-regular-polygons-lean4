import Mathlib

/-! The ambient space, the marked regular polygon and the variational Dirichlet spectrum.
Eigenvalue indices are zero based. No choice of eigenfunctions is used in this definition. -/
noncomputable section
open Metric MeasureTheory Filter Set Topology Real
open scoped ContDiff
namespace Polygon

abbrev Plane := EuclideanSpace ℝ (Fin 2)

structure Body where
  pts : Set Plane
  compact : IsCompact pts
  convex : Convex ℝ pts
  inside : (interior pts).Nonempty

theorem Body.nonempty (P : Body) : P.pts.Nonempty := P.inside.mono interior_subset

def NGon (n : ℕ) (P : Body) : Prop :=
  (P.pts.extremePoints ℝ).Finite ∧ (P.pts.extremePoints ℝ).ncard = n

def vertex (n : ℕ) (j : Fin n) : Plane :=
  let θ := 2 * π * (j.val : ℝ) / n
  let r := (2 * sin (π / n))⁻¹
  !₂[r * cos θ, r * sin θ]

def Regular (n : ℕ) (R : Body) : Prop :=
  NGon n R ∧ R.pts = convexHull ℝ (range (vertex n))

def Congruent (P K : Body) : Prop := ∃ e : Plane ≃ᵢ Plane, e '' P.pts = K.pts

def gap (P K : Body) : ℝ :=
  ⨅ e : Plane ≃ᵢ Plane, hausdorffDist (e '' P.pts) K.pts

theorem gap_nonneg (P K : Body) : 0 ≤ gap P K :=
  le_ciInf fun _ => hausdorffDist_nonneg

theorem gap_le (P K : Body) (e : Plane ≃ᵢ Plane) :
    gap P K ≤ hausdorffDist (e '' P.pts) K.pts :=
  ciInf_le (show BddBelow (range fun f : Plane ≃ᵢ Plane =>
    hausdorffDist (f '' P.pts) K.pts) from
    ⟨0, by rintro _ ⟨_, rfl⟩; exact hausdorffDist_nonneg⟩) e

theorem congruent_of_fit {P K : Body} {e : Plane ≃ᵢ Plane}
    (h : hausdorffDist (e '' P.pts) K.pts ≤ 0) : Congruent P K := by
  have hP := P.compact.image e.continuous
  have fin := hausdorffEDist_ne_top_of_nonempty_of_bounded (P.nonempty.image e)
    K.nonempty hP.isBounded K.compact.isBounded
  exact ⟨e, (hP.isClosed.hausdorffDist_zero_iff_eq K.compact.isClosed fin).mp
    (le_antisymm h hausdorffDist_nonneg)⟩

theorem gap_congr_right (P : Body) {K R : Body} (h : Congruent K R) :
    gap P R ≤ gap P K := by
  obtain ⟨e, he⟩ := h
  refine le_ciInf fun f => ?_
  refine (gap_le P R (f.trans e)).trans ?_
  rw [← he]
  change hausdorffDist ((e ∘ f) '' P.pts) _ ≤ _
  rw [Set.image_comp, hausdorffDist_image e.isometry]

/-- Smooth trials with compact support inside the domain. The infimum over
(j+1)-dimensional trial spaces is the min-max definition of λ_{j+1}. -/
def admissible (K : Body) (j : ℕ) (c : ℝ) : Prop :=
  ∃ V : Submodule ℝ (Plane → ℝ), FiniteDimensional ℝ V ∧ Module.finrank ℝ V = j+1 ∧
    ∀ u ∈ V, ContDiff ℝ ∞ u ∧ HasCompactSupport u ∧ tsupport u ⊆ interior K.pts ∧
      (∫ x : Plane, ‖fderiv ℝ u x‖ ^ 2) ≤ c * ∫ x : Plane, (u x) ^ 2

def eigen (K : Body) (j : ℕ) : ℝ := sInf {c | admissible K j c}

def heat (K : Body) (t : ℝ) : ℝ := ∑' j : ℕ, Real.exp (-t * eigen K j)
def U (K : Body) (t : ℝ) : ℝ := 4 * π * t * heat K t

def firstHeat (K : Body) (t : ℝ) (m : ℕ) : ℝ :=
  4 * π * t * ∑ j ∈ Finset.range m, Real.exp (-t * eigen K j)

def Matches (P K : Body) (J : ℕ) (δ : ℝ) : Prop :=
  ∀ j < J, |eigen P j - eigen K j| ≤ δ

theorem Matches.mono {P K : Body} {J J' : ℕ} {δ : ℝ} (h : Matches P K J δ)
    (hJ : J' ≤ J) : Matches P K J' δ :=
  fun j hj => h j (hj.trans_le hJ)

def Approaches (P : ℕ → Body) (R : Body) : Prop :=
  Tendsto (fun i => gap (P i) R) atTop (𝓝 0)

theorem Approaches.subseq {P : ℕ → Body} {R : Body} (h : Approaches P R)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) : Approaches (P ∘ φ) R :=
  (show Tendsto _ _ _ from h).comp hφ.tendsto_atTop

def step (i : ℕ) : ℝ := 1 / ((i : ℝ) + 1)
theorem step_pos (i : ℕ) : 0 < step i := by unfold step; positivity
theorem step_lim : Tendsto step atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat

theorem approaches_of_lt {P : ℕ → Body} {R : Body}
    (h : ∀ i, gap (P i) R < step i) : Approaches P R :=
  squeeze_zero (fun i => gap_nonneg (P i) R) (fun i => (h i).le) step_lim

end Polygon
