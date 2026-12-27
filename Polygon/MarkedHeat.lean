import Polygon.Canonical
import Polygon.OrbitMarkAction
import Polygon.ArcJets
import Polygon.CornerRatePolygon
import Polygon.CornerRateGeometry

/-! A heat chart on the explicit centroid and rotation slice. The geometric
map, choice of mark and whole-cluster truncations are fixed throughout. -/
noncomputable section
namespace Polygon
open Filter Topology Real MeasureTheory Set Module OrbitMark
open CornerRate Erosion ShapeRate Wave

variable {n : ℕ} [NeZero n] {R : Body} {ι Ξ : Type} [Fintype ι] [MeasurableSpace Ξ]

/-- One finite set of arcs extracts all components of a heat row. -/
structure HeatArcs (L : Law Ξ) (n : ℕ) (ι : Type) [Fintype ι]
    (a : ℝ → (ι → ℝ) →L[ℝ] ℝ) where
  count : ℕ
  radius : ℝ
  bound : ℝ
  pos : 0 < radius
  threshold : 0.30 < radius^2
  path : Fin count → ℝ → Body
  order : Fin count → ℕ
  weight : Fin count → (ι → ℝ) →L[ℝ] ℝ
  sides : ∀ i, Sides L (path i) n radius bound
  regular : ∀ i, regularCoeff (order i) (area ∘ path i) ∧
    regularCoeff (order i) (perimeter ∘ path i) ∧
    regularCoeff (order i) (sides i).model.constant
  derivatives : ∀ i, ∀ j : ℕ, ∃ (p : ℕ) (B : ℝ), ∀ᶠ t in 𝓝[>] (0:ℝ),
    ContDiffOn ℝ ((j:WithTop ℕ∞)+1) ((sides i).model.residual t) (Icc 0 1) ∧
    ∀ s ∈ Icc (0:ℝ) 1, ‖iteratedDerivWithin (j+1) ((sides i).model.residual t)
      (Icc 0 1) s‖ ≤ B*(t⁻¹)^p
  extract : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ v, a t v =
    ∑ i, weight i v * coeff (fun s => U (path i s) t) (order i)

omit [NeZero n] in
theorem HeatArcs.realization {L : Law Ξ} {a : ℝ → (ι → ℝ) →L[ℝ] ℝ}
    (A : HeatArcs L n ι a) (B : Motion L) (v : ι → ℝ) :
    Realization (fun t => a t v) :=
  from_models A.path A.order (fun i => A.weight i v) _ (fun i => (A.sides i).model)
    A.pos A.threshold (B.upper_bound A.pos) B.bounded A.regular A.derivatives
    (A.extract.mono fun _ h => h v)

def generatedPolynomials (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] :=
  OrbitMetric.polys V

def coord (hn : 3 ≤ n) (R : Body) (p : ι → space n → ℝ) (P : Body) (i : ι) :=
  p i (mark hn R P) - p i 0

/-- Remaining factorization and jet estimates in invariant coordinates. -/
structure MarkedHeat (hn : 3 ≤ n) (R : Body) (ι : Type) [Fintype ι] (L : Law Ξ) where
  p : ι → space n → ℝ
  polynomial : ∀ i, p i ∈ generatedPolynomials ↥(space n)
  F : ℕ → ℝ → (ι → ℝ) → ℝ
  A : ℕ → ℝ → (ι → ℝ) →L[ℝ] ℝ
  a : ℝ → (ι → ℝ) →L[ℝ] ℝ
  factor : ∀ H t, 0 < t → ∃ r > 0, ∀ P, NGon n P → gap P R < r →
    firstHeat P t (gapCutoff R H) = F H t (coord hn R p P)
  smooth : ∀ H t, 0 < t → HasStrictFDerivAt (F H t) (A H t) 0
  limit : ∀ t, 0 < t → ∀ v, Tendsto (fun H => A H t v) atTop (𝓝 (a t v))
  arcs : HeatArcs L n ι a

namespace MarkedHeat
variable {hn : 3 ≤ n} {L : Law Ξ} (D : MarkedHeat hn R ι L)

private theorem polynomial_continuous {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {f : V → ℝ} (h : f ∈ OrbitMetric.polys V) : Continuous f := by
  induction h using Algebra.adjoin_induction with
  | mem _ hx =>
    obtain ⟨f,rfl⟩ := hx
    exact f.continuous_of_finiteDimensional
  | algebraMap _ => exact continuous_const
  | add _ _ _ _ hf hg => exact hf.add hg
  | mul _ _ _ _ hf hg => exact hf.mul hg

omit [Fintype ι] in
private theorem coordinate_limit {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {p : ι → V → ℝ} (hp : ∀ i, p i ∈ generatedPolynomials V)
    {x : ℕ → V} (hx : Tendsto x atTop (𝓝 0)) :
    Tendsto (fun j i => p i (x j) - p i 0) atTop (𝓝 (0 : ι → ℝ)) := by
  apply tendsto_pi_nhds.mpr
  intro i
  have h := ((polynomial_continuous (hp i)).tendsto 0).comp hx
  simpa only [Function.comp_def,Pi.zero_apply,sub_self] using h.sub_const (p i 0)

omit [NeZero n] in
theorem center (hR : Regular n R) {P : ℕ → Body}
    (hP : ∀ i, NGon n (P i)) (ht : Approaches P R) :
    Tendsto (fun i => coord hn R D.p (P i)) atTop (𝓝 0) := by
  exact coordinate_limit (V := ↥(space n)) (p := D.p) D.polynomial
    (x := fun j => mark hn R (P j)) (mark_limit hn hR hP ht)

def chart (hR : Regular n R) (B : Motion L) : HeatChart n R (ι → ℝ) where
  p := coord hn R D.p
  center := D.center hR
  F := D.F
  A := D.A
  a := D.a
  factor := D.factor
  smooth := D.smooth
  jetLimit := D.limit
  arcs := D.arcs.realization B

def coordinates (hR : Regular n R) (B : Motion L) :
    Orbit.Coordinates (V := ↥(space n)) (G := DihedralGroup n) (action n) ((D.chart hR B).atlas hn hR) ι where
  toMarking := marking hn hR
  p := D.p
  read i := ContinuousLinearMap.proj i
  values i P _ _ := by
    change D.p i (mark hn R P) = D.p i 0 + (D.p i (mark hn R P) - D.p i 0)
    ring

end MarkedHeat
end Polygon
