import Polygon.OrbitWordParamFamily
import Polygon.OrbitWordParamInverse

/-! # Parameter-dependent change of variables with a compact support inside the charts -/

noncomputable section
namespace Polygon.Transfer.NormalForm
open Real Filter Topology MeasureTheory Finset Hexagon.Packet OrbitMark

variable {m : ℕ}

open scoped ContDiff SchwartzMap
open Metric

/-- A compact parameter set and a common compact set in the normal variables.
Only the values of the inverse and the original amplitude in the chart matter. -/
structure SmoothCharts (m : ℕ) where
  X : Type
  [group : NormedAddCommGroup X]
  [spaceX : NormedSpace ℝ X]
  P : Set X
  K : Set (V m)
  compact : IsCompact P
  bounded : IsCompact K
  U : X → Set (V m)
  g : X → V m → V m
  a : X → V m → ℂ
  inner : ∀ x ∈ P, ∀ y ∈ K, ∀ᶠ z in 𝓝 (x,y), z.2 ∈ U z.1
  support : ∀ x ∈ P, ∀ᶠ t in 𝓝 x, ∀ y ∈ U t, a t (g t y) ≠ 0 → y ∈ K
  inverse : ∀ x ∈ P, ∀ y ∈ K, ContDiffAt ℝ ∞ (Function.uncurry g) (x,y)
  regular : ∀ x ∈ P, ∀ y ∈ K, (fderiv ℝ (g x) y).det ≠ 0
  amplitude : ∀ x ∈ P, ∀ y ∈ K, ContDiffAt ℝ ∞ (Function.uncurry a) (x,g x y)

attribute [instance] SmoothCharts.group SmoothCharts.spaceX

namespace SmoothCharts
variable (S : SmoothCharts m)

def normal (x : S.X) : V m → ℂ := transport (S.g x) (S.U x) (S.a x)

lemma outside {x : S.X} (hx : x ∈ S.P) {y : V m} (hy : y ∉ S.K) :
    Function.uncurry S.normal =ᶠ[𝓝 (x,y)] 0 := by
  have ht : Tendsto Prod.fst (𝓝 ((x,y) : S.X × V m)) (𝓝 x) := continuous_fst.continuousAt
  have hu : Tendsto Prod.snd (𝓝 ((x,y) : S.X × V m)) (𝓝 y) := continuous_snd.continuousAt
  filter_upwards [ht.eventually (S.support x hx),
    hu.eventually (S.bounded.isClosed.isOpen_compl.mem_nhds hy)] with z hz hz'
  change (S.U z.1).indicator (fun v => |(fderiv ℝ (S.g z.1) v).det| • S.a z.1 (S.g z.1 v))
    z.2 = 0
  by_cases h : z.2 ∈ S.U z.1
  · have he : S.a z.1 (S.g z.1 z.2) = 0 := Classical.byContradiction (fun hn => hz' (hz z.2 h hn))
    rw [Set.indicator_of_mem h,he,smul_zero]
  · exact Set.indicator_of_notMem h _

theorem smooth {x : S.X} (hx : x ∈ S.P) (y : V m) :
    ContDiffAt ℝ ∞ (Function.uncurry S.normal) (x,y) := by
  by_cases hy : y ∈ S.K
  · have hg := S.inverse x hx y hy
    have hd := (smooth_det (smooth_partial hg)).abs (S.regular x hx y hy)
    have ha : ContDiffAt ℝ ∞ (fun z : S.X × V m => S.a z.1 (S.g z.1 z.2)) (x,y) := by
      let q := fun z : S.X × V m => (z.1,S.g z.1 z.2)
      have hs : ContDiffAt ℝ ∞ q (x,y) := contDiffAt_fst.prodMk hg
      have he : ContDiffAt ℝ ∞ (Function.uncurry S.a) (q (x,y)) := S.amplitude x hx y hy
      exact he.comp _ hs
    apply (hd.smul ha).congr_of_eventuallyEq
    filter_upwards [S.inner x hx y hy] with z hz
    exact Set.indicator_of_mem hz (fun v => |(fderiv ℝ (S.g z.1) v).det| • S.a z.1 (S.g z.1 v))
  · exact (contDiffAt_const (c:=(0:ℂ))).congr_of_eventuallyEq (S.outside hx hy)

lemma supported {x : S.X} (hx : x ∈ S.P) : tsupport (S.normal x) ⊆ S.K := by
  refine closure_minimal ?_ S.bounded.isClosed
  intro y hy
  by_contra hn
  exact hy (S.outside hx hn).self_of_nhds

theorem jets : ∃ R M : ℝ, ∀ x ∈ S.P, Jet R M (S.normal x) := by
  obtain ⟨R,hR⟩ := S.bounded.isBounded.subset_closedBall (0:V m)
  exact ⟨R,compact_jets S.compact R S.normal (fun _ hx => S.smooth hx)
    (fun _ hx => (S.supported hx).trans hR)⟩

theorem control : ∃ B : ℝ, 0 ≤ B ∧ ∀ x ∈ S.P,
    ∃ A : 𝓢(E m, ℂ), pull A = S.normal x ∧ major (fourierNormal A) ≤ B := by
  obtain ⟨R,M,hM⟩ := S.jets
  refine ⟨fourierBound m (sobolevBound m R M),fourierBound_nonneg sobolevBound_nonneg,?_⟩
  intro x hx
  exact ⟨(hM x hx).symbol,(hM x hx).pull_symbol,(hM x hx).major_le⟩

end SmoothCharts

end Polygon.Transfer.NormalForm
