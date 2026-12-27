import Polygon.CapacityHelmPatches
import Polygon.CapacityHelmUniform
import Polygon.CapacityHelmFamily

/-! Uniform regular charts for every bounded family of planar convex
Dirichlet eigenmodes away from its extreme points. The limiting ground
state need only be nonzero in the interior. -/

noncomputable section
namespace Polygon.Strict.Helm
open Real MeasureTheory Filter Topology Metric Set Capacity.Dirichlet Capacity.Corner
open scoped NNReal

variable {A R : Body} {Q : ℕ → Body} {u w : ℕ → Plane → ℝ} {L : ℝ≥0} {M : ℝ}

theorem regular (h : Near Q R) (ha : ∀ k, (Q k).pts ⊆ A.pts)
    (hu : ∀ k, Mode (Q k) (u k) L M) (hw : ∀ k, Mode (Q k) (w k) L M)
    (hp : ∀ k p, p ∈ interior (Q k).pts → 0 < w k p)
    {g : Plane → ℝ} (hn : ∀ p ∈ interior R.pts, g p ≠ 0)
    (hc : ∀ p ∈ interior R.pts, Tendsto (fun k => w k p) atTop (𝓝 (g p)))
    (r : ℝ) (hr : 0 < r) :
    ∃ (c : ℝ) (D : ℝ≥0), 0 < c ∧ ∀ k, ∀ p ∈ interior (Q k).pts, Away (Q k) r p →
      RegularChart (u k) (w k) p c D := by
  obtain ⟨B,D,hd,hd',hb⟩ := constants A L
  obtain ⟨a,h₁,h₂⟩ := ball_uniform h
  obtain ⟨s,hs,hs'⟩ := wall_radius (half_pos hr) h₁ B
  let ρ := min s r
  have hρ : 0 < ρ := lt_min hs hr
  have hρ' : ρ ≤ r := min_le_right _ _
  obtain ⟨m,hm,hm'⟩ := core_uniform h ha (fun k => (hw k).lip) hp hn hc
    (show 0 < ρ/16 by positivity)
  refine ⟨min m (baseCost m ρ),max D (fieldCost L M ρ),
    lt_min hm (by unfold baseCost; positivity),?_⟩
  intro k p hi he
  refine patch hρ (hu k) (hw k) (hp k) hm (hm' k) hd (hb (ha k) (hu k)) (hb (ha k) (hw k))
    hi ?_
  intro x hx hx'
  have ha' (y : Plane) (hy : y ∈ (Q k).pts.extremePoints ℝ) : r/2 ≤ dist x y := by
    linarith [he y hy,dist_triangle p x y]
  obtain ⟨z,hz⟩ := h₂ k
  obtain ⟨v,W⟩ := hs' hx ha' hz
    (hd' _ (ha k (hz (mem_closedBall_self h₁.le))) _ (ha k ((Q k).compact.isClosed.frontier_subset hx)))
  exact ⟨v,W.unit,W.supports,fun q hq =>
    W.fills q (ball_subset_ball (show ρ ≤ s from min_le_left _ _) hq)⟩

end Polygon.Strict.Helm

namespace Polygon.Capacity.Dirichlet
open Real MeasureTheory Filter Topology Metric Set Strict.Helm
open scoped NNReal

attribute [local instance] separable

variable {A R : Body} {P K : ℕ → Body}

theorem Family.away (F : Family A R P K) (hP : Approaches P R)
    {u : ℕ → ℕ → Plane → ℝ} {L : ℕ → ℝ≥0}
    (he : ∀ k j, ⇑(F.weakMode k j).1 =ᵐ[volume] u k j)
    (hl : ∀ k j, LipschitzWith (L j) (u k j))
    (hp : ∀ k p, p ∈ interior (F.outer k).pts → 0 < u k 0 p)
    {v : ℕ → Plane → ℝ} (hn : ∀ p ∈ interior R.pts, v 0 p ≠ 0)
    (hc : ∀ j p, p ∈ interior R.pts → Tendsto (fun k => u k j p) atTop (𝓝 (v j p))) :
    ∀ j, ∀ r > 0, ∃ (c : ℝ) (D : ℝ≥0), 0 < c ∧ ∀ k, ∀ p ∈ interior (F.outer k).pts,
      Corner.Away (F.outer k) r p → RegularChart (u k j) (u k 0) p c D := by
  have modes (j : ℕ) : ∃ M : ℝ, ∀ k, Strict.Helm.Mode (F.outer k) (u k j) (L j) M := by
    obtain ⟨M,hM⟩ := (Selection.spectral_continuity scaled_inclusion hP j).bddAbove_range
    exact ⟨M,fun k => ⟨hl k j,F.weakMode k j,eigen (P k) j,F.weakMode_mem k j,F.weakMode_weak k j,
      he k j,eigen_nonneg _ _,hM (mem_range_self k)⟩⟩
  intro j
  obtain ⟨M,hM⟩ := modes j
  obtain ⟨N,hN⟩ := modes 0
  exact Strict.Helm.regular F.near_outer (fun k => (F.q k).inside)
    (fun k => (hM k).weaken (le_max_left (L j) (L 0)) (le_max_left M N))
    (fun k => (hN k).weaken (le_max_right _ _) (le_max_right _ _)) hp hn (hc 0)

end Polygon.Capacity.Dirichlet
