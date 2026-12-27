import Polygon.OrbitSpatialRadialTests

/-! # A mixed radial and ordinary pair with a flat focus allowed to move -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Radial
open Real Set Filter Topology MeasureTheory Metric
open Cone Cone.Slab.Slice
open scoped ContDiff


open Shear.Billiard Angular CornerRate.Sector.Radial
variable {d : ℝ}



theorem flat_test {c y b : Plane} {s : ℝ} (hr : y ≠ c) (hs : 0 < s) (hb : y ≠ b)
    (hv : 0 < deriv (fun u : ℝ => broken c b (y + u • unitDir (y-c))) 0) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ d : ℝ, ∀ hd : 0 < d, d ≤ ε →
      ∀ W V : Slab, ∀ f : Plane → ℂ, ContDiff ℝ ∞ f →
      ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ h ∈ Ioc (0:ℝ) 1, ∀ c' ∈ closedBall c ε,
        ∀ y' ∈ closedBall y ε, ∀ b' ∈ closedBall b ε, ∀ s' ∈ closedBall s ε,
        ∀ p ∈ closedBall (1:ℝ) ε, ∀ q ∈ closedBall (1:ℝ) ε,
        ∀ T T' a : ℝ, |a-1| < ε →
          ‖∫ t in (0:ℝ)..1, along hd f c' y' t *
            W.planar (chord (radius d c' y' t) s' a) h p T *
            V.planar (dist (point c' y' (tick d t)) b') h q T'‖ ≤ C*h^k := by
  obtain ⟨ε,hε,he⟩ := mixed_bounds hr hs hb hv
  refine ⟨ε,hε,fun d hd hl W V f hf k => ?_⟩
  obtain ⟨C,hC,hc⟩ := he d hd hl W V f hf k
  refine ⟨C,hC,fun h hh u hu v hv' w hw z hz p hp q hq T T' a ha => ?_⟩
  rw [← unfold_mixed]
  have h₀ : a ∈ closedBall (1:ℝ) ε := mem_closedBall.mpr (by rw [Real.dist_eq]; exact ha.le)
  exact hc h hh (u,v,w,z,a,p,q) (by
    simp only [mem_closedBall,Prod.dist_eq,max_le_iff]
    exact ⟨hu,hv',hw,hz,h₀,hp,hq⟩) T T'

theorem double_test {c y : Plane} {s b : ℝ} (hr : y ≠ c) (hs : 0 < s) (hb : 0 < b) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ d : ℝ, ∀ hd : 0 < d, d ≤ ε →
      ∀ W V : Slab, ∀ f : Plane → ℂ, ContDiff ℝ ∞ f →
      ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ h ∈ Ioc (0:ℝ) 1, ∀ c' ∈ closedBall c ε,
        ∀ y' ∈ closedBall y ε, ∀ b' ∈ closedBall b ε, ∀ s' ∈ closedBall s ε,
        ∀ p ∈ closedBall (1:ℝ) ε, ∀ q ∈ closedBall (1:ℝ) ε,
        ∀ T T' a a' : ℝ, |a-1| < ε → |a'-1| < ε →
          ‖∫ t in (0:ℝ)..1, along hd f c' y' t *
            W.planar (chord (radius d c' y' t) s' a) h p T *
            V.planar (chord (radius d c' y' t) b' a') h q T'‖ ≤ C*h^k := by
  obtain ⟨ε,hε,he⟩ := twin_bounds hr hs hb
  refine ⟨ε,hε,fun d hd hl W V f hf k => ?_⟩
  obtain ⟨C,hC,hc⟩ := he d hd hl W V f hf k
  refine ⟨C,hC,fun h hh u hu v hv' w hw z hz p hp q hq T T' a a' ha ha' => ?_⟩
  rw [← unfold_twin]
  have h₀ : a ∈ closedBall (1:ℝ) ε := mem_closedBall.mpr (by rw [Real.dist_eq]; exact ha.le)
  have h₁ : a' ∈ closedBall (1:ℝ) ε := mem_closedBall.mpr (by rw [Real.dist_eq]; exact ha'.le)
  exact hc h hh (u,v,z,a,w,a',p,q) (by
    simp only [mem_closedBall,Prod.dist_eq,max_le_iff]
    exact ⟨hu,hv',hz,h₀,hw,h₁,hp,hq⟩) T T'

end Polygon.Transfer.NormalForm.Sectors.Radial

