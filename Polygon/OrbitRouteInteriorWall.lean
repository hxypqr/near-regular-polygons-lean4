import Polygon.OrbitRouteMovingWall

/-! # Uniform two-time decay on the interior integration domain -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Real Set Filter Topology OrbitMark OrbitFactor Shear Shear.Billiard
open Cone Cone.Slab.Slice MeasureTheory Metric
open scoped ContDiff
variable {n k : ℕ} [NeZero n] {K : Body} {hn : 3 ≤ n} {hK : Regular n K}
    {X : Fin (k+1) → Plane} {w : Fin (k+1) → List (Fin n)} {i : Fin (k+1)}

def InteriorWall (hn : 3 ≤ n) (hK : Regular n K) (w : Fin (k+1) → List (Fin n))
    (X : Fin (k+1) → Plane) (i : Fin (k+1)) (d : ℝ) :=
  ∀ W V : Slab, ∀ f : Plane → ℂ, ContDiff ℝ ∞ f →
    Function.support f ⊆ closedBall (X i) d →
    ∀ m : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ h ∈ Ioc (0:ℝ) 1,
      ∀ z ∈ closedBall (0:space n) d, ∀ Y ∈ closedBall X d,
      ∀ p ∈ closedBall (1:ℝ) d, ∀ q ∈ closedBall (1:ℝ) d, ∀ T T' : ℝ,
        ‖∫ y in interior (body hn hK z).pts, timed W V f T T' h (routeFoci z w Y i p q) y‖ ≤ C*h^m

lemma RouteWall.interior_eq (B : Body) (f : Plane → ℂ) :
    (∫ y in interior B.pts, f y) = ∫ y in B.pts, f y := by
  have hf : ∀ᵐ y ∂volume, y ∉ frontier B.pts := by
    simpa only [ae_iff,not_not,setOf_mem_eq] using B.convex.addHaar_frontier volume
  apply setIntegral_congr_set
  filter_upwards [hf] with y hy
  exact propext ⟨fun h => interior_subset h,fun h => by_contra fun hh => hy ⟨subset_closure h,hh⟩⟩

theorem Sliding.interior (hs : Sliding hn hK X w i 1 1) :
    ∃ d : ℝ, 0 < d ∧ InteriorWall hn hK w X i d := by
  obtain ⟨r,hr,hu⟩ := hs.wall_decay
  obtain ⟨d,hd,hd',hw⟩ := focus_window hn w X i 1 hr
  refine ⟨d,hd,fun W V f hf hsf m => ?_⟩
  obtain ⟨C,hC,hc⟩ := hu W V f hf (hsf.trans (closedBall_subset_closedBall hd')) m
  refine ⟨C,hC,fun h hh z hz Y hY p hp q hq T T' => ?_⟩
  rw [RouteWall.interior_eq]
  exact hc h hh z (closedBall_subset_closedBall hd' hz) _ (hw z hz Y hY p hp q hq) T T'

end Polygon.Transfer.NormalForm.Sectors
