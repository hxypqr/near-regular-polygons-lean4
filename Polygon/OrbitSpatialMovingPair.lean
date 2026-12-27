import Polygon.OrbitSpatialWeightedSite
import Polygon.OrbitRouteFoci
import Polygon.OrbitWordParamConeLineTimes

/-! # Uniform decay for independent propagation times and moving unfolded endpoints -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Real Set Filter Topology OrbitMark OrbitFactor Shear Shear.Billiard Angular
open Cone Cone.Slab.Slice
variable {n k : ℕ} [NeZero n] {a b y d : Plane} {p q : ℝ}

open MeasureTheory Metric
open scoped ContDiff

variable {w : Fin (k+1) → List (Fin n)} {X : Fin (k+1) → Plane} {l u : ℝ}


def MovingPair (w : Fin (k+1) → List (Fin n)) (X : Fin (k+1) → Plane)
    (i : Fin (k+1)) (l u d : ℝ) :=
  ∀ W V : Slab, ∀ f : Plane → ℂ, ContDiff ℝ ∞ f →
    Function.support f ⊆ closedBall (X i) d →
    ∀ m : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ h ∈ Ioc (0:ℝ) 1,
      ∀ z ∈ closedBall (0:space n) d, ∀ Y ∈ closedBall X d,
      ∀ p ∈ Icc l u, ∀ q ∈ Icc l u, ∀ T T' : ℝ,
        ‖∫ y, timed W V f T T' h (routeFoci z w Y i p q) y‖ ≤ C*h^m

theorem RapidSite.moving (hn : 3 ≤ n) (h : RapidSite w X l u) :
    ∃ (i : Fin (k+1)) (d : ℝ), 0 < d ∧ MovingPair w X i l u d := by
  obtain ⟨i,r,U,hr,ho,hu,hU⟩ := h
  let K := (Icc l u) ×ˢ (Icc l u)
  have hk : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hh : ∀ᶠ v in 𝓝 ((0:space n),X), ∀ s ∈ K,
      routeFoci v.1 w v.2 i s.1 s.2 ∈ U := by
    apply hk.eventually_forall_of_forall_eventually
    intro s hs
    have hc : ContinuousAt (RouteGradient.focus w i) (0,X,s.1,s.2) :=
      RouteGradient.continuous_focus hn
    have hc' := hc.comp (x:=(((0:space n),X),s))
      (f:=fun t : (space n × (Fin (k+1) → Plane)) × ℝ × ℝ =>
        (t.1.1,t.1.2,t.2)) (by fun_prop)
    exact hc'.eventually (ho.mem_nhds (hu s.1 hs.1 s.2 hs.2))
  obtain ⟨ε,hε,he⟩ := nhds_basis_closedBall.mem_iff.mp hh
  refine ⟨i,min r ε,lt_min hr hε,fun W V f hf hs m => ?_⟩
  obtain ⟨C,hC,hc⟩ := hU W V f hf (hs.trans (closedBall_subset_closedBall (min_le_left _ _))) 0 m
  refine ⟨C,hC,fun t ht z hz Y hy p hp q hq T T' => ?_⟩
  rw [norm_timed W V f 0]
  apply hc t ht
  exact he (a:=(z,Y)) (by
    rw [mem_closedBall, Prod.dist_eq]
    exact max_le ((mem_closedBall.mp hz).trans (min_le_right _ _))
      ((mem_closedBall.mp hy).trans (min_le_right _ _))) (p,q) ⟨hp,hq⟩

end Polygon.Transfer.NormalForm.Sectors

