import Polygon.PolygonPhysical
import Polygon.PolygonRegular
import Polygon.PolygonHullLimit

/-! # Finite spectral determination among all quadrilaterals

The second polygon need not lie in a prescribed neighbourhood. The
reference square is the only spectral limit of quadrilaterals with its
spectrum, including sequences with potentially collapsing sides. -/
noncomputable section
namespace Polygon
open Filter Topology Metric

variable {n : ℕ} [NeZero n] {R : Body}

theorem polygon_localize (hn : 3 ≤ n) (hR : Regular n R) {r : ℝ} (hr : 0 < r) :
    ∃ (ε : ℝ) (J : ℕ), 0 < ε ∧ ∀ P K, NGon n K → gap P R < ε →
      Matches P K J ε → gap K R < r := by
  let S := Selection.finite_compactness R
  by_contra h
  push Not at h
  choose P K hK hp hm hk using fun i : ℕ => h (step i) (i+1) (step_pos i)
  have lim := diagonal S (P := P) (K := K) (approaches_of_lt hp) hm
  obtain ⟨W, φ, hφ, hw⟩ := S.selection K lim
  have heq : eigen W = eigen R := funext fun j =>
    tendsto_nhds_unique (S.continuous hw j) ((lim j).comp hφ.tendsto_atTop)
  obtain ⟨V,hV,hull⟩ := hull_limit (K := K ∘ φ) (fun i => hK (φ i)) hw
  have hc := regular_hull_unique hn hR hV hull heq
  unfold Approaches at hw
  obtain ⟨i, hi⟩ := (hw.eventually (gt_mem_nhds hr)).exists
  exact not_lt_of_ge (hk (φ i)) (lt_of_le_of_lt (gap_congr_right _ hc) hi)


theorem LocalPolygonStability.unrestricted (h : LocalPolygonStability n R)
    (hn : 3 ≤ n) (hR : Regular n R) : PolygonStability n R := by
  obtain ⟨r,C,J,hr,hC,hJ,l⟩ := h
  obtain ⟨u,I,hu,hg⟩ := polygon_localize hn hR hr
  refine ⟨min u r,C,max I J,lt_min hu hr,hC,hJ.trans_le (le_max_right _ _),?_⟩
  intro P K hP hK hp δ hδ hd hm
  have hk := hg P K hK (lt_min_iff.mp hp).1 (fun j hj =>
    (hm.mono (le_max_left _ _) j hj).trans (hd.trans (min_le_left _ _)))
  exact l P K hP hK (lt_min_iff.mp hp).2 hk δ hδ (hm.mono (le_max_right _ _))


/-- Endpoint exponent 1/4 with uniform radius and cutoff. -/
theorem square_polygon_stability (hR : Regular 4 R) : PolygonStability 4 R :=
  (square_local_stability hR).unrestricted (by decide) hR

theorem square_finite (hR : Regular 4 R) :
    ∃ (r : ℝ) (J : ℕ), 0 < r ∧ 0 < J ∧
      ∀ P K, NGon 4 P → NGon 4 K → gap P R < r →
      (∀ j < J, eigen P j = eigen K j) → Congruent P K :=
  (square_polygon_stability hR).finite (by decide)

theorem square_inverse (hR : Regular 4 R) :
    ∃ (r C : ℝ) (J : ℕ), 0 < r ∧ 0 < C ∧ 0 < J ∧
      ∀ P K, NGon 4 P → NGon 4 K → gap P R < r →
      ∀ δ : ℝ, 0 ≤ δ → δ ≤ r → Matches P K J δ →
      ∃ e : Plane ≃ᵢ Plane, hausdorffDist (e '' P.pts) K.pts ≤ C * δ ^ ((1:ℝ)/4) := by
  simpa only [PolygonStability,Nat.cast_ofNat] using square_polygon_stability hR

end Polygon
