import Polygon.HeatSampleCount
import Polygon.ConvexSpatialStationary

/-! # A common stability bound for heat and ordered spectral data -/
noncomputable section
namespace Polygon
open Set Metric Transfer.Shear.Core
variable {n m : ℕ} {R : Body} {b : ℝ}

/-- The times are independent of the exponent. For each exponent both
measurement procedures share a neighbourhood and the same constants.
The competitor need only be a planar convex body. -/
def JointObservations (n : ℕ) (R : Body) (m : ℕ) (b : ℝ) : Prop :=
  ∃ t : Fin m → ℝ, Function.Injective t ∧ (∀ i, t i ∈ Ioo 0 b) ∧
    ∀ α, Exponent n α → ∃ (r C : ℝ) (J : ℕ), 0 < r ∧ 0 < C ∧ 0 < J ∧
      ∀ P K, NGon n P → gap P R < r → ∀ δ : ℝ, 0 ≤ δ → δ ≤ r →
        ((∀ i, |heat P (t i) - heat K (t i)| ≤ δ) ∨ Matches P K J δ) →
        ∃ e : Plane ≃ᵢ Plane, hausdorffDist (e '' P.pts) K.pts ≤ C * δ^α

theorem HeatExperiment.joint (h : HeatExperiment n R m b)
    (hs : ∀ α, Exponent n α → Stability n R α) : JointObservations n R m b := by
  obtain ⟨t,hi,ht,hg⟩ := h
  refine ⟨t,hi,ht,fun α hα => ?_⟩
  obtain ⟨r,C,hr,hC,hheat⟩ := hg α hα
  obtain ⟨s,D,J,hs',_,hJ,hspec⟩ := hs α hα
  refine ⟨min r s,max C D,J,lt_min hr hs',hC.trans_le (le_max_left _ _),hJ,?_⟩
  intro P K hp hx δ hd hu hdata
  obtain ⟨hr',hs''⟩ := lt_min_iff.mp hx
  obtain ⟨hδ,hδ'⟩ := le_min_iff.mp hu
  rcases hdata with he|he
  · have hnorm : heatError t P K ≤ δ :=
      (pi_norm_le_iff_of_nonneg hd).mpr (fun i => by rw [Real.norm_eq_abs]; exact he i)
    obtain ⟨e,he'⟩ := gap_attained P K
    exact ⟨e,he'.trans_le ((hheat P K hp hr' δ hd hδ hnorm).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hd α)))⟩
  obtain ⟨e,he'⟩ := hspec P K hp hs'' δ hd hδ' he
  exact ⟨e,he'.trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
    (Real.rpow_nonneg hd α))⟩

theorem triangle_observations (hR : Regular 3 R) (hb : 0 < b) :
    JointObservations 3 R 10 b :=
  (triangle_heat_ten hR hb).joint (low_order_inverse (by decide) hR (by decide)).2

theorem square_observations (hR : Regular 4 R) (hb : 0 < b) :
    JointObservations 4 R 14 b :=
  (square_heat_fourteen hR hb).joint (low_order_inverse (by decide) hR (by decide)).2

theorem low_observations (h : n = 3 ∨ n = 4) (hb : 0 < b) :
    ∃ R, Regular n R ∧ JointObservations n R (4*n-2) b := by
  haveI : NeZero n := ⟨by omega⟩
  obtain ⟨R,hR⟩ := exists_regular (show 3 ≤ n by omega)
  refine ⟨R,hR,?_⟩
  rcases h with rfl|rfl
  · exact triangle_observations hR hb
  · exact square_observations hR hb

theorem wave_observations [NeZero n] (hn : 3 ≤ n) (hR : Regular n R) (hb : 0 < b)
    (hw : WaveRemainders hn hR) : JointObservations n R (4*n) b :=
  (rank_heat_convex hn hR hb hw.data.path.physical.rank).joint (wave_inverse hn hR hw).2

theorem stationary_observations [NeZero n] (hn : 3 ≤ n) (hR : Regular n R) (hb : 0 < b)
    (hw : ∀ e : n = 6, Hexagon.Packet.LocalCharts (by decide) (e ▸ hR : Regular 6 R))
    (hg : ∀ (h₅ : 5 ≤ n) (h₆ : n ≠ 6), Arms.StationaryData h₅ h₆ (Arms.physicalWords_spec h₅) hn hR) :
    JointObservations n R (4*n) b :=
  wave_observations hn hR hb ⟨fun e => (hw e).localizations.expansion,
    fun h k => (((hg h k).catalogs).bands k).words⟩

end Polygon
