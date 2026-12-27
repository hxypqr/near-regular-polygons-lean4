import Polygon.HeatSpectrumRank

/-! # Simultaneous selection of heat times and the eigenvalue cutoff -/
noncomputable section
namespace Polygon
open Set Metric
variable {n m : ℕ} {R : Body} {b : ℝ}

def FixedObservations (n : ℕ) (R : Body) (m : ℕ) (b : ℝ) : Prop :=
  ∃ t : Fin m → ℝ, Function.Injective t ∧ (∀ i, t i ∈ Ioo 0 b) ∧
    ∃ J : ℕ, 0 < J ∧ ∀ α, Exponent n α → ∃ r C : ℝ, 0 < r ∧ 0 < C ∧
      ∀ P K, NGon n P → gap P R < r → ∀ δ : ℝ, 0 ≤ δ → δ ≤ r →
        ((∀ i, |heat P (t i) - heat K (t i)| ≤ δ) ∨ Matches P K J δ) →
        ∃ e : Plane ≃ᵢ Plane, hausdorffDist (e '' P.pts) K.pts ≤ C * δ^α

theorem HeatExperiment.fixed (h : HeatExperiment n R m b)
    (hs : FixedSpectrum n R) : FixedObservations n R m b := by
  obtain ⟨t,hi,ht,hg⟩ := h
  obtain ⟨J,hJ,hs⟩ := hs
  refine ⟨t,hi,ht,J,hJ,fun α hα => ?_⟩
  obtain ⟨r,C,hr,hC,hheat⟩ := hg α hα
  obtain ⟨s,D,hs',_,hspec⟩ := hs α hα
  refine ⟨min r s,max C D,lt_min hr hs',hC.trans_le (le_max_left _ _),?_⟩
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


theorem rank_observations [NeZero n] (hn : 3 ≤ n) (hR : Regular n R) (hb : 0 < b)
    (H : RankInput hn hR) : FixedObservations n R (4*n) b :=
  (rank_heat_convex hn hR hb H).fixed (rank_fixed_spectrum hn hR H)

theorem triangle_fixed (hR : Regular 3 R) (hb : 0 < b) : FixedObservations 3 R 10 b :=
  (triangle_heat_ten hR hb).fixed (rank_fixed_spectrum (by decide) hR (RankInput.triangle hR))

theorem square_fixed (hR : Regular 4 R) (hb : 0 < b) : FixedObservations 4 R 14 b :=
  (square_heat_fourteen hR hb).fixed (rank_fixed_spectrum (by decide) hR (RankInput.square hR))

theorem low_fixed [NeZero n] (hn : 3 ≤ n) (hl : n ≤ 4) (hR : Regular n R) (hb : 0 < b) :
    FixedObservations n R (4*n) b :=
  rank_observations hn hR hb ⟨by omega,by omega⟩

end Polygon

