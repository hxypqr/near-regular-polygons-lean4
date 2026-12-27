import Polygon.OrbitHexWaveRegionSplit
import Polygon.OrbitHexWaveRegionStandard

/-! A physical wave trace reduced to time slices with a fixed smooth
partition of unity and a fixed model type at every input patch. -/
noncomputable section
namespace Polygon.Hexagon.Packet.Spectral.Charts
open Real Filter Topology MeasureTheory Set Tail Tail.Fan Transfer OrbitMark OrbitFactor
open scoped ContDiff

def Layout.hybrid (A : Layout) (p : space 6) {D : Cutoff}
    (hd : Away D) (h ρ t : ℝ) : Operators Ambient :=
  ∑ i, Region.splitWindow p (A.edge i) (A.c i) (A.m i) hd h ρ t

theorem Layout.hybrid_standard (A : Layout) {B : Body} (hn : 3 ≤ 6) (hR : Regular 6 B)
    {ρ : ℝ} (hρ : 0 < ρ) (hm : ∀ i, (A.m i).InBall (A.c i) ρ) :
    ∀ᶠ p in 𝓝 (0 : space 6), ∀ {D : Cutoff} (hd : Away D) (h t : ℝ), |t| < ρ →
      A.hybrid p hd h ρ t = A.standard p hd h ρ t := by
  filter_upwards [normal_data hn hR,eventually_all.mpr
    (fun i => Region.split_eventually (A.edge i) (hm i) hρ)] with p hp hs D hd h t ht
  exact Finset.sum_congr rfl fun i _ => hs i hp hd h t ht

theorem hybrid_reduction {B : Body} (hn : 3 ≤ 6) (hR : Regular 6 B)
    {C : Cutoff} (hc : Away C) (L : ℝ) :
    ∃ (D : Cutoff) (H : Surrounds D C) (ρ t : ℝ) (n : ℕ) (A : Layout),
      0 < ρ ∧ |t| < ρ ∧ 0 < n ∧ (n:ℝ)*t = L ∧ (∀ i, (A.m i).InBall (A.c i) ρ) ∧
      (∀ i, ContDiff ℝ ∞ (A.m i).f ∧ HasCompactSupport (A.m i).f) ∧
      (∀ i x, ∃ y ∈ Set.Icc (0:ℝ) 1, (A.m i).f x = ↑y) ∧
      ∀ x : space 6, Residual hn hR C x (fun h s =>
        raw hn hR C L h (s • x) - bandTrace (moving hn hR x h s) C h
          (restrictTo (moving hn hR x h s)
            (A.hybrid (h • s • x) H.away h ρ t ^ n))) := by
  obtain ⟨D,H,ρ,t,n,A,hρ,ht,h₀,he,hm,hsm,hv,hP⟩ := standard_reduction hn hR hc L
  refine ⟨D,H,ρ,t,n,A,hρ,ht,h₀,he,hm,hsm,hv,fun x => ?_⟩
  obtain ⟨M,hM⟩ := hP x
  refine ⟨M,?_⟩
  filter_upwards [NormalForm.Cone.along_arc x (A.hybrid_standard hn hR hρ hm),hM]
    with h hp hw s hs
  rw [hp s hs H.away h t ht]
  exact hw s hs

end Polygon.Hexagon.Packet.Spectral.Charts
