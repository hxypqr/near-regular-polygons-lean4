import Polygon.OrbitWordParamConeOperator
import Polygon.OrbitHexWaveRegionStandard

/-! The actual short-time window as an operator reconstructed from
geometric images and delayed diffraction profiles in physical coordinates. -/
noncomputable section
namespace Polygon.Hexagon.Packet.Spectral
open Real Filter Topology MeasureTheory Set Tail Tail.Fan Transfer OrbitMark OrbitFactor

namespace Region
open CornerRate.Angle.Sommerfeld

variable {p : space 6} {K : Body} (N : Tail.Fan.NormalData K p)
  {c : Plane} {r δ : ℝ} {m : FilterMask}

include N in
theorem physical_wave (i : Fin 6) (hm : m.InBall c r) (hr : 0 < r)
    (v g : Ambient) (hg : Integrable g volume) (t : ℝ) :
    (∫ x, g x * (sector (displaced p) i).wave m t v x) =
      cosineTrace (CornerRate.Sector.pairing (delta p i) (chart p i) (m.multiplier v) g) t := by
  have h := (sector (displaced p) i).retarded_eq (N.order.gap i) (preserving (chart p i))
    (fun a x y => by rw [sector_kernel N,chart_apply,chart_apply]) hm hr v g hg
  rw [← observer_apply,(sector (displaced p) i).observe_cosine hm hr v (observer g) h]

include N in
theorem physical_window (i : Fin 6) (hm : m.InBall c r) (hr : 0 < r)
    (hd : 0 < δ) {D : Cutoff} (hD : Away D) (h t : ℝ) :
    explicitWindow (delta p i) (chart p i) m hD h δ t =
      (sector (displaced p) i).window m hD h δ t := by
  refine (sector (displaced p) i).retarded_window (N.order.gap i)
    (preserving (chart p i)) ?_ hm hr hd hD h t
  intro a x y
  rw [sector_kernel N,chart_apply,chart_apply]

end Region

namespace Charts

def Layout.physical (A : Layout) (p : space 6) {D : Cutoff}
    (hd : Away D) (h ρ t : ℝ) : Operators Ambient :=
  ∑ i, Region.explicitWindow (delta p (A.edge i)) (Region.chart p (A.edge i)) (A.m i) hd h ρ t

theorem Layout.physical_standard (A : Layout) {K : Body} {p : space 6}
    (N : Tail.Fan.NormalData K p) {ρ : ℝ} (hρ : 0 < ρ)
    (hm : ∀ i, (A.m i).InBall (A.c i) ρ) {D : Cutoff} (hd : Away D) (h t : ℝ) :
    A.physical p hd h ρ t = A.standard p hd h ρ t := by
  exact Finset.sum_congr rfl (fun i _ =>
    (Region.physical_window N (A.edge i) (hm i) hρ hρ hd h t).trans
      (Region.window_cone N (A.edge i) (hm i) hρ hρ hd h t))

theorem Layout.Valid.physical {A : Layout} {K : Body} {p : space 6} {ρ : ℝ}
    (H : A.Valid K (displaced p) ρ) (N : Tail.Fan.NormalData K p)
    (hρ : 0 < ρ) {D : Cutoff} (hd : Away D) (h t : ℝ) (ht : |t| < ρ) :
    A.physical p hd h ρ t = padded K (travel K hd h ρ t) :=
  (A.physical_standard N hρ H.1 hd h t).trans (H.standard N hρ hd h t ht)

open scoped ContDiff in
theorem physical_reduction {B : Body} (hn : 3 ≤ 6) (hR : Regular 6 B)
    {C : Cutoff} (hc : Away C) (L : ℝ) :
    ∃ (D : Cutoff) (H : Surrounds D C) (ρ t : ℝ) (n : ℕ) (A : Layout),
      0 < ρ ∧ |t| < ρ ∧ 0 < n ∧ (n:ℝ)*t = L ∧ (∀ i, (A.m i).InBall (A.c i) ρ) ∧
      (∀ i, ContDiff ℝ ∞ (A.m i).f ∧ HasCompactSupport (A.m i).f) ∧
      (∀ i x, ∃ y ∈ Set.Icc (0:ℝ) 1, (A.m i).f x = ↑y) ∧
      ∀ x : space 6, Residual hn hR C x (fun h s =>
        raw hn hR C L h (s • x) - bandTrace (moving hn hR x h s) C h
          (restrictTo (moving hn hR x h s)
            (A.physical (h • s • x) H.away h ρ t ^ n))) := by
  obtain ⟨D,H,ρ,t,n,A,hρ,ht,h₀,he,hm,hsm,hv,hP⟩ := standard_reduction hn hR hc L
  refine ⟨D,H,ρ,t,n,A,hρ,ht,h₀,he,hm,hsm,hv,fun x => ?_⟩
  obtain ⟨M,hM⟩ := hP x
  refine ⟨M,?_⟩
  filter_upwards [NormalForm.Cone.along_arc x (normal_data hn hR),hM]
    with h hp hw s hs
  rw [A.physical_standard (hp s hs) hρ hm H.away h t]
  exact hw s hs

end Charts
end Polygon.Hexagon.Packet.Spectral
