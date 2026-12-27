import Polygon.OrbitDensityOuter

/-! # Smooth amplitudes for nonstationary full-plane integrals -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Real Filter Topology MeasureTheory Set Tail Tail.Fan OrbitMark OrbitFactor CornerRate
open Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window Cone Cone.Slab
open Mesh CornerPlan Longitudinal Shear Shear.Billiard Shear.Billiard.Angular
open scoped Classical ContDiff Fin.CommRing
namespace Mesh
variable {N : ℕ} [NeZero N] {R : Body} {hn : 3 ≤ N} {hR : Regular N R}
    {L : ℝ} {P : Subdivision hn hR L} {Y : Mesh P} {Z : Slab} {C D : Cutoff}
    {S : Window.Schedule (P.n+1)} {w : Y.SlotWord S}
open Metric Coherent.Moving
variable {e : Fin (S.degree+1) → Fin N} {X : Fin (S.degree+1) → Plane}
    {l : Fin (S.degree+1) → Beam.Image}


open Rapid Mobile

set_option maxHeartbeats 1600000 in
theorem rapid_symbol (hl : l ∈ sheets e (elapsed P S) X)
    (hL : (plan _ _ _ hl).Located R)
    (hr : ∀ i, i ∉ directSet e (elapsed P S) X →
      X (previous i) ∈ interior R.pts ∧ X i ∈ interior R.pts) :
    let J := directSet e (elapsed P S) X
    ∀ᶠ d in 𝓝[>] (0:ℝ), ∀ {Y : Mesh P} {Z : Slab} (F : Mobile Y Z) (w : Y.SlotWord S),
      e = Y.A.edge ∘ w → ∀ {ℓ : ℝ}, w ∈ Y.surviving ℓ Z S → Y.Centered S w X d →
      ∀ m : Fin (S.degree+1) → Option (Fin N),
        (∀ j i, m j = some i → X j ∈ Shear.Billiard.edge 0 i) →
        (∀ i, diskChart 0 R (X i) (4*d) (m i)) →
      ∀ V : Y.SeriesBundle Z S w J, (∀ i hi, (V i hi).OpenTable) →
      ∀ {C D : Cutoff}, Away C → Away D → InBand C D d →
      ∀ (x : space N) (k : ℕ), ∃ a : ℝ × ℝ → CycleSpace S.degree → ℂ,
        (∀ U, FastPatch.symbol U (closedBall (X,(1:Samples S.degree)) (3*d)) a) ∧
        ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ s ∈ Icc (0:ℝ) 1, ∀ v,
          a (h,s) v = (Unfold.weight m:ℂ) * Unfold.gate F w m (h • s • x) v.1 *
            Y.freeInterpolation S w J V l C D k (h,h • s • x,v) := by
  intro J
  filter_upwards [regular_small hl hL hr,self_mem_nhdsWithin] with d hu (hd : 0 < d)
    Y Z F w he ℓ hw hx m hm ht V ho C D hc hd' hb x k
  subst e
  have hs : ∀ j, Y.A.supports (w j) ⊆ closedBall (X j) d := fun j =>
    closure_minimal (hx.mask hw j) isClosed_closedBall
  obtain ⟨b,hb',hK,hbK⟩ := Rapid.cutoff F hd ht hu V ho hc hd' k
  let q : (ℝ × ℝ) × CycleSpace S.degree → AmbientPhase N S.degree :=
    fun p => (p.1.1,p.1.1 • p.1.2 • x,p.2)
  have hq : ContDiff ℝ ∞ q := by unfold q;fun_prop
  refine ⟨fun t v => (b (q (t,v)):ℂ) * amp F w m V l C D k (q (t,v)),fun U => ⟨?_,?_⟩,?_⟩
  · exact fun _ _ _ _ => (hb'.comp hq).contDiffAt
  · intro t _
    refine closure_minimal ?_ isClosed_closedBall
    intro v hv
    exact hK (q (t,v)) (Complex.ofReal_ne_zero.mp (left_ne_zero_of_mul hv))
  · filter_upwards [scaled_path x hbK,Cone.along_arc x (on_active F hd hb hs hr hm)]
      with h hh hu' s hs' v
    change (b (h,h • s • x,v):ℂ) * amp F w m V l C D k (h,h • s • x,v) =
      amp F w m V l C D k (h,h • s • x,v)
    by_cases he : amp F w m V l C D k (h,h • s • x,v) = 0
    · rw [he,mul_zero]
    have hg := right_ne_zero_of_mul (left_ne_zero_of_mul he)
    have hf := left_ne_zero_of_mul (right_ne_zero_of_mul he)
    rw [hh s hs' v (hu' s hs' v hg hf),Complex.ofReal_one,one_mul]

end Mesh
end Polygon.Transfer.NormalForm.Sectors
