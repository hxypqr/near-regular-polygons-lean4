import Polygon.OrbitSpatialForcingReadings
import Polygon.OrbitSpatialForcingTube

/-! # Local charts for a whole supported tube, including both time endpoints -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Coherent.Moving
open Real Set MeasureTheory Filter Topology Hexagon.Packet Hexagon.Packet.Spectral
open Hexagon.Packet.Spectral.Evolution OrbitMark Metric Shear Shear.Billiard Shear.Billiard.Angular
open scoped ContDiff
variable {n : ℕ} [NeZero n] {z : space n} {K : Body} {p v x ξ y q e d : Plane}
    {s t T r R ε : ℝ} {c w l : List (Fin n)} {i j : Option (Fin n)}
    {u a : ℝ → Ambient} {f : Ambient}

namespace Readings
variable (D : Readings z K p v T R)

theorem read_local (H : Arena z K) (J : Lift z K x ξ c p v)
    (ht : t ∈ Icc (0:ℝ) T) (hr : 0 < r) (hR : r < R) :
    ∀ᶠ s in 𝓝 t, ∀ f : Ambient, (s ∈ Icc (0:ℝ) T →
      ∀ᵐ q ∂volume, f q ≠ 0 → dist q (center x ξ s) < r) →
      view K z (c++D.word (clock T s)) (D.wall (clock T s)) f =
        view K z (c++D.word t) (D.wall t) f := by
  have hT : T ∈ Icc (0:ℝ) T := ⟨ht.1.trans ht.2,le_rfl⟩
  obtain ⟨l,y,d,hl,hs⟩ := (D.flight T hT).local_prefix ht
  obtain ⟨he,hh⟩ := (D.flight t ht).unique_position H hl
  subst y
  have hc : ContinuousAt (fun s => dist (center x ξ s) (center x ξ t) + r) t := by
    unfold center
    fun_prop
  have hd := hc.eventually (eventually_le_nhds
    (show dist (center x ξ t) (center x ξ t) + r < R by simpa using hR))
  filter_upwards [hs,hd,clock_near ht] with s hu hd' he f hf
  by_cases ha : s ∈ Icc (0:ℝ) T
  · rw [clock_in ha]
    obtain ⟨w,q,e,hw,hq⟩ := hu ha
    rw [view_same H (D.chart t ht) (mem_ball_self (hr.trans hR)) (hh.append c)]
    exact local_view H J hl hw (D.flight s ha) hq (D.chart t ht) (D.chart s ha) hr hd' (hf ha)
  rw [he ha]

theorem disk_jet (H : Arena z K) (J : Lift z K x ξ c p v) (hr : 0 < r) (hR : r < R)
    (hf : ∀ s ∈ Icc (0:ℝ) T, TubeJet u a s (center x ξ s) r ε)
    (ht : t ∈ Icc (0:ℝ) T) :
    DiskJet z K (D.read c u) (D.read c a) t ε := by
  have hg : center x ξ t = Path.iso z (c++D.word t) (D.point t) :=
    (J.endpoint (D.flight t ht).sweep).symm
  have hj := hf t ht
  rw [hg] at hj
  refine hj.in_disk (D.chart t ht) hR.le ?_
  filter_upwards [D.read_local H J ht hr hR] with s hs
  exact ⟨hs _ fun h => (hf s h).both.1,hs _ fun h => (hf s h).both.2⟩

end Readings
end Polygon.Transfer.NormalForm.Sectors.Coherent.Moving
