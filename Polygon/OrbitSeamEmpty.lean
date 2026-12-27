import Polygon.OrbitSeamDrift

/-! # A test on the unexpanded moving kernel

For a word with no orbit passage one may work directly with finite
differences of the physical density on reflected disks, with no legal
angle assumption and without differentiating across a geometric front. -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Mobile
open Real Filter Topology MeasureTheory Set OrbitMark OrbitFactor Tail.Fan
open Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window Cone
open scoped Classical
variable {n : ℕ} [NeZero n] {R : Body} {hn : 3 ≤ n} {hR : Regular n R}
    {L : ℝ} {P : Subdivision hn hR L} {Y : Mesh P} {Z : Slab}
    {S : Window.Schedule (P.n+1)} {w : Y.SlotWord S} {C D : Cutoff} {x : space n}
    {q : ℝ} {ι : Type}

structure OffAxis (F : Mobile Y Z) (S : Window.Schedule (P.n+1)) (w : Y.SlotWord S)
    (C D : Cutoff) (x : space n) (q : ℝ) where
  t : ℕ
  patches : Fin t → Drift.Patch (CycleSpace S.degree) q
  cover : ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ s ∈ Icc (0:ℝ) 1,
    ∃ M : ∀ j, Seam.Disk (h • s • x) (domain hn hR x h s) S.degree ((patches j).field h s),
    ∀ᵐ v ∂volume, F.field C D S w (domain hn hR x h s) (h • s • x) h v =
      ∑ j, (M j).sum v

theorem OffAxis.rate {F : Mobile Y Z} (A : F.OffAxis S w C D x q)
    (b : HilbertBasis ι ℂ Ambient) (hc : Away C) (hd : Away D) :
    Rate q (fun h s => spatialTrace b (F.product (h • s • x) hc hd h S w)) := by
  letI : Measure.IsAddHaarMeasure (volume : Measure (CycleSpace S.degree)) := by
    let μ : Measure (Fin (S.degree+1) → Plane) := volume
    let ν : Measure (Fin (S.degree+1) → ℝ) := volume
    change Measure.IsAddHaarMeasure (μ.prod ν)
    letI : Measure.IsAddHaarMeasure μ :=
      Measure.pi.isAddHaarMeasure (fun _ : Fin (S.degree+1) => (volume : Measure Plane))
    letI : Measure.IsAddHaarMeasure ν := isAddHaarMeasure_volume_pi _
    exact Measure.prod.instIsAddHaarMeasure _ _

  obtain ⟨B,hB⟩ := Rate.sum Finset.univ
    (fun j h s => ∫ v, (A.patches j).field h s v) (fun j _ => (A.patches j).rate)
  refine ⟨B,?_⟩
  filter_upwards [hB,A.cover,eventually_all.mpr (fun j => (A.patches j).test),
    along_arc x F.ready,along_arc x (normal_data hn hR),self_mem_nhdsWithin]
    with h hh hm ht hz hg (hp : 0 < h) s hs
  obtain ⟨M,hM⟩ := hm s hs
  have hu (j) := (M j).exact_sum (ht j s hs).1
  rw [(F.product_field b hc hd hp (hz s hs) (hg s hs) S w).2,
      integral_congr_ae hM,integral_finsetSum _ (fun j _ => (hu j).1)]
  simp_rw [fun j => (hu j).2]
  exact hh s hs

end Polygon.Transfer.NormalForm.Sectors.Mobile
