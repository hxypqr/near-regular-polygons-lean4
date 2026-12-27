import Polygon.OrbitSpatialWaveDiskForced

/-! # Reading a disk jet backwards in physical time -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Coherent.Moving
open Real Set MeasureTheory Filter Topology Hexagon.Packet Hexagon.Packet.Spectral
open Hexagon.Packet.Spectral.Evolution OrbitMark Metric Shear Shear.Billiard Shear.Billiard.Angular
open scoped ContDiff
variable {n : ℕ} [NeZero n] {z : space n} {K : Body} {p v x ξ y q e d : Plane}
    {s t T r R ε : ℝ} {c w l : List (Fin n)} {i j : Option (Fin n)}
    {u a : ℝ → Ambient} {f : Ambient}


lemma disk_backwards (H : Arena z K)
    (h : ∀ t ∈ Icc (0:ℝ) T, DiskJet z K u a (-t) ε) :
    ∃ g : ℝ → Mass K, Forced K T (fun s => restrictWave K (u (-s)))
      (fun s => -restrictWave K (a (-s))) g ∧ ∀ s ∈ Icc (0:ℝ) T, ‖g s‖ ≤ 2*ε := by
  choose! g hg he using fun t (ht : t ∈ Icc (0:ℝ) T) => (h t ht).modal H
  have hn (i : ℕ) (b : Mass K) : Evolution.coeff K i (-b) = -Evolution.coeff K i b :=
    inner_neg_right ..
  refine ⟨g,⟨?_,?_⟩,hg⟩
  · intro i s hs
    have hx := (he s hs i).1.scomp s (hasDerivAt_id' s).neg
    simpa only [hn,Function.comp_def,neg_one_smul] using hx
  intro i s hs
  have hx := ((he s hs i).2.scomp s (hasDerivAt_id' s).neg).neg
  simpa only [hn,Function.comp_def,neg_one_smul,neg_neg] using! hx

end Polygon.Transfer.NormalForm.Sectors.Coherent.Moving
