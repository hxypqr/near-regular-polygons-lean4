import Polygon.OrbitSpatialWaveJet
import Polygon.OrbitSpatialWavePassField

/-! # Dirichlet forcing along an itinerary of locally reflected packets -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Coherent.Moving
open Tail Real Set MeasureTheory Filter Topology Hexagon.Packet Hexagon.Packet.Spectral
open Hexagon.Packet.Spectral.Evolution Strict
open scoped ContDiff
variable {K : Body} {φ ψ : Plane → ℂ} {f d : Ambient}

open OrbitMark Metric Shear Shear.Billiard
variable {n : ℕ} [NeZero n] {z : space n} {x : Plane} {l : ℝ} {i : Option (Fin n)}

variable {U V : ℝ → Ambient} {t T ε : ℝ}

theorem disk_forced (H : Arena z K) (h : ∀ t ∈ Icc (0:ℝ) T, DiskJet z K U V t ε) :
    ∃ g : ℝ → Mass K, Forced K T (restrictWave K ∘ U) (restrictWave K ∘ V) g ∧
      ∀ t ∈ Icc (0:ℝ) T, ‖g t‖ ≤ 2*ε := by
  choose! g hg he using fun t (ht : t ∈ Icc (0:ℝ) T) => (h t ht).modal H
  exact ⟨g,⟨fun i t ht => (he t ht i).1,fun i t ht => (he t ht i).2⟩,hg⟩

lemma disk_mem (h : DiskJet z K U V t ε) : (restrictWave K (U t)).val = U t := by
  obtain ⟨x,l,i,φ,u,v,d,g,_,_,_,_,_,_,_,_,_,he⟩ := h
  rw [he.self_of_nhds.1,← projected_image]
  unfold restrictWave
  rw [Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]

end Polygon.Transfer.NormalForm.Sectors.Coherent.Moving
