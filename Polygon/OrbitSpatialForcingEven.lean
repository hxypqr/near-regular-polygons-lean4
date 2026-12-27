import Polygon.OrbitSpatialForcingCosine
import Polygon.OrbitSpatialForcingBackward

/-! # Physical error for the real-time cosine family -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Coherent.Moving
open Real Set MeasureTheory Filter Topology Hexagon.Packet Hexagon.Packet.Spectral
open Hexagon.Packet.Spectral.Evolution OrbitMark Metric Shear Shear.Billiard Shear.Billiard.Angular
open scoped ContDiff
variable {n : ℕ} [NeZero n] {z : space n} {K : Body} {p v x ξ y q e d : Plane}
    {s t T r R ε : ℝ} {c w l : List (Fin n)} {i j : Option (Fin n)}
    {u a : ℝ → Ambient} {f : Ambient}


lemma disk_even (H : Arena z K)
    (h : ∀ s : ℝ, |s| ≤ T → DiskJet z K u a s ε) (ht : |t| ≤ T) :
    let b := restrictWave K ∘ u
    ‖b t + b (-t) - doubleCos K t (b 0)‖ ≤ 4*T^2*ε := by
  intro b
  have hε : 0 ≤ ε := by
    obtain ⟨_,_,_,_,_,_,_,g,_,_,_,_,_,_,_,_,he,_⟩ := h t ht
    exact (norm_nonneg _).trans he
  have work (s : ℝ) (h₀ : 0 ≤ s) (hs : s ≤ T) :
      ‖b s + b (-s) - doubleCos K s (b 0)‖ ≤ 4*T^2*ε := by
    have hh (p : ℝ) (hp : p ∈ Icc (0:ℝ) s) : |p| ≤ T :=
      (abs_of_nonneg hp.1).le.trans (hp.2.trans hs)
    obtain ⟨_,hf,hf'⟩ := disk_forced H fun p hp => h p (hh p hp)
    obtain ⟨_,hg,hg'⟩ := disk_backwards H (T := s) fun p hp => h (-p)
      (by rw [abs_neg]; exact hh p hp)
    refine (hf.paired hg h₀ (by simp) (by simp) hf' hg').trans ?_
    rw [show 2*(s*(2*ε)*s) = 4*s^2*ε by ring]
    gcongr
  rcases le_total 0 t with hp|hp
  · exact work t hp ((abs_of_nonneg hp).ge.trans ht)
  have he := work (-t) (neg_nonneg.mpr hp) ((abs_of_nonpos hp).ge.trans ht)
  rw [neg_neg,add_comm,doubleCos,neg_neg,add_comm (Spectral.U K (-t))] at he
  exact he

end Polygon.Transfer.NormalForm.Sectors.Coherent.Moving
