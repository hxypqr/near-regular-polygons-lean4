import Polygon.OrbitSpatialWaveDisk

/-! # Gluing the modal derivatives of chartwise wave fields

The chart, local extension and reflected side can change with the time.
Only equality in the ambient L² space is required on the overlaps. -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Coherent.Moving
open Tail Real Set MeasureTheory Filter Topology Hexagon.Packet Hexagon.Packet.Spectral
open Hexagon.Packet.Spectral.Evolution Strict
open scoped ContDiff
variable {K : Body} {φ ψ : Plane → ℂ} {f d : Ambient}

open OrbitMark Metric Shear Shear.Billiard
variable {n : ℕ} [NeZero n] {z : space n} {x : Plane} {l : ℝ} {i : Option (Fin n)}

variable {U V : ℝ → Ambient} {t T ε : ℝ}

def DiskJet (z : space n) (K : Body) (U V : ℝ → Ambient) (t ε : ℝ) : Prop :=
  ∃ (x : Plane) (l : ℝ) (i : Option (Fin n)) (φ : Plane → ℂ)
    (u v : ℝ → Ambient) (d g : Ambient),
    diskChart z K x l i ∧ ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧
    Function.support φ ⊆ ball x l ∧ (⇑(u t) =ᵐ[volume] φ) ∧ (⇑d =ᵐ[volume] lapC φ) ∧
    HasDerivAt u (v t) t ∧ HasDerivAt v (g+d) t ∧ ‖g‖ ≤ ε ∧
    (∀ᶠ s in 𝓝 t, U s = fold (room K) z i (u s) ∧ V s = fold (room K) z i (v s))

lemma image_deriv (z : space n) (i : Option (Fin n)) {u : ℝ → Ambient} {v : Ambient}
    (hu : HasDerivAt u v t) :
    HasDerivAt (imageWave z i ∘ u) (imageWave z i v) t :=
  ((imageWave z i).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t hu

lemma fold_coeff (K : Body) (z : space n) (i : Option (Fin n)) (j : ℕ) (f : Ambient) :
    Evolution.coeff K j (restrictWave K (fold (room K) z i f)) =
      Evolution.coeff K j (restrictWave K (imageWave z i f)) := by
  rw [← projected_image]
  unfold restrictWave
  rw [Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]

set_option maxHeartbeats 1000000 in
theorem DiskJet.modal (H : Arena z K) (h : DiskJet z K U V t ε) :
    ∃ a : Mass K, ‖a‖ ≤ 2*ε ∧ ∀ j,
      HasDerivAt (fun s => Evolution.coeff K j (restrictWave K (U s))) (Evolution.coeff K j (restrictWave K (V t))) t ∧
      HasDerivAt (fun s => Evolution.coeff K j (restrictWave K (V s)))
        (Evolution.coeff K j a - (speed K j:ℂ)^2 * Evolution.coeff K j (restrictWave K (U t))) t := by
  obtain ⟨x,l,i,φ,u,v,d,g,hi,hφ,hc,hs,hu,hd,hu',hv',hg,he⟩ := h
  refine ⟨restrictWave K (imageWave z i g),?_,fun j => ?_⟩
  · change ‖(restrictWave K (imageWave z i g)).val‖ ≤ _
    rw [projected_image]
    exact (fold_bound _ _ _ _).trans (mul_le_mul_of_nonneg_left hg (by norm_num))
  have hh := (disk_trace H hi hφ hc hs hu hd).modal j
  have ht := he.self_of_nhds
  rw [ht.1,ht.2,fold_coeff,fold_coeff]
  constructor
  · refine (coeff_deriv K j (image_deriv z i hu')).congr_of_eventuallyEq ?_
    filter_upwards [he] with s he'
    rw [he'.1,fold_coeff]
    rfl
  · have hv := coeff_deriv K j (image_deriv z i hv')
    have hadd : Evolution.coeff K j (restrictWave K (imageWave z i (g + d))) =
        Evolution.coeff K j (restrictWave K (imageWave z i g)) +
        Evolution.coeff K j (restrictWave K (imageWave z i d)) := by
      rw [map_add,map_add,Evolution.coeff,inner_add_right]
      rfl
    rw [hadd,hh,neg_mul,← sub_eq_add_neg] at hv
    refine hv.congr_of_eventuallyEq ?_
    filter_upwards [he] with s he'
    rw [he'.2,fold_coeff]
    rfl

end Polygon.Transfer.NormalForm.Sectors.Coherent.Moving
