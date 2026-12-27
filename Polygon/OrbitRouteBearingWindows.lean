import Polygon.OrbitRoutePacketDirections
import Polygon.OrbitHexWaveMaskFamily
import Polygon.OrbitHexWaveSommerfeldAnnulusSlices

/-! # Smooth windows in a moving cone

The same mask works at either end of a passage. Its derivative constants
are independent of the motion and of coincidences among the bearings. -/
noncomputable section
namespace Polygon.Transfer.Shear.Billiard.Angular
open Real Set OrbitMark CornerRate NormalForm.Sectors Hexagon.Packet.Spectral
open Hexagon.Packet.Strict MeasureTheory
variable {n : ℕ} [NeZero n]

lemma bearing_meas (z : space n) (i : Fin n) : Measurable (bearing z i) := by
  have hf : Isometry (centerFrame z i) := Isometry.of_dist_eq (NormalForm.Cone.Slab.center_dist z i)
  exact Sector.azimuth_meas.comp hf.continuous.measurable

structure Screen (z : space n) (i : Fin n) (B a : ℝ) (D : ℕ → ℝ) (u : FilterMask) : Prop where
  profile : ∃ w : Profile (4*((charts n B).ncard:ℝ)*a), Uniform a D w.f ∧
    ∀ x, u.f x = (w.f (bearing z i x) : ℂ)
  slices : Annulus.Slices u (centerFrame z i) (2*a) (charts n B).ncard
  away : ∀ x, u.f x ≠ 1 → Outside z i B a x

theorem screens (n : ℕ) [NeZero n] (B : ℝ) :
    ∃ D : ℕ → ℝ, ∀ (z : space n) (i : Fin n) (a : ℝ), 0 < a →
      ∃ u : FilterMask, Screen z i B a D u := by
  obtain ⟨D,hD⟩ := window_family (charts n B).ncard
  refine ⟨D,fun z i a ha => ?_⟩
  obtain ⟨w,hw,h₁,h₀⟩ := hD a ha _ (bearings_card z i B) _ le_rfl
  let f : Plane → ℂ := fun x => w.f (bearing z i x)
  have hf : Measurable f := Complex.continuous_ofReal.measurable.comp
    (hw.smooth.continuous.measurable.comp (bearing_meas z i))
  have hb (x : Plane) : ‖f x‖ ≤ 1 := by
    rw [show f x = (w.f (bearing z i x) : ℂ) from rfl,Complex.norm_real,
      Real.norm_of_nonneg (hw.small _).1]
    exact (hw.small _).2
  refine ⟨⟨f,hf.aestronglyMeasurable,ae_of_all _ hb⟩,⟨w,hw,fun _ => rfl⟩,
    ⟨⟨hf,hb⟩,bearings z i B,bearings_card z i B,?_⟩,?_⟩
  · intro x hx
    change (w.f (bearing z i x) : ℂ) ≠ 0 at hx
    have hh : ¬ ∀ c ∈ bearings z i B, 2*a ≤ dist (bearing z i x) c := by
      intro h
      exact hx (by rw [h₀ _ h,Complex.ofReal_zero])
    push Not at hh
    obtain ⟨c,hc,h⟩ := hh
    rw [Real.dist_eq] at h
    refine ⟨c,hc,?_⟩
    change bearing z i x ∈ _
    exact ⟨by linarith [(abs_lt.mp h).1],by linarith [(abs_lt.mp h).2]⟩
  · intro x hx c hc
    change (w.f (bearing z i x) : ℂ) ≠ 1 at hx
    by_contra! h
    rw [← Real.dist_eq] at h
    exact hx (by rw [h₁ c hc _ h.le,Complex.ofReal_one])

end Polygon.Transfer.Shear.Billiard.Angular
