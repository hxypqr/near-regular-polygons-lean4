import Polygon.OrbitSpatialFrequency

/-! # Uniform companion bounds for the spatial integrals on a finite partition -/
noncomputable section
namespace Polygon.Hexagon.Packet.Spectral
open Real Filter Topology MeasureTheory Set Tail Transfer NormalForm.Cone CornerRate
open Window
variable {δ h t : ℝ} {W : Slab} {C D : Cutoff} {T : Plane → Plane}


theorem Region.waveKernel_cost (W : Slab) (hc : Away C) {a : ℝ} (ha : 0 < a) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ δ ∈ Ioo (0:ℝ) π, a ≤ π-δ →
      ∀ (T : Plane → Plane) x y, ∀ h t : ℝ, 0 < h → h ≤ 1 →
      ‖Region.waveKernel W C h t δ T x y‖ ≤ B / h^2 := by
  obtain ⟨ε,hε,hp⟩ := hc
  obtain ⟨b,hb⟩ := C.band.compact.isCompact.bddAbove
  obtain ⟨B,hB,h⟩ := W.companion ha (show 0 < max 1 b from lt_max_of_lt_left zero_lt_one)
  refine ⟨(∫ p, |C.chi 3 p|)*B,mul_nonneg (integral_nonneg fun _ => abs_nonneg _) hB,
    fun δ hd hu T x y r t hr hl => ?_⟩
  rw [mul_div_assoc]
  apply Region.waveKernel_majorant
  intro p he
  have hl' : |p| ≤ max 1 b := by
    rw [abs_of_pos (hε.trans_le (hp p he))]
    exact (hb (subset_tsupport _ he)).trans (le_max_right _ _)
  exact h _ hd hu _ _ _ _ _ hr hl hl'

variable {m : FilterMask} {K : Body} {g : Plane → ℝ} {s : Set Plane} {B : ℝ}

theorem Region.link (hB : 0 ≤ B) (hg : ∀ y, ‖m.f y‖ ≤ g y)
    (he : ∀ x ∈ s, ∀ y ∈ tsupport m.f, ‖Region.waveKernel W C h t δ T x y‖ ≤ B) :
    Link g s (tsupport m.f) (Region.slabKernel K W C h t δ T m) B := by
  have hu (x y) (hy : y ∉ tsupport m.f) :
      Region.slabKernel K W C h t δ T m x y = 0 := by
    simp [Region.slabKernel,image_eq_zero_of_notMem_tsupport hy]
  refine ⟨hB,hu,fun x hx y => ?_⟩
  have h₀ := mul_nonneg hB ((norm_nonneg _).trans (hg y))
  by_cases hy : y ∈ tsupport m.f
  · by_cases hp : x ∈ interior K.pts
    · rw [Region.slabKernel,indicator_of_mem hp,norm_mul]
      exact mul_le_mul (he x hx y hy) (hg y) (norm_nonneg _) hB
    rw [Region.slabKernel,indicator_of_notMem hp,norm_zero]
    exact h₀
  rw [hu x y hy,norm_zero]
  exact h₀

end Polygon.Hexagon.Packet.Spectral
