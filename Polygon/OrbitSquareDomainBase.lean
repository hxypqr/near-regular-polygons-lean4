import Polygon.CornerRateOuter
import Polygon.CornerRateTrapezoid

/-! Area-preserving coordinates on the actual marked unit square. -/

noncomputable section
namespace Polygon.Square.Domain
open MeasureTheory Set Real Tangential

variable {R : Body}

def X (p : Plane) : ℝ := face (π/4) p + 1/2
def Y (p : Plane) : ℝ := CornerRate.tangent (π/4) p + 1/2

def coords : Plane ≃ᵐ ℝ × ℝ :=
  ((((CornerRate.frame (π/4)).toLinearIsometryEquiv rfl).toMeasurableEquiv.trans
    (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm).trans MeasurableEquiv.finTwoArrow).trans
      (MeasurableEquiv.addRight ((1/2,1/2) : ℝ × ℝ))

lemma coords_apply (p : Plane) : coords p = (X p, Y p) := rfl

theorem coords_volume : MeasurePreserving coords volume volume :=
  (measurePreserving_add_right volume ((1/2,1/2) : ℝ × ℝ)).comp (CornerRate.coords_volume (π/4))

lemma apothem_four : apothem 4 = 1/2 := by
  norm_num [apothem, sin_pi_div_four, cos_pi_div_four]
  field_simp
  exact Real.sq_sqrt (by norm_num)

private lemma flipped_face (a : ℝ) (p : Plane) : face (a+π) p = -face a p := by
  simp [face, cos_add_pi, sin_add_pi]
  ring

lemma mem_iff (hR : Regular 4 R) (p : Plane) :
    p ∈ R.pts ↔ X p ∈ Icc (0:ℝ) 1 ∧ Y p ∈ Icc (0:ℝ) 1 := by
  have e0 : CornerRate.normal (0 : Fin 4) = π/4 := by norm_num [CornerRate.normal]
  have e1 : CornerRate.normal (1 : Fin 4) = π/4 + π/2 := by
    norm_num [CornerRate.normal, CornerRate.turn]
    ring
  have e2 : CornerRate.normal (2 : Fin 4) = π/4 + π := by
    norm_num [CornerRate.normal, CornerRate.turn]
    ring
  have e3 : CornerRate.normal (3 : Fin 4) = π/4 + π/2 + π := by
    norm_num [CornerRate.normal, CornerRate.turn]
    ring
  rw [CornerRate.regular_shape (by decide) hR, CornerRate.shape, mem_setOf_eq, X, Y,
    CornerRate.tangent, mem_Icc, mem_Icc]
  simp only [apothem_four]
  constructor
  · intro h
    have h0 := h 0
    have h1 := h 1
    have h2 := h 2
    have h3 := h 3
    rw [e0] at h0
    rw [e1] at h1
    rw [e2, flipped_face] at h2
    rw [e3, flipped_face] at h3
    exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  rintro ⟨⟨h₀,h₁⟩,h₂,h₃⟩ i
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 from by fin_cases i <;> decide) with rfl | rfl | rfl | rfl
  · rw [e0]; linarith
  · rw [e1]; linarith
  · rw [e2, flipped_face]; linarith
  · rw [e3, flipped_face]; linarith

lemma coords_preimage (hR : Regular 4 R) :
    coords ⁻¹' (Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1) = R.pts := by
  ext p
  exact (mem_iff hR p).symm

lemma coords_image (hR : Regular 4 R) :
    coords '' R.pts = Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1 := by
  rw [← coords_preimage hR, image_preimage_eq _ coords.surjective]

def wave (m n : ℕ) (p : Plane) := 2 * sin (m * π * X p) * sin (n * π * Y p)

end Polygon.Square.Domain
