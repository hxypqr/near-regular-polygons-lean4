import Polygon.CornerRateMixed
import Polygon.CornerRateBoundary
import Polygon.CornerRatePolygon

/-! Assembly for the regular reference polygon. The shape data are
computed from its actual vertices and the path range. -/

noncomputable section
namespace Polygon.CornerRate
open Set Metric Real MeasureTheory Filter Topology Tangential Erosion ShapeRate

variable {Ω : Type} [MeasurableSpace Ω] {L : Law Ω} {K : Body} {n : ℕ}

def regularConstant (n : ℕ) (K : Body) :=
  max (n:ℝ) (max (area K) (area K / (apothem n)^2))

lemma Motion.compact (B : Motion L) (ω : Ω) : IsCompact (L.path ω) := by
  rw [B.bridge]
  exact isCompact_range (pin (B.W ω)).continuous

/-- All one-dimensional projections have the standard bridge mean. -/
def ProjectionMean (L : Law Ω) := ∀ θ : ℝ,
  (∫ ω, support (L.path ω) θ ∂L.μ) = sqrt (π/8)

lemma ProjectionMean.integrable (h : ProjectionMean L) (θ : ℝ) :
    Integrable (fun ω => support (L.path ω) θ) L.μ := by
  by_contra hi
  have he := h θ
  rw [integral_undef hi] at he
  exact (by positivity : 0 < sqrt (π/8)).ne he

/-- The reference polygon as a constant arc, with every geometric
condition on the bridge hull verified. -/
def regularSides (hn : 3 ≤ n) (hK : Regular n K) (B : Motion L)
    (hm : ProjectionMean L)
    (ho : Integrable (fun ω => volume.real (outer n (L.path ω))) L.μ) :
    Sides L (fun _ => K) n (regularCut n) (regularConstant n K) where
  side _ _ := 1
  left _ _ := turn n
  right _ _ := turn n
  height _ i ω := support (L.path ω) (normal i)
  width _ ω i := CornerRate.width (support (L.path ω)) i
  outer _ ω := volume.real (CornerRate.outer n (L.path ω))
  nonneg := (Nat.cast_nonneg n).trans (le_max_left _ _)
  area_le _ _ := (le_max_left _ _).trans (le_max_right _ _)
  perimeter_le _ _ := (regular_perimeter hn hK).trans_le (le_max_left _ _)
  perimeter_eq _ _ := by simp [regular_perimeter hn hK]
  side_pos _ _ _ := zero_lt_one
  cutoff _ _ _ := by
    have hp := zero_lt_one.trans_le (factor_ge_one (turn n))
    change (1 / factor (turn n)) * _ ≤ _
    field_simp
    norm_num
  height_int _ _ i := hm.integrable (normal i)
  height_mean _ _ i := hm (normal i)
  outer_int _ _ := ho
  bounds _ _ := by
    filter_upwards with ω R hR hs
    have hc := B.compact ω
    have hne : (L.path ω).Nonempty := ⟨_,L.origin ω⟩
    refine ⟨fun i => support_le hc hne (normal i) hs,?_⟩
    rw [Real.norm_of_nonneg measureReal_nonneg]
    exact (outer_area hn hK hc hne hR hs).trans (mul_le_mul_of_nonneg_right
      ((le_max_right _ _).trans (le_max_right _ _)) (sq_nonneg _))
  contacts _ _ := by
    filter_upwards with ω c R hR hs i
    exact Or.inr (support_contacts (B.compact ω) ⟨_,L.origin ω⟩ hR hs
      (turn_mem hn) (turn_mem hn) (normal i))
  mixed _ _ b hb := by
    filter_upwards with ω hshort
    simp only [one_mul]
    exact regular_mixed hn hK (B.compact ω) ⟨_,L.origin ω⟩ hb.le (fun i => (hshort i).le)

/-- The full reference trace remainder at every rate below the
geometric cutoff. -/
theorem regular_trace (hn : 3 ≤ n) (hK : Regular n K) (B : Motion L)
    (hm : ProjectionMean L)
    (ho : Integrable (fun ω => volume.real (outer n (L.path ω))) L.μ)
    {d : ℝ} (hd : 0 < d) (hda : d < (regularCut n)^2) :
    ∃ A : ℝ, ∀ᶠ t in 𝓝[>] (0:ℝ),
      ‖heat K t - area K/(4*π*t) + perimeter K/(8*sqrt (π*t)) -
        (∫ ω, volume.real (outer n (L.path ω)) ∂L.μ)/(2*π)‖ ≤ A*damp d t := by
  have ha : 0 < regularCut n := (by norm_num : (0:ℝ) < 11/20).trans (regular_margin hn)
  obtain ⟨A,hA⟩ := (regularSides hn hK B hm ho).model.bridge_error B ha hd hda
  exact ⟨A,hA.mono fun _ h => h 0 ⟨le_rfl,zero_le_one⟩⟩

end Polygon.CornerRate
