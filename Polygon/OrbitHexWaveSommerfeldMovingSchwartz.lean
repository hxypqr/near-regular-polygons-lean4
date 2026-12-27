import Polygon.OrbitHexWaveSommerfeldMovingSymbol

/-! Uniform Schwartz estimates before applying the inverse Fourier transform. -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Coherent.Moving
open Real Filter Topology Set Metric MeasureTheory FourierTransform
open Transfer.Ray Hexagon.Packet Hexagon.Packet.Spectral
open scoped ContDiff InnerProductSpace ComplexConjugate SchwartzMap
variable {v u ξ η : Plane} {r R s t h : ℝ}


/-- Parameters for a frequency-localized packet in a translating frame.
Here s is the momentum scale, and t the time times the phase convention. -/
structure Frame (r R : ℝ) where
  ξ : Plane
  s : ℝ
  t : ℝ
  band : ‖ξ‖ ∈ Icc r R
  small : s ∈ Ioo (0:ℝ) (r/4)
  time : |t| ≤ R

lemma jets (g : 𝓢(Plane, ℂ)) (l k : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ η : Plane,
      (1+‖η‖)^l * ‖iteratedFDeriv ℝ k g η‖ ≤ M := by
  have h := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜:=ℂ) (m:=(l,k))
    (k:=l) (n:=k) le_rfl le_rfl g
  exact ⟨_,le_trans (by positivity) (h 0),h⟩

lemma cut_bound (hr : 0 < r) (R : ℝ) (g : 𝓢(Plane, ℂ)) (l k : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ a : Frame r R, ∀ η : Plane,
      ‖η‖^l * ‖iteratedFDeriv ℝ k (fun y => symbol hr a.ξ a.s a.t y * g y) η‖ ≤ M := by
  choose A hA ha using symbol_bound hr R
  choose B hB hb using jets g
  let M := ∑ j ∈ Finset.range (k+1), (k.choose j : ℝ) * A j * B (l+j) (k-j)
  have hM : 0 ≤ M := Finset.sum_nonneg fun j _ =>
    mul_nonneg (mul_nonneg (by positivity) (hA _)) (hB _ _)
  refine ⟨M,hM,fun a η => ?_⟩
  have he := norm_iteratedFDeriv_mul_le (symbol_smooth hr a.small.1 a.band.1 a.t)
    (g.smooth ⊤) η (n:=k) (WithTop.coe_le_coe.mpr le_top)
  refine (mul_le_mul_of_nonneg_left he (pow_nonneg (norm_nonneg η) l)).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  refine (mul_le_mul (pow_le_pow_left₀ (norm_nonneg η)
    (le_add_of_nonneg_left zero_le_one) l)
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (ha j a.ξ a.band a.t a.time a.s a.small η) (by positivity)) (norm_nonneg _))
    (by positivity) (by positivity)).trans ?_
  have hx := hb (l+j) (k-j) η
  rw [pow_add] at hx
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left hx
    (mul_nonneg (Nat.cast_nonneg (k.choose j)) (hA j)))

def Frame.cut (a : Frame r R) (hr : 0 < r) (g : 𝓢(Plane, ℂ)) : 𝓢(Plane, ℂ) where
  toFun y := symbol hr a.ξ a.s a.t y * g y
  smooth' := (symbol_smooth hr a.small.1 a.band.1 a.t).mul (g.smooth ⊤)
  decay' l k := by
    obtain ⟨M,_,h⟩ := cut_bound hr R g l k
    exact ⟨M,h a⟩

end Polygon.Transfer.NormalForm.Sectors.Coherent.Moving

