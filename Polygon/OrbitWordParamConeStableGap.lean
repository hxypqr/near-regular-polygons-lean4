import Polygon.OrbitWordParamConeGateResponse

/-! # Stability of the finite direct-image gap under perturbation of both rays -/

noncomputable section
namespace Polygon.Transfer.NormalForm.Cone
open Real Filter Topology MeasureTheory Set CornerRate Hexagon.Packet
open scoped ContDiff

variable {r s h p T w ψ a b : ℝ}

open CornerRate.Sector

lemma Legal.no_grazing (h : Legal (w,ψ)) (j : ℤ) :
    |imageAngle w ψ j| ≠ π := by
  intro he
  have hw : 0 < w := h.positive
  have ht : π/w * imageAngle w ψ j = π*ψ/w+j*(2*π) := by
    rw [imageAngle,mul_div_cancel₀ _ (by positivity)]
  have hc : cos (π/w * imageAngle w ψ j) = cos (π*ψ/w) := by
    rw [ht,cos_add_int_mul_two_pi]
  apply h.strict
  change cos (π^2/w) = cos (π*ψ/w)
  rw [← hc,show π^2/w = π/w*π by ring]
  rcases (abs_eq pi_pos.le).mp he with hθ|hθ
  · rw [hθ]
  rw [hθ,mul_neg,cos_neg]

lemma image_short {θ : ℝ} (hr : 0 < r) (hs : 0 < s) (hθ : |θ| < π) :
    imageDistance r s θ < r+s := by
  have hc := cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg θ) le_rfl hθ
  rw [cos_pi,cos_abs] at hc
  have hp := mul_pos (mul_pos hr hs) (show 0 < 1+cos θ by linarith)
  have he := imageDistance_sq hr hs θ
  nlinarith

abbrev Rays := Angle × (ℝ × ℝ)

def angleAt (x : Rays) (j : ℤ) := x.1.2 + 2*j*x.1.1
def distanceAt (x : Rays) (j : ℤ) := imageDistance x.2.1 x.2.2 (angleAt x j)
def visible (x : Rays) (j : ℤ) := |angleAt x j| < π

lemma finite_labels (x : Rays) (hx : 0 < x.1.1) :
    ∃ S : Finset ℤ, S.Nonempty ∧ ∀ᶠ z in 𝓝 x, ∀ j, visible z j → j ∈ S := by
  obtain ⟨N,hN⟩ := exists_nat_gt ((π+|x.1.2|+1)/x.1.1)
  have hm : Continuous (fun z : Rays => z.1.1) := by fun_prop
  have hn : Continuous (fun z : Rays => |z.1.2|) := by fun_prop
  refine ⟨Finset.Icc (-(N:ℤ)) N,⟨0,Finset.mem_Icc.mpr (by constructor <;> omega)⟩,?_⟩
  filter_upwards [hm.continuousAt.eventually (eventually_gt_nhds (half_lt_self hx)),
    hn.continuousAt.eventually (eventually_lt_nhds (lt_add_one _))] with z hz hu j hj
  have hpos : 0 < z.1.1 := (half_pos hx).trans hz
  have h₀ : |2*j*z.1.1| ≤ |angleAt z j| + |z.1.2| := by
    simpa only [angleAt,add_sub_cancel_left] using abs_sub (angleAt z j) z.1.2
  rw [abs_mul,abs_of_pos hpos,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at h₀
  have h₁ : |(j:ℝ)| < (N:ℝ) := by
    unfold visible at hj
    apply lt_of_lt_of_le _ hN.le
    rw [lt_div_iff₀ hx]
    nlinarith [abs_nonneg (j:ℝ)]
  rw [Finset.mem_Icc]
  exact_mod_cast abs_le.mp h₁.le

theorem stable_gap (h : Legal (w,ψ)) (hr : 0 < r) (hs : 0 < s) :
    ∃ (S : Finset ℤ) (L : ℝ), 0 < L ∧ L < r+s ∧
      ∀ᶠ z in 𝓝 (((w,ψ),(r,s)) : Rays), 0 < z.1.1 ∧ ∀ j, visible z j →
        j ∈ S ∧ distanceAt z j ≤ L := by
  classical
  let x : Rays := ((w,ψ),(r,s))
  obtain ⟨S,hS,h₁⟩ := finite_labels x h.positive
  let dist (j : ℤ) := if visible x j then distanceAt x j else 0
  obtain ⟨j₀,h₀,hmax⟩ := Finset.exists_max_image S dist hS
  have hp (j : ℤ) : 0 ≤ dist j := by
    unfold dist
    split_ifs
    · exact sqrt_nonneg _
    exact le_rfl
  have hj : dist j₀ < r+s := by
    unfold dist
    split_ifs with h'
    · exact image_short hr hs h'
    exact add_pos hr hs
  obtain ⟨L,hL,hL'⟩ := exists_between hj
  have hz : ∀ᶠ z in 𝓝 x, ∀ j ∈ S, visible z j → distanceAt z j ≤ L := by
    rw [Filter.eventually_all_finset]
    intro j hj
    have hc : Continuous (fun z => |angleAt z j|) := by unfold angleAt;fun_prop
    have hh : Continuous (fun z => distanceAt z j) := by
      unfold distanceAt imageDistance angleAt;fun_prop
    have hne : |angleAt x j| ≠ π := by
      simpa only [angleAt,x,imageAngle_eq h.positive] using h.no_grazing j
    rcases lt_or_gt_of_ne hne with ha|ha
    · have hu : distanceAt x j < L := by
        have he := (hmax j hj).trans_lt hL
        rwa [show dist j = distanceAt x j from if_pos ha] at he
      filter_upwards [hh.continuousAt.eventually (eventually_lt_nhds hu)]
        with z h' _ using h'.le
    · filter_upwards [hc.continuousAt.eventually (eventually_gt_nhds ha)]
        with z h' h₀ using False.elim (not_lt.mpr h'.le h₀)
  refine ⟨S,L,(hp _).trans_lt hL,hL',?_⟩
  have hm : Continuous (fun z : Rays => z.1.1) := by fun_prop
  filter_upwards [h₁,hz,hm.continuousAt.eventually
    (eventually_gt_nhds (show 0 < x.1.1 from h.positive))] with z hs hz hpos
  exact ⟨hpos,fun j hj => ⟨hs j hj,hz j (hs j hj) hj⟩⟩

end Polygon.Transfer.NormalForm.Cone
