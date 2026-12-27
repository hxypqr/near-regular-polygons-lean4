import Polygon.OrbitWordParamConeApexRapid
import Polygon.OrbitWordParamConeLight

/-! # All sheet labels and angles at an apex -/

noncomputable section
namespace Polygon.Transfer.NormalForm.Cone
open Real Filter Topology MeasureTheory Set CornerRate Hexagon.Packet
open scoped ContDiff

variable {r s h p T w ψ a b : ℝ}


namespace Apex
open Slab

lemma labels (ha : 0 < a) (b : ℝ) :
    ∃ S : Finset ℤ, ∀ z : Rays, shape z ∈ box a b → ∀ j, visible z j → j ∈ S := by
  obtain ⟨N,hN⟩ := exists_nat_gt (3*π/a)
  refine ⟨Finset.Icc (-(N:ℤ)) N,fun z hz j hj => ?_⟩
  have hw : a ≤ z.1.1 := hz.1.1.1
  have hu : |z.1.2| ≤ 2*π := abs_le.mpr hz.1.2
  have hpos := ha.trans_le hw
  have h₀ : |2*j*z.1.1| ≤ |angleAt z j| + |z.1.2| := by
    simpa only [angleAt,add_sub_cancel_left] using abs_sub (angleAt z j) z.1.2
  rw [abs_mul,abs_of_pos hpos,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at h₀
  have h₁ : |(j:ℝ)| < (N:ℝ) := by
    unfold visible at hj
    apply lt_of_lt_of_le _ hN.le
    rw [lt_div_iff₀ ha]
    nlinarith [abs_nonneg (j:ℝ),mul_le_mul_of_nonneg_left hw (abs_nonneg (j:ℝ)),pi_pos]
  rw [Finset.mem_Icc]
  exact_mod_cast abs_le.mp h₁.le

theorem uniform_lag (W : Slab) (ha : 0 < a) (h₀ : 0 ≤ b) (hb : b < W.lo) (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : Rays, shape z ∈ box a b → 0 < z.2.1 → 0 < z.2.2 → ∀ h p T : ℝ,
      |p/h|^j * ‖W.lagged z h p T‖ ≤ C := by
  have hQ : 0 < D b W.lo := by
    exact div_pos (sub_pos.mpr (pow_lt_pow_left₀ hb h₀ (by decide))) (by norm_num)
  let χ : ContDiffBump (0:ℝ) := ⟨D b W.lo/4,D b W.lo/2,by positivity,by linarith⟩
  have hh : ∀ R ∈ Icc 0 b, ∀ t ∈ Icc W.lo W.hi, χ.rOut < D R t := by
    intro R hR t ht
    refine lt_of_lt_of_le (show χ.rOut < D b W.lo from half_lt_self hQ) ?_
    have hp := h₀.trans hb.le
    unfold D
    gcongr
    · exact ht.1
    · exact hR.1
    · exact hR.2
  obtain ⟨S,hS⟩ := labels ha b
  obtain ⟨C,hC,hc⟩ := separated_rapid S hb j
  obtain ⟨B,hB,hf⟩ := lag_rapid W χ ha hb hh j
  refine ⟨C+B,by positivity,fun z hz hr hs u p t => ?_⟩
  have hw : 0 < z.1.1 := ha.trans_le hz.1.1.1
  have ht : z.2.1+z.2.2 ≤ b := hz.2.1.2
  have hd : W.Separated S b z := ⟨hw,fun i hi =>
    ⟨hS z hz i hi,Or.inl ((image_short hr hs hi).le.trans ht)⟩⟩
  have hspl : W.lagged z u p t = W.reflected z u p t +
      W.lag z.1.1 z.1.2 z.2.1 z.2.2 u p t :=
    (W.test u p t).action_retarded hw hr hs _
  rw [hspl]
  refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity : 0 ≤ |p/u|^j)).trans ?_
  rw [mul_add]
  exact add_le_add (hc z hd u p t) (hf z hz hr hs u p t)

open CornerRate.Sector

def region (a b : ℝ) : Set Rays :=
  {z | a < z.1.1 ∧ z.2.1+z.2.2 < b ∧ z.2.1*z.2.2 < 1}

lemma region_box {δ : ℝ} {x y : Plane} (hd : δ ∈ Ioo 0 π) (hx : x ∈ Sector.cone δ)
    (hy : y ∈ Sector.cone δ) (e : Bool) (hz : physicalRays δ x y e ∈ region a b) :
    shape (physicalRays δ x y e) ∈ box a b := by
  have hr := (azimuth_data hd hx).1
  have hs := (azimuth_data hd hy).1
  refine ⟨⟨⟨hz.1.le,sub_le_self π hd.1.le⟩,?_⟩,⟨(add_pos hr hs).le,hz.2.1.le⟩,
    (mul_pos hr hs).le,hz.2.2.le⟩
  have h₁ := (azimuth_data hd hx).2.1
  have h₂ := (azimuth_data hd hy).2.1
  change signedAngle (azimuth x) (azimuth y) e ∈ Icc (-(2*π)) (2*π)
  cases e <;> simp only [signedAngle,mem_Icc,Bool.false_eq_true,↓reduceIte]
    <;> constructor <;> linarith [h₁.1,h₁.2,h₂.1,h₂.2,hd.1]

theorem uniform_rapid (W : Slab) (ha : 0 < a) (h₀ : 0 ≤ b) (hb : b < W.lo) :
    W.Rapid (fun _ => region a b) := by
  intro j
  obtain ⟨C,hC,hc⟩ := uniform_lag W ha h₀ hb j
  refine ⟨C+C,by positivity,fun δ hd x y hv t p u => ?_⟩
  by_cases he : x ∈ Sector.cone δ ∧ y ∈ Sector.cone δ
  · rw [Sector.Test.weak_pair_split _ hd he.1 he.2]
    refine (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by positivity : 0 ≤ |p/t|^j)).trans ?_
    rw [mul_add]
    have hh (e : Bool) := hc _ (region_box hd he.1 he.2 e (hv e)) (azimuth_data hd he.1).1
      (azimuth_data hd he.2).1 t p u
    exact add_le_add (hh false) (hh true)
  simp only [Sector.Test.weakKernel,Sector.Test.field,id_eq,retardedPair,if_neg he,
    Complex.ofReal_zero,mul_zero,integral_zero,norm_zero]
  exact add_nonneg hC hC

end Apex


end Polygon.Transfer.NormalForm.Cone
