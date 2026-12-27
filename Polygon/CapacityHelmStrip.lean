import Polygon.CapacityHelmHalfPlane
import Polygon.CapacityNormalSegment

/-! Normal segments and interior tangent balls along a straight side. -/

noncomputable section
namespace Polygon.Strict.Helm
open Real Metric Set MeasureTheory Filter Topology Capacity.Dirichlet
open scoped RealInnerProductSpace NNReal

def strip (K : Body) (x : Plane) (ρ : ℝ) := interior K.pts ∩ ball x (ρ/8)

variable {K : Body} {x v p : Plane} {ρ : ℝ}

lemma Wall.depth (W : Wall K x v ρ) (hp : p ∈ strip K x ρ) :
    0 < -offset v x p ∧ -offset v x p < ρ/8 := by
  rw [offset,neg_sub]
  exact ⟨sub_pos.mpr (support_strict W.unit W.supports hp.1),
    (support_dist W.unit x p).trans_lt (mem_ball.mp hp.2)⟩

lemma Wall.segment (W : Wall K x v ρ) (hp : p ∈ strip K x ρ) {t : ℝ} (ht : t ∈ Icc 0 1) :
    normalSegment (offset v x) v p t ∈ ball x (ρ/4) := by
  obtain ⟨h₁,h₂⟩ := W.depth hp
  have hs : ‖((t-1)*offset v x p) • v‖ < ρ/8 := by
    rw [norm_smul,W.unit,mul_one,Real.norm_of_nonneg (by nlinarith [ht.2] :
      0 ≤ (t-1)*offset v x p)]
    nlinarith [ht.1]
  rw [mem_ball]
  refine (dist_triangle _ p x).trans_lt ?_
  rw [normalSegment,dist_eq_norm _ p,add_sub_cancel_left]
  linarith [mem_ball.mp hp.2]

lemma Wall.segment_lip (W : Wall K x v ρ) {t : ℝ} (ht : t ∈ Icc 0 1) :
    LipschitzWith 2 (fun p => normalSegment (offset v x) v p t) := by
  apply LipschitzWith.of_dist_le_mul
  intro p q
  have hh : ‖(t-1)‖ ≤ 1 := by
    rw [Real.norm_eq_abs,abs_le]
    constructor <;> linarith [ht.1,ht.2]
  have hd : ‖offset v x p - offset v x q‖ ≤ dist p q := by
    rw [offset,offset,sub_sub_sub_cancel_right,← inner_sub_right,dist_eq_norm]
    simpa [W.unit] using norm_inner_le_norm (𝕜:=ℝ) v (p-q)
  rw [normalSegment,normalSegment,NNReal.coe_ofNat]
  refine (dist_add_add_le _ _ _ _).trans ?_
  rw [dist_eq_norm_sub (((t-1)*offset v x p) • v),← sub_smul,← mul_sub,norm_smul,W.unit,
    mul_one,norm_mul]
  linarith [mul_le_mul hh hd (norm_nonneg _) zero_le_one]

def tangentCenter (x v p : Plane) (ρ : ℝ) :=
  normalSegment (offset v x) v p 0 - (ρ/4) • v

lemma Wall.tangent (W : Wall K x v ρ) (hp : p ∈ strip K x ρ) :
    dist p (tangentCenter x v p ρ) = ρ/4 + offset v x p ∧
    ball (tangentCenter x v p ρ) (ρ/4) ⊆ interior K.pts := by
  obtain ⟨h₁,h₂⟩ := W.depth hp
  have hρ : 0 < ρ := by linarith
  constructor
  · rw [dist_eq_norm,show p - tangentCenter x v p ρ = (ρ/4 + offset v x p) • v by
      unfold tangentCenter normalSegment; module,norm_smul,W.unit,mul_one,
      Real.norm_of_nonneg (by linarith : 0 ≤ ρ/4 + offset v x p)]
  intro q hq
  have hd := mem_ball.mp hq
  apply W.inside
  · let z := normalSegment (offset v x) v p 0
    have hs : dist z x < ρ/4 := W.segment hp (left_mem_Icc.mpr zero_le_one)
    have hz : dist (tangentCenter x v p ρ) z = ρ/4 := by
      change dist (z - (ρ/4) • v) z = _
      rw [dist_eq_norm,sub_right_comm,sub_self,zero_sub,norm_neg,norm_smul,W.unit,mul_one,
        Real.norm_of_nonneg (by positivity : 0 ≤ ρ/4)]
    rw [mem_ball]
    linarith [dist_triangle q (tangentCenter x v p ρ) z,dist_triangle q z x]
  have ht := support_dist W.unit q (tangentCenter x v p ρ)
  rw [dist_comm] at ht
  have he : ⟪v,tangentCenter x v p ρ⟫ = ⟪v,x⟫ - ρ/4 := by
    simp [tangentCenter,normalSegment,offset,inner_add_right,inner_sub_right,
      real_inner_smul_right,W.unit]
  linarith

end Polygon.Strict.Helm
