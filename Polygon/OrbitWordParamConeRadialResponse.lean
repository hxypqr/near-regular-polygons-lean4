import Polygon.OrbitWordParamConeRadialMeasure

/-! # Both signs of every physical radial pulse under a single angular measure -/

noncomputable section
namespace Polygon.CornerRate.Sector.Radial
open Real MeasureTheory Filter Topology Set
open Angle.Sommerfeld
variable {ω r s a : ℝ}

open Transfer.NormalForm.Cone Slab
variable (W : Slab)

def response (r s h p t : ℝ) (v : ℝ × ℝ) :=
  (v.2:ℂ) * W.planar (chord r s v.1) h p t

lemma response_meas (r s h p t : ℝ) : Measurable (response W r s h p t) :=
  (Complex.continuous_ofReal.measurable.comp measurable_snd).mul
    (W.planar_meas (D:=fun v : ℝ × ℝ => chord r s v.1) (q:=fun _ => p)
      (by unfold chord; fun_prop) measurable_const h t)

lemma sheet_response (hω : ω ∈ Ioc (0:ℝ) π) (ψ σ r s h p t : ℝ) :
    Integrable (response W r s h p t) (sheet ω ψ σ) ∧
    (∫ v, response W r s h p t v ∂sheet ω ψ σ) = (σ:ℂ)*W.radialRay ω ψ r s h p t := by
  have hj : IntegrableOn (response W r s h p t ∘ graph ω ψ σ) (Ioi (0:ℝ)) := by
    have hi := (W.radial_integrable hω ψ r s h p t).const_mul (σ:ℂ)
    simpa only [IntegrableOn,Function.comp_def,response,graph,Complex.ofReal_mul,mul_assoc,chord,length] using hi
  obtain ⟨hi,he⟩ := sheet_eq (response_meas W r s h p t).stronglyMeasurable hj
  refine ⟨hi,?_⟩
  rw [he,radialRay,mul_add,←integral_const_mul]
  congr 1
  · rw [←(illuminated ω ψ).sum_attach
      (fun j => W.planar (imageDistance r s (ψ+2*(j:ℝ)*ω)) h p t),Finset.mul_sum]
    change (∑ j ∈ (illuminated ω ψ).attach, _) = _
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [atom,response,chord,imageDistance,mul_neg,←sub_eq_add_neg]
  simp only [graph,response,Complex.ofReal_mul,mul_assoc,chord,length]

theorem paired_response {δ : ℝ} (hd : δ ∈ Ioo (0:ℝ) π) (α β r s h p t : ℝ) :
    Integrable (response W r s h p t) (angles δ α β) ∧
    (∫ v, response W r s h p t v ∂angles δ α β) = W.radialPair δ α β r s h p t := by
  have hω : π-δ ∈ Ioc (0:ℝ) π := ⟨sub_pos.mpr hd.2,sub_le_self _ hd.1.le⟩
  obtain ⟨hi,he⟩ := sheet_response W hω (α-β) 1 r s h p t
  obtain ⟨hj,hf⟩ := sheet_response W hω (α+β) (-1) r s h p t
  refine ⟨hi.add_measure hj,?_⟩
  rw [angles,integral_add_measure hi hj,he,hf,radialPair,Complex.ofReal_neg,
    Complex.ofReal_one,one_mul,neg_one_mul,←sub_eq_add_neg]
end Polygon.CornerRate.Sector.Radial
