import Polygon.OrbitWordParamConeRadialMeasure

/-! # Uniform angular variation for moving sectors of opening at least π/2 -/

noncomputable section
namespace Polygon.CornerRate.Sector.Radial
open Real MeasureTheory Filter Topology Set
open Angle.Sommerfeld
variable {ω r s a : ℝ}

open Transfer.NormalForm.Cone Slab

lemma illuminated_card {ψ : ℝ} (hω : π/2 ≤ ω) (hψ : |ψ| ≤ 2*ω) :
    (illuminated ω ψ).card ≤ 3 := by
  have hp : 0 < ω := by linarith [pi_pos]
  have hs : illuminated ω ψ ⊆ Finset.Icc (-1:ℤ) 1 := by
    intro j hj
    have hu := abs_lt.mp ((mem_illuminated hp j).mp hj)
    have hv := abs_le.mp hψ
    rw [Finset.mem_Icc]
    constructor
    · by_contra h
      have hd : (j:ℝ) ≤ -2 := by exact_mod_cast (show j ≤ -2 from by omega)
      nlinarith
    by_contra h
    have hd : (2:ℝ) ≤ j := by exact_mod_cast (show 2 ≤ j from by omega)
    nlinarith
  exact (Finset.card_le_card hs).trans (by decide)

lemma sheet_mass {ψ σ : ℝ} (hω : π/2 ≤ ω) (hπ : ω ≤ π)
    (hψ : |ψ| ≤ 2*ω) (hσ : |σ| = 1) :
    Integrable (fun v => |v.2|) (sheet ω ψ σ) ∧
      (∫ v, |v.2| ∂sheet ω ψ σ) ≤ 19 := by
  have hp : 0 < ω := by linarith [pi_pos]
  obtain ⟨hi,hm⟩ := mass (ω:=ω) ⟨hp,hπ⟩ ψ
  have hj : IntegrableOn ((fun v : ℝ × ℝ => |v.2|) ∘ graph ω ψ σ) (Ioi (0:ℝ)) := by
    simpa only [IntegrableOn,Function.comp_def,graph,abs_mul,hσ,one_mul] using hi.abs
  obtain ⟨hh,he⟩ := sheet_eq (continuous_snd.abs.stronglyMeasurable) hj
  refine ⟨hh,?_⟩
  rw [he]
  simp only [atom,graph,abs_mul,hσ,one_mul,Finset.sum_const,Finset.card_univ,
    Fintype.card_coe,nsmul_eq_mul,mul_one]
  have hh' : ((illuminated ω ψ).card:ℝ) ≤ 3 := by exact_mod_cast illuminated_card hω hψ
  have hh'' : 2/ω*(4*π) ≤ 16 := by
    rw [div_mul_eq_mul_div,div_le_iff₀ hp]
    linarith
  linarith

lemma angles_mass {δ α β : ℝ} (hd : δ ∈ Ioc (0:ℝ) (π/2))
    (ha : α ∈ Ioo (0:ℝ) (π-δ)) (hb : β ∈ Ioo (0:ℝ) (π-δ)) :
    Integrable (fun v => |v.2|) (angles δ α β) ∧
      (∫ v, |v.2| ∂angles δ α β) ≤ 38 := by
  have hu : π/2 ≤ π-δ := by linarith [hd.2]
  have hv : π-δ ≤ π := sub_le_self _ hd.1.le
  obtain ⟨hi,he⟩ := sheet_mass (ψ:=α-β) (σ:=1) hu hv
    (by rw [abs_le]; constructor <;> linarith [ha.1,hb.1,ha.2,hb.2]) (by simp)
  obtain ⟨hj,hf⟩ := sheet_mass (ψ:=α+β) (σ:=-1) hu hv
    (by rw [abs_le]; constructor <;> linarith [ha.1,hb.1,ha.2,hb.2]) (by simp)
  refine ⟨hi.add_measure hj,?_⟩
  rw [angles,integral_add_measure hi hj]
  linarith

end Polygon.CornerRate.Sector.Radial
