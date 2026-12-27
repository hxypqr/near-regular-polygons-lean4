import Polygon.OrbitWordParamConeRadialPhysical
import Polygon.OrbitWordParamConeRadialDistance

/-! # A measure on chord coordinates and their real coefficients -/

noncomputable section
namespace Polygon.CornerRate.Sector.Radial
open Real MeasureTheory Filter Topology Set
open Angle.Sommerfeld
variable {ω r s a : ℝ}

open Transfer.NormalForm.Cone Slab

def atom (ω ψ σ : ℝ) (j : illuminated ω ψ) := (-cos (ψ+2*(j.val:ℝ)*ω),σ)

def graph (ω ψ σ u : ℝ) := (cosh u,σ * weight ω ψ u)

def sheet (ω ψ σ : ℝ) : Measure (ℝ × ℝ) :=
  Measure.map (atom ω ψ σ) Measure.count +
    Measure.map (graph ω ψ σ) (volume.restrict (Ioi (0:ℝ)))

def angles (δ α β : ℝ) :=
  sheet (π-δ) (α-β) 1 + sheet (π-δ) (α+β) (-1)

instance sheet_sFinite (ω ψ σ : ℝ) : SFinite (sheet ω ψ σ) := by
  unfold sheet
  infer_instance

instance angles_sFinite (δ α β : ℝ) : SFinite (angles δ α β) := by
  unfold angles
  infer_instance

lemma atom_meas (ω ψ σ : ℝ) : Measurable (atom ω ψ σ) := measurable_of_countable _

lemma graph_meas (ω ψ σ : ℝ) : Measurable (graph ω ψ σ) :=
  continuous_cosh.measurable.prodMk (measurable_const.mul (weight_meas ω ψ))

lemma sheet_support (ω ψ σ : ℝ) : ∀ᵐ v ∂sheet ω ψ σ, -1 ≤ v.1 := by
  rw [sheet,ae_add_measure_iff]
  have hm : MeasurableSet {v : ℝ × ℝ | -1 ≤ v.1} :=
    measurableSet_le measurable_const measurable_fst
  refine ⟨(ae_map_iff (atom_meas _ _ _).aemeasurable hm).mpr ?_,
    (ae_map_iff (graph_meas _ _ _).aemeasurable hm).mpr ?_⟩
  · filter_upwards with j
    exact neg_le_neg (cos_le_one _)
  filter_upwards with u
  exact (show (-1:ℝ) ≤ 1 by norm_num).trans (one_le_cosh _)

lemma angles_support (δ α β : ℝ) : ∀ᵐ v ∂angles δ α β, -1 ≤ v.1 :=
  ae_add_measure_iff.mpr ⟨sheet_support ..,sheet_support ..⟩

lemma sheet_eq {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {ψ σ : ℝ} {f : ℝ × ℝ → E} (hm : StronglyMeasurable f)
    (hi : IntegrableOn (f ∘ graph ω ψ σ) (Ioi (0:ℝ))) :
    Integrable f (sheet ω ψ σ) ∧
    (∫ v, f v ∂sheet ω ψ σ) =
      (∑ j : illuminated ω ψ, f (atom ω ψ σ j)) +
      ∫ u in Ioi (0:ℝ), f (graph ω ψ σ u) := by
  have ha : Integrable f (Measure.map (atom ω ψ σ) Measure.count) := by
    rw [integrable_map_measure hm.aestronglyMeasurable (atom_meas _ _ _).aemeasurable]
    exact Integrable.of_finite
  have hb : Integrable f (Measure.map (graph ω ψ σ) (volume.restrict (Ioi (0:ℝ)))) :=
    (integrable_map_measure hm.aestronglyMeasurable (graph_meas _ _ _).aemeasurable).mpr hi
  refine ⟨ha.add_measure hb,?_⟩
  rw [sheet,integral_add_measure ha hb,
    integral_map (atom_meas _ _ _).aemeasurable hm.aestronglyMeasurable,
    integral_map (graph_meas _ _ _).aemeasurable hm.aestronglyMeasurable,integral_count]

end Polygon.CornerRate.Sector.Radial
