import Polygon.OrbitSpatialLoop

/-! An open path with n internal variables. A product of L² majorants
for its two endpoints per edge gives an L¹ majorant for the path. -/
noncomputable section
namespace Polygon.Hexagon.Packet.Spectral.Window
open MeasureTheory Filter Set

variable {n : ℕ} {F : Fin (n+1) → SpatialKernel}

def openPath (F : Fin (n+1) → SpatialKernel) (x z : Plane) (X : Fin n → Plane) : ℂ :=
  ∏ i, F i (Fin.cons (α:=fun _ => Plane) x X i) (Fin.snoc (α:=fun _ => Plane) X z i)

lemma openPath_meas (hF : ∀ i, Controlled (F i)) (x z : Plane) :
    Measurable (openPath F x z) := by
  have h₁ (i : Fin (n+1)) :
      Measurable (fun X : Fin n → Plane => Fin.cons (α:=fun _ => Plane) x X i) := by
    cases i using Fin.cases
    · simp
    · simp only [Fin.cons_succ]; exact measurable_pi_apply _
  have h₂ (i : Fin (n+1)) :
      Measurable (fun X : Fin n → Plane => Fin.snoc (α:=fun _ => Plane) X z i) := by
    cases i using Fin.lastCases
    · simp
    · simp only [Fin.snoc_castSucc]; exact measurable_pi_apply _
  exact Finset.measurable_prod _ fun i _ => (hF i).1.comp ((h₁ i).prodMk (h₂ i))

lemma openPath_integrable (hF : ∀ i, Controlled (F i)) (x z : Plane) :
    Integrable (openPath F x z) := by
  choose g h hg hh hb using fun i => (hF i).2
  let R (j : Fin n) (y : Plane) := g j.succ y * h j.castSucc y
  have hi : Integrable (fun X : Fin n → Plane => ∏ j, R j (X j)) :=
    Integrable.fintype_prod (f:=R) (μ:=fun _ => volume)
      (fun j => (hg j.succ).integrable_mul (hh j.castSucc))
  refine ((hi.const_mul (g 0 x)).mul_const (h (Fin.last n) z)).mono'
    (openPath_meas hF x z).aestronglyMeasurable (Eventually.of_forall fun X => ?_)
  rw [openPath,norm_prod]
  refine (Finset.prod_le_prod (fun _ _ => norm_nonneg _)
    (fun i _ => hb i (Fin.cons (α:=fun _ => Plane) x X i)
      (Fin.snoc (α:=fun _ => Plane) X z i))).trans_eq ?_
  rw [Finset.prod_mul_distrib,Fin.prod_univ_succ,Fin.prod_univ_castSucc
    (fun i => h i (Fin.snoc (α:=fun _ => Plane) X z i))]
  simp only [Fin.cons_zero,Fin.cons_succ,Fin.snoc_last,Fin.snoc_castSucc,R,
    Finset.prod_mul_distrib,mul_assoc]

lemma openPath_cons {F : Fin (n+2) → SpatialKernel} (x y z : Plane) (X : Fin n → Plane) :
    openPath F x z (Fin.cons (α:=fun _ => Plane) y X) =
      F 0 x y * openPath (Fin.tail F) y z X := by
  rw [openPath,Fin.prod_univ_succ]
  simp only [← Fin.cons_snoc_eq_snoc_cons,Fin.cons_zero,Fin.cons_succ,openPath,Fin.tail]

lemma pi_cons {f : (Fin (n+1) → Plane) → ℂ} (hf : Integrable f) :
    (∫ X, f X) = ∫ x, ∫ X : Fin n → Plane, f (Fin.cons (α:=fun _ => Plane) x X) := by
  have h := (volume_preserving_piFinSuccAbove (fun _ : Fin (n+1) => Plane) 0).symm
  have hi := (h.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).mpr hf
  rw [← h.integral_comp']
  refine (integral_prod _ hi).trans ?_
  simp only [Function.comp_apply,MeasurableEquiv.piFinSuccAbove_symm_apply,
    Fin.insertNthEquiv,Fin.insertNth_zero,Equiv.coe_fn_mk,Fin.zero_succAbove,cast_eq]

end Polygon.Hexagon.Packet.Spectral.Window
