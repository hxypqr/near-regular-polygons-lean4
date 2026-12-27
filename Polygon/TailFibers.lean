import Polygon.TailTrace
import Polygon.TailContour

/-! Pointwise trace pairing on the two resolvent lines. -/
noncomputable section
namespace Polygon.Tail

abbrev Fiber := BoundedContinuousFunction ℝ HS
abbrev Fibers := Fiber × Fiber

def singlePair (X Y : Fiber) : Profile :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun s => tracePair (X s) (Y s))
    ((tracePair.continuous.comp X.continuous).clm_apply Y.continuous) (‖X‖ * ‖Y‖)
    (fun s => (tracePair_bound _ _).trans (mul_le_mul (X.norm_coe_le_norm s)
      (Y.norm_coe_le_norm s) (norm_nonneg _) (norm_nonneg _)))

lemma singlePair_apply (X Y : Fiber) (s : ℝ) : singlePair X Y s = tracePair (X s) (Y s) := rfl

lemma singlePair_bound (X Y : Fiber) : ‖singlePair X Y‖ ≤ ‖X‖ * ‖Y‖ := by
  apply BoundedContinuousFunction.norm_le_of_nonempty.mpr
  exact fun s => (tracePair_bound (X s) (Y s)).trans (mul_le_mul (X.norm_coe_le_norm s)
      (Y.norm_coe_le_norm s) (norm_nonneg _) (norm_nonneg _))

def paired : Fibers →ₗ[ℂ] Fibers →ₗ[ℂ] Rays where
  toFun X :=
    { toFun := fun Y => (singlePair X.1 Y.1,singlePair X.2 Y.2)
      map_add' := by
        intro Y Z
        ext s <;> simp [singlePair_apply]
      map_smul' := by
        intro c Y
        ext s <;> simp [singlePair_apply] }
  map_add' := by
    intro X Y
    ext Z s <;> simp [singlePair_apply]
  map_smul' := by
    intro c X
    ext Z s <;> simp [singlePair_apply]

lemma paired_bound (X Y : Fibers) : ‖paired X Y‖ ≤ 1 * ‖X‖ * ‖Y‖ := by
  rw [one_mul,Prod.norm_def,Prod.norm_def X,Prod.norm_def Y]
  exact max_le ((singlePair_bound X.1 Y.1).trans
    (mul_le_mul (le_max_left _ _) (le_max_left _ _) (norm_nonneg _)
      (le_max_of_le_left (norm_nonneg _))))
    ((singlePair_bound X.2 Y.2).trans
    (mul_le_mul (le_max_right _ _) (le_max_right _ _) (norm_nonneg _)
      (le_max_of_le_left (norm_nonneg _))))

def pairedTrace : Fibers →L[ℂ] Fibers →L[ℂ] Rays := paired.mkContinuous₂ 1 paired_bound

lemma pairedTrace_bound : ‖pairedTrace‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro X
  exact ContinuousLinearMap.opNorm_le_bound _ (by positivity) (paired_bound X)

end Polygon.Tail
