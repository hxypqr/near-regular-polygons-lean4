import Polygon.CapacityMultiplier
import Polygon.CapacityDirichlet

/-! Leibniz's rule on the actual completion of the smooth test pairs.
It applies to nested domains when the cutoff is supported in the
smaller one. -/
noncomputable section
namespace Polygon.Capacity.Dirichlet
open MeasureTheory Filter Set Strict

variable {f u : Plane → ℝ} {A K : Body}

lemma smooth_mul (hf : Trials.Smooth f) (hu : Trials.Smooth u) : Trials.Smooth (f*u) :=
  ⟨hf.cd.mul hu.cd,hf.cp.mul_right⟩

lemma grad_mul (hf : Trials.Smooth f) (hu : Trials.Smooth u) (x : Plane) :
    grad (f*u) x = f x • grad u x + u x • grad f x := by
  unfold grad
  rw [fderiv_mul (hf.cd.differentiable (by simp) x) (hu.cd.differentiable (by simp) x),
    map_add,map_smul,map_smul]

namespace Multiplier

variable (M : Multiplier f)

def act : Strict.Pair →L[ℝ] Strict.Pair :=
  let a := ContinuousLinearMap.fst ℝ Strict.Scalar Strict.Vector
  let b := ContinuousLinearMap.snd ℝ Strict.Scalar Strict.Vector
  (M.scalar.comp a).prod (M.vector.comp b + M.deriv.comp a)

lemma act_eq (z : Strict.Pair) :
    M.act z = (M.scalar z.1,M.vector z.2 + M.deriv z.1) := rfl

lemma act_test (hf : Trials.Smooth f) (hu : Trials.Smooth u) :
    M.act (pair hu) = pair (smooth_mul hf hu) := by
  rw [act_eq]
  apply Prod.ext
  · change M.scalar ((scalar_mem hu).toLp u) = (scalar_mem (smooth_mul hf hu)).toLp _
    apply Lp.ext
    filter_upwards [M.scalar_eq ((scalar_mem hu).toLp _),(scalar_mem hu).coeFn_toLp,
      (scalar_mem (smooth_mul hf hu)).coeFn_toLp] with x h₁ h₂ h₃
    rw [h₁,h₂,h₃,Pi.mul_apply]
  change M.vector ((vector_mem hu).toLp _) + M.deriv ((scalar_mem hu).toLp _) =
    (vector_mem (smooth_mul hf hu)).toLp _
  apply Lp.ext
  filter_upwards [Lp.coeFn_add (M.vector ((vector_mem hu).toLp _)) (M.deriv ((scalar_mem hu).toLp _)),
    M.vector_eq ((vector_mem hu).toLp _),M.deriv_eq ((scalar_mem hu).toLp _),
    (vector_mem hu).coeFn_toLp,(scalar_mem hu).coeFn_toLp,
    (vector_mem (smooth_mul hf hu)).coeFn_toLp] with x h₁ h₂ h₃ h₄ h₅ h₆
  rw [h₁,Pi.add_apply,h₂,h₃,h₄,h₅,h₆,grad_mul hf hu]

lemma maps (hf : Trials.Smooth f) (hs : tsupport f ∩ interior A.pts ⊆ interior K.pts)
    {z : Strict.Pair} (hz : z ∈ H0 A) : M.act z ∈ H0 K := by
  have hc := (Strict.tests K).isClosed_topologicalClosure.preimage M.act.continuous
  refine closure_minimal (s := (Strict.tests A : Set Strict.Pair)) ?_ hc hz
  rintro _ ⟨u,hu,ht,rfl⟩
  apply (Strict.tests K).le_topologicalClosure
  refine ⟨_,smooth_mul hf hu,?_,(M.act_test hf hu).symm⟩
  exact fun x hx => hs ⟨tsupport_mul_subset_left hx,ht (tsupport_mul_subset_right hx)⟩

lemma preserves (hf : Trials.Smooth f) {z : Strict.Pair} (hz : z ∈ H0 K) :
    M.act z ∈ H0 K := M.maps hf inter_subset_right hz

def mult (hf : Trials.Smooth f) (A : Body) : space A →ₗ[ℝ] space A :=
  let T := (ContinuousLinearMap.snd ℝ Strict.Scalar Strict.Vector).comp (M.act.comp (realize A))
  T.toLinearMap.codRestrict (space A) (fun w => ⟨_,M.preserves hf (pair_mem w)⟩)

theorem mult_pair (hf : Trials.Smooth f) (w : space A) :
    realize A (M.mult hf A w) = M.act (realize A w) := by
  apply Prod.ext
  · exact inclusion_eq _ (M.preserves hf (pair_mem w))
  rfl

theorem mult_domain (hf : Trials.Smooth f) {w : space A} (hw : w ∈ domain A K) :
    M.mult hf A w ∈ domain A K := by
  change realize A _ ∈ H0 K
  rw [M.mult_pair]
  exact M.preserves hf hw

end Multiplier
end Polygon.Capacity.Dirichlet
