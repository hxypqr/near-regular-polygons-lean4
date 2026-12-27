import Mathlib

/-! # Newton interpolation at moving, possibly coincident nodes

Repeated divided differences are defined by integrals. Their joint
continuity does not require smooth motion of the interpolation nodes. -/
noncomputable section
namespace Polygon
namespace Transfer.Newton
open Real Filter Topology Finset Module MeasureTheory Metric
open scoped ContDiff

variable {A : Type} [TopologicalSpace A]

structure Family (A : Type) [TopologicalSpace A] where
  val : ℕ → A → ℝ → ℝ
  cont : ∀ k, Continuous (fun x : A × ℝ => val k x.1 x.2)
  diff : ∀ k a x, HasDerivAt (val k a) (val (k+1) a x) x

def initial {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) : Family A where
  val k _ := iteratedDeriv k f
  cont k := (hf.continuous_iteratedDeriv k (WithTop.coe_le_coe.mpr le_top)).comp continuous_snd
  diff k _ x := by
    rw [iteratedDeriv_succ]
    exact (hf.differentiable_iteratedDeriv k (WithTop.coe_lt_coe.mpr (ENat.coe_lt_top _)) x).hasDerivAt

namespace Family
variable (F : Family A) (z : A → ℝ)

def kernel (k : ℕ) (a : A) (x t : ℝ) :=
  t^k * F.val (k+1) a (z a + t*(x-z a))

lemma kernel_cont (hz : Continuous z) (k : ℕ) :
    Continuous (fun p : (A × ℝ) × ℝ => F.kernel z k p.1.1 p.1.2 p.2) := by
  refine (continuous_snd.pow k).mul ((F.cont (k+1)).comp
    (f := fun p : (A × ℝ) × ℝ => (p.1.1,z p.1.1 + p.2*(p.1.2-z p.1.1))) ?_)
  fun_prop

lemma kernel_diff (k : ℕ) (a : A) (x t : ℝ) :
    HasDerivAt (fun y => F.kernel z k a y t) (F.kernel z (k+1) a x t) x := by
  have h := ((F.diff (k+1) a _).comp x
    ((((hasDerivAt_id' x).sub_const (z a)).const_mul t).const_add (z a))).const_mul (t^k)
  convert h using 1 <;> first | rfl | (unfold kernel; ring)

lemma kernel_section (k : ℕ) (a : A) :
    Continuous (fun p : ℝ × ℝ => F.kernel z k a p.1 p.2) := by
  refine (continuous_snd.pow k).mul ((F.cont (k+1)).comp
    (f := fun p : ℝ × ℝ => (a,z a + p.2*(p.1-z a))) ?_)
  fun_prop

lemma integral_diff (k : ℕ) (a : A) (x : ℝ) :
    HasDerivAt (fun y => ∫ t in (0:ℝ)..1, F.kernel z k a y t)
      (∫ t in (0:ℝ)..1, F.kernel z (k+1) a x t) x := by
  have hC (l : ℕ) (y : ℝ) : Continuous (F.kernel z l a y) :=
    (F.kernel_section z l a).comp (continuous_const.prodMk continuous_id)
  obtain ⟨C,hC'⟩ := ((isCompact_closedBall x 1).prod (isCompact_uIcc (a := (0:ℝ)) (b := 1))).exists_bound_of_continuousOn (F.kernel_section z (k+1) a).continuousOn
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F.kernel z k a) (F' := F.kernel z (k+1) a) (bound := fun _ => C)
    (closedBall_mem_nhds x one_pos) (Eventually.of_forall fun y => (hC k y).aestronglyMeasurable)
    ((hC k x).intervalIntegrable _ _) (hC _ x).aestronglyMeasurable
    (Eventually.of_forall fun t ht y hy => hC' (y,t) ⟨hy,Set.uIoc_subset_uIcc ht⟩)
    intervalIntegrable_const
    (Eventually.of_forall fun t _ y _ => F.kernel_diff z k a y t)).2

def next (hz : Continuous z) : Family A where
  val k a x := ∫ t in (0:ℝ)..1, F.kernel z k a x t
  cont k := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun p : A × ℝ => F.kernel z k p.1 p.2) (F.kernel_cont z hz k) 0 1
  diff := F.integral_diff z

lemma step (hz : Continuous z) (a : A) (x : ℝ) :
    F.val 0 a x = F.val 0 a (z a) + (x-z a) * (F.next z hz).val 0 a x := by
  let D (t : ℝ) := (x-z a) * F.kernel z 0 a x t
  have hd (t : ℝ) : HasDerivAt (fun s => F.val 0 a (z a + s*(x-z a))) (D t) t := by
    have h := (F.diff 0 a _).comp t (((hasDerivAt_id' t).mul_const (x-z a)).const_add (z a))
    convert h using 1 <;> first | rfl | (unfold D kernel; ring)
  have hc : Continuous D := continuous_const.mul
    ((F.kernel_section z 0 a).comp (continuous_const.prodMk continuous_id))
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
    (hc.intervalIntegrable 0 1)
  simp only [D,intervalIntegral.integral_const_mul,one_mul,zero_mul,add_zero,add_sub_cancel] at he
  change _ = _ + (x-z a) * ∫ t in (0:ℝ)..1, F.kernel z 0 a x t
  rw [he]
  abel

end Family
end Transfer.Newton
end Polygon
