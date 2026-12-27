import Polygon.CapacityStrictGradient
import Polygon.CapacityMultiplier

/-! Directional integration by parts survives closure of the smooth
test pairs. This characterizes the gradient field by integration
against scalar tests along either coordinate axis. -/
noncomputable section
namespace Polygon.Capacity.Dirichlet
open Strict MeasureTheory Filter Set
open scoped Topology NNReal RealInnerProductSpace

variable {A : Body} {z : Strict.Pair} {u g : Plane → ℝ} {i : Fin 2}

lemma axial_test (hg : Trials.Smooth g) (i : Fin 2) :
    ∃ V : Strict.Vector, ∀ᵐ x ∂volume, V x = g x • axis i := by
  have ht : MemLp (fun x => g x • axis i) 2 volume :=
    (hg.cd.continuous.smul continuous_const).memLp_of_hasCompactSupport
      (hg.cp.smul_right)
  exact ⟨ht.toLp _,ht.coeFn_toLp⟩

lemma axial_pair (v : Strict.Vector) {V : Strict.Vector}
    (hV : ∀ᵐ x ∂volume, V x = g x • axis i) :
    ⟪v,V⟫ = ∫ x, g x * ⟪v x,axis i⟫ := by
  rw [L2.inner_def]
  exact integral_congr_ae (hV.mono fun x hx => by dsimp only; rw [hx,real_inner_smul_right])

lemma axial_smooth (hu : Trials.Smooth u) (hg : Trials.Smooth g) {V : Strict.Vector}
    (hV : ∀ᵐ x ∂volume, V x = g x • axis i) :
    ⟪(pair hu).2,V⟫ = -⟪(pair hu).1,(pair (D_smooth hg i)).1⟫ := by
  obtain ⟨L,hL⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hu.cp hu.cd (by simp)
  obtain ⟨M,hM⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hg.cp hg.cd (by simp)
  have hi := LipschitzWith.integral_lineDeriv_mul_eq (μ := volume) hL hM hg.cp (axis i)
  rw [axial_pair _ hV,mass_inner]
  calc
    _ = ∫ x, lineDeriv ℝ u x (axis i) * g x := by
      apply integral_congr_ae
      have hm : ∀ᵐ x ∂volume, (pair hu).2 x = grad u x := (vector_mem hu).coeFn_toLp
      filter_upwards [hm] with x hx
      rw [hx,← InnerProductSpace.toDual_apply_apply,grad,LinearIsometryEquiv.apply_symm_apply,
        (hu.cd.differentiable (by simp) x).lineDeriv_eq_fderiv,mul_comm]
    _ = _ := by
      rw [hi,← integral_neg]
      apply integral_congr_ae
      filter_upwards with x
      rw [(hg.cd.differentiable (by simp) x).lineDeriv_eq_fderiv,map_neg,neg_mul,mul_comm,D]

lemma axial_weak (hz : z ∈ Strict.H0 A) (hg : Trials.Smooth g) {V : Strict.Vector}
    (hV : ∀ᵐ x ∂volume, V x = g x • axis i) :
    ⟪z.2,V⟫ = -⟪z.1,(pair (D_smooth hg i)).1⟫ := by
  have hc : IsClosed {w : Strict.Pair | ⟪w.2,V⟫ = -⟪w.1,(pair (D_smooth hg i)).1⟫} :=
    isClosed_eq (by fun_prop) (by fun_prop)
  refine closure_minimal (s := (Strict.tests A : Set Strict.Pair)) ?_ hc hz
  rintro _ ⟨v,hv,_,rfl⟩
  exact axial_smooth hv hg hV

end Polygon.Capacity.Dirichlet
