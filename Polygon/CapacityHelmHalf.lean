import Polygon.BridgePointKernel
import Polygon.Contact

/-! The projection maximum of a pinned bridge bounds the diagonal
by the square of the distance to any point outside the domain. -/

noncomputable section
namespace Polygon.CornerRate.Kernel
open Set MeasureTheory Filter Topology Real Metric Tangential Construction Erosion
open scoped RealInnerProductSpace
attribute [local instance] Construction.realSpace Construction.realBorel pathSpace pathBorel

lemma unit_direction {v : Plane} (hv : ‖v‖ = 1) : ∃ θ : ℝ, v = Tangential.ray 1 θ := by
  let z : ℂ := ⟨v 0,v 1⟩
  have hz : ‖z‖ = 1 := by
    rw [← hv,← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
      Complex.sq_norm,Complex.normSq_apply,EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_two]
    change v 0 * v 0 + v 1 * v 1 = v 0 ^ 2 + v 1 ^ 2
    ring
  have hne : z ≠ 0 := norm_ne_zero_iff.mp (hz.trans_ne one_ne_zero)
  refine ⟨z.arg,?_⟩
  ext i
  fin_cases i <;> simp [Tangential.ray,Complex.cos_arg hne,Complex.sin_arg,z,hz]

theorem diagonal_distance {K : Body} {x y : Plane} (hx : x ∈ interior K.pts)
    (hy : y ∉ interior K.pts) :
    killed K 1 x x ≤ dist x y ^ 2 := by
  let L := standardLaw heat_diagonal
  haveI := standard_raw.gaussian.isProbabilityMeasure
  obtain ⟨v,hv,hs⟩ := Contact.supporting hy
  obtain ⟨θ,hθ⟩ := unit_direction hv
  have hd : 0 < dist x y := dist_pos.mpr (fun he => hy (he ▸ hx))
  let r := dist x y / √2
  have hr : 0 < r := div_pos hd (by positivity)
  have h₀ : ∀ ω, IsCompact (L.path ω) := (standardMotion heat_diagonal).compact
  let S := {ω | r < support (L.path ω) θ}
  have hm : MeasurableSet S := measurableSet_lt measurable_const (support_measurable h₀ θ)
  have hu : survives K 1 x x ⊆ Sᶜ := by
    intro ω hh
    obtain ⟨z,hz,he,_⟩ := support_max (h₀ ω) ⟨_,L.origin ω⟩ θ
    change z ∈ Set.range (pin (planar ω)) at hz
    obtain ⟨u,rfl⟩ := hz
    have hp := hh u
    rw [sub_self,smul_zero,add_zero,mul_one] at hp
    have ht := hs _ (interior_subset hp)
    rw [inner_add_right,real_inner_smul_right] at ht
    have hb := Contact.bound v (y-x) hv
    rw [inner_sub_right,← dist_eq_norm, dist_comm] at hb
    rw [hθ,Contact.ray_inner,Contact.ray_inner,Contact.ray_inner,he] at ht
    rw [hθ,Contact.ray_inner,Contact.ray_inner] at hb
    change ¬ r < support (L.path ω) θ
    refine not_lt.mpr ((le_div_iff₀ (by positivity : 0 < √(2:ℝ))).mpr ?_)
    linarith
  have hprob := measureReal_mono hu (measure_ne_top standard _)
  have hs' : standard.real S = exp (-2*r^2) := standardProjection heat_diagonal θ r hr
  rw [probReal_compl_eq_one_sub hm,hs'] at hprob
  have hr' : -2*r^2 = -(dist x y ^ 2) := by
    unfold r
    rw [div_pow,sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    ring
  rw [hr'] at hprob
  have hp : standard.real (survives K 1 x x) ≤ dist x y ^ 2 := by
    linarith [add_one_le_exp (-(dist x y ^ 2))]
  simp only [killed,dist_self,zero_pow (by decide : 2 ≠ 0),neg_zero,zero_div,exp_zero,mul_one]
  exact (mul_le_of_le_one_left measureReal_nonneg ((div_le_one (by positivity)).mpr
    (by linarith [pi_gt_three]))).trans hp

end Polygon.CornerRate.Kernel
