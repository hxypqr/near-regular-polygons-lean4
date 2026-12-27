import Polygon.OrbitWordParamConeLineRoute
import Polygon.OrbitRouteTimedTest

/-! # A varying geometric length cannot be stationary at positive unequal frequencies -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Real Set Filter Topology OrbitMark OrbitFactor Shear Shear.Billiard Angular
open Cone Cone.Slab.Slice
variable {n k : ℕ} [NeZero n] {a b y d : Plane} {p q : ℝ}


lemma imbalance_unit (y a b : Plane) (p q : ℝ) :
    imbalance (y,a,b,p,q) = p • unitDir (y-a) + q • unitDir (y-b) := by
  simp only [imbalance,p₁,p₂,unitDir,smul_smul,dist_eq_norm,div_eq_mul_inv]

theorem weighted_direction (ha : y ≠ a) (hb : y ≠ b)
    (hd : deriv (fun t : ℝ => broken a b (y+t • d)) 0 ≠ 0)
    (hp : 0 < p) (hq : 0 < q) :
    ∃ v : Plane, Good v (y,a,b,p,q) := by
  have hu : unitDir (y-a) + unitDir (y-b) ≠ 0 := by
    intro he
    apply hd
    unfold broken
    refine ((dist_first ha d).add (dist_first hb d)).deriv.trans ?_
    rw [← inner_add_left,he,inner_zero_left]
  have hm : imbalance (y,a,b,p,q) ≠ 0 := by
    rw [imbalance_unit]
    intro he
    have hx := congrArg norm (eq_neg_of_add_eq_zero_left he)
    rw [norm_neg,norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
      abs_of_pos hp,abs_of_pos hq,unit_norm (sub_ne_zero.mpr ha),
      unit_norm (sub_ne_zero.mpr hb),mul_one,mul_one] at hx
    subst q
    rw [← smul_add] at he
    exact (smul_ne_zero hp.ne' hu) he
  exact ⟨_,ha,hb,hp.ne',hq.ne',fun he => hm (inner_self_eq_zero.mp he)⟩

end Polygon.Transfer.NormalForm.Sectors
