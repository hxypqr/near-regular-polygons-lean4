import Polygon.OrbitWordParamConeMoving

/-! # The moving aperture formula specializes to the ordinary doubled cone kernel -/

noncomputable section
namespace Polygon.Transfer.NormalForm
open Real Filter Topology MeasureTheory Finset Hexagon.Packet OrbitMark

variable {m : ℕ}

open scoped ContDiff
namespace Cone
open Hexagon.Packet.Front

lemma blend_eq (u : Angle) (r s t : ℝ) :
    blend (fun v => sample (u,(r,s),v)) t =
      ↑((-2:ℝ) * Front.integral (A u) (B u) (κ u) (Front.offset r s t) /
        (4*π^2*κ u*√2) : ℝ) := by
  let c := -2 / (4*π^2*κ u*√2)
  let F := fun v => Front.weight v * angularFactor (A u) (B u) (κ u) (Front.offset r s t * v)
  have he (v : ℝ) : Front.weight v • sample (u,(r,s),v) t = ↑(c * F v) := by
    rw [Complex.real_smul,sample,←Complex.ofReal_mul]
    congr 1
    dsimp only [c,F,kernel]
    ring
  unfold blend
  simp_rw [he]
  rw [integral_complex_ofReal,integral_const_mul]
  congr 1
  change c * (∫ v in Set.Ioc (0:ℝ) 1, F v) = -2 * (∫ v in Set.Ioc (0:ℝ) 1, F v) / _
  unfold c
  ring

theorem Gate.moving_regular (g : Gate) (n : ℕ) (ψ r s h p : ℝ) (hr : 0 < r) (hs : 0 < s) :
    g.moving (wedge n,ψ) r s h p = g.normal n ψ r s h p := by
  have he (t : ℝ) : blend (fun v => sample ((wedge n,ψ),(r,s),v)) t =
      (2*√(r*s)) • (↑(after n ψ r s t):ℂ) := by
    rw [blend_eq,Complex.real_smul,←Complex.ofReal_mul]
    congr 1
    unfold after coefficient
    dsimp only [A,B,κ]
    rw [mul_assoc (2:ℝ) r s,Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
    have hp : √(r*s) ≠ 0 := by positivity
    field_simp
  unfold Gate.moving Gate.normal Gate.step weakStep response
  simp_rw [he,smul_mul_assoc,intervalIntegral.integral_smul,smul_neg]

end Cone

end Polygon.Transfer.NormalForm
