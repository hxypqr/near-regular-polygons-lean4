import Polygon.OrbitHexPhysicalDistance
import Polygon.OrbitHexPhysicalCircuit

/-! The actual first variations, evaluated by differentiating the squares
of the three auxiliary developed lengths. -/
noncomputable section
namespace Polygon.Hexagon.Physical
open Real OrbitMark Transfer

variable {b : ℕ}

private theorem contSMul (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    ContinuousSMul ℝ E := inferInstance

local instance : ContinuousSMul ℝ (space 6) := contSMul _

set_option maxHeartbeats 600000

def diff (F : space 6 → ℝ) (L : ℝ) : space 6 →L[ℝ] ℝ :=
  (2 * L)⁻¹ • fderiv ℝ (fun x => F x ^ 2) 0

def row (b : ℕ) (o : Bool) : space 6 →ₗ[ℝ] ℝ :=
  (diff (arm 0 1 (aux01 17)) (√(radicand 17)) +
   diff (arm 1 2 (aux12 24)) (√(radicand 24)) +
   diff (lastArm b o) (√3*√(radicand b))).toLinearMap

lemma hasDiff (p : Leg 6) {L : ℝ} (hl : p.length 0 = L) :
    HasFDerivAt p.length (diff p.length L) 0 := by
  subst L
  have hf := ((p.smooth (by decide)).differentiableAt (by norm_num)).hasFDerivAt
  have hp : 0 < p.length 0 := norm_pos_iff.mpr (sub_ne_zero.mpr p.nonzero)
  have h₂ := (hf.pow 2).fderiv
  rw [diff,h₂,nsmul_eq_mul,Nat.cast_ofNat,show (2:ℕ)-1 = 1 by decide,pow_one,
    inv_smul_smul₀ (show 2*p.length 0 ≠ 0 by positivity)]
  exact hf

lemma total_arms (hb : 0 < b) (o : Bool) :
    totalLength (legs hb o) =
      ((leg01 (by decide : 0 < 17)).length + (leg12 (by decide : 0 < 24)).length) +
        (leg20 hb o).length := by
  funext x
  simp [totalLength,Fin.sum_univ_succ,legs,add_assoc]

theorem derivative (hb : 0 < b) (o : Bool) :
    (fderiv ℝ (totalLength (legs hb o)) 0).toLinearMap = row b o := by
  have h₀ := hasDiff _ (L01 (by decide : 0 < 17))
  have h₁ := hasDiff _ (L12 (by decide : 0 < 24))
  have h₂ := hasDiff _ (L20 hb o)
  rw [total_arms,((h₀.add h₁).add h₂).fderiv,row,
    side01 (by decide : 0 < 17),side12 (by decide : 0 < 24),side20 hb]

theorem variation {P : Hexagon.Pair 6} (hb : 0 < b) (hm : Matches hb P) (o : Bool) :
    P.ξ o = row b o := by
  change (fderiv ℝ (totalLength (P.rep o).legs) 0).toLinearMap = _
  rw [hm]
  exact derivative hb o

theorem length {P : Hexagon.Pair 6} (hb : 0 < b) (hm : Matches hb P) :
    P.family.L = √(radicand 17) + √(radicand 24) + √3*√(radicand b) := by
  have h : totalLength (P.rep true).legs 0 = P.family.L := P.family.common _
  rw [← h,hm]
  exact legs_length hb true

end Polygon.Hexagon.Physical

