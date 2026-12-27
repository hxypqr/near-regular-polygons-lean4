import Polygon.CornerRateKernelWeak
import Polygon.CornerRateKernelExpansion

/-! Derive the semigroup splitting on the diagonal. A spectral
comparison moves time between the rows. Let the second time tend
to zero, then use continuity to pass from almost every space point
to the desired diagonal value. -/

noncomputable section
namespace Polygon.CornerRate.Kernel
open Set MeasureTheory Filter Topology Real Tail.Physical
open scoped RealInnerProductSpace

variable {K : Body}

def Good (F : Flow K) (x : Plane) : Prop :=
  ∀ j, ∀ t : ℝ, 0 < t →
    ⟪e K j, embed K (F.row t x)⟫ = exp (-t * eigen K j) * e K j x

lemma shift (F : Flow K) {x y : Plane} (hx : Good F x) (hy : Good F y)
    {t r : ℝ} (ht : 0 < t) (hr : 0 < r) :
    ⟪embed K (F.row t x),embed K (F.row r y)⟫ =
      ⟪embed K (F.row (t/2) x),embed K (F.row (t/2+r) y)⟫ := by
  rw [← (mass_parseval _ _).tsum_eq,← (mass_parseval _ _).tsum_eq]
  apply tsum_congr
  intro i
  rw [hx _ _ ht,hy _ _ hr,hx _ _ (half_pos ht),hy _ _ (by positivity),
    mul_mul_mul_comm (exp _) _ (exp _),mul_mul_mul_comm (exp (-(t/2)*_)) _ (exp _),
    ← exp_add,← exp_add]
  congr 2
  ring

lemma half_identity (F : Flow K) {x : Plane} (hx : Good F x) {t : ℝ} (ht : 0 < t) :
    (⇑(embed K (F.row t x))) =ᵐ[volume]
      fun y => ⟪embed K (F.row (t/2) x),embed K (F.row (t/2) y)⟫ := by
  filter_upwards [F.initial (F.row t x),F.weakHeat (F.row (t/2) x),F.coefficients]
    with y hi hd hy
  have hc := (hd _ (half_pos ht)).continuousAt
  have hl : Tendsto (fun r => t/2+r) (𝓝[>] (0:ℝ)) (𝓝 (t/2)) := by
    simpa only [add_zero] using
      (tendsto_const_nhds (x := t/2)).add
        (show Tendsto (fun r => r) (𝓝[>] (0:ℝ)) (𝓝 0) from nhdsWithin_le_nhds)
  apply tendsto_nhds_unique hi
  refine (hc.tendsto.comp hl).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
  exact (shift F hx hy ht hr).symm

theorem diagonal_series (F : Flow K) {x : Plane} (hx : Good F x)
    {t : ℝ} (ht : 0 < t) :
    HasSum (fun j => term K t j x)
      ⟪embed K (F.row (t/2) x),embed K (F.row (t/2) x)⟫ := by
  refine (mass_parseval _ _).congr_fun fun i => ?_
  rw [hx i _ (half_pos ht),term,mul_mul_mul_comm,← exp_add,
    show -(t/2)*eigen K i + -(t/2)*eigen K i = -t*eigen K i by ring,sq]

end Polygon.CornerRate.Kernel
