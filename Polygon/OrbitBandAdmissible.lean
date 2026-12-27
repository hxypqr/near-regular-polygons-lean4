import Polygon.OrbitBandAngular
import Polygon.OrbitShearArrangement

/-! # Regularity of ordered diffraction products -/
noncomputable section
namespace Polygon.Transfer.Shear
open Real Set Filter Topology OrbitMark OrbitMark.Closing OrbitMark.Closing.CyclicArms
variable {n m r : ℕ} [NeZero n] [NeZero r]

lemma argument_analytic {a : ℝ → ℝ} (ha : AnalyticOnNhd ℝ a univ)
    (n : ℕ) (c f v : Bool) :
    AnalyticOnNhd ℝ (fun t => 2*π/n*xArg n c f v (units n (a t))) univ ∧
    AnalyticOnNhd ℝ (fun t => 2*π/n*yArg n c f v (units n (a t))) univ := by
  have h : AnalyticOnNhd ℝ (fun t => units n (a t)) univ := by
    simp only [units,div_eq_mul_inv]
    exact ha.mul analyticOnNhd_const
  constructor <;> apply AnalyticOnNhd.mul analyticOnNhd_const <;>
    simp only [xArg,yArg,depart,arrive] <;> split_ifs <;>
    first | exact h | exact h.add analyticOnNhd_const | exact h.sub analyticOnNhd_const
          | exact (h.sub analyticOnNhd_const).add analyticOnNhd_const
          | exact (h.add analyticOnNhd_const).sub analyticOnNhd_const

def angles (p : ℕ → ℝ) : Fin m → ℝ := fun i => p i.val

namespace Order
variable (O : Order n r (Fin m)) (c : Fin m → Bool)

def Admissible (p : Fin m → ℝ) :=
  ∀ e : Fin m × Fin m, O.cyclic.pos e.1 + 1 = O.cyclic.pos e.2 →
    SafeJoint n (2*π/n*O.y c p e.1) (2*π/n*O.x c p e.2)

omit [NeZero n] [NeZero r] in
theorem separate_x (i : Fin m) :
    Separate m (fun p => 2*π/n*O.x c (angles p) i) :=
  fun k hk p => (argument_analytic (Separate.coord i.val m k hk p) n (c i)
    (mirrorFlag (O.symm i)) (O.rev i)).1

omit [NeZero n] [NeZero r] in
theorem separate_y (i : Fin m) :
    Separate m (fun p => 2*π/n*O.y c (angles p) i) :=
  fun k hk p => (argument_analytic (Separate.coord i.val m k hk p) n (c i)
    (mirrorFlag (O.symm i)) (O.rev i)).2

omit [NeZero n] in
theorem avoids : Avoids (fun p => O.Admissible c (angles p)) m := by
  intro k hk p hp
  apply eventually_all.mpr
  intro e
  by_cases he : O.cyclic.pos e.1 + 1 = O.cyclic.pos e.2
  · exact ((O.separate_y c e.1).safe n (O.separate_x c e.2) k hk p (hp e he)).mono
      fun _ ht _ => ht
  · exact Eventually.of_forall fun _ h => (he h).elim

omit [NeZero n] in
theorem clear_product (hn : 5 ≤ n) {p : ℕ → ℝ} (hp : O.Admissible c (angles p))
    {k : ℕ} (hk : k < m) :
    ClearAt (p k) (fun t (_ : Unit) => ∏ e, O.factor c (angles (Function.update p k t)) e) := by
  apply ClearAt.prod Finset.univ (f := fun e t (_ : Unit) =>
    O.factor c (angles (Function.update p k t)) e)
  intro e _
  by_cases he : O.cyclic.pos e.1 + 1 = O.cyclic.pos e.2
  · have h := hp e he
    rw [← Function.update_eq_self k p] at h
    simp only [factor,if_pos he]
    exact (ClearAt.diffraction_weight hn (O.separate_y c e.1 k hk p)
      (O.separate_x c e.2 k hk p) h).neg
  · simp only [factor,if_neg he]
    exact ClearAt.const _

end Order
end Polygon.Transfer.Shear
