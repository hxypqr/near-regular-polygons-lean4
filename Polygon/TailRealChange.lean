import Polygon.TailCellLaw

/-! # The real integral identities on the reference fan -/
noncomputable section
namespace Polygon.Tail.Physical
open OrbitMark OrbitFactor Filter Topology ContinuousLinearMap
open scoped InnerProductSpace
variable {n : ℕ} [NeZero n] {R K : Body}

def energy (p : space n) (u v : H R) : ℝ :=
  ⟪v,u⟫_ℝ + ∑ i, increment (derivative R i 0) (derivative R i 1) p i u v

def mass (p : space n) (w t : M) : ℝ :=
  ⟪t,w⟫_ℝ + ∑ i, (jac p i - 1) * ⟪restrict i t, restrict i w⟫_ℝ

set_option maxHeartbeats 900000 in
lemma on_cell (p : space n) (i : Fin n) (u v : H R) (w t : M) :
    ⟪CX.realPart v,Fan.stiffness (block R i) i (Fan.chart n p) (CX.realPart u)⟫_ℂ =
      (increment (derivative R i 0) (derivative R i 1) p i u v : ℂ) ∧
    ⟪CX.realPart t,((Fan.det (Fan.chart n p) i - 1) • (block R i).mass)
      (CX.realPart w)⟫_ℂ = (((jac p i-1) * ⟪restrict i t,restrict i w⟫_ℝ : ℝ) : ℂ) :=
  @one_piece (H R) M (OnCell i) _
    (Submodule.innerProductSpace (Capacity.Dirichlet.domain R R))
    (Capacity.Dirichlet.domainComplete R R) _ _ _ _ _ _ n _
    (derivative R i 0) (derivative R i 1) (restrict i) p i u v w t

omit [NeZero n] in
lemma pair_sum {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (u v : F) (f : Fin n → Operators F) :
    ⟪v,(1 + ∑ i, f i : Operators F) u⟫_ℂ = ⟪v,u⟫_ℂ + ∑ i, ⟪v,f i u⟫_ℂ := by
  rw [add_apply,one_apply_eq_self,sum_apply,
    inner_add_right,inner_sum]

set_option maxHeartbeats 900000 in
lemma test (p : space n) (u v : H R) (w t : M) :
    ⟪CX.realPart v,(Fan.forms (block R) (Fan.chart n p)).1 (CX.realPart u)⟫_ℂ =
      (energy p u v : ℂ) ∧
    ⟪CX.realPart t,(Fan.forms (block R) (Fan.chart n p)).2 (CX.realPart w)⟫_ℂ =
      (mass p w t : ℂ) := by
  unfold Fan.forms energy mass
  dsimp only
  constructor
  · erw [pair_sum,CX.pairing,Complex.ofReal_add,Complex.ofReal_sum]
    exact congrArg (_ + ·) (Finset.sum_congr rfl fun i _ => (on_cell p i u v w t).1)
  · erw [pair_sum,CX.pairing,Complex.ofReal_add,Complex.ofReal_sum]
    exact congrArg (_ + ·) (Finset.sum_congr rfl fun i _ => (on_cell p i u v w t).2)

def RealChange (hn : 3 ≤ n) (hR : Regular n R) : Prop :=
  ∀ᶠ p in 𝓝 (0 : space n), ∃ P : H (body hn hR p) ≃L[ℝ] H R,
    ∀ u v, energy p (P u) (P v) = ⟪v,u⟫_ℝ ∧
      mass p (embed R (P u)) (embed R (P v)) =
        ⟪embed (body hn hR p) v,embed (body hn hR p) u⟫_ℝ

variable {hn : 3 ≤ n} {hR : Regular n R}

set_option maxHeartbeats 1200000 in
theorem RealChange.fan (h : RealChange hn hR) : FanChange hn hR := by
  filter_upwards [h] with p hp
  obtain ⟨P,hP⟩ := hp
  refine ⟨P,fun u v => ?_⟩
  have ht := test p (P u) (P v) (embed R (P u)) (embed R (P v))
  exact ⟨ht.1.trans (congrArg Complex.ofReal (hP u v).1),
    ht.2.trans (congrArg Complex.ofReal (hP u v).2)⟩

theorem RealChange.contours (h : RealChange hn hR) : Contours hn hR (Fan.chart n) :=
  h.fan.contours

theorem RealChange.estimates (h : RealChange hn hR) : Estimates hn hR :=
  h.contours.disks.estimates

end Polygon.Tail.Physical
