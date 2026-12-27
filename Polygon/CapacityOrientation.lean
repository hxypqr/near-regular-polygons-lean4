import Polygon.CapacityEnergyModes

/-! # Orienting the mass of the ground mode

The Hilbert eigenbasis is only unique up to orthogonal changes on every
eigenspace. We fix the sign by requiring the ground integral over the
physical domain to be nonnegative. -/
noncomputable section
namespace Polygon.Capacity.Dirichlet
open MeasureTheory
open scoped RealInnerProductSpace

variable {A P K : Body}

namespace Basis

def oppositeBasis {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (B : HilbertBasis ℕ ℝ V) : HilbertBasis ℕ ℝ V :=
  HilbertBasis.ofRepr ((LinearIsometryEquiv.neg ℝ).trans B.repr)

lemma oppositeBasis_apply {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (B : HilbertBasis ℕ ℝ V) (j : ℕ) : oppositeBasis B j = -(B j) := rfl

private lemma neg_weak {H E : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {x y : H} {u v : E} {a : ℝ}
    (h : ⟪x,y⟫ = a * ⟪u,v⟫) : ⟪-x,y⟫ = a * ⟪-u,v⟫ := by
  rw [inner_neg_left,inner_neg_left,mul_neg,h]

lemma weak_opposite (B : Basis A P K) (j : ℕ) (z : Strict.Pair) (hz : z ∈ Strict.tests P) :
    ⟪((oppositeBasis B.b j).val).val,z.2⟫ =
      eigen K j * ⟪inclusion A (oppositeBasis B.b j).val,z.1⟫ := by
  rw [oppositeBasis_apply B.b j,Submodule.coe_neg,Submodule.coe_neg,
      map_neg]
  exact neg_weak (B.weak j z hz)

def opposite (B : Basis A P K) : Basis A P K :=
  ⟨B.inside,oppositeBasis B.b,weak_opposite B⟩

lemma opposite_apply (B : Basis A P K) (j : ℕ) :
    B.opposite.b j = -(B.b j) := oppositeBasis_apply B.b j

def mean (B : Basis A P K) := ∫ x in P.pts, inclusion A (B.b 0).val x

lemma opposite_mean (B : Basis A P K) : B.opposite.mean = -B.mean := by
  rw [mean,opposite_apply,Submodule.coe_neg,map_neg,mean,← integral_neg]
  exact integral_congr_ae (ae_restrict_of_ae (Lp.coeFn_neg _))

def orient (B : Basis A P K) : Basis A P K := if 0 ≤ B.mean then B else B.opposite

lemma orient_mean (B : Basis A P K) : 0 ≤ B.orient.mean := by
  unfold orient
  split_ifs with h
  · exact h
  rw [opposite_mean]
  exact neg_nonneg.mpr (not_le.mp h).le

end Basis
end Polygon.Capacity.Dirichlet
