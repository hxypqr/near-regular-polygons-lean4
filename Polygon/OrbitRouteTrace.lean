import Polygon.OrbitRouteExact
import Polygon.OrbitShearFamily

/-! # The actual wave weight and first variation of a sampled path -/
noncomputable section
namespace Polygon.Transfer.Shear
open Real Set Filter Topology OrbitMark Axis Billiard Billiard.Angular
variable {n m k : ℕ} [NeZero n] [NeZero m]

namespace ArmRecord
variable (a : Fin m → Fin n) (x y : Fin m → Plane) (t : Fin m → ℝ)
    (w : Fin m → List (Fin n))

def phaseLength (z : space n) :=
  ∑ i, dist (Path.iso z (w i) (point (a (i+1)) z)) (point (a i) z)

def first := (fderiv ℝ (phaseLength a w) 0).toLinearMap

def incident (i : Fin m) :=
  InnerProductGeometry.angle (side (a i)) (unitDir (y (i-1)-point (a i) 0))

def leaving (i : Fin m) :=
  InnerProductGeometry.angle (side (a i)) (unitDir (x i-point (a i) 0))

def weight :=
  (-1:ℝ)^(∑ i, (w i).length) *
    ∏ i, diffraction n (incident a y i) (leaving a x i) / √(t i)

variable {a x y t w} {D : Circuit n m}

theorem observations (h : ∀ i,
    ExactArm (a i) (a (i+1)) (x i) (y i) (t i) (w i) (D.legs i)) :
    totalLength D.legs = phaseLength a w ∧ D.W = weight a x y t w := by
  have ht (i) : 0 < t i := (D.length_pos i).trans_eq (h i).time
  have ho (i) : betaRay D.legs i = leaving a x i := by
    rw [betaRay,(h i).start,(h i).departure,InnerProductGeometry.angle_smul_right_of_pos _ _ (ht i)]
    rfl
  have hi (i) : alpha D.legs i = incident a y i := by
    have he : unitDir (point (a i) 0 - y (i-1)) = -unitDir (y (i-1) - point (a i) 0) := by
      rw [unitDir,← neg_sub (y (i-1)),norm_neg,smul_neg]
      rfl
    rw [alpha,(h i).start,(h (i-1)).arrival,sub_add_cancel,he,neg_smul,smul_neg,neg_neg,
      InnerProductGeometry.angle_smul_right_of_pos _ _ (ht (i-1))]
    rfl
  have hs : (-1:ℝ)^D.hits = (-1:ℝ)^(∑ i, (w i).length) := by
    rw [Circuit.hits,← Finset.prod_pow_eq_pow_sum,← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_congr rfl fun i _ => (h i).sign
  constructor
  · funext z
    exact Finset.sum_congr rfl fun i _ => (h i).length z
  · rw [Circuit.W,weight,hs]
    congr 1
    exact Finset.prod_congr rfl fun i _ => by rw [hi,ho,(h i).time]

end ArmRecord

namespace IsolatedWindow
variable {K : Body} {h₅ : 5 ≤ n} {hK : Regular n K}
    {S : Selection n (canonical h₅).available (Fin m)} {O : Fin k → Order n m (Fin m)}
    (I : IsolatedWindow h₅ hK S O)

theorem wave_record (hm : 3 ≤ m) (hk : 0 < k) (hg : ∀ i, (O i).legal S.F)
    {a : Fin m → Fin n} {x y : Fin m → Plane}
    {t : Fin m → ℝ} {w : Fin m → List (Fin n)}
    (h : ∀ i, ArmRecord (a i) (a (i+1)) (x i) (y i) (t i) (w i))
    (ht : |(∑ i, t i) - ∑ j, S.length j| < I.gap) :
    let B := Order.family O S h₅ hm hk hg
    ∃ l, B.length l = ArmRecord.phaseLength a w ∧
      B.first l = ArmRecord.first a w ∧ B.W l = ArmRecord.weight a x y t w := by
  obtain ⟨_,_,l,hl⟩ := I.exact_table h ht
  let B := Order.family O S h₅ hm hk hg
  have he := ArmRecord.observations (D:=B.circuits l) (a:=a) (x:=x) (y:=y) (t:=t) (w:=w) hl
  have hd : B.length l = ArmRecord.phaseLength a w := he.1
  exact ⟨l,hd,show B.first l = _ by rw [CircuitFamily.first,hd];rfl,he.2⟩

end IsolatedWindow
end Polygon.Transfer.Shear
