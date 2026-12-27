import Polygon.OrbitRouteCount
import Polygon.OrbitRouteTrace

/-! # Physical arm classification for mixed vertex and direct slots -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.CornerPlan
open Real Set OrbitMark OrbitFactor Shear Shear.Billiard Shear.Axis CutOrder
open scoped Fin.CommRing
variable {n k m l : ℕ} [NeZero n] [NeZero m] {K : Body}
    {X : Fin (k+1) → Plane} {e : Fin (k+1) → Fin n} {T : Fin (k+1) → ℝ}
    {C : CornerPlan e T X} {h₅ : 5 ≤ n} {hK : Regular n K}
    {S : Shear.Selection n (canonical h₅).available (Fin m)}
    {O : Fin l → Order n m (Fin m)} (I : IsolatedWindow h₅ hK S O)

include I in
theorem recover (hc : C.cuts.card = m) (hs : ∑ i, T i = ∑ j, S.length j)
    (h : C.Located K) (hv : ¬C.Varies K) :
    ∃ (w : Fin m → List (Fin n)) (a : Fin l),
      (∀ i, (w i).length + 1 ≤ 3*(1 + between hc i + 1)) ∧
      ∀ i, ExactArm (label hc i) (label hc (i+1)) (start hc i) (last hc i) (length hc i)
        (w i) ((O a).legs h₅ S i) := by
  have hn : 3 ≤ n := by omega
  have G := (Tail.Fan.normal_data hn hK).self_of_nhds
  rw [regular_zero hn hK] at G
  choose w hw hr using fun i => (arc hc h hv i).record (regular hn hK) G
  obtain ⟨_,_,a,ha⟩ := I.exact_table (a:=label hc) hr
    (by rw [duration hc,hs,sub_self,abs_zero]; exact I.positive)
  exact ⟨w,a,hw,ha⟩

include I in
theorem identify (hm : 3 ≤ m) (hl : 0 < l) (hg : ∀ i, (O i).legal S.F)
    (hc : C.cuts.card = m) (hs : ∑ i, T i = ∑ j, S.length j)
    (h : C.Located K) (hv : ¬C.Varies K) :
    let B := Order.family O S h₅ hm hl hg
    ∃ (w : Fin m → List (Fin n)) (a : Fin l),
      (∀ i, (w i).length + 1 ≤ 3*(1 + between hc i + 1)) ∧
      (∀ i, ExactArm (label hc i) (label hc (i+1)) (start hc i) (last hc i) (length hc i)
        (w i) ((B.circuits a).legs i)) ∧
      B.length a = ArmRecord.phaseLength (label hc) w ∧
      B.first a = ArmRecord.first (label hc) w ∧
      B.W a = ArmRecord.weight (label hc) (start hc) (last hc) (length hc) w := by
  let B := Order.family O S h₅ hm hl hg
  obtain ⟨w,a,hw,ha⟩ := CornerPlan.recover I hc hs h hv
  have ho := ArmRecord.observations (D:=B.circuits a) ha
  have he : B.length a = ArmRecord.phaseLength (label hc) w := ho.1
  exact ⟨w,a,hw,ha,he,show B.first a = _ by rw [CircuitFamily.first,he]; rfl,ho.2⟩

end Polygon.Transfer.NormalForm.Sectors.CornerPlan
