import Polygon.OrbitRouteSigns
import Polygon.OrbitRouteArmTable

/-! # The exact moving arm attached to a stationary contact development

The two endpoint rays, the sign in the odd sheet sum, and the whole
moving length function agree simultaneously. The identities hold for
any contact spelling, including cancellations at edge samples. -/
noncomputable section
namespace Polygon.Transfer.Shear
open Real Set Filter Topology OrbitMark Axis Billiard Billiard.Angular Transfer.Ray

variable {n m k : ℕ} [NeZero n] {K : Body} {a b : Fin n} {t : ℝ}
    {x y : Plane} {w : List (Fin n)}

structure ArmRecord (a b : Fin n) (x y : Plane) (t : ℝ) (w : List (Fin n)) : Prop where
  positive : 0 < t
  start : x ≠ point a 0
  path : Contacts 0 (point a 0) (point b 0) w t
  straight : Straight 0 w (point a 0) (unitDir (x-point a 0))
    (point b 0) (unitDir (point b 0-y)) t

lemma Billiard.ContactArc.record (H : Arena (0 : space n) K)
    (G : Tail.Fan.NormalData K (0 : space n)) {N : ℕ}
    (h : ContactArc (0:space n) K (point a 0) x y (point b 0) N t) :
    ∃ w : List (Fin n), w.length + 1 ≤ 3*N ∧ ArmRecord a b x y t w := by
  obtain ⟨w,hw,hc,hs⟩ := h.develop H G
  exact ⟨w,hw,h.forget.data.1,h.forget.data.2.1.symm,hc,hs⟩

structure ExactArm (a b : Fin n) (x y : Plane) (t : ℝ) (w : List (Fin n))
    (M : Leg n) : Prop where
  start : M.start = a
  finish : M.finish = b
  time : M.length 0 = t
  departure : outgoing M = t • unitDir (x-point a 0)
  arrival : incoming M = (-t) • unitDir (point b 0-y)
  sign : (-1:ℝ)^M.word.length = (-1:ℝ)^w.length
  motion : ∀ u : space n, ∀ p, Path.iso u M.word p = Path.iso u w p
  length : ∀ u : space n, M.length u = dist (Path.iso u w (point b u)) (point a u)

namespace ArmRecord
variable (h : ArmRecord a b x y t w)
include h

lemma length : dist (point a 0) (Path.iso 0 w (point b 0)) = t :=
  (dist_comm ..).trans (h.straight.length h.positive.le (unit_norm (sub_ne_zero.mpr h.start)))

lemma leg (H : Arena (0 : space n) K) :
    ∃ M : Leg n, PhysicalLeg K M 0 ∧ M.start = a ∧ M.finish = b ∧ M.length 0 = t ∧
      outgoing M = t • unitDir (x-point a 0) := by
  obtain ⟨M,ha,hb,_,he,hl,hm⟩ := h.path.physical H h.length h.positive
  refine ⟨M,hm,ha,hb,hl,?_⟩
  rw [outgoing,ha,hb,he,h.straight.endpoint,line,add_sub_cancel_left]

theorem exact_arm (H : Arena (0 : space n) K) {M : Leg n} (hm : Trajectory K M 0)
    (ha : M.start = a) (hb : M.finish = b) (ht : M.length 0 = t)
    (hv : outgoing M = t • unitDir (x-point a 0)) :
    ExactArm a b x y t w M := by
  subst a b
  have hd : Path.iso 0 w (point M.finish 0) - point M.start 0 = outgoing M := by
    rw [h.straight.endpoint,line,add_sub_cancel_left,hv]
  obtain ⟨hs,hg⟩ := h.path.signed H hm h.length hd
  refine ⟨rfl,rfl,ht,hv,?_,hs,hg,fun u => ?_⟩
  · have he := h.straight (-t)
    rw [add_neg_cancel,line,line,zero_smul,add_zero] at he
    rw [incoming,moved_endpoint,←Path.iso_move,Contacts.reverse_eq (hg 0),Path.iso_reverse,
      ← he]
    simp
  · rw [Leg.length,moved_endpoint,← Path.iso_move,hg,dist_eq_norm]

end ArmRecord

namespace IsolatedWindow
variable [NeZero m] {h₅ : 5 ≤ n} {hK : Regular n K}
    {S : Selection n (canonical h₅).available (Fin m)} {O : Fin k → Order n m (Fin m)}
    (I : IsolatedWindow h₅ hK S O)

theorem exact_table {a : Fin m → Fin n} {x y : Fin m → Plane}
    {t : Fin m → ℝ} {w : Fin m → List (Fin n)}
    (h : ∀ i, ArmRecord (a i) (a (i+1)) (x i) (y i) (t i) (w i))
    (ht : |(∑ i, t i) - ∑ j, S.length j| < I.gap) :
    (∑ i, t i) = (∑ j, S.length j) ∧
    (∀ σ : Equiv.Perm (Fin m), (∀ j, t (σ j) = t j) → σ = 1) ∧
    ∃ l, ∀ i, ExactArm (a i) (a (i+1)) (x i) (y i) (t i) (w i) ((O l).legs h₅ S i) := by
  have hn : 3 ≤ n := by omega
  have H := regular hn hK
  choose M hm ha hb hl hv using fun i => (h i).leg H
  have hh : ∀ i, ∀ L ∈ (Piece.single (M i)).start :: (Piece.single (M i)).rest,
      PhysicalLeg K L 0 := by
    intro i L hL
    change L ∈ [M i] at hL
    exact (List.mem_singleton.mp hL).symm ▸ hm i
  have hj (i) : (Piece.single (M (i-1))).finish = (Piece.single (M i)).start.start := by
    change (M (i-1)).finish = (M i).start
    rw [ha,hb,sub_add_cancel]
  obtain ⟨he,_,hf,l,hg⟩ := I.critical (fun i => Piece.single (M i)) hh hj
    (by simpa only [Piece.single_len,hl] using ht)
  simp only [Piece.single_len,hl] at he hf
  refine ⟨he,hf,l,fun i => ?_⟩
  have hu := I.stable.stable.self_of_nhds l i
  rw [regular_zero _ hK,hg] at hu
  rw [hg]
  exact (h i).exact_arm H hu (ha i) (hb i) (hl i) (hv i)

end IsolatedWindow
end Polygon.Transfer.Shear
