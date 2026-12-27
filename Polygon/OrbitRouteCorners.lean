import Polygon.OrbitRouteTimedArrival
import Polygon.OrbitRouteExact
import Polygon.OrbitSpatialDirectBeams

/-! # Mixed choices of direct images and tip fronts on a merged schedule

Direct links carry an actual arrival index. At a tip link the first
and second distances are radial. The local phase for varying a cut
is the sum of distances to its true developed neighbours. -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Real Set Filter Topology OrbitMark OrbitFactor Shear Shear.Billiard
open Cone Cone.Slab Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window
open scoped Fin.CommRing
variable {n k : ℕ} [NeZero n] {K : Body} {hn : 3 ≤ n} {hK : Regular n K}
    {X : Fin (k+1) → Plane} {e : Fin (k+1) → Fin n} {T : Fin (k+1) → ℝ}

structure CornerPlan (e : Fin (k+1) → Fin n) (T : Fin (k+1) → ℝ) (X : Fin (k+1) → Plane) where
  cuts : Finset (Fin (k+1))
  image : Fin (k+1) → Beam.Image
  corner : ∀ i ∈ cuts, cornerTime 0 (e i) (X (previous i)) (X i) = T i
  direct : ∀ i ∉ cuts, image i ∈ (beams e T X i).images

namespace CornerPlan
variable (C : CornerPlan e T X)

def before (i : Fin (k+1)) : Plane :=
  if i ∈ C.cuts then tip (e i+1) else Path.iso 0 (developments e C.image i).reverse (X (previous i))

def after (i : Fin (k+1)) : Plane :=
  if i+1 ∈ C.cuts then tip (e (i+1)+1) else Path.iso 0 (developments e C.image (i+1)) (X (i+1))

def Varies (R : Body) : Prop :=
  ∃ (i : Fin (k+1)) (d : Plane), (∀ᶠ u : ℝ in 𝓝 0, X i + u • d ∈ R.pts) ∧
    deriv (fun u : ℝ => broken (C.before i) (C.after i) (X i + u • d)) 0 ≠ 0

lemma critical {R : Body} (hv : ¬C.Varies R) (i : Fin (k+1)) :
    CriticalAt R (broken (C.before i) (C.after i)) (X i) :=
  fun d hd => by_contra fun h => hv ⟨i,d,hd,h⟩

structure Located (R : Body) : Prop where
  inside : ∀ i, X i ∈ R.pts
  off : ∀ i, ∀ j : Fin n, X i ≠ tip j
  link : ∀ i ∉ C.cuts, ContactArc (0:space n) R (X (i-1)) (C.after (i-1)) (C.before i) (X i) 1 (T i)

lemma Located.step {R : Body} (h : C.Located R) (i : Fin (k+1)) (hi : i+1 ∉ C.cuts) :
    ContactArc (0:space n) R (X i) (C.after i) (C.before (i+1)) (X (i+1)) 1 (T (i+1)) := by
  simpa only [add_sub_cancel_right] using h.link (i+1) hi

variable {L r : ℝ} {P : Subdivision hn hK L} {Y : Mesh P}
    {S : Window.Schedule (P.n+1)} {a : Y.SlotWord S} {x : Fin (S.degree+1) → Plane}

theorem located (h₅ : 5 ≤ n) (hr : 0 < r)
    (h : Reference P r S (Y.A.edge ∘ a) x)
    (hc : ∀ i, dist (x i) (Y.A.c (a i)) ≤ P.radius)
    (D : CornerPlan (Y.A.edge ∘ a) (elapsed P S) x) : D.Located K := by
  have hx (i) (j : Fin n) : x i ≠ tip j := dist_pos.mp ((half_pos hr).trans_le ((h.1 i).2 j))
  have H := (Billiard.nearby hn hK).self_of_nhds
  have G := (Tail.Fan.normal_data hn hK).self_of_nhds
  have hi := h.1
  refine Eq.mp (congrArg D.Located (regular_zero hn hK)) ?_
  refine ⟨fun i => (hi i).1,hx,?_⟩
  intro i hne
  have hp := Y.fine.valid.self_of_nhds.patch G (a i)
  have hd := ((eventually_obtuse h₅).self_of_nhds (Y.A.edge (a i))).2
  have ht : elapsed P S i < 2*P.radius := by
    unfold elapsed TimeSlot.instant
    split <;> linarith [P.short,P.pos]
  have hm : (D.image i).2 ∈ arrivals
      (readings (Y.A.edge (a i)) (x (previous i)) (x i) 0 (D.image i).1) (elapsed P S i) :=
    (Finset.mem_sigma.mp (D.direct i hne)).2
  obtain ⟨he,hw⟩ := terminal_contacts H G hp hd (hi _).1 (hi _).1 (hx _ _) (hx _ _)
    (by linarith [hc i]) hm
  have h₀ := elapsed_pos S i
  rw [← he] at h₀ hw
  rw [after,before,sub_add_cancel,if_neg hne,if_neg hne,← previous_sub,←he]
  exact .direct _ _ _ (flightWord_short ..) h₀ hw

theorem located_near (h₅ : 5 ≤ n) (hr : 0 < r)
    (h : Reference P r S (Y.A.edge ∘ a) x) {η : ℝ} (hη : η + Y.ε ≤ P.radius)
    {x' : Fin (S.degree+1) → Plane} (hs : ∀ i, x' i ∈ Y.A.supports (a i))
    (hd : dist x' x < η) (D : CornerPlan (Y.A.edge ∘ a) (elapsed P S) x) :
    D.Located K := by
  refine located h₅ hr h (fun i => ?_) D
  refine (dist_triangle _ (x' i) _).trans ((add_le_add ?_
    (Metric.mem_closedBall.mp (Y.fine.support _ (hs i)))).trans hη)
  rw [dist_comm]
  exact (dist_le_pi_dist x' x i).trans hd.le

end CornerPlan
end Polygon.Transfer.NormalForm.Sectors
