import Polygon.OrbitRouteMatched

/-! # Physical directions of all arms before grouping the geometric joints -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.CornerPlan
open Real Set OrbitMark OrbitFactor Shear Shear.Billiard Shear.Axis CutOrder
open Cone Cone.Slab CornerRate Tail.Fan
variable {n k r : ℕ} [NeZero n] [NeZero r] {K : Body}
    {X : Fin (k+1) → Plane} {e : Fin (k+1) → Fin n} {T : Fin (k+1) → ℝ}
    {C : CornerPlan e T X} (hc : C.cuts.card = r)

structure Aligned (K : Body) (M : Fin r → Leg n) : Prop where
  physical : ∀ i, PhysicalLeg K (M i) 0
  origin : ∀ i, (M i).start = label hc i
  target : ∀ i, (M i).finish = label hc (i+1)
  time : ∀ i, (M i).length 0 = length hc i
  outward : ∀ i, outgoing (M i) =
    length hc i • Angular.unitDir (start hc i - point (label hc i) 0)
  inward : ∀ i, incoming (M i) =
    (-length hc i) • Angular.unitDir (point (label hc (i+1)) 0 - last hc i)

theorem aligned (h₅ : 5 ≤ n) (hK : Regular n K) (h : C.Located K) (hv : ¬C.Varies K) :
    ∃ M, Aligned hc K M := by
  have hn : 3 ≤ n := by omega
  have H := regular hn hK
  have G := (Tail.Fan.normal_data hn hK).self_of_nhds
  rw [regular_zero _ hK] at G
  choose w _ hw using fun i => (arc hc h hv i).record H G
  choose M h₁ h₂ h₃ h₄ h₅ h₆ using fun i =>
    (hw i).path.moving H (hw i).length (hw i).positive
  refine ⟨M,h₃,h₁,h₂,fun i => ?_,fun i => ?_,fun i => ?_⟩
  · rw [h₆,dist_comm]
    exact (hw i).length
  · rw [outgoing,h₁,h₂,h₄,(hw i).straight.endpoint,Ray.line,add_sub_cancel_left]
  · have he := (hw i).straight (-(length hc i))
    rw [add_neg_cancel,Ray.line,Ray.line,zero_smul,add_zero] at he
    rw [incoming,h₁,h₂,h₅,Path.iso_reverse,←he]
    simp

variable {M : Fin r → Leg n}

lemma Aligned.join (a : Aligned hc K M) (i : Fin r) :
    (M i).finish = (M (i+1)).start := by rw [a.target,a.origin]

lemma Aligned.duration (a : Aligned hc K M) :
    (∑ i, (M i).length 0) = ∑ j, T j := by
  simp only [a.time]
  exact CornerPlan.duration hc

lemma Aligned.readings_eq (a : Aligned hc K M) (h₅ : 5 ≤ n)
    (G : Tail.Fan.NormalData K (0:space n)) (h : C.Located K) (i : Fin r) :
    let j := atSlot hc i
    Sector.azimuth (centerFrame 0 (e j) (X (previous j))) =
      Transfer.wedge n - alpha M i ∧
    Sector.azimuth (centerFrame 0 (e j) (X j)) =
      Transfer.wedge n - betaRay M i := by
  have ht (j) : 0 < length hc j := by
    rw [←a.time]
    exact norm_pos_iff.mpr (sub_ne_zero.mpr (M j).nonzero)
  have hw (l) : π - Tail.Fan.delta (0:space n) l = Transfer.wedge n :=
    (opening_eq G l).symm.trans (opening_zero h₅ (l+1))
  have hp (j u) : Sector.azimuth (centerFrame 0 (e j) (X u)) = Transfer.wedge n -
      InnerProductGeometry.angle (side (e j+1)) (X u - point (e j+1) 0) := by
    have hs := closed_ray_angle G (h.inside u) (i:=e j) (h.off u _)
    rw [movedSide_zero,hw] at hs
    linarith
  dsimp only
  constructor
  · rw [hp,alpha,a.origin,a.inward,sub_add_cancel,previous_sub,last,sub_add_cancel]
    let p := point (label hc i) 0
    let y := X (atSlot hc i - 1)
    have hh : Angular.unitDir (p-y) = -Angular.unitDir (y-p) := by
      rw [Angular.unitDir,← neg_sub y p,norm_neg,smul_neg]
      rfl
    rw [hh,neg_smul,smul_neg,neg_neg]
    exact congrArg (fun u => Transfer.wedge n-u) (aligned_angle (h.off _ _) _ (ht (i-1))).symm
  · rw [hp,betaRay,a.origin,a.outward]
    exact congrArg (fun u => Transfer.wedge n-u) (aligned_angle (h.off _ _) _ (ht i)).symm

def Strict (e : Fin (k+1) → Fin n) (X : Fin (k+1) → Plane) (i : Fin (k+1)) :=
  ∀ b, Legal (readings (e i) (X (previous i)) (X i) 0 b).1

lemma Aligned.geometric (a : Aligned hc K M) (h₅ : 5 ≤ n)
    (G : Tail.Fan.NormalData K (0:space n)) (h : C.Located K) (i : Fin r)
    (hs : ¬ Strict e X (atSlot hc i)) :
    Geometric (M (i-1)) (M i) := by
  by_contra hh
  apply hs
  intro b
  obtain ⟨h₁,h₂⟩ := a.readings_eq hc h₅ G h i
  have hw := (opening_eq G (e (atSlot hc i))).symm.trans (opening_zero h₅ _)
  unfold Geometric at hh
  simp only [readings,physicalRays,hw,h₁,h₂]
  refine ⟨wedge_pos h₅,?_⟩
  simp only [Cone.A,Cone.B,opposite_base (wedge_pos h₅)]
  cases b
  · exact fun he => hh (.inl he)
  exact fun he => hh (.inr he)

end Polygon.Transfer.NormalForm.Sectors.CornerPlan
