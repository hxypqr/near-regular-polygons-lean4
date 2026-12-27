import Polygon.OrbitRouteIncidence

/-! # The actual two retarded sheets at every selected visit are legal

At a critical stationary configuration, the incoming and outgoing
samples lie strictly inside the two local walls. Their two retarded
coefficients are exactly the two summands in the circuit diffraction
factor, even though the local polar chart starts from the other wall. -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.CornerPlan
open Real Set OrbitMark OrbitFactor Shear Shear.Billiard Shear.Axis CutOrder
open Cone Cone.Slab
variable {n k m l : ℕ} [NeZero n] [NeZero m] {K : Body}
    {X : Fin (k+1) → Plane} {e : Fin (k+1) → Fin n} {T : Fin (k+1) → ℝ}
    {C : CornerPlan e T X} {h₅ : 5 ≤ n} {hK : Regular n K}
    {S : Shear.Selection n (canonical h₅).available (Fin m)}
    {O : Fin l → Order n m (Fin m)} (I : IsolatedWindow h₅ hK S O)

lemma aligned_angle {p y : Plane} (h : y ≠ p) (a : Plane) {t : ℝ} (ht : 0 < t) :
    InnerProductGeometry.angle a (t • Angular.unitDir (y-p)) =
      InnerProductGeometry.angle a (y-p) := by
  rw [InnerProductGeometry.angle_smul_right_of_pos _ _ ht,Angular.unitDir,
    InnerProductGeometry.angle_smul_right_of_pos _ _
      (inv_pos.mpr (norm_pos_iff.mpr (sub_ne_zero.mpr h)))]

theorem visits (h₅ : 5 ≤ n) (G : Tail.Fan.NormalData K (0:space n))
    (hc : C.cuts.card = m) (h : C.Located K)
    {w : Fin m → List (Fin n)} {D : Circuit n m}
    (he : ∀ i, ExactArm (label hc i) (label hc (i+1)) (start hc i) (last hc i) (length hc i)
        (w i) (D.legs i)) (i : Fin m) :
    StrictFront (e (atSlot hc i)) (X (previous (atSlot hc i))) (X (atSlot hc i))
      (alpha D.legs i) (betaRay D.legs i) := by
  have ht (j) : 0 < length hc j := (D.length_pos j).trans_eq (he j).time
  refine strict_front h₅ G (h.inside _) (h.inside _) (h.off _ _) (h.off _ _) ?_ ?_ (D.strict i)
  · rw [alpha,(he i).start,(he (i-1)).arrival,sub_add_cancel,previous_sub]
    rw [last,sub_add_cancel]
    let p := point (label hc i) 0
    let y := X (atSlot hc i - 1)
    have hn : Angular.unitDir (p-y) = -Angular.unitDir (y-p) := by
      rw [Angular.unitDir,← neg_sub y p,norm_neg,smul_neg]
      rfl
    rw [hn,neg_smul,smul_neg,neg_neg]
    exact (aligned_angle (h.off _ _) _ (ht (i-1))).symm
  · rw [betaRay,(he i).start,(he i).departure]
    exact (aligned_angle (h.off _ _) _ (ht i)).symm

include I in
theorem incident_fronts (hm : 3 ≤ m) (hl : 0 < l) (hg : ∀ i, (O i).legal S.F)
    (hc : C.cuts.card = m) (hs : ∑ i, T i = ∑ j, S.length j)
    (h : C.Located K) (hv : ¬C.Varies K) :
    let B := Order.family O S h₅ hm hl hg
    ∃ (w : Fin m → List (Fin n)) (a : Fin l),
      (∀ i, ExactArm (label hc i) (label hc (i+1)) (start hc i) (last hc i) (length hc i)
        (w i) ((B.circuits a).legs i)) ∧
      B.length a = ArmRecord.phaseLength (label hc) w ∧
      B.first a = ArmRecord.first (label hc) w ∧
      B.W a = ArmRecord.weight (label hc) (start hc) (last hc) (length hc) w ∧
      ∀ i, StrictFront (e (atSlot hc i)) (X (previous (atSlot hc i))) (X (atSlot hc i))
        (alpha (B.circuits a).legs i) (betaRay (B.circuits a).legs i) := by
  have G := (Tail.Fan.normal_data (by omega : 3 ≤ n) hK).self_of_nhds
  rw [regular_zero _ hK] at G
  obtain ⟨w,a,_,he,hL,hF,hW⟩ := identify I hm hl hg hc hs h hv
  exact ⟨w,a,he,hL,hF,hW,visits h₅ G hc h he⟩

include I in
theorem legal (hm : 3 ≤ m) (hl : 0 < l) (hg : ∀ i, (O i).legal S.F)
    (hc : C.cuts.card = m) (hs : ∑ i, T i = ∑ j, S.length j)
    (h : C.Located K) (hv : ¬C.Varies K) (j : Fin (k+1)) (hj : j ∈ C.cuts) :
    ∀ b, Legal (readings (e j) (X (previous j)) (X j) 0 b).1 := by
  obtain ⟨_,_,_,_,_,_,he⟩ := incident_fronts I hm hl hg hc hs h hv
  obtain ⟨i,rfl⟩ := enumerate hc hj
  exact (he i).legal

end Polygon.Transfer.NormalForm.Sectors.CornerPlan
