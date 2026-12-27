import Polygon.OrbitDensityProfile

/-! # The geometric channel and a compact, nonnegative position density -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Real Filter Topology MeasureTheory Set Tail Tail.Fan OrbitMark OrbitFactor CornerRate
open Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window Cone Cone.Slab
open Mesh CornerPlan Longitudinal Shear Shear.Billiard Shear.Billiard.Angular
open scoped Classical ContDiff Fin.CommRing
namespace Mesh
variable {N : ℕ} [NeZero N] {R : Body} {hn : 3 ≤ N} {hR : Regular N R}
    {L : ℝ} {P : Subdivision hn hR L} {Y : Mesh P} {Z : Slab} {C D : Cutoff}
    {S : Window.Schedule (P.n+1)} {w : Y.SlotWord S}
open Metric Coherent.Moving
variable {e : Fin (S.degree+1) → Fin N} {X : Fin (S.degree+1) → Plane}
    {l : Fin (S.degree+1) → Beam.Image}

namespace Seed
open CutOrder Mobile
variable {r j : ℕ} [NeZero r] {B : CircuitFamily N r j}

variable {I : Seed P S e X l} {F : Mobile Y Z} {hw : Y.A.edge ∘ w = e}
    {m : Fin (S.degree+1) → Option (Fin N)}
    {V : Y.SeriesBundle Z S w (directSet e (elapsed P S) X)}

lemma clock_nonneg (I : Seed P S e X l) (F : Mobile Y Z) (hw : Y.A.edge ∘ w = e)
    (m : Fin (S.degree+1) → Option (Fin N)) (t : ℝ) : 0 ≤ I.clock F hw m t := by
  rw [clock_eq]
  apply mul_nonneg (by unfold Unfold.weight; positivity)
  let y := (I.atWord hw).A.arriveAt (fun _ => t)
  choose u hu he using fun i => F.G.values 0 (w i) (Unfold.foldSite 0 (y i) (m i))
  change 0 ≤ (Unfold.gate F w m 0 y).re
  simp only [Unfold.gate,he,← Complex.ofReal_prod,Complex.ofReal_re]
  exact Finset.prod_nonneg fun i _ => (hu i).1

lemma Certified.clock_regular {hc : Away C} (hd : Surrounds D (adjusted B hc))
    (A : I.Certified F hw m (Unfold.weight m) V (adjusted B hc) D) :
    ContDiff ℝ ∞ (I.clock F hw m) ∧ HasCompactSupport (I.clock F hw m) ∧
      ∀ t, I.clock F hw m t ≠ 0 → (I.atWord hw).A.Spaced (fun _ => t) := by
  obtain ⟨p,hp⟩ := C.band.nonzero
  obtain ⟨W,b,hA,_,H,_⟩ := A
  let c := I.atWord hw
  let f := c.sectionMask (c.wallGate F m (Unfold.weight m)) b
  have he (t : ℝ) : f (t,p) = I.clock F hw m t := mask_clock hd H (t,p) hp
  have h₀ : ContDiff ℝ ∞ f := (hA 0).mask_diff
  have h₁ : IsCompact (tsupport f) := (hA 0).mask_compact
  refine ⟨?_,?_,fun t ht => (hA 0).spacing_of_mask (t,p) ((he t).trans_ne ht)⟩
  · rw [show I.clock F hw m = f ∘ (fun t => (t,p)) from (funext he).symm]
    exact h₀.comp (contDiff_id.prodMk contDiff_const)
  have hk := h₁.image continuous_fst
  apply hk.of_isClosed_subset (isClosed_tsupport _)
  apply closure_minimal _ hk.isClosed
  intro t ht
  exact ⟨(t,p),subset_tsupport f ((he t).trans_ne ht),rfl⟩

set_option maxHeartbeats 1600000 in
theorem Certified.native {hc : Away C} (hd : Surrounds D (adjusted B hc))
    (A : I.Certified F hw m (Unfold.weight m) V (adjusted B hc) D)
    (ho : (I.atWord hw).order = r) (x : space N) (s : ℝ) :
    I.amount F hw m (adjusted B hc) D x s =
      (∫ t, I.clock F hw m t) • (CircuitFamily.scalar r 1 *
        (flux ho ((I.atWord hw).join.arm ho) •
          Hexagon.Packet.profile C (ArmRecord.first (label ho) ((I.atWord hw).join.arm ho) (s • x)))) := by
  let c := I.atWord hw
  let g := c.wallGate F m (Unfold.weight m)
  apply c.lead_of_slots (c.boxFor x) ho x s
    (fun _ v => g 0 v.1 * (slotFrequency c.S (adjusted B hc) D v.2 * c.join.product v))
    (I.clock F hw m) B hc hd (A.clock_regular hd).2.2
  refine Eventually.of_forall fun v => ?_
  dsimp only
  rw [c.axis_eval, Complex.real_smul]
  have he : (I.clock F hw m v.1:ℂ) = g 0 (c.A.arriveAt (fun _ => v.1)) :=
    c.wallGate_real F (m:=m) (Unfold.weight m) _
  rw [he]

end Seed
end Mesh
end Polygon.Transfer.NormalForm.Sectors
