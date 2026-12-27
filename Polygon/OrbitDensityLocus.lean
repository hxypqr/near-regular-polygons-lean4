import Polygon.OrbitDensityFold
import Polygon.OrbitUnfoldAmounts
import Polygon.OrbitSeamRapid

/-! # Regularity of the actual symbol on arbitrary unfolded sheets -/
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

namespace Rapid
open Unfold Mobile
variable {J : Finset (Fin (S.degree+1))} {m : Fin (S.degree+1) → Option (Fin N)} {d : ℝ}

def Meets (Y : Mesh P) (w : Y.SlotWord S) (J : Finset (Fin (S.degree+1)))
    (y : Fin (S.degree+1) → Plane) :=
  ∀ i, i ∉ J → y (previous i) ∈ Y.A.supports (w (previous i)) ∧ y i ∈ Y.A.supports (w i)

def active (Y : Mesh P) (w : Y.SlotWord S) (J : Finset (Fin (S.degree+1)))
    (X : Fin (S.degree+1) → Plane) (d : ℝ) : Set (CycleSpace S.degree) :=
  closedBall (X,(1:Samples S.degree)) (2*d) ∩ {v | Meets Y w J v.1}

lemma compact (Y : Mesh P) (w : Y.SlotWord S) (J : Finset (Fin (S.degree+1)))
    (X : Fin (S.degree+1) → Plane) (d : ℝ) : IsCompact (active Y w J X d) := by
  apply (isCompact_closedBall _ _).inter_right
  have hs : ∀ i, IsClosed {v : CycleSpace S.degree | v.1 i ∈ Y.A.supports (w i)} :=
    fun i => (show IsCompact (Y.A.supports (w i)) from
      Y.fine.smooth.support (w i)).isClosed.preimage ((continuous_apply i).comp continuous_fst)
  simp only [Meets,setOf_forall]
  exact isClosed_iInter fun i => isClosed_iInter fun _ =>
    (hs (previous i)).inter (hs i)

def inside (R : Body) (J : Finset (Fin (S.degree+1))) (X : Fin (S.degree+1) → Plane) :=
  ∀ i, i ∉ J → X (previous i) ∈ interior R.pts ∧ X i ∈ interior R.pts

def regular (P : Subdivision hn hR L) (S : Window.Schedule (P.n+1))
    (e : Fin (S.degree+1) → Fin N) (l : Fin (S.degree+1) → Beam.Image)
    (J : Finset (Fin (S.degree+1))) (v : CycleSpace S.degree) :=
  (∀ i, 0 < v.2 i) ∧ inside R J v.1 ∧ ∀ i ∈ J,
    P.t/2 < trail (e i) 0 (v.1 (previous i)) (v.1 i) (l i).1 (l i).2

lemma regular_small (hl : l ∈ sheets e (elapsed P S) X)
    (hL : (plan _ _ _ hl).Located R) (hr : inside R (directSet e (elapsed P S) X) X) :
    ∀ᶠ d in 𝓝[>] (0:ℝ), ∀ v ∈ closedBall (X,(1:Samples S.degree)) (2*d),
      regular P S e l (directSet e (elapsed P S) X) v := by
  let J := directSet e (elapsed P S) X
  let p : Samples S.degree := 1
  have hp : ∀ᶠ v in 𝓝 (X,p), ∀ i, 0 < v.2 i :=
    eventually_all.mpr fun i => ((continuous_apply i |>.comp continuous_snd).tendsto _).eventually
      (eventually_gt_nhds (show 0 < p i from zero_lt_one))
  have hm : ∀ᶠ v in 𝓝 (X,p), inside R J v.1 := by
    refine eventually_all.mpr fun i => ?_
    by_cases hi : i ∈ J
    · exact Eventually.of_forall fun _ he => (he hi).elim
    have h₁ := ((continuous_apply (previous i)).comp continuous_fst |>.tendsto (X,p)).eventually
      (isOpen_interior.mem_nhds (hr i hi).1)
    have h₂ := ((continuous_apply i).comp continuous_fst |>.tendsto (X,p)).eventually
      (isOpen_interior.mem_nhds (hr i hi).2)
    filter_upwards [h₁,h₂] with v hv hv' _ using ⟨hv,hv'⟩
  have ha : ∀ᶠ v in 𝓝 (X,p), ∀ i ∈ J,
      P.t/2 < trail (e i) 0 (v.1 (previous i)) (v.1 i) (l i).1 (l i).2 := by
    refine (eventually_all_finset J).mpr fun i hi => ?_
    have he : trail (e i) 0 (X (previous i)) (X i) (l i).1 (l i).2 = elapsed P S i :=
      hL.direct_time i (fun h => Finset.mem_compl.mp h hi)
    have ht : P.t/2 < elapsed P S i := by
      unfold elapsed TimeSlot.instant
      split <;> linarith [P.pos]
    have hu := (trail_smooth hn (he.symm ▸ elapsed_pos S i :
      0 < trail (e i) 0 (X (previous i)) (X i) (l i).1 (l i).2)).continuousAt
    let f := fun y : CycleSpace S.degree => ((0:space N),y.1 (previous i),y.1 i)
    have hf : Continuous f := by unfold f;fun_prop
    exact (hf.tendsto (X,p)).eventually (hu.eventually (eventually_gt_nhds (ht.trans_eq he.symm)))
  obtain ⟨ε,hε,hu⟩ := nhds_basis_closedBall.mem_iff.mp (hp.and (hm.and ha))
  filter_upwards [(eventually_lt_nhds (half_pos hε)).filter_mono nhdsWithin_le_nhds]
    with δ hδ v hv
  exact hu (closedBall_subset_closedBall (by linarith : 2*δ ≤ ε) hv)

lemma free (V : Y.SeriesBundle Z S w J) (hc : Away C) (hd : Away D)
    (ho : ∀ i hi, (V i hi).OpenTable)
    (v : CycleSpace S.degree) (hv : regular P S (Y.A.edge ∘ w) l J v)
    (ht : Meets Y w J v.1) :
    ∀ᶠ q in 𝓝 ((0:ℝ),(0:space N),v), ∀ k,
      ContDiffAt ℝ ∞ (Y.freeInterpolation S w J V l C D k) q := by
  refine free_open V hc hd 0 hv.1 ?_ ho
  intro i
  by_cases hi : i ∈ J
  · rw [ClosedSite,dif_pos hi]
    exact (hv.2.2 i hi).le
  rw [ClosedSite,dif_neg hi]
  have hG := (normal_data hn hR).self_of_nhds
  rw [Shear.regular_zero hn hR] at hG
  exact subset_closure ⟨⟨Metric.mem_closedBall_self (V i hi).pos.le,ht i hi⟩,
    siteScene_inside hG (hv.2.1 i hi).1 (hv.2.1 i hi).2⟩

end Rapid
end Mesh
end Polygon.Transfer.NormalForm.Sectors
