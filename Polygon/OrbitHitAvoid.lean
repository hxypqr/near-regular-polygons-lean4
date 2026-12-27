import Polygon.OrbitHitTime
import Polygon.OrbitHitClock
import Polygon.OrbitCoincideGrid
import Polygon.OrbitUniqueShift
import Polygon.OrbitUniqueRigid

/-! # The exceptional side samples and positive-measure hits -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Real Filter Topology MeasureTheory Set Tail Tail.Fan OrbitMark OrbitFactor CornerRate
open Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window Cone Cone.Slab
open Shear Shear.Billiard Coherent.Moving
open Mesh CornerPlan Stage Unfold CutOrder CornerCutoff
open scoped Classical ContDiff Fin.CommRing
set_option maxHeartbeats 760000
variable {n r k : ℕ} [NeZero n] [NeZero r] {R : Body} {hn : 3 ≤ n} {hR : Regular n R}
    {L : ℝ} {P : Subdivision hn hR L} {Y : Mesh P} {Z : Slab}
    {S : Window.Schedule (P.n+1)} {w : Y.SlotWord S}
    {E : Finset (Fin (P.n+1))}
    {X : Fin (S.degree+1) → Plane} {m : Fin (S.degree+1) → Option (Fin n)}
    {e : Fin (S.degree+1) → Fin n} {l : Fin (S.degree+1) → Beam.Image}
    {ℓ η : ℝ} {ρ : Accuracy P} {A : Stage.Spot Y Z ℓ η ρ S w}
    {B : CircuitFamily n r k} {Q : Subdivision hn hR B.L}

namespace Hit

variable [Fact (0 < L)] {σ d : ℝ} {D : Circuit n r} {f : ℝ → Plane}

lemma faults_circle (hf : FamilyCurve.Follows σ R D L f) :
    {t : AddCircle L | curve L f t ∉ interior R.pts}.Finite := by
  apply (hf.finite.image (fun t : ℝ => (t : AddCircle L))).subset
  intro x hx
  obtain ⟨t,ht,rfl⟩ := repr_time x
  exact ⟨t,⟨ht,fun h => hx (by simpa only [curve,hf.lift_at ht] using h)⟩,rfl⟩

lemma avoid (hf : FamilyCurve.Follows σ R D L f) (H : Synced E S)
    (x : AddCircle L) : {t : AddCircle L | ¬ ∀ j,
       curve L f (x+t+offset P H j) ∈ interior R.pts}.Finite := by
  let s := {t : AddCircle L | curve L f t ∉ interior R.pts}
  have h (j) : ((fun t => x+t+offset P H j) ⁻¹' s).Finite :=
    (faults_circle hf).preimage (by
      intro a _ b _ he
      exact add_left_cancel (add_right_cancel he))
  apply (Set.finite_iUnion h).subset
  intro t ht
  change ¬ ∀ _, _ at ht
  obtain ⟨j,hj⟩ := not_forall.mp ht
  exact mem_iUnion.mpr ⟨j,hj⟩

lemma pick (hd : 0 < d) (hl : d < L) {T : Set (AddCircle L)} (ht : T.Finite) :
    ∃ b : ℝ, |b| ≤ d ∧ (b:AddCircle L) ∉ T := by
  have hin : Set.InjOn (fun t : ℝ => (t : AddCircle L)) (Ioo 0 d) := by
    intro a ha b hb he
    apply (AddCircle.coe_eq_coe_iff_of_mem_Ico (a:=(0:ℝ)) (p:=L)
      (x:=a) (y:=b) ⟨ha.1.le,by linarith [ha.2]⟩ ⟨hb.1.le,by linarith [hb.2]⟩).mp he
  obtain ⟨_,⟨b,hb,rfl⟩,hh⟩ := ((Set.Ioo_infinite hd).image hin).exists_notMem_finite ht
  exact ⟨b,by rw [abs_of_pos hb.1]; exact hb.2.le,hh⟩

omit [Fact (0 < L)] in
lemma frequent_nonzero {F : ℝ → ℝ} {t : ℝ} (hp : 0 < L) (ht : t ∈ Icc 0 L)
    (h : ContinuousOn F (Icc 0 L)) (he : F t ≠ 0) :
    ∃ᵐ s ∂volume.restrict (Icc 0 L), F s ≠ 0 := by
  obtain ⟨δ,hδ,hf⟩ := Metric.continuousWithinAt_iff.mp (h t ht) _ (abs_pos.mpr he)
  let V := Ioo (max 0 (t-δ)) (min L (t+δ))
  have hv : 0 < volume V := isOpen_Ioo.measure_pos volume (Set.nonempty_Ioo.mpr
    (max_lt (lt_min hp (by linarith [ht.1])) (lt_min (by linarith [ht.2]) (by linarith))))
  intro hz
  rw [ae_restrict_iff' measurableSet_Icc] at hz
  have hw : ∀ᵐ s ∂volume, s ∉ V := by
    filter_upwards [hz] with s hs hV
    obtain ⟨ha,hb⟩ := max_lt_iff.mp hV.1
    obtain ⟨hc,hd⟩ := lt_min_iff.mp hV.2
    have hm : s ∈ Icc 0 L := ⟨ha.le,hc.le⟩
    have h' := hf hm (by rw [Real.dist_eq,abs_lt]; constructor <;> linarith)
    rw [not_ne_iff.mp (hs hm),Real.dist_eq,zero_sub,abs_neg] at h'
    exact (lt_irrefl _ h')
  exact hv.ne' (by simpa using ae_iff.mp hw)

end Hit
end Polygon.Transfer.NormalForm.Sectors
