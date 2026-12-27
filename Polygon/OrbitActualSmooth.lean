import Polygon.OrbitActualOpenFactors
import Polygon.OrbitActualPlateau

/-! One compact smooth family for all orders of the localized cyclic product. -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Mobile
open Real Filter Topology MeasureTheory Set Tail Tail.Fan OrbitMark OrbitFactor CornerRate
open Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window Cone Cone.Slab
open Mesh
open scoped Classical ContDiff
variable {N : ℕ} [NeZero N] {R : Body} {hn : 3 ≤ N} {hR : Regular N R}
    {L : ℝ} {P : Subdivision hn hR L} {Y : Mesh P} {Z : Slab} {C D : Cutoff}
    {ι : Type} {z : space N} {h ρ d : ℝ} {K : Body}
    {S : Window.Schedule (P.n+1)} {w : Y.SlotWord S}
    {X : Fin (S.degree+1) → Plane} {l : Fin (S.degree+1) → Beam.Image}
    {J : Finset (Fin (S.degree+1))}
variable (F : Mobile Y Z)

open CornerPlan

variable {r : ℝ}



theorem cluster_closedSite (h₅ : 5 ≤ N) (hr : 0 < r)
    (hX : Reference P r S (Y.A.edge ∘ w) X)
    (hl : l ∈ sheets (Y.A.edge ∘ w) (elapsed P S) X)
    (hd : d ≤ P.t/8) (hx : Y.Centered S w X d)
    (V : Y.SeriesBundle Z S w (directSet (Y.A.edge ∘ w) (elapsed P S) X))
    (H : Surrounds D C) {v : CycleSpace S.degree}
    (hv : v ∈ F.cluster C D S w) :
    ∀ i, Y.ClosedSite Z S w _ V l 0 i (v.1 (previous i)) (v.1 i) := by
  let J := directSet (Y.A.edge ∘ w) (elapsed P S) X
  obtain ⟨a,b,ha,hab,hb⟩ := F.cluster_bounds H S w
  intro i
  by_cases hi : i ∈ J
  · have hu := Metric.closedBall_subset_closedBall hd (hx v.1 (fun j => (hb v hv j).1))
    have he := ((hX.direct_bounds h₅ hr hl).self_of_nhds v.1 hu i hi).1
    rw [Beam.pathLength,if_pos hi] at he
    rw [ClosedSite,dif_pos hi]
    exact he
  rw [ClosedSite,dif_neg hi]
  let A := Function.support (fun q : space N × CycleSpace S.degree =>
    F.amplitude C D S w (body hn hR q.1) q.1 q.2)
  let f := 𝓝[A] ((0:space N),v)
  haveI : f.NeBot := mem_closure_iff_nhdsWithin_neBot.mp hv
  have hu : Tendsto (fun q : space N × CycleSpace S.degree => q.1) f (𝓝 0) :=
    (continuous_fst.tendsto _).mono_left nhdsWithin_le_nhds
  let T := fun q : space N × CycleSpace S.degree => (q.1,q.2.1 (previous i),q.2.1 i)
  have ht : Continuous T := by unfold T;fun_prop
  refine mem_closure_of_tendsto (f:=T) ((ht.tendsto ((0:space N),v)).mono_left
    (show f ≤ 𝓝 ((0:space N),v) from nhdsWithin_le_nhds)) ?_
  filter_upwards [hu.eventually (F.actual_sites h₅ hr hX hl hd hx V),
      hu.eventually (normal_data hn hR), show ∀ᶠ q in f, q ∈ A from self_mem_nhdsWithin]
    with q he hG hq
  have hi' := (he hG C D q.2 hq i).2
  rw [FactorSite,dif_neg hi] at hi'
  exact hi'

theorem cluster_near (h₅ : 5 ≤ N) (hr : 0 < r)
    (hX : Reference P r S (Y.A.edge ∘ w) X)
    (hl : l ∈ sheets (Y.A.edge ∘ w) (elapsed P S) X)
    (hd : d ≤ P.t/8) (hx : Y.Centered S w X d)
    (V : Y.SeriesBundle Z S w (directSet (Y.A.edge ∘ w) (elapsed P S) X))
    (ho : ∀ i hi, (V i hi).OpenTable)
    (hc : Away C) (H : Surrounds D C) (h : ℝ) {v : CycleSpace S.degree}
    (hv : v ∈ F.cluster C D S w) :
    ∀ᶠ q in 𝓝 (h,(0:space N),v), ∀ k, ContDiffAt ℝ ∞ (F.interpolation S w _ V l C D k) q := by
  obtain ⟨a,b,ha,hab,hb⟩ := F.cluster_bounds H S w
  have he := Y.extendedProduct_open _ _ _ _ V l h (fun i => ha.trans_le (hb v hv i).2.1)
    (F.cluster_closedSite h₅ hr hX hl hd hx V H hv) ho
  have hd := H.away
  filter_upwards [he] with q hq k
  unfold interpolation
  refine ContDiffAt.mul (ContDiffAt.mul ?_ ?_) (hq k)
  · unfold Layout.spatialWeight
    apply contDiffAt_prod
    intro i _
    exact ((F.G.smooth (w i)).comp
      (f:=fun q : ℝ × space N × CycleSpace S.degree => (q.2.1,q.2.2.1 i))
      (by fun_prop)).contDiffAt
  unfold slotFrequency
  apply contDiffAt_prod
  intro i _
  exact ((Complex.ofRealCLM.contDiff.comp
    (smooth_chi (TimeSlot.bandpass_away hc hd (S.label i)))).comp
      (f:=fun q : ℝ × space N × CycleSpace S.degree => q.2.2.2 i) (by fun_prop)).contDiffAt

abbrev AmbientPhase (N m : ℕ) [NeZero N] := ℝ × space N × CycleSpace m

def localized (S : Window.Schedule (P.n+1)) (K : Body)
    (a : AmbientPhase N S.degree → ℂ) (z : space N) (h : ℝ) :=
  {u : CycleSpace S.degree | ∀ i, u.1 i ∈ interior K.pts}.indicator
    (fun u => a (h,z,u))

theorem smooth_model (h₅ : 5 ≤ N) (hr : 0 < r)
    (hX : Reference P r S (Y.A.edge ∘ w) X)
    (hl : l ∈ sheets (Y.A.edge ∘ w) (elapsed P S) X)
    (hd : d ≤ P.t/8) (hx : Y.Centered S w X d)
    (V : Y.SeriesBundle Z S w (directSet (Y.A.edge ∘ w) (elapsed P S) X))
    (ho : ∀ i hi, (V i hi).OpenTable)
    (hc : Away C) (H : Surrounds D C) :
    ∃ B : ℕ → AmbientPhase N S.degree → ℂ,
      (∀ k, ContDiff ℝ ∞ (B k)) ∧
      (∃ K, IsCompact K ∧ ∀ k, tsupport (B k) ⊆ K) ∧
      (∀ v ∈ F.cluster C D S w, ∀ᶠ y in 𝓝 ((0:ℝ),(0:space N),v),
        ∀ k, B k y = F.interpolation S w _ V l C D k y) ∧
      ∀ᶠ t : ℝ × space N in 𝓝 (0,0), ∀ k,
        F.filled S w _ V l C D (body hn hR t.2) k t.2 t.1 =
          localized S (body hn hR t.2) (B k) t.2 t.1 := by
  let A := F.interpolation S w _ V l C D
  let e : CycleSpace S.degree → AmbientPhase N S.degree := fun v => (0,0,v)
  have he : Continuous e := by unfold e;fun_prop
  obtain ⟨f,hf,hk,hg,hs⟩ := Planar.compact_germs ((F.cluster_compact H S w).image he)
    A (by
      rintro _ ⟨v,hv,rfl⟩
      exact F.cluster_near h₅ hr hX hl hd hx V ho hc H 0 hv)
  let B := fun k y => (f y:ℂ) * A k y
  refine ⟨B,hs,⟨tsupport f,hk,?_⟩,?_,?_⟩
  · intro k
    refine closure_minimal ?_ (isClosed_tsupport f)
    intro y hy
    exact subset_tsupport f (fun h => hy (by simp [B,h]))
  · intro v hv
    filter_upwards [hg _ (mem_image_of_mem e hv)] with y hy k
    simp [B,A,hy]
  have hu : ∀ v ∈ F.cluster C D S w, ((0:ℝ),(0:space N),v) ∈ interior {y | f y = 1} :=
    fun v hv => mem_interior_iff_mem_nhds.mpr (hg _ (mem_image_of_mem e hv))
  filter_upwards [F.cluster_localize H isOpen_interior hu] with t ht k
  funext v
  have heq : localized S (body hn hR t.2) (B k) t.2 t.1 v =
      (f (t.1,t.2,v):ℂ) * F.filled S w _ V l C D (body hn hR t.2) k t.2 t.1 v := by
    rw [F.filled_indicator,localized]
    simp [indicator_apply,B,A,mul_ite]
  rw [heq]
  by_cases hv : F.amplitude C D S w (body hn hR t.2) t.2 v = 0
  · simp [filled,hv]
  have hy : f (t.1,t.2,v) = 1 := interior_subset (s:={y | f y = 1}) (ht v hv)
  rw [hy,Complex.ofReal_one,one_mul]

end Polygon.Transfer.NormalForm.Sectors.Mobile
