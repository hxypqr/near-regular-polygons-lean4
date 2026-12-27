import Polygon.OrbitActualFactors

/-! Moving amplitudes. We separate the polygonal indicator from the smooth
factor and prove exact agreement on the full physical integral. -/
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

def interpolation (S : Window.Schedule (P.n+1)) (w : Y.SlotWord S)
    (J : Finset (Fin (S.degree+1))) (V : Y.SeriesBundle Z S w J)
    (l : Fin (S.degree+1) → Beam.Image) (C D : Cutoff) (k : ℕ)
    (q : ℝ × space N × CycleSpace S.degree) :=
  (F.G.layout q.2.1).spatialWeight w q.2.2.1 * slotFrequency S C D q.2.2.2 *
    Y.extendedProduct Z S w J V l k q.2.1 q.1 q.2.2

def filled (S : Window.Schedule (P.n+1)) (w : Y.SlotWord S)
    (J : Finset (Fin (S.degree+1))) (V : Y.SeriesBundle Z S w J)
    (l : Fin (S.degree+1) → Beam.Image) (C D : Cutoff) (K : Body) (k : ℕ)
    (z : space N) (h : ℝ) (v : CycleSpace S.degree) :=
  F.amplitude C D S w K z v * Y.extendedProduct Z S w J V l k z h v

lemma filled_indicator (V : Y.SeriesBundle Z S w J) (l : Fin (S.degree+1) → Beam.Image)
    (C D : Cutoff) (K : Body) (k : ℕ) (z : space N) (h : ℝ) (v : CycleSpace S.degree) :
    F.filled S w J V l C D K k z h v =
      {u : CycleSpace S.degree | ∀ i, u.1 i ∈ interior K.pts}.indicator
        (fun u => F.interpolation S w J V l C D k (h,z,u)) v := by
  simp [filled,amplitude,Set.indicator_apply,interpolation,ite_mul]

lemma interpolation_smooth (V : Y.SeriesBundle Z S w J) (hc : Away C) (hd : Away D)
    (k : ℕ) (h : ℝ) {v : CycleSpace S.degree} (hp : ∀ i, 0 < v.2 i)
    (hx : ∀ i, Y.ClosedSite Z S w J V l 0 i (v.1 (previous i)) (v.1 i)) :
    ContDiffAt ℝ ∞ (F.interpolation S w J V l C D k) (h,0,v) := by
  unfold interpolation
  refine ContDiffAt.mul (ContDiffAt.mul ?_ ?_) (Y.extendedProduct_smooth Z S w J V l k h hp hx)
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

theorem actual_sites (h₅ : 5 ≤ N) (hr : 0 < r)
    (hX : Reference P r S (Y.A.edge ∘ w) X)
    (hl : l ∈ sheets (Y.A.edge ∘ w) (elapsed P S) X)
    (hd : d ≤ P.t/8) (hx : Y.Centered S w X d)
    (V : Y.SeriesBundle Z S w (directSet (Y.A.edge ∘ w) (elapsed P S) X)) :
    ∀ᶠ z in 𝓝 (0:space N), ∀ {K : Body}, Tail.Fan.NormalData K z →
      ∀ (C D : Cutoff) (v : CycleSpace S.degree), F.amplitude C D S w K z v ≠ 0 →
        ∀ i, 0 < v.2 i ∧ Y.FactorSite Z S w _ V l z i (v.1 (previous i)) (v.1 i) := by
  let J := directSet (Y.A.edge ∘ w) (elapsed P S) X
  have hV : ∀ᶠ z in 𝓝 (0:space N), ∀ i ∈ Jᶜ,
      ∀ hi : i ∉ J, z ∈ Metric.closedBall 0 (V i hi).a := by
    rw [eventually_all_finset]
    intro i hi
    filter_upwards [Metric.closedBall_mem_nhds (0:space N) (V i (Finset.mem_compl.mp hi)).pos]
      with z hz h using hz
  filter_upwards [F.ready,hX.direct_bounds h₅ hr hl,hV] with z hz hdir hz' K G C D v hv i
  have hs := F.active_support hz (C:=C) (D:=D) (S:=S) (w:=w) (K:=K) (v:=v) hv
  refine ⟨((S.label i).bandpass C D).band.positive_freq _ (hs i).2.2,?_⟩
  by_cases hi : i ∈ J
  · have hu := Metric.closedBall_subset_closedBall hd (hx v.1 (fun j => (hs j).2.1))
    have he := (hdir v.1 hu i hi).1
    rw [Beam.pathLength,if_pos hi] at he
    rw [FactorSite,dif_pos hi]
    exact he
  rw [FactorSite,dif_neg hi]
  exact ⟨⟨hz' i (Finset.mem_compl.mpr hi) hi,(hs (previous i)).2.1,(hs i).2.1⟩,
    siteScene_inside G (hs (previous i)).1 (hs i).1⟩

theorem filled_eq (h₅ : 5 ≤ N) (hr : 0 < r)
    (hX : Reference P r S (Y.A.edge ∘ w) X)
    (hl : l ∈ sheets (Y.A.edge ∘ w) (elapsed P S) X)
    (hd : d ≤ P.t/8) (hx : Y.Centered S w X d)
    (V : Y.SeriesBundle Z S w (directSet (Y.A.edge ∘ w) (elapsed P S) X)) :
    ∀ᶠ z in 𝓝 (0:space N), ∀ {K : Body}, Tail.Fan.NormalData K z →
      ∀ (C D : Cutoff) (k : ℕ) (h : ℝ), 0 < h →
        F.filled S w _ V l C D K k z h = F.symbol S w _ V l C D K k z h := by
  filter_upwards [F.actual_sites h₅ hr hX hl hd hx V] with z hz K G C D k h hh
  funext v
  by_cases hv : F.amplitude C D S w K z v = 0
  · simp [filled,symbol,hv]
  unfold filled symbol extendedProduct
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  obtain ⟨hp,hi⟩ := hz G C D v hv i
  exact Y.extendedFactor_eq _ _ _ _ V l k hh hp hi

theorem active_smooth_zero (h₅ : 5 ≤ N) (hr : 0 < r)
    (hX : Reference P r S (Y.A.edge ∘ w) X)
    (hl : l ∈ sheets (Y.A.edge ∘ w) (elapsed P S) X)
    (hd : d ≤ P.t/8) (hx : Y.Centered S w X d)
    (V : Y.SeriesBundle Z S w (directSet (Y.A.edge ∘ w) (elapsed P S) X))
    (hc : Away C) (hb : Away D) (k : ℕ) {v : CycleSpace S.degree}
    (hv : F.amplitude C D S w (body hn hR 0) 0 v ≠ 0) :
    ContDiffAt ℝ ∞ (F.interpolation S w _ V l C D k) (0,0,v) ∧
    F.interpolation S w _ V l C D k (0,0,v) =
      (F.G.layout 0).spatialWeight w v.1 * slotFrequency S C D v.2 *
        Y.zeroProduct Z S w (directSet (Y.A.edge ∘ w) (elapsed P S) X) l 0 v := by
  have he := (F.actual_sites h₅ hr hX hl hd hx V).self_of_nhds
    (normal_data hn hR).self_of_nhds C D v hv
  refine ⟨F.interpolation_smooth V hc hb k 0 (fun i => (he i).1)
    (fun i => FactorSite.closed _ _ _ _ _ _ _ (he i).2),?_⟩
  unfold interpolation
  exact congrArg (_ * ·) (Y.extendedProduct_zero _ _ _ _ V l k (fun i => (he i).1)
    (fun i => (he i).2))

theorem actual_cycles (h₅ : 5 ≤ N) {r : ℝ} (hr : 0 < r)
    {e : Fin (S.degree+1) → Fin N} (hX : Reference P r S e X) :
    let J := directSet e (elapsed P S) X
    ∀ᶠ d in 𝓝[>] (0:ℝ),
    ∀ {Y : Mesh P} {Z : Slab} (F : Mobile Y Z) (w : Y.SlotWord S),
    e = Y.A.edge ∘ w → Y.Centered S w X d → Y.ShortPair Z d →
    ∀ hs : ∀ i, i ∉ J → Y.Shielded Z S w i,
    ∀ {ι : Type} (b : HilbertBasis ι ℂ Ambient) {C D : Cutoff} (hc : Away C)
      (H : Surrounds D C) (x : space N) (q : ℝ) (k : ℕ), q ≤ k →
      Rate q (fun h s => spatialTrace b (F.product (h • s • x) hc H.away h S w) -
        ∑ l ∈ sheets e (elapsed P S) X,
          physicalMass S.degree J.card (Y.slotPhase S w X J l (h • s • x))
            (F.filled S w J (seriesBundle hs) l C D (domain hn hR x h s)
              (truncationOrder S k) (h • s • x) h) h) := by
  intro J
  filter_upwards [local_cycles h₅ hr hX,
      (eventually_le_nhds (show 0 < P.t/8 from div_pos P.pos (by norm_num))).filter_mono
        nhdsWithin_le_nhds]
    with d he hd Y Z F w he' hx hshort hs ι b C D hc H x q k hk
  subst e
  let V := seriesBundle hs
  let L := sheets (Y.A.edge ∘ w) (elapsed P S) X
  obtain ⟨A,hA⟩ := he F w rfl hx hshort hs b hc H x q k hk
  have hu : ∀ᶠ z in 𝓝 (0:space N), ∀ l ∈ L, ∀ {K : Body}, Tail.Fan.NormalData K z →
      ∀ (C D : Cutoff) (k : ℕ) (h : ℝ), 0 < h →
        F.filled S w J V l C D K k z h = F.symbol S w J V l C D K k z h :=
    (eventually_all_finset L).mpr fun _ hl => F.filled_eq h₅ hr hX hl hd hx V
  refine ⟨A,?_⟩
  filter_upwards [hA,Cone.along_arc x hu,Cone.along_arc x (normal_data hn hR),self_mem_nhdsWithin]
    with h ha hU hG (hh : 0 < h) s hs'
  convert ha s hs' using 3
  apply Finset.sum_congr rfl
  intro l hl
  exact congrArg (fun a => physicalMass S.degree J.card
    (Y.slotPhase S w X J l (h • s • x)) a h) (hU s hs' l hl (hG s hs') C D _ h hh)

end Polygon.Transfer.NormalForm.Sectors.Mobile
