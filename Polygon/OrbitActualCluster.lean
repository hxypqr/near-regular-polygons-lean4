import Polygon.OrbitActualInterpolation

/-! Joint smoothness on the full limiting support, including limits of moving
interior configurations. No boundary smoothness is assumed of the indicator. -/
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


def cluster (C D : Cutoff) (S : Window.Schedule (P.n+1)) (w : Y.SlotWord S) :=
  {v : CycleSpace S.degree | ((0:space N),v) ∈
    tsupport (fun q : space N × CycleSpace S.degree =>
      F.amplitude C D S w (body hn hR q.1) q.1 q.2)}

lemma cluster_bounds (H : Surrounds D C) (S : Window.Schedule (P.n+1)) (w : Y.SlotWord S) :
    ∃ a b : ℝ, 0 < a ∧ a ≤ b ∧ ∀ v ∈ F.cluster C D S w,
      ∀ i, v.1 i ∈ Y.A.supports (w i) ∧ v.2 i ∈ Icc a b := by
  obtain ⟨a,b,ha,hab,hb⟩ := bandpass_interval H
  refine ⟨a,b,ha,hab,?_⟩
  intro v hv i
  let A := Function.support (fun q : space N × CycleSpace S.degree =>
    F.amplitude C D S w (body hn hR q.1) q.1 q.2)
  let f := 𝓝[A] ((0:space N),v)
  haveI : f.NeBot := mem_closure_iff_nhdsWithin_neBot.mp hv
  have hu : Tendsto (fun q : space N × CycleSpace S.degree => q.1) f (𝓝 0) :=
    (continuous_fst.tendsto _).mono_left nhdsWithin_le_nhds
  have he : ∀ᶠ q in f, q.2.1 i ∈ Y.A.supports (w i) ∧ q.2.2 i ∈ Icc a b := by
    filter_upwards [hu.eventually F.ready,show ∀ᶠ q in f, q ∈ A from self_mem_nhdsWithin]
      with q hq he
    have hs := F.active_support hq (C:=C) (D:=D) (S:=S) (w:=w)
      (K:=body hn hR q.1) (v:=q.2) he i
    exact ⟨hs.2.1,hb _ _ hs.2.2⟩
  have hx : Continuous (fun q : space N × CycleSpace S.degree => q.2.1 i) := by fun_prop
  have hp : Continuous (fun q : space N × CycleSpace S.degree => q.2.2 i) := by fun_prop
  exact ⟨(isClosed_tsupport _).mem_of_tendsto
    ((hx.tendsto _).mono_left nhdsWithin_le_nhds) (he.mono fun _ h => h.1),
    isClosed_Icc.mem_of_tendsto
      ((hp.tendsto _).mono_left nhdsWithin_le_nhds) (he.mono fun _ h => h.2)⟩

lemma cluster_compact (H : Surrounds D C) (S : Window.Schedule (P.n+1)) (w : Y.SlotWord S) :
    IsCompact (F.cluster C D S w) := by
  obtain ⟨a,b,ha,hab,hb⟩ := F.cluster_bounds H S w
  have hc : IsClosed (F.cluster C D S w) := (isClosed_tsupport _).preimage
    (show Continuous (fun v : CycleSpace S.degree => ((0:space N),v)) by fun_prop)
  have hx := isCompact_univ_pi (fun i => (Y.fine.smooth.support (w i)).isCompact)
  have hp := isCompact_univ_pi (fun _ : Fin (S.degree+1) => isCompact_Icc (a:=a) (b:=b))
  exact (hx.prod hp).of_isClosed_subset hc (fun v hv =>
    ⟨fun i _ => (hb v hv i).1,fun i _ => (hb v hv i).2⟩)

theorem cluster_smooth (h₅ : 5 ≤ N) (hr : 0 < r)
    (hX : Reference P r S (Y.A.edge ∘ w) X)
    (hl : l ∈ sheets (Y.A.edge ∘ w) (elapsed P S) X)
    (hd : d ≤ P.t/8) (hx : Y.Centered S w X d)
    (V : Y.SeriesBundle Z S w (directSet (Y.A.edge ∘ w) (elapsed P S) X))
    (hc : Away C) (H : Surrounds D C) (k : ℕ) (h : ℝ) {v : CycleSpace S.degree}
    (hv : v ∈ F.cluster C D S w) :
    ContDiffAt ℝ ∞ (F.interpolation S w _ V l C D k) (h,0,v) := by
  let J := directSet (Y.A.edge ∘ w) (elapsed P S) X
  obtain ⟨a,b,ha,hab,hb⟩ := F.cluster_bounds H S w
  apply F.interpolation_smooth V hc H.away k h (fun i => ha.trans_le (hb v hv i).2.1)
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

/-- The moving physical supports eventually fit inside *any* open neighborhood of
the compact limiting support, simultaneously in the deformation and the scale. -/
theorem cluster_localize (H : Surrounds D C)
    {U : Set (ℝ × space N × CycleSpace S.degree)} (ho : IsOpen U)
    (hu : ∀ v ∈ F.cluster C D S w, (0,0,v) ∈ U) :
    ∀ᶠ t : ℝ × space N in 𝓝 (0,0), ∀ v,
      F.amplitude C D S w (body hn hR t.2) t.2 v ≠ 0 → (t.1,t.2,v) ∈ U := by
  obtain ⟨a,b,ha,hab,hb⟩ := bandpass_interval H
  let K : Set (CycleSpace S.degree) :=
    (univ.pi (fun i => Y.A.supports (w i))) ×ˢ (univ.pi (fun _ => Icc a b))
  have hk : IsCompact K := (isCompact_univ_pi
    (fun i => (Y.fine.smooth.support (w i)).isCompact)).prod
      (isCompact_univ_pi fun _ => isCompact_Icc)
  have he : ∀ᶠ t : ℝ × space N in 𝓝 (0,0), ∀ v ∈ K,
      F.amplitude C D S w (body hn hR t.2) t.2 v ≠ 0 → (t.1,t.2,v) ∈ U := by
    apply hk.eventually_forall_of_forall_eventually
    intro v _
    by_cases hv : v ∈ F.cluster C D S w
    · have ht : Continuous (fun t : (ℝ × space N) × CycleSpace S.degree =>
          (t.1.1,t.1.2,t.2)) := by fun_prop
      filter_upwards [(ht.tendsto ((0,0),v)).eventually (ho.mem_nhds (hu v hv))]
        with t ht _ using ht
    let A := fun q : space N × CycleSpace S.degree =>
      F.amplitude C D S w (body hn hR q.1) q.1 q.2
    have ht : Continuous (fun t : (ℝ × space N) × CycleSpace S.degree =>
        (t.1.2,t.2)) := by fun_prop
    have ha' : (0,v) ∈ (tsupport A)ᶜ := hv
    filter_upwards [(ht.tendsto ((0,0),v)).eventually
      ((isClosed_tsupport A).isOpen_compl.mem_nhds ha')] with t ht hn
    exact False.elim (ht (subset_tsupport A hn))
  filter_upwards [he,(continuous_snd.tendsto ((0:ℝ),(0:space N))).eventually F.ready]
    with t ht hr v hv
  have hs := F.active_support hr (C:=C) (D:=D) (S:=S) (w:=w)
    (K:=body hn hR t.2) (v:=v) hv
  exact ht v ⟨fun i _ => (hs i).2.1,fun i _ => hb _ _ (hs i).2.2⟩ hv

end Polygon.Transfer.NormalForm.Sectors.Mobile
