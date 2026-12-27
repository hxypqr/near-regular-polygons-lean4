import Polygon.OrbitDensityLocus

/-! # Compact localization for the full-plane rapid integral -/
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

lemma tube {b : AmbientPhase N S.degree → ℝ} {K : Set (CycleSpace S.degree)}
    (hk : IsCompact K) (hb : ∀ v ∈ K, ∀ᶠ y in 𝓝 ((0:ℝ),(0:space N),v), b y = 1) :
    ∀ᶠ t in 𝓝 ((0:ℝ),(0:space N)), ∀ v ∈ K, b (t.1,t.2,v) = 1 := by
  let a : (ℝ × space N) × CycleSpace S.degree → AmbientPhase N S.degree :=
    fun t => (t.1.1,t.1.2,t.2)
  have ha : Continuous a := by unfold a;fun_prop
  let O := a ⁻¹' (interior {q | b q = 1})
  let t : ℝ × space N := (0,0)
  have h : ({t} : Set (ℝ × space N)) ×ˢ K ⊆ O := by
    rintro ⟨u,v⟩ ⟨(rfl : u = t),hv⟩
    exact mem_interior_iff_mem_nhds.mpr (hb v hv)
  obtain ⟨U,W,ho,_,hu,hw,hs⟩ :=
    generalized_tube_lemma isCompact_singleton hk (isOpen_interior.preimage ha) h
  filter_upwards [ho.mem_nhds (hu (mem_singleton t))] with y hy v hv
  change a (y,v) ∈ {q | b q = 1}
  exact interior_subset (hs (show (y,v) ∈ U ×ˢ W from ⟨hy,hw hv⟩))

variable (F : Mobile Y Z)

lemma on_active (hd : 0 < d) (hb : InBand C D d)
    (hs : ∀ j, Y.A.supports (w j) ⊆ closedBall (X j) d)
    (hr : inside R J X)
    (hm : ∀ j i, m j = some i → X j ∈ Shear.Billiard.edge 0 i) :
    ∀ᶠ z in 𝓝 (0:space N), ∀ v : CycleSpace S.degree,
      Unfold.gate F w m z v.1 ≠ 0 → slotFrequency S C D v.2 ≠ 0 → v ∈ active Y w J X d := by
  have h₁ := gate_support F (by positivity : 0 < 2*d) hs (by linarith) hm
  filter_upwards [F.ready,h₁] with z hz hu v hg hf
  have hx : ∀ j, X j ∈ interior R.pts → v.1 j ∈ Y.A.supports (w j) := by
    intro j hj
    have he := gate_active F hz hg j
    cases hv : m j with
    | none => rwa [hv,foldSite] at he
    | some i => exact (((Shear.Billiard.regular hn hR).edge_mem (hm j i hv)).2 hj).elim
  refine ⟨?_,fun i hi => ⟨hx _ (hr i hi).1,hx _ (hr i hi).2⟩⟩
  rw [mem_closedBall,Prod.dist_eq,max_le_iff]
  refine ⟨(dist_pi_le_iff (by positivity)).mpr fun i => (mem_ball.mp (hu _ hg i)).le,?_⟩
  refine (dist_pi_le_iff (by positivity)).mpr fun i => le_trans ?_ (by linarith : d ≤ 2*d)
  have he := Finset.prod_ne_zero_iff.mp hf i (Finset.mem_univ _)
  exact (hb (S.label i) (v.2 i) (left_ne_zero_of_mul (Complex.ofReal_ne_zero.mp he))).le

def amp (w : Y.SlotWord S) (m : Fin (S.degree+1) → Option (Fin N))
    (V : Y.SeriesBundle Z S w J) (l : Fin (S.degree+1) → Beam.Image) (C D : Cutoff) (k : ℕ)
    (q : AmbientPhase N S.degree) :=
  (Unfold.weight m:ℂ) * Unfold.gate F w m q.2.1 q.2.2.1 * Y.freeInterpolation S w J V l C D k q

set_option maxHeartbeats 1300000 in
lemma cutoff (hd : 0 < d)
    (ht : ∀ i, diskChart 0 R (X i) (4*d) (m i))
    (hu : ∀ v ∈ closedBall (X,(1:Samples S.degree)) (2*d), regular P S (Y.A.edge ∘ w) l J v)
    (V : Y.SeriesBundle Z S w J) (ho : ∀ i hi, (V i hi).OpenTable) (hc : Away C) (hd' : Away D)
    (k : ℕ) :
    ∃ b : AmbientPhase N S.degree → ℝ, ContDiff ℝ ∞ (fun q => (b q:ℂ) * amp F w m V l C D k q) ∧
      (∀ q, b q ≠ 0 → q.2.2 ∈ closedBall (X,(1:Samples S.degree)) (3*d)) ∧
      ∀ᶠ t in 𝓝 ((0:ℝ),(0:space N)), ∀ v ∈ active Y w J X d,
        b (t.1,t.2,v) = 1 := by
  let e : CycleSpace S.degree → AmbientPhase N S.degree := fun v => (0,0,v)
  have he : Continuous e := by unfold e;fun_prop
  let A := {q : AmbientPhase N S.degree | ContDiffAt ℝ ∞ (amp F w m V l C D k) q ∧
    q.2.2 ∈ ball (X,(1:Samples S.degree)) (3*d)}
  have ha : e '' active Y w J X d ⊆ interior A := by
    rintro _ ⟨v,hv,rfl⟩
    have h₁ := free V hc hd' ho v (hu v hv.1) hv.2
    have h₂ : ∀ i, v.1 i ∈ ball (X i) (4*d) := by
      have h := mem_closedBall.mp hv.1
      rw [Prod.dist_eq,max_le_iff] at h
      exact fun i => mem_ball.mpr ((dist_le_pi_dist v.1 X i).trans_lt (h.1.trans_lt (by linarith)))
    have h₃ := (continuous_snd.snd.tendsto (e v)).eventually (isOpen_ball.mem_nhds
      (show v ∈ ball (X,(1:Samples S.degree)) (3*d) from
        mem_ball.mpr ((mem_closedBall.mp hv.1).trans_lt (by linarith))))
    refine mem_interior_iff_mem_nhds.mpr ?_
    filter_upwards [h₁,gate_smooth F ht w v h₂,h₃] with q hv' hg hz
    exact ⟨(contDiffAt_const.mul hg).mul (hv' k),hz⟩
  have hk := compact Y w J X d
  obtain ⟨b,hb,_,hs,hbK⟩ := Planar.compact_plateau (hk.image he) isOpen_interior ha

  have hh : tsupport b ⊆ A := hs.trans interior_subset
  refine ⟨b,?_,fun q hq => ball_subset_closedBall (hh (subset_tsupport b hq)).2,
    tube hk (fun v hv => hbK _ (mem_image_of_mem e hv))⟩
  apply contDiff_iff_contDiffAt.mpr
  intro q
  by_cases hq : q ∈ tsupport b
  · exact ((Complex.ofRealCLM.contDiff.comp hb).contDiffAt).mul (hh hq).1
  refine (contDiffAt_const (c:=(0:ℂ))).congr_of_eventuallyEq ?_
  filter_upwards [(isClosed_tsupport b).isOpen_compl.mem_nhds hq] with y hy
  rw [image_eq_zero_of_notMem_tsupport hy,Complex.ofReal_zero,zero_mul]

end Rapid
end Mesh
end Polygon.Transfer.NormalForm.Sectors
