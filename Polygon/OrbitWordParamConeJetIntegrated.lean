import Polygon.OrbitWordParamConeJetShield

/-! # Integrated spatial derivative estimates on the moving sampling region -/

noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Mesh
open Real Filter Topology Set Metric OrbitMark OrbitFactor Tail.Fan CornerRate MeasureTheory
open Cone Cone.Slab Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window
open scoped ContDiff
variable {N : ℕ} [NeZero N] {R : Body} {hn : 3 ≤ N} {hR : Regular N R}
    {L : ℝ} {P : Subdivision hn hR L} {Y : Mesh P} {S : Window.Schedule (P.n+1)}
    {w : Y.SlotWord S} {Z : Slab} {i : Fin (S.degree+1)}

def sampleSquare (Y : Mesh P) (S : Window.Schedule (P.n+1)) (w : Y.SlotWord S)
    (i : Fin (S.degree+1)) :=
  Y.A.supports (w (previous i)) ×ˢ Y.A.supports (w i)

def pairSamples (Y : Mesh P) (S : Window.Schedule (P.n+1)) (w : Y.SlotWord S)
    (i : Fin (S.degree+1)) (K : Body) :=
  Y.sampleSquare S w i ∩ (interior K.pts ×ˢ interior K.pts)

lemma sampleSquare_compact : IsCompact (Y.sampleSquare S w i) :=
  (Y.fine.smooth.support _).isCompact.prod (Y.fine.smooth.support _).isCompact

lemma pairSamples_measurable (K : Body) : MeasurableSet (Y.pairSamples S w i K) :=
  sampleSquare_compact.measurableSet.inter
    (isOpen_interior.measurableSet.prod isOpen_interior.measurableSet)

def residualJet (Y : Mesh P) (Z : Slab) (S : Window.Schedule (P.n+1)) (w : Y.SlotWord S)
    (i : Fin (S.degree+1)) (j : ℕ) (z : space N) (h p t : ℝ) (v : Plane × Plane) :=
  iteratedFDeriv ℝ j (Y.slotResidual Z S w i h p t) (z,v)

lemma jetNorm_cont {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {z : E} {f : E → ℂ} (hf : ContDiffAt ℝ ∞ f z) (j : ℕ) :
    ContinuousAt (fun v => ‖iteratedFDeriv ℝ j f v‖) z :=
  (hf.continuousAt_iteratedFDeriv (k:=j) (WithTop.coe_le_coe.mpr le_top)).norm

theorem Shielded.integrated_tip (H : Y.Shielded Z S w i) {ε : ℝ} (hε : 0 < ε) (j : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ z in 𝓝 (0:space N), ∀ {K : Body},
      Tail.Fan.NormalData K z → ∀ h p t : ℝ, 0 < h → ε ≤ |p| →
        IntegrableOn (fun v => ‖Y.residualJet Z S w i j z h p t v‖) (Y.pairSamples S w i K) ∧
        (∫ v in Y.pairSamples S w i K, ‖Y.residualJet Z S w i j z h p t v‖) ≤ B*h := by
  obtain ⟨M,hM,hm⟩ := H.spatial_tip hε j
  refine ⟨volume.real (Y.sampleSquare S w i)*M,by positivity,?_⟩
  filter_upwards [hm] with z hz
  intro K G h p t hh hp
  let f := Y.residualJet Z S w i j z h p t
  let V := Y.pairSamples S w i K
  have hs : V ⊆ Y.sampleSquare S w i := inter_subset_left

  have hf : ContinuousOn (fun v => ‖f v‖) V := by
    intro v hv
    have hc := (hz G v.1 hv.2.1 v.2 hv.2.2 h p t hh hp).1
    exact ((jetNorm_cont hc j).comp
      (f:=fun v => (z,v)) (by fun_prop)).continuousWithinAt
  have hb (v) (hv : v ∈ V) : ‖f v‖ ≤ M*h := (hz G v.1 hv.2.1 v.2 hv.2.2 h p t hh hp).2
  have hi : IntegrableOn (fun _ => M*h) V :=
    (integrableOn_const (sampleSquare_compact (Y:=Y) (S:=S) (w:=w) (i:=i)).measure_ne_top).mono_set hs
  have hb' : ∀ᵐ v ∂volume.restrict V, ‖f v‖ ≤ M*h :=
    (ae_restrict_mem (pairSamples_measurable (Y:=Y) (S:=S) (w:=w) (i:=i) K)).mono hb
  have hi' : IntegrableOn (fun v => ‖f v‖) V := by
    refine hi.mono' (hf.aestronglyMeasurable (pairSamples_measurable (Y:=Y) (S:=S) (w:=w) (i:=i) K)) ?_
    filter_upwards [hb'] with v hv
    rw [Real.norm_of_nonneg (ContinuousMultilinearMap.opNorm_nonneg _)]
    exact hv
  refine ⟨hi',(integral_mono_ae hi' hi hb').trans ?_⟩
  rw [setIntegral_const,smul_eq_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_right (measureReal_mono hs (sampleSquare_compact (Y:=Y) (S:=S) (w:=w) (i:=i)).measure_ne_top)
    (by positivity)

theorem Shielded.arc_tip (H : Y.Shielded Z S w i) {ε : ℝ} (hε : 0 < ε) (j : ℕ)
    (x : space N) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ s ∈ Icc (0:ℝ) 1, ∀ p : ℝ, ε ≤ |p| →
      (∫ v in Y.pairSamples S w i (domain hn hR x h s),
        ‖Y.residualJet Z S w i j (h • s • x) h p (elapsed P S i) v‖) ≤ B*h := by
  obtain ⟨B,hB,hb⟩ := H.integrated_tip hε j
  refine ⟨B,hB,?_⟩
  filter_upwards [Cone.along_arc x hb,Cone.along_arc x (Tail.Fan.normal_data hn hR),
    self_mem_nhdsWithin] with h hh he hh' s hs p hp
  exact (hh s hs (he s hs) h p _ hh' hp).2

end Polygon.Transfer.NormalForm.Sectors.Mesh
