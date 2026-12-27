import Polygon.OrbitWordParamConeJetIntegrated

/-! # Replacement of a strict visit on the moving mixed path -/

noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Mesh
open Real Filter Topology Set Metric OrbitMark OrbitFactor Tail.Fan CornerRate MeasureTheory
open Cone Cone.Slab Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window
open scoped ContDiff
variable {N : ℕ} [NeZero N] {R : Body} {hn : 3 ≤ N} {hR : Regular N R}
    {L : ℝ} {P : Subdivision hn hR L} {Y : Mesh P} {S : Window.Schedule (P.n+1)}
    {w : Y.SlotWord S} {Z : Slab} {i : Fin (S.degree+1)}

variable {J : Finset (Fin (S.degree+1))}

/-- Both adjacent masks, with the true incoming and outgoing spatial
variables. The oscillation by the total distance to the tip is removed. -/
def pathCorrection (Y : Mesh P) (Z : Slab) (S : Window.Schedule (P.n+1)) (w : Y.SlotWord S)
    (i : Fin (S.degree+1)) (J : Finset (Fin (S.degree+1)))
    (X : Fin (S.degree+1) → Plane) (l : Fin (S.degree+1) → Beam.Image)
    (h p : ℝ) (v : SceneDomain N) :=
  let T := elapsed P S
  let L := beams (Y.A.edge ∘ w) T X
  Y.masksAt S w i v *
    ((phase (p/h*(cornerTime v.1 (Y.A.edge (w i)) v.2.1 v.2.2-T i)))⁻¹ *
      (Y.partialPath Z S L J v.1 h l i v.2.1 v.2.2 p - Y.principal Z S w v.1 h i v.2.1 v.2.2 p))

lemma pathCorrection_eq (hi : i ∉ J) (X : Fin (S.degree+1) → Plane)
    (l : Fin (S.degree+1) → Beam.Image) (h p : ℝ) :
    Y.pathCorrection Z S w i J X l h p =
      Y.slotResidual Z S w i h p (elapsed P S i) := by
  funext v
  simp only [pathCorrection,partialPath,Beam.mixed,if_neg hi,Beam.actual,Temporal.bare_eq]
  rfl

theorem Shielded.leading_jets (H : Y.Shielded Z S w i) (hi : i ∉ J)
    {ε : ℝ} (hε : 0 < ε) (j : ℕ) (x : space N) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ s ∈ Icc (0:ℝ) 1,
      ∀ (X : Fin (S.degree+1) → Plane) (l : Fin (S.degree+1) → Beam.Image)
        (p : ℝ), ε ≤ |p| →
      let E := Y.pathCorrection Z S w i J X l h p
      let z := h • s • x
      let K := domain hn hR x h s
      (∀ u ∈ interior K.pts, ∀ v ∈ interior K.pts,
        ContDiffAt ℝ ∞ E (z,u,v) ∧ ‖iteratedFDeriv ℝ j E (z,u,v)‖ ≤ M*h) ∧
      (∫ v in Y.pairSamples S w i K, ‖iteratedFDeriv ℝ j E (z,v)‖) ≤ M*h := by
  obtain ⟨A,hA,ha⟩ := H.spatial_tip hε j
  obtain ⟨B,hB,hb⟩ := H.arc_tip hε j x
  refine ⟨A+B,by positivity,?_⟩
  filter_upwards [Cone.along_arc x ha,Cone.along_arc x (Tail.Fan.normal_data hn hR),
    hb,self_mem_nhdsWithin] with h hh he hh' h₀ s hs X l p hp
  rw [pathCorrection_eq hi]
  refine ⟨fun u hu v hv => ?_,(hh' s hs p hp).trans
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hA) (show 0 < h from h₀).le)⟩
  obtain ⟨hc,hd⟩ := hh s hs (he s hs) u hu v hv h p (elapsed P S i) h₀ hp
  exact ⟨hc,hd.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hB)
    (show 0 < h from h₀).le)⟩

end Polygon.Transfer.NormalForm.Sectors.Mesh
