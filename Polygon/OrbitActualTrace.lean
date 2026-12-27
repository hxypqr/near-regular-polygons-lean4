import Polygon.OrbitMobileTraceRapid
import Polygon.OrbitSpatialExactClassical

/-! Moving gates in the exact spatial-frequency trace formula.
The dominating function for all gate products is chosen on the original mesh. -/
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

def amplitude (C D : Cutoff) (S : Window.Schedule (P.n+1)) (w : Y.SlotWord S)
    (K : Body) (z : space N) (v : CycleSpace S.degree) :=
  (univ.pi (fun _ : Fin (S.degree+1) => interior K.pts)).indicator
    ((F.G.layout z).spatialWeight w) v.1 * slotFrequency S C D v.2

def field (C D : Cutoff) (S : Window.Schedule (P.n+1)) (w : Y.SlotWord S)
    (K : Body) (z : space N) (h : ℝ) (v : CycleSpace S.degree) :=
  F.amplitude C D S w K z v * ((↑(2*π*h):ℂ)⁻¹)^(S.degree+1) *
    Y.slotBare Z z h S w v.1 v.2

lemma field_eq {s : ℝ} {x : space N} (hz : F.Ready (h • s • x)) (C D : Cutoff)
    (S : Window.Schedule (P.n+1)) (w : Y.SlotWord S) :
    F.field C D S w (domain hn hR x h s) (h • s • x) h =
      (F.place _ hz).slotField Z C D x h s S w := by
  funext v
  rw [slot_formula]
  rfl

set_option maxHeartbeats 900000 in
theorem product_field (b : HilbertBasis ι ℂ Ambient)
    (hc : Away C) (hd : Away D) {x : space N} {s : ℝ} (hh : 0 < h)
    (hz : F.Ready (h • s • x)) (G : Tail.Fan.NormalData (domain hn hR x h s) (h • s • x))
    (S : Window.Schedule (P.n+1)) (w : Y.SlotWord S) :
    let z := h • s • x
    let f := F.field C D S w (domain hn hR x h s) z h
    Integrable f ∧ spatialTrace b (F.product z hc hd h S w) = ∫ v, f v := by
  intro z f
  let Y' := F.place z hz
  let K := domain hn hR x h s
  let W := Y'.slotDensity K z Z C D h
  have he (a : Y'.Tag) : Absolute (W a) :=
    hz.valid.absolute Y'.fine.smooth G _ _ _ _ _
  have ha : (fun a => averageKernel (W a)) = Y'.slotKernel K z Z C D h := by
    ext1 a
    exact Layout.average _ _ _ _ _ _ _ _
  have hf : atBand W W (labeled S.label w) = (fun i => W (S.label i,w i)) := by
    ext1 i
    cases i using Fin.lastCases
    · rw [atBand,Fin.lastCases_last]; rfl
    · rw [atBand,Fin.lastCases_castSucc]; rfl
  have hx := loop_pi he he (labeled S.label w)
  rw [ha,hf] at hx
  have h₁ := frequencyProduct_integrable (F:=fun i => W (S.label i,w i)) (fun i => he _)
  have hm := (shiftSites_preserving (n:=S.degree)).prod
    (MeasurePreserving.id (volume : Measure (Fin (S.degree+1) → ℝ)))
  have ht : Integrable (Y'.slotJoint Z C D x h s S w) := hm.integrable_comp_of_integrable h₁
  have hJ : f = Y'.slotJoint Z C D x h s S w :=
    (F.field_eq hz C D S w).trans (funext fun v => (Y'.slot_packet_eq Z C D x h s S w v).symm)
  rw [hJ,F.product_trace b hz G hc hd hh]
  refine ⟨ht,hx.trans ?_⟩
  refine Eq.trans ?_ (integral_prod _ ht).symm
  exact (shiftSites_integral (fun X => ∫ Q, Y'.slotProduct Z C D x h s S w X Q)).symm

theorem amplitude_cost (C D : Cutoff) (S : Window.Schedule (P.n+1)) (w : Y.SlotWord S) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (z : space N), F.Ready z → ∀ K : Body,
      Integrable (F.amplitude C D S w K z) ∧
        (∫ v, ‖F.amplitude C D S w K z v‖) ≤ M := by
  obtain ⟨g,hi,hp,hg⟩ := F.majorant
  let G := fun X : Fin (S.degree+1) → Plane => ∏ i, g (X i)
  have hG : Integrable G :=
    Integrable.fintype_prod (f:=fun _ : Fin (S.degree+1) => g)
      (μ:=fun _ => volume) (fun _ => hi)
  have hA := (hG.mul_prod (slotFrequency_integrable S C D).norm)
  refine ⟨∫ v : CycleSpace S.degree, ‖G v.1 * ‖slotFrequency S C D v.2‖‖,(integral_nonneg (fun _ => norm_nonneg _)),fun z hz K => ?_⟩
  let Y' := F.place z hz
  have hf := ((Y'.slot_amplitude C D S w).choose_spec K z).1
  change Integrable (F.amplitude C D S w K z) at hf
  refine ⟨hf,integral_mono hf.norm hA.norm ?_⟩
  intro v
  have hu : ‖(F.G.layout z).spatialWeight w v.1‖ ≤ G v.1 := by
    rw [Layout.spatialWeight,norm_prod]
    exact Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun i _ => hg _ hz (w i) _)
  simp only [amplitude,norm_mul,Real.norm_of_nonneg ((norm_nonneg _).trans hu),
    Real.norm_of_nonneg (norm_nonneg _)]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  by_cases hv : v.1 ∈ univ.pi (fun _ : Fin (S.degree+1) => interior K.pts)
  · rw [indicator_of_mem hv]
    exact hu
  rw [indicator_of_notMem hv,norm_zero]
  exact (norm_nonneg _).trans hu

end Polygon.Transfer.NormalForm.Sectors.Mobile
