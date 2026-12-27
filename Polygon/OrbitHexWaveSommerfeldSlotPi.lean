import Polygon.OrbitHexWaveSommerfeldSlotLoop
import Polygon.OrbitHexWaveSommerfeldPiJoint

/-! Spatial and frequency integrals for a mixed schedule of single and
double apertures, with the endpoint convention used in geometric tests. -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Real Filter Topology MeasureTheory Set Tail Tail.Fan OrbitMark OrbitFactor
open Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window Cone

variable {N : ℕ} [NeZero N] {K : Body} {p : space N}
    {R : Body} {hn : 3 ≤ N} {hR : Regular N R} {L : ℝ} {P : Subdivision hn hR L}

namespace Mesh

variable (Y : Mesh P)

def slotProduct (Z : Slab) (C D : Cutoff) (x : space N) (h s : ℝ)
    (S : Window.Schedule (P.n+1)) (w : Y.SlotWord S) :=
  let F := Y.slotDensity (domain hn hR x h s) (h • s • x) Z C D h
  frequencyProduct (fun i => F (S.label i,w i))

theorem slot_pi (Z : Slab) (C D : Cutoff) (x : space N) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ s ∈ Icc (0:ℝ) 1, ∀ S : Window.Schedule (P.n+1),
      ∀ w : Y.SlotWord S,
      Integrable (Function.uncurry (Y.slotProduct Z C D x h s S w)) (volume.prod volume) ∧
      Y.slotIntegral Z C D x h s S w = (∫ X, ∫ Q, Y.slotProduct Z C D x h s S w X Q) ∧
      Y.slotIntegral Z C D x h s S w = (∫ Q, ∫ X, Y.slotProduct Z C D x h s S w X Q) := by
  filter_upwards [Cone.along_arc x Y.fine.valid,Cone.along_arc x (normal_data hn hR)]
    with h hv ho s hs S w
  let K := domain hn hR x h s
  let p := h • s • x
  let F := Y.slotDensity K p Z C D h
  have he (a : Y.Tag) : Absolute (F a) :=
    (hv s hs).absolute Y.fine.smooth (ho s hs) _ _ _ _ _
  have ha : (fun a => averageKernel (F a)) = Y.slotKernel K p Z C D h := by
    ext1 a
    exact Layout.average _ _ _ _ _ _ _ _
  have hf : atBand F F (labeled S.label w) = (fun i => F (S.label i,w i)) := by
    ext1 i
    cases i using Fin.lastCases
    · rw [atBand,Fin.lastCases_last]; rfl
    · rw [atBand,Fin.lastCases_castSucc]; rfl
  have hx := loop_pi he he (labeled S.label w)
  have hp := loop_pi_swap he he (labeled S.label w)
  rw [ha,hf] at hx hp
  exact ⟨frequencyProduct_integrable (F:=fun i => F (S.label i,w i)) (fun i => he _),hx,hp⟩

def slotJoint (Z : Slab) (C D : Cutoff) (x : space N) (h s : ℝ)
    (S : Window.Schedule (P.n+1)) (w : Y.SlotWord S) (z : CycleSpace S.degree) :=
  Y.slotProduct Z C D x h s S w (shiftSites z.1) z.2

theorem slot_joint (Z : Slab) (C D : Cutoff) (x : space N) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ s ∈ Icc (0:ℝ) 1, ∀ S : Window.Schedule (P.n+1),
      ∀ w : Y.SlotWord S,
      Integrable (Y.slotJoint Z C D x h s S w) ∧
      Y.slotIntegral Z C D x h s S w = ∫ z, Y.slotJoint Z C D x h s S w z := by
  filter_upwards [Y.slot_pi Z C D x] with h hi s hs S w
  obtain ⟨h₁,h₂,_⟩ := hi s hs S w
  have hm := (shiftSites_preserving (n:=S.degree)).prod
    (MeasurePreserving.id (volume : Measure (Fin (S.degree+1) → ℝ)))
  have ht : Integrable (Y.slotJoint Z C D x h s S w) :=
    hm.integrable_comp_of_integrable h₁
  refine ⟨ht,h₂.trans ?_⟩
  refine Eq.trans ?_ (integral_prod _ ht).symm
  exact (shiftSites_integral (fun X => ∫ Q, Y.slotProduct Z C D x h s S w X Q)).symm

end Mesh
end Polygon.Transfer.NormalForm.Sectors

