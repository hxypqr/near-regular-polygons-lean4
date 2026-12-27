import Polygon.OrbitHexWaveSommerfeldSlotPi

/-! Factor each term as the physical local wave responses, a compact
frequency weight and an endpoint mask. No regularity of the polygonal
boundary indicator is required. -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Real Filter Topology MeasureTheory Set Tail Tail.Fan OrbitMark OrbitFactor
open Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window Cone

variable {N : ℕ} [NeZero N] {R : Body} {hn : 3 ≤ N} {hR : Regular N R}
    {L : ℝ} {P : Subdivision hn hR L}

def slotFrequency {n : ℕ} (S : Window.Schedule n) (C D : Cutoff)
    (Q : Fin (S.degree+1) → ℝ) : ℂ :=
  ∏ i, (((S.label i).bandpass C D).chi 3 (Q i) : ℂ)

lemma slotFrequency_integrable {n : ℕ} (S : Window.Schedule n) (C D : Cutoff) :
    Integrable (slotFrequency S C D) := by
  refine Integrable.fintype_prod (f:=fun i p => (((S.label i).bandpass C D).chi 3 p:ℂ))
    (μ:=fun _ => volume) (fun i => ?_)
  have hc : HasCompactSupport (((S.label i).bandpass C D).chi 3) :=
    ((S.label i).bandpass C D).band.compact.mul_right
  exact (Complex.continuous_ofReal.comp (Region.density_chi_cont _)).integrable_of_hasCompactSupport
    (hc.comp_left (show (↑(0:ℝ):ℂ) = 0 by simp))

namespace Mesh
variable (Y : Mesh P)

def slotApertures (Z : Slab) (S : Window.Schedule (P.n+1)) (i : Fin (S.degree+1)) :=
  (S.label i).aperture Y.W Z

def slotPacket (C D : Cutoff) (K : Body) (p : space N)
    (S : Window.Schedule (P.n+1)) (w : Y.SlotWord S) :
    Slab.Configuration (Fin (S.degree+1)) (CycleSpace S.degree) where
  δ i := Tail.Fan.delta p (Y.A.edge (w i))
  T i := (S.label i).instant P.t
  f z := z.2
  x z i := centerFrame p (Y.A.edge (w i)) (z.1 (previous i))
  y z i := centerFrame p (Y.A.edge (w i)) (z.1 i)
  amplitude z := (univ.pi (fun _ : Fin (S.degree+1) => interior K.pts)).indicator
    (Y.A.spatialWeight w) z.1 * slotFrequency S C D z.2

theorem slot_packet_eq (Z : Slab) (C D : Cutoff) (x : space N) (h s : ℝ)
    (S : Window.Schedule (P.n+1)) (w : Y.SlotWord S) (z : CycleSpace S.degree) :
    Y.slotJoint Z C D x h s S w z =
      (Y.slotPacket C D (domain hn hR x h s) (h • s • x) S w).density
        (Y.slotApertures Z S) h z := by
  let K := domain hn hR x h s
  by_cases hs : ∀ i, z.1 i ∈ interior K.pts
  · have hx : z.1 ∈ univ.pi (fun _ : Fin (S.degree+1) => interior K.pts) := fun i _ => hs i
    simp only [K] at hx hs
    simp only [slotJoint,slotProduct,frequencyProduct,slotDensity,Layout.density,
      Region.slabDensity,shiftSites,previous_next,indicator_of_mem (hs _),Region.waveDensity,
      Complex.real_smul,Slab.Configuration.density,slotPacket,slotApertures,indicator_of_mem hx,
      Slab.normalized,slotFrequency,Layout.spatialWeight,Finset.prod_mul_distrib,
      Finset.prod_const,Finset.card_univ,Fintype.card_fin,Complex.ofReal_inv]
    ring
  have hx : z.1 ∉ univ.pi (fun _ : Fin (S.degree+1) => interior K.pts) :=
    fun e => hs (fun i => e i (mem_univ _))
  obtain ⟨i,hi⟩ := not_forall.mp hs
  have hz : shiftSites z.1 (i+1) ∉ interior K.pts := by simpa only [shiftSites,previous_next] using hi
  simp only [K] at hx hz
  simp only [Slab.Configuration.density,slotPacket,indicator_of_notMem hx,zero_mul]
  simp only [slotJoint,slotProduct,frequencyProduct]
  refine Finset.prod_eq_zero (Finset.mem_univ (i+1)) ?_
  rw [slotDensity,Layout.density,Region.slabDensity,indicator_of_notMem hz]

theorem slot_amplitude (C D : Cutoff) (S : Window.Schedule (P.n+1)) (w : Y.SlotWord S) :
    ∃ M : ℝ, ∀ K p,
      Integrable (Y.slotPacket C D K p S w).amplitude ∧
      (∫ z, ‖(Y.slotPacket C D K p S w).amplitude z‖) ≤ M := by
  have hs := Layout.spatialWeight_integrable Y.fine.smooth w
  have hf := slotFrequency_integrable S C D
  have hj := (hs.mul_prod hf).norm
  refine ⟨∫ z : CycleSpace S.degree, ‖Y.A.spatialWeight w z.1 * slotFrequency S C D z.2‖,
    fun K p => ?_⟩
  have hu : MeasurableSet (univ.pi (fun _ : Fin (S.degree+1) => interior K.pts)) :=
    MeasurableSet.univ_pi fun _ => isOpen_interior.measurableSet
  have hi : Integrable (Y.slotPacket C D K p S w).amplitude := (hs.indicator hu).mul_prod hf
  refine ⟨hi,integral_mono hi.norm hj ?_⟩
  intro z
  by_cases h : z.1 ∈ univ.pi (fun _ : Fin (S.degree+1) => interior K.pts)
  · simp [slotPacket,h]
  simp [slotPacket,h]
  positivity

end Mesh
end Polygon.Transfer.NormalForm.Sectors

