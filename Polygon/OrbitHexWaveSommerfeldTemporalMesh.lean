import Polygon.OrbitHexWaveSommerfeldTemporalMeas

/-! Total time localization for individual words of the actual moving
mesh. Its error is uniform in the interpolation parameter and rapidly
decreasing at every order. -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Real Filter Topology Set MeasureTheory Tail Tail.Fan OrbitMark OrbitFactor
open Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window
open Cone Temporal

variable {C D : Cutoff} {N : ℕ} [NeZero N]
namespace Mesh
variable {R : Body} {hn : 3 ≤ N} {hR : Regular N R} {L : ℝ}
    {P : Subdivision hn hR L} (Y : Mesh P)

def siteValue (C D : Cutoff) (x : space N) (h s : ℝ) (w : Y.Word) :=
  Y.A.frequencyIntegral (domain hn hR x h s) (h • s • x) Y.W C D h P.t w

def shortValue (hc : Away C) (hd : Away D) (x : space N) (h s : ℝ) (w : Y.Word) :=
  Y.A.transient (domain hn hR x h s) (h • s • x) Y.W hc hd h P.t w

theorem siteValue_eq (C D : Cutoff) (x : space N) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ s ∈ Icc (0:ℝ) 1, ∀ w : Y.Word,
      Integrable (Y.siteValue C D x h s w) ∧
      Y.integral C D x h s w = ∫ X, Y.siteValue C D x h s w X := by
  filter_upwards [Y.joint C D x] with h hj s hs w
  obtain ⟨hi,he⟩ := hj s hs w
  have hf : Integrable (Y.integrand C D x h s w) (volume.prod volume) := hi
  have hu := hf.integral_prod_left
  have he := he.trans (integral_prod _ hf)
  simp only [packet_eq] at hu he
  exact ⟨hu,he⟩

theorem shortValue_error (hc : Away C) (hd : Away D) (x : space N) (q : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ s ∈ Icc (0:ℝ) 1, ∀ w : Y.Word,
      Integrable (Y.shortValue hc hd x h s w) ∧
      ‖Y.integral C D x h s w - ∫ X, Y.shortValue hc hd x h s w X‖ ≤
        (∫ X, ‖Y.A.spatialWeight w X‖) * (M*h^q) := by
  obtain ⟨a,ha,hg⟩ := Y.A.safe_near hn hR
  obtain ⟨M,hM,hm⟩ := Y.A.transient_error (n:=P.n) Y.W hc hd ha q
  refine ⟨M,hM,?_⟩
  filter_upwards [Y.siteValue_eq C D x,Cone.along_arc x hg,self_mem_nhdsWithin,
    (eventually_lt_nhds (zero_lt_one : (0:ℝ) < 1)).filter_mono nhdsWithin_le_nhds]
    with h he hs' hh hu s hs w
  change 0 < h at hh
  obtain ⟨hi,hv⟩ := he s hs w
  let U := Y.siteValue C D x h s w
  let V := Y.shortValue hc hd x h s w
  have ha : Measurable V := Layout.transient_meas Y.fine.smooth (hs' s hs) _ _ _ _ _ _ _
  have hF := (Layout.spatialWeight_integrable Y.fine.smooth w).norm.mul_const (M*h^q)
  have hb (X) : ‖(U-V) X‖ ≤ ‖Y.A.spatialWeight w X‖ * (M*h^q) :=
    hm _ _ (hs' s hs) _ _ w X hh hu.le
  have hdiff : Integrable (U-V) := hF.mono' (hi.aestronglyMeasurable.sub
    ha.aestronglyMeasurable) (Eventually.of_forall hb)
  have hV : Integrable V := by
    have hI : Integrable (U-(U-V)) := hi.sub hdiff
    rwa [sub_sub_cancel] at hI
  refine ⟨hV,?_⟩
  rw [hv,←integral_sub hi hV,←integral_mul_const]
  exact norm_integral_le_of_norm_le hF (Eventually.of_forall hb)

end Mesh
end Polygon.Transfer.NormalForm.Sectors
