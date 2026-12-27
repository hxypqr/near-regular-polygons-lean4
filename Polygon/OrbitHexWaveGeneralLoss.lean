import Polygon.OrbitHexWaveGeneralBand
import Polygon.OrbitHexWaveUniversal

/-! Arbitrary polygon order and number of diffractions. The loss for
the true band follows from the analytic mass and stiffness forms. -/
noncomputable section
namespace Polygon.Transfer.RealBand
open Real Filter Topology OrbitMark OrbitFactor Hexagon.Packet

variable {n : ℕ} [NeZero n] {R : Body} {hn : 3 ≤ n} {hR : Regular n R}
    {L : ℝ} {C : Cutoff} {x : space n}

lemma envelope_sum (D : Envelope C L) {h : ℝ} (hh : h ∈ Set.Ioc (0:ℝ) 1) (t : ℝ) :
    sum3 hn hR C L h (t • x) =
      ∑' k, fc (signal D.a D.p h) k * curveMode hn hR x h k t := by
  let K := body hn hR (h • t • x)
  change _ = ∑' k, fc (signal D.a D.p h) k * mode K h k
  rw [← interchange K hh.1 _ (D.amplitude.summable D.smooth hh)]
  apply tsum_congr
  intro j
  have hp := (first_positive K).trans_le (eigen_ordered K (Nat.zero_le j))
  have hv := compress_mem hh.1 hp
  change kernel C L h (eigen K j) = _
  rw [D.agrees h hh.1 _ hp,(D.amplitude.expand D.smooth hh
    (show compress h (eigen K j) ∈ Set.Ioc (0:ℝ) 1 from ⟨hv.1,hv.2.le⟩)).tsum_eq]

theorem CurveDiscs.loss (H : CurveDiscs hn hR x) (D : Envelope C L) :
    Loss6 (fun h => sum3 hn hR C L h ∘ Wave.line x) := by
  obtain ⟨c,B,hc,hB,hF⟩ := H
  choose A _ hA using fun m => D.amplitude.rapid D.smooth (m+2)
  apply loss_of_series (A:=A) hc hB
  filter_upwards [hF,self_mem_nhdsWithin,
    (eventually_lt_nhds (show (0:ℝ) < 1 from zero_lt_one)).filter_mono nhdsWithin_le_nhds]
    with h hx hp hu
  have hh : h ∈ Set.Ioc (0:ℝ) 1 := ⟨hp,hu.le⟩
  exact ⟨curveMode hn hR x h,fc (signal D.a D.p h),hx,fun m => hA m h hh,
    fun t _ => envelope_sum D hh t⟩


end Polygon.Transfer.RealBand

namespace Polygon.Transfer.CircuitFamily
open Real Filter Topology OrbitMark Hexagon.Packet RealBand

variable {n r k : ℕ} [NeZero n] [NeZero r] {R : Body} {hn : 3 ≤ n} {hR : Regular n R}
    {C : Cutoff}

theorem loss (hn : 3 ≤ n) (hR : Regular n R) (B : CircuitFamily n r k)
    (hc : Away C) (d : ℕ) (x : space n) :
    Wave.Loss (5+(r:ℝ)/2) (fun h => B.bandTrace hn hR C d h ∘ Wave.line x) := by
  obtain ⟨b,hb,he⟩ := reweight B.order hc
  have hs := (RealBand.mode_discs hn hR x).loss (hb.envelope B.L).some
  intro m
  obtain ⟨A,hA⟩ := loss_project r hs (channel r d B.L) m
  refine ⟨A,?_⟩
  filter_upwards [hA,self_mem_nhdsWithin] with t ht hp
  have hf : B.bandTrace hn hR C d t ∘ Wave.line x =
      fun s => t ^ (1-(r:ℝ)/2) * channel r d B.L
        ((sum3 hn hR b B.L t ∘ Wave.line x) s) := by
    funext s
    exact to_band hn hR C B.L b r d he hp _
  rw [hf]
  exact ht

theorem bounds_of_stationary (B : CircuitFamily n r k) (hc : Away C) (d : ℕ)
    (h : ∀ x, Wave.Small (fun h =>
      B.bandTrace hn hR C d h ∘ Wave.line x - B.leading C d x h)) :
    B.Bounds hn hR C d :=
  ⟨h,B.loss hn hR hc d⟩

theorem leaf (B : CircuitFamily n r k) (hc : Away C) (d : ℕ)
    (h : ∀ x, Wave.Small (fun h =>
      B.bandTrace hn hR C d h ∘ Wave.line x - B.leading C d x h)) :
    WordProof hn hR d (Wave.moment B.W B.first d) :=
  .cycle B C (B.bounds_of_stationary hc d h)

end Polygon.Transfer.CircuitFamily
