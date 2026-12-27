import Polygon.OrbitWordParamConeSmooth
import Polygon.OrbitHexWaveSommerfeldReach

/-! # Independent spatial and time scales in the local sector decomposition

The chart radius is fixed before the time subdivision. The spatial
resolution can subsequently be taken as small as needed for the given
subdivision. Both choices remain valid under all small vertex motions. -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Real Filter Topology MeasureTheory Set Tail Tail.Fan OrbitMark OrbitFactor
open Hexagon.Packet Hexagon.Packet.Spectral
variable {N : ℕ} [NeZero N] {R : Body} {hn : 3 ≤ N} {hR : Regular N R}
    {A : Layout N} {ρ ε : ℝ}

structure Fine (hn : 3 ≤ N) (hR : Regular N R) (A : Layout N) (ρ ε : ℝ) : Prop where
  smooth : A.Smooth
  centers : ∀ i, A.c i ∈ interior (body hn hR 0).pts
  masks : ∀ i, (A.m i).InBall (A.c i) ε
  valid : ∀ᶠ p in 𝓝 (0 : space N), A.Valid (body hn hR p) (displaced p) ρ

theorem fine_layouts (hN : 5 ≤ N) (hn : 3 ≤ N) (hR : Regular N R) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ρ → ∃ A, Fine hn hR A ρ ε := by
  obtain ⟨d,hd,hs⟩ := separated_uniform hn
  let ρ := d/4
  refine ⟨ρ,by unfold ρ; positivity,fun ε hε hr => ?_⟩
  obtain ⟨n,c,m,hc,hm,hf,hv,ht⟩ := smooth_masks hn hR hε
  choose e he using fun i => fixed_side hN hn hR (hc i) (r:=3*ρ) (d:=d)
    (by unfold ρ;positivity) (by unfold ρ;linarith) hs.self_of_nhds
  refine ⟨⟨n,c,m,e⟩,⟨fun i => (hf i).1,fun i => (hf i).2,hv⟩,hc,hm,?_⟩
  filter_upwards [ht,eventually_all.mpr he] with p hp hq
  refine ⟨fun i => ?_,fun x hx => hp x (interior_subset hx),hq⟩
  filter_upwards [hm i] with x hx using fun h => hx (lt_of_le_of_lt hr h)

theorem Fine.support (H : Fine hn hR A ρ ε) (i : Fin A.count) :
    tsupport (A.m i).f ⊆ Metric.closedBall (A.c i) ε := by
  apply closure_minimal _ Metric.isClosed_closedBall
  intro x hx
  rw [Metric.mem_closedBall]
  by_contra! h
  have he : {y | ¬ (ε < dist y (A.c i) → (A.m i).f y = 0)} ∈ 𝓝 x := by
    filter_upwards [(continuous_id.dist continuous_const).continuousAt.eventually
        (lt_mem_nhds h),(H.smooth.smooth i).continuous.continuousAt.eventually
        (isClosed_singleton.isOpen_compl.mem_nhds (show (A.m i).f x ∈ ({0}:Set ℂ)ᶜ from hx))] with y hy hz
    exact fun ht => hz (ht hy)
  exact (Measure.measure_pos_of_mem_nhds volume he).ne' (ae_iff.mp (H.masks i))

end Polygon.Transfer.NormalForm.Sectors
