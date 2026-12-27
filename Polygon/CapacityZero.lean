import Polygon.StrictSpace

/-! The gradient component of a Dirichlet pair vanishes outside the
open body. This includes the boundary with no regularity assumptions. -/
noncomputable section
namespace Polygon.Strict
open MeasureTheory Filter Set
open scoped Topology

theorem vanish_grad {K : Body} {z : Pair} (hz : z ∈ H0 K) :
    ∀ᵐ x ∂volume, x ∉ interior K.pts → z.2 x = 0 := by
  change z ∈ closure (tests K : Set Pair) at hz
  obtain ⟨v,hv,ht⟩ := mem_closure_iff_seq_limit.mp hz
  have he : ∀ᵐ x ∂volume, ∀ n : ℕ, x ∉ interior K.pts → (v n).2 x = 0 := by
    apply ae_all_iff.mpr
    intro n
    obtain ⟨u,hu,hs,hpair⟩ := hv n
    rw [← hpair]
    filter_upwards [(vector_mem hu).coeFn_toLp] with x hx hx'
    change (vector_mem hu).toLp _ x = 0
    rw [hx,grad,(Trials.away (u := u) (fun h => hx' (hs h))).2,map_zero]
  have hf : Tendsto (fun i => (v i).2) atTop (𝓝 z.2) := (continuous_snd.tendsto z).comp ht
  obtain ⟨φ,_,hφ⟩ := (tendstoInMeasure_of_tendsto_Lp hf).exists_seq_tendsto_ae
  filter_upwards [he,hφ] with x hx hφx hx'
  exact tendsto_nhds_unique hφx
    (tendsto_const_nhds.congr' (Eventually.of_forall fun i => (hx (φ i) hx').symm))

end Polygon.Strict
