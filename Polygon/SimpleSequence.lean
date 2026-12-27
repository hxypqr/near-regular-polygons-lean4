import Polygon.SimpleSequenceTrial
import Polygon.SimpleSequenceShift

/-! # A sign-changing minimizing sequence under multiplicity

The first two variational eigenvalues being equal gives unit, zero-mean
tests with error at most the square of the regularization scale. Rellich
compactness preserves both the unit norm and the zero mean. The resulting
almost-everywhere limit vanishes outside the open domain, and the positive
and negative sets overlap in positive measure after one fixed translation.
-/

noncomputable section
namespace Polygon
namespace Strict
open MeasureTheory Set Filter Topology

theorem changing_sequence {K : Body} (he : eigen K 0 = eigen K 1) : ChangingSequence K := by
  obtain ⟨w,hw,hn,hb,hm⟩ := zero_mean_seq he
  have hstep (i : ℕ) : step i ≤ 1 := by
    unfold step
    rw [div_le_one (by positivity)]
    linarith [Nat.cast_nonneg (α:=ℝ) i]
  let C := eigen K 0 + 2
  have hne := eigen_nonneg K 0
  have h₁ (i) : ‖(w i).1‖ ≤ C := by rw [hn]; unfold C; linarith
  have h₂ (i) : ‖(w i).2‖ ≤ C := by
    have hi := pow_le_one₀ (step_pos i).le (hstep i) (n:=2)
    unfold C
    nlinarith [hb i,sq_nonneg (‖(w i).2‖ - 1)]
  obtain ⟨φ,z,hφ,hlim⟩ := rellich K w C hw h₁ h₂
  have hunit : ‖z‖ = 1 := tendsto_nhds_unique hlim.norm
    (tendsto_const_nhds.congr' (Eventually.of_forall fun i => (hn _).symm))
  have hmean : (∫ x in interior K.pts, z x) = 0 := by
    rw [← bodyIndicator_inner]
    exact tendsto_nhds_unique (tendsto_const_nhds.inner hlim)
      (tendsto_const_nhds.congr' (Eventually.of_forall fun i => (hm _).symm))
  obtain ⟨ψ,hψ,hae⟩ := (tendstoInMeasure_of_tendsto_Lp hlim).exists_seq_tendsto_ae
  let σ := φ ∘ ψ
  have htest (i) : ∃ (u : Plane → ℝ) (hu : Trials.Smooth u),
      tsupport u ⊆ interior K.pts ∧ pair hu = w (σ i) := hw (σ i)
  choose u hu hs hv using htest
  have hrep : ∀ᵐ x ∂volume, ∀ i, (w (σ i)).1 x = u i x := by
    apply ae_all_iff.mpr
    intro i
    rw [← hv i]
    exact (scalar_mem (hu i)).coeFn_toLp
  have hpt : ∀ᵐ x ∂volume, Tendsto (fun i => u i x) atTop (𝓝 (z x)) := by
    filter_upwards [hae,hrep] with x hx hx'
    exact hx.congr' (Eventually.of_forall hx')
  have hvan : ∀ᵐ x ∂volume, x ∉ interior K.pts → z x = 0 := by
    filter_upwards [hpt] with x hx hx'
    apply tendsto_nhds_unique hx
    exact tendsto_const_nhds.congr' (Eventually.of_forall fun i =>
      (Trials.away (u:=u i) (fun h => hx' (hs i h))).1.symm)
  obtain ⟨hp,hneg⟩ := signs_of_mean_zero hunit hmean hvan
  obtain ⟨h,hcross⟩ := crossing_of_signs K z hp hneg
  refine ⟨u,step ∘ σ,z,h,hu,hs,?_,fun _ => step_pos _,fun _ => hstep _,
    step_lim.comp (hφ.comp hψ).tendsto_atTop,?_,hpt,hcross⟩
  · intro i
    rw [← pair_mass (hu i),hv i,hn,one_pow]
  · intro i
    rw [← pair_energy (hu i),hv i]
    exact hb (σ i)

end Strict
end Polygon
