import Polygon.OrbitWordParamConeGainPair
import Polygon.OrbitRoutePulseCoefficients

/-! # Frequency profiles for all orders of the strict diffraction symbol -/

noncomputable section
namespace Polygon.Transfer.NormalForm.Cone.Slab
open Real Filter Topology MeasureTheory Set CornerRate Hexagon.Packet Spectral
open scoped ContDiff
variable {T d h t : ℝ} {U : Set Rays} {W : Slab} {C : Cutoff}

/-- The frequency weight for the i-th term of the outgoing symbol. -/
def inverseBand (C : Cutoff) (i : ℕ) (p : ℝ) : ℂ :=
  (C.chi 3 p : ℂ) * (Complex.I / p)^i

def inverseProfile (C : Cutoff) (i : ℕ) (s : ℝ) :=
  ∫ p, inverseBand C i p * phase (s*p)

private theorem inverse_slab (hc : Away C) (i : ℕ) :
    ∃ V : Slab, V.χ = inverseBand C i ∧ Function.support V.χ ⊆ Ioc V.lo V.hi := by
  obtain ⟨V,hv,hs⟩ := frequency_slab hc
  let F := fun p => V.χ p * (Complex.I / p)^i
  have h0 (p : ℝ) (h : V.χ =ᶠ[𝓝 p] fun _ => 0) : F =ᶠ[𝓝 p] fun _ => 0 := by
    filter_upwards [h] with q hq
    simp only [F,hq,zero_mul]
  have hf : ContDiff ℝ ∞ F := by
    refine contDiff_iff_contDiffAt.mpr fun p => ?_
    by_cases hp : p = 0
    · subst p
      refine (contDiffAt_const (c:=(0:ℂ))).congr_of_eventuallyEq (h0 _ ?_)
      filter_upwards [eventually_lt_nhds V.pos] with q hq
      exact Classical.byContradiction fun hn => hq.not_ge (hs hn).1.le
    · have hi : ContDiffAt ℝ ∞ (fun q : ℝ => (q⁻¹:ℝ)) p := contDiffAt_id.inv hp
      have he : F = fun q => V.χ q * (Complex.I * ((q⁻¹:ℝ):ℂ))^i := by
        funext q
        simp only [F,div_eq_mul_inv,Complex.ofReal_inv]
      rw [he]
      exact V.smooth.contDiffAt.mul ((contDiffAt_const.mul
        (Complex.ofRealCLM.contDiff.contDiffAt.comp p hi)).pow i)
  refine ⟨⟨V.lo,V.hi,V.pos,V.ordered,F,hf,h0 _ V.left,h0 _ V.right⟩,?_,?_⟩
  · change F = inverseBand C i
    funext p
    simp [F,hv,inverseBand]
  · intro p hp
    exact hs (show V.χ p ≠ 0 from left_ne_zero_of_mul hp)

lemma inverse_integrable (hc : Away C) (i : ℕ) (s : ℝ) :
    Integrable (fun p => inverseBand C i p * phase (s*p)) := by
  obtain ⟨V,hv,hs⟩ := inverse_slab hc i
  rw [← hv]
  have hf : Continuous (fun p => V.χ p * phase (s*p)) :=
    V.smooth.continuous.mul (by unfold phase; fun_prop)
  have hv' : HasCompactSupport V.χ :=
    HasCompactSupport.of_support_subset_isCompact isCompact_Icc (hs.trans Ioc_subset_Icc_self)
  exact hf.integrable_of_hasCompactSupport hv'.mul_right

theorem inverse_tail (hc : Away C) (i j : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ s : ℝ, |s|^j * ‖inverseProfile C i s‖ ≤ M := by
  obtain ⟨V,hv,hs⟩ := inverse_slab hc i
  obtain ⟨M,hM,hm⟩ := V.rapid (isCompact_singleton (x:=(0:ℝ))) (A:=fun _ => V.χ)
    (fun _ _ => (V.smooth.comp (contDiff_snd (E:=ℝ))).contDiffAt)
    (fun _ _ => V.left) (fun _ _ => V.right) j
  refine ⟨M,hM,fun s => ?_⟩
  have he : inverseProfile C i s = V.integral V.χ s 0 := by
    rw [inverseProfile,← hv,integral,intervalIntegral.integral_of_le V.ordered,
      ←setIntegral_eq_integral_of_forall_compl_eq_zero (s:=Ioc V.lo V.hi)]
    · simp
    intro p hp
    have hz : V.χ p = 0 := Classical.byContradiction fun hn => hp (hs hn)
    rw [hz,zero_mul]
  rw [he]
  exact hm 0 rfl s 0

end Polygon.Transfer.NormalForm.Cone.Slab
