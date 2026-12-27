import Polygon.OrbitHexWaveSommerfeldMovingDerivative

/-! A common compact spatial support suffices for strong differentiability. -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Coherent.Moving
open Real Filter Topology Set Metric MeasureTheory FourierTransform
open Transfer.Ray Hexagon.Packet Hexagon.Packet.Spectral
open scoped ContDiff InnerProductSpace ComplexConjugate SchwartzMap
variable {v u ξ η : Plane} {r R s t h : ℝ}


variable {U V : ℝ → Ambient} {u v : ℝ → Plane → ℂ} {K : Set Plane}

lemma compact_majorant (hK : IsCompact K)
    (hc : Continuous (Function.uncurry v))
    (hs : ∀ s ∈ Icc (t-1) (t+1), ∀ x ∉ K, v s x = 0) :
    ∃ B : Plane → ℝ, Integrable (fun x => B x^2) ∧
      ∀ s ∈ Icc (t-1) (t+1), ∀ x, ‖v s x‖ ≤ B x := by
  obtain ⟨C,hC⟩ := (isCompact_Icc.prod hK).exists_bound_of_continuousOn
    (s:=Icc (t-1) (t+1) ×ˢ K) hc.continuousOn
  refine ⟨K.indicator (fun _ => C),?_,?_⟩
  · have hf : IntegrableOn (fun _ : Plane => C^2) K volume :=
      integrableOn_const (show volume K ≠ ⊤ from hK.measure_lt_top.ne)
    refine (hf.integrable_indicator hK.measurableSet).congr (Eventually.of_forall fun x => ?_)
    by_cases hx : x ∈ K <;> simp [hx]
  intro s ht x
  by_cases hx : x ∈ K
  · rw [indicator_of_mem hx]
    exact hC (s,x) ⟨ht,hx⟩
  rw [hs s ht x hx,norm_zero,indicator_of_notMem hx]

theorem compact_derivative (hu : ∀ s, ∀ᵐ x ∂volume, U s x = u s x)
    (hv : ∀ s, ∀ᵐ x ∂volume, V s x = v s x)
    (hd : ∀ s x, HasDerivAt (fun a => u a x) (v s x) s)
    (hc : Continuous (Function.uncurry v)) (hK : IsCompact K)
    (hs : ∀ s ∈ Icc (t-1) (t+1), ∀ x ∉ K, v s x = 0) :
    HasDerivAt U (V t) t := by
  obtain ⟨_,hB,hb⟩ := compact_majorant hK hc hs
  exact ambient_derivative hu hv hd hB hb

end Polygon.Transfer.NormalForm.Sectors.Coherent.Moving

