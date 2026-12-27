import Polygon.TailCircle
import Polygon.TailDecay

/-! Diagonal convergence for every Taylor order. -/
noncomputable section
namespace Polygon.Tail
open Real Metric Set Filter Topology

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The scalar restriction of the remainder extends to a complex
disk, with a bound required only on the circle. -/
def Circle (K : Body) (t : ℝ) (f : V → ℝ) (p : ℕ → V → ℝ) : Prop :=
  ∀ x : V, ∃ c b : ℝ, 0 < c ∧ ∀ᶠ i in atTop,
    ∃ F : ℂ → ℂ, DiffContOnCl ℂ F (ball 0 (window c (gapHeight K i))) ∧
      (∀ z ∈ sphere (0:ℂ) (window c (gapHeight K i)),
        ‖F z‖ ≤ majorant t b (gapHeight K i)) ∧
      ∀ᶠ s : ℝ in 𝓝 0, Complex.ofReal (f (s • x) - p i (s • x)) = F (s:ℂ)

theorem Circle.limit {K : Body} {t : ℝ} (ht : 0 < t)
    {f : V → ℝ} {p : ℕ → V → ℝ} (h : Circle K t f p)
    {Q : FormalMultilinearSeries ℝ V ℝ} {P : ℕ → FormalMultilinearSeries ℝ V ℝ}
    (hf : HasFPowerSeriesAt f Q 0) (hp : ∀ i, HasFPowerSeriesAt (p i) (P i) 0)
    (k : ℕ) (x : V) :
    Tendsto (fun i => P i k (fun _ => x)) atTop (𝓝 (Q k (fun _ => x))) := by
  obtain ⟨c,b,hc,hh⟩ := h x
  refine vanish (K := K) (b := b) ht hc k ?_
  filter_upwards [hh] with i hi
  obtain ⟨F,hF,hb,he⟩ := hi
  let L := ContinuousLinearMap.toSpanSingleton ℝ x
  have hu : HasFPowerSeriesAt (f - p i) (Q - P i) (L 0) := by
    rw [map_zero]
    exact hf.sub (hp i)
  have hv := hu.compContinuousLinearMap (u := L) (x := 0)
  have hq := congrArg (fun W : FormalMultilinearSeries ℝ ℝ ℝ => W.coeff k)
    (hv.analyticAt.hasFPowerSeriesAt.eq_formalMultilinearSeries hv)
  simp only [FormalMultilinearSeries.coeff_ofScalars] at hq
  have hw : 0 < window c (gapHeight K i) :=
    div_pos hc (add_pos one_pos (gapHeight_pos K i))
  have hd := bound hw hv.analyticAt hF hb he k
  rw [hq] at hd
  change |(Q - P i) k (L ∘ (fun _ => (1:ℝ)))| ≤ _ at hd
  have hv' : L ∘ (fun _ : Fin k => (1:ℝ)) = fun _ => x := by
    funext j
    simp [L]
  rw [hv'] at hd
  exact hd

end Polygon.Tail
