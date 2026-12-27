import Polygon.OrbitSectorPeak
import Polygon.OrbitSectorFreeStep

/-! # Excluding infinity and the initial time from the maximum principle -/

noncomputable section
namespace Polygon
namespace CornerRate.Sector
open Real MeasureTheory Filter Topology Set Kernel Construction
attribute [local instance] Construction.realSpace Construction.realBorel pathSpace pathBorel

variable {δ M t : ℝ} {F : ℝ → Plane → ℝ} {x : Plane} {u : ℕ → ℝ} {y : ℕ → Plane}

lemma Caloric.escapes (H : Caloric δ F) : escapes δ F := by
  intro u y hu hy
  obtain ⟨B,hB⟩ := H.bound
  have hz := (left_mem_Icc.mpr (zero_le_one : (0:ℝ) ≤ 1))
  have hg := H.spatial hz
  have hl : Tendsto (fun i => Kernel.mean (u i) (fun z => ‖F 0 z‖) (y i))
      atTop (𝓝 0) := by
    have hl' : Tendsto (fun i => Kernel.mean (u i) (fun z => ‖F 0 z‖) (y i))
        atTop (𝓝 (∫ _ : Construction.Pair, (0:ℝ) ∂standard)) := by
      apply free_scaled (g:=fun _ z => ‖F 0 z‖) (G:=fun _ => 0) (B:=B)
        (Eventually.of_forall fun i => (hu i).1) (Eventually.of_forall fun _ => hg.norm)
        (Eventually.of_forall fun i z => by simpa using hB 0 hz z)
      intro z
      have hn : Tendsto (fun i => ‖y i + sqrt (2*u i) • z‖) atTop atTop := by
        apply Filter.tendsto_atTop.mpr
        intro A
        filter_upwards [hy.eventually (eventually_ge_atTop (A+sqrt 2 * ‖z‖))] with i hi
        have hh : ‖sqrt (2*u i) • z‖ ≤ sqrt 2 * ‖z‖ := by
          rw [norm_smul,Real.norm_of_nonneg (sqrt_nonneg _)]
          gcongr
          linarith [(hu i).2]
        have hd := norm_sub_le (y i + sqrt (2*u i) • z) (sqrt (2*u i) • z)
        rw [add_sub_cancel_right] at hd
        change A + sqrt 2 * ‖z‖ ≤ ‖y i‖ at hi
        linarith
      simpa using (H.decay (fun _ => 0) _ (fun _ => hz) hn).norm
    simpa using hl'
  have hr : Tendsto (fun i => run δ (u i) (F 0) (y i)) atTop (𝓝 0) :=
    squeeze_zero_norm (fun i => run_free δ (hu i).1 hg.measurable (hB _ hz) _) hl
  simpa only [gap,sub_zero,norm_zero] using
    (hr.sub (H.decay u y (fun i => Ioc_subset_Icc_self (hu i)) hy)).norm

lemma eq_initial (hd : δ ∈ Ioo 0 π) (H : Caloric δ F)
    (hu : ∀ i, u i ∈ Ioc (0:ℝ) 1) (hy : Tendsto y atTop (𝓝 x))
    (ht : Tendsto u atTop (𝓝 0)) (hx : x ∈ closure (cone δ)) :
    Tendsto (fun i => run δ (u i) (F 0) (y i)) atTop (𝓝 (F 0 x)) := by
  obtain ⟨B,hB⟩ := H.bound
  have hz := left_mem_Icc.mpr (zero_le_one : (0:ℝ) ≤ 1)
  have hf := (H.spatial hz).measurable
  have hi : ∀ᶠ i in atTop, 0 < u i := Eventually.of_forall fun i => (hu i).1
  by_cases hm : x ∈ cone δ
  · obtain ⟨C,_,hl⟩ := cone_loss hd hm
    have he : Tendsto (fun i => run δ (u i) (F 0) (y i) -
        Kernel.mean (u i) (F 0) (y i)) atTop (𝓝 0) := by
      apply squeeze_zero_norm' _ (show Tendsto (fun i => C*(u i)^2*B) atTop (𝓝 0) by
        simpa using ((ht.pow 2).const_mul C).mul_const B)
      filter_upwards [hy.eventually hl] with i hi
      exact (free_error hd (hu i).1 hf (hB _ hz) _).trans
        (mul_le_mul_of_nonneg_right (hi _ (hu i).1) ((norm_nonneg _).trans (hB 0 hz x)))
    have hm' := free_limit_zero H.toEnvelope hz ht hi tendsto_const_nhds hy
      (Eventually.of_forall fun _ => hz)
    simpa using he.add hm'
  have hw := H.wall 0 hz x ⟨hx, fun h => hm (interior_subset h)⟩
  rw [hw]
  apply squeeze_zero_norm (fun i => run_free δ (hu i).1 hf (hB _ hz) _)
  have hl := free_limit_zero H.toEnvelope.abs hz ht hi tendsto_const_nhds hy
    (Eventually.of_forall fun _ => hz)
  simpa only [hw,norm_zero] using hl

lemma Peak.positive_time (P : Peak δ F M t x u y)
    (hd : δ ∈ Ioo 0 π) (H : Caloric δ F) : 0 < t := by
  apply P.time.1.lt_of_ne
  rintro rfl
  have hi := eq_initial hd H P.ts P.yl P.tl
    (mem_closure_of_tendsto P.yl (Eventually.of_forall P.ys))
  have hj : Tendsto (fun i => F (u i) (y i)) atTop (𝓝 (F 0 x)) :=
    (H.cont _ P.time x).tendsto.comp (P.tl.prodMk_nhds P.yl)
  have he := tendsto_nhds_unique P.limit (hi.sub hj).norm
  exact P.pos.ne' (by simpa using he)

end CornerRate.Sector
end Polygon
