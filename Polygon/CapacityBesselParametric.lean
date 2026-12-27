import Polygon.CapacityBesselSector

/-! Continuity and differentiation under the angular integral.
The compact neighborhood used for domination stays away from the vertex. -/

noncomputable section
namespace Polygon.Capacity.Arc
open Real Set Topology Filter MeasureTheory

def clip (b x : ℝ) := min b (max 0 x)

@[fun_prop] lemma clip_continuous (b : ℝ) : Continuous (clip b) := by unfold clip; fun_prop

lemma clip_mem {b : ℝ} (hb : 0 ≤ b) (x : ℝ) : clip b x ∈ Icc 0 b :=
  ⟨le_min hb (le_max_left ..),min_le_left ..⟩

lemma clip_eq {b x : ℝ} (hx : x ∈ Icc 0 b) : clip b x = x := by
  rw [clip,max_eq_right hx.1,min_eq_right hx.2]

lemma moment_congr {u v : ℝ → ℝ} (h : EqOn u v (Icc 0 π)) (n : ℕ) :
    moment u n = moment v n := by
  apply BesselSector.integral_eq pi_pos.le
  intro t ht
  exact congrArg (· * basis n t) (h (Ioo_subset_Icc_self ht))

lemma coeff_congr {u v : ℝ → ℝ} (h : EqOn u v (Icc 0 π)) (n : ℕ) :
    coeff u n = coeff v n := by
  rw [coeff,coeff,moment_congr h]

variable {u v : ℝ → ℝ → ℝ} {s : Set ℝ}

lemma section_cont (hu : ContinuousOn (Function.uncurry u) (s ×ˢ Icc 0 π))
    {r : ℝ} (hr : r ∈ s) : ContinuousOn (u r) (Icc 0 π) :=
  hu.comp (f := fun t => (r,t)) (continuous_const.prodMk continuous_id).continuousOn
    (fun _ ht => ⟨hr,ht⟩)

lemma moment_cont (hu : ContinuousOn (Function.uncurry u) (Icc 0 1 ×ˢ Icc 0 π)) (n : ℕ) :
    ContinuousOn (fun r => moment (u r) n) (Icc 0 1) := by
  let w (r t : ℝ) := u (clip 1 r) (clip π t) * basis n t
  have hc : Continuous (Function.uncurry w) :=
    (hu.comp_continuous (f := fun p : ℝ × ℝ => (clip 1 p.1,clip π p.2))
      (by fun_prop) (fun p => ⟨clip_mem zero_le_one _,clip_mem pi_pos.le _⟩)).mul
        ((continuous_basis n).comp continuous_snd)
  apply (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (μ := volume) hc 0 π).continuousOn.congr
  intro r hr
  apply BesselSector.integral_eq pi_pos.le
  intro t ht
  change u r t * basis n t = u (clip 1 r) (clip π t) * basis n t
  rw [clip_eq hr,clip_eq (Ioo_subset_Icc_self ht)]

lemma moment_deriv (hu : ContinuousOn (Function.uncurry u) (Ioo 0 1 ×ˢ Icc 0 π))
    (hv : ContinuousOn (Function.uncurry v) (Ioo 0 1 ×ˢ Icc 0 π))
    (hd : ∀ x ∈ Ioo (0:ℝ) 1, ∀ t ∈ Icc 0 π, HasDerivAt (fun y => u y t) (v x t) x)
    {r : ℝ} (hr : r ∈ Ioo (0:ℝ) 1) (n : ℕ) :
    HasDerivAt (fun x => moment (u x) n) (moment (v r) n) r := by
  obtain ⟨a,b,_,hs,hsub⟩ := exists_Icc_mem_subset_of_mem_nhds (isOpen_Ioo.mem_nhds hr)
  obtain ⟨C,hC⟩ := (isCompact_Icc.prod (isCompact_Icc (a := (0:ℝ)) (b := π))).exists_bound_of_continuousOn
    (hv.mono (prod_mono hsub (Subset.refl _)))
  have hi {w : ℝ → ℝ → ℝ} (hw : ContinuousOn (Function.uncurry w) (Ioo 0 1 ×ˢ Icc 0 π))
      {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) :
      IntervalIntegrable (fun t => w x t * basis n t) volume 0 π :=
    ((section_cont hw hx).mul (continuous_basis n).continuousOn).intervalIntegrable_of_Icc pi_pos.le
  have ht {t : ℝ} (h : t ∈ uIoc 0 π) : t ∈ Icc 0 π := by
    rw [uIoc_of_le pi_pos.le] at h
    exact ⟨h.1.le,h.2⟩
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun x t => u x t * basis n t) (F' := fun x t => v x t * basis n t)
    (bound := fun _ => C) hs ?_ (hi hu hr)
    (intervalIntegrable_iff.mp (hi hv hr)).aestronglyMeasurable ?_
    intervalIntegrable_const ?_).2
  · filter_upwards [hs] with x hx
    exact (intervalIntegrable_iff.mp (hi hu (hsub hx))).aestronglyMeasurable
  · filter_upwards with t htt x hx
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (abs_sin_le_one _)).trans
      (hC (x,t) ⟨hx,ht htt⟩)
  · filter_upwards with t htt x hx
    exact (hd x (hsub hx) t (ht htt)).mul_const _

end Polygon.Capacity.Arc
