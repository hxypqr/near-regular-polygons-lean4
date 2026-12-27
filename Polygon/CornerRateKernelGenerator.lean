import Polygon.CornerRateKernelDifference
import Polygon.CornerRateKernelTime

/-! # The heat equation for smooth compactly supported data

Both one-sided derivatives come from the same estimate with a moving
base time. Only the derivative of the free Gaussian on a test function,
the composition identity, and the short-time interior mass bound enter. -/
noncomputable section
namespace Polygon.CornerRate.Kernel
open MeasureTheory Filter Topology Set Real Capacity.Dirichlet
attribute [local instance] Construction.realSpace Construction.realBorel pathSpace pathBorel

variable {K : Body} {t : ℝ}

def quotient (f : Plane → ℝ) (h : ℝ) (x : Plane) := (mean h f x - f x)/h

structure Generator (u : functions K) : Prop where
  limit : ∀ y, Tendsto (fun h => quotient u.val h y) (𝓝[>] (0:ℝ)) (𝓝 (Strict.lap u.val y))
  bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ y, ∀ h : ℝ, 0 < h → ‖quotient u.val h y‖ ≤ C

variable {u : functions K} {l : Filter ℝ} [IsCountablyGenerated l] {s h : ℝ → ℝ}

lemma integrate_quotient (x : Plane) (u : functions K) {h : ℝ} (hp : 0 < t) (hh : 0 < h) :
    Integrable (fun y => killed K t x y * quotient u.val h y) volume ∧
    (∫ y, killed K t x y * quotient u.val h y) =
      ((∫ y, killed K t x y * mean h u.val y) - action K x u.val t)/h := by
  have hi := mean_int hh (row_integrable K hp x) (test_int u)
  have hj := act_int K hp x (test_int u)
  have he : (fun y => killed K t x y * quotient u.val h y) =
      fun y => (killed K t x y * mean h u.val y - killed K t x y * u.val y) / h := by
    funext y
    rw [quotient,← mul_div_assoc,mul_sub]
  rw [he,integral_div,integral_sub hi hj]
  exact ⟨(hi.sub hj).div_const _,rfl⟩

set_option maxHeartbeats 700000 in
lemma Generator.approx (G : Generator u) (x : Plane) (ht : 0 < t)
    (hs : Tendsto s l (𝓝 t)) (hh : Tendsto h l (𝓝[>] (0:ℝ))) :
    Tendsto (fun i => ∫ y, killed K (s i) x y * quotient u.val (h i) y)
       l (𝓝 (action K x (Strict.lap u.val) t)) := by
  obtain ⟨C,hC,hb⟩ := G.bound
  let M := 1/(4*π*(t/2))*C
  have ha := half_pos ht
  have he := hs.eventually (le_mem_nhds (half_lt_self ht))
  have hp : ∀ᶠ i in l, 0 < h i := hh.eventually self_mem_nhdsWithin
  have hi : Integrable (K.pts.indicator fun _ : Plane => M) volume :=
    (integrable_indicator_iff K.compact.measurableSet).mpr
      (integrableOn_const K.compact.measure_lt_top.ne)
  refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_ hi ?_
  · filter_upwards [he,hp] with i h₁ h₂
    exact (integrate_quotient x u (ha.trans_le h₁) h₂).1.aestronglyMeasurable
  · filter_upwards [he,hp] with i h₁ h₂
    filter_upwards with y
    by_cases hy : y ∈ K.pts
    · rw [indicator_of_mem hy,norm_mul]
      exact mul_le_mul (uniform_row K ha h₁ x y) (hb y _ h₂) (norm_nonneg _) (by positivity)
    simp [hy,outside K _ _ y hy]
  · filter_upwards with y
    exact ((time_continuous K ht x y).tendsto.comp hs).mul ((G.limit y).comp hh)

set_option maxHeartbeats 700000 in
lemma Generator.difference (G : Generator u) (L : InteriorLoss) (D : Reproduces K)
    (x : Plane) (ht : 0 < t) (hs : Tendsto s l (𝓝 t)) (hh : Tendsto h l (𝓝[>] (0:ℝ))) :
    Tendsto (fun i => (action K x u.val (s i+h i) - action K x u.val (s i))/h i)
      l (𝓝 (action K x (Strict.lap u.val) t)) := by
  obtain ⟨M,hM⟩ := L.compare D (half_pos ht) x u
  have he := hs.eventually (le_mem_nhds (half_lt_self ht))
  have hp : ∀ᶠ i in l, 0 < h i := hh.eventually self_mem_nhdsWithin
  have hm : Tendsto (fun i => M*h i) l (𝓝 0) := by
    simpa only [mul_zero] using (hh.mono_right nhdsWithin_le_nhds).const_mul M
  have hz : Tendsto (fun i =>
      (action K x u.val (s i+h i) - action K x u.val (s i))/h i -
      ∫ y, killed K (s i) x y * quotient u.val (h i) y) l (𝓝 0) := by
    apply squeeze_zero_norm' _ hm
    filter_upwards [he,hp] with i h₁ h₂
    rw [(integrate_quotient x u ((half_pos ht).trans_le h₁) h₂).2, Real.norm_eq_abs,
      ← sub_div, sub_sub_sub_cancel_right,abs_div,abs_of_pos h₂,div_le_iff₀ h₂,abs_sub_comm]
    simpa only [sq,mul_assoc] using hM _ h₁ _ h₂
  simpa only [sub_add_cancel,zero_add] using hz.add (G.approx x ht hs hh)

lemma Generator.derivative (G : Generator u) (L : InteriorLoss) (D : Reproduces K)
    (x : Plane) (ht : 0 < t) :
    HasDerivAt (action K x u.val) (action K x (Strict.lap u.val) t) t := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have hs : Tendsto (fun z => min t (t+z)) (𝓝[≠] (0:ℝ)) (𝓝 t) := by
    simpa using ((show Continuous (fun z : ℝ => min t (t+z)) by fun_prop).tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := {(0:ℝ)}ᶜ))
  have hh : Tendsto (fun z => |z|) (𝓝[≠] (0:ℝ)) (𝓝[>] (0:ℝ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa using (continuous_abs.tendsto (0:ℝ)).mono_left
        (nhdsWithin_le_nhds (s := {(0:ℝ)}ᶜ))
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact abs_pos.mpr hz
  refine (G.difference L D x ht hs hh).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z (hz : z ≠ 0)
  rcases lt_or_gt_of_ne hz with hn|hp
  · rw [min_eq_right (by linarith : t+z ≤ t),abs_of_neg hn,add_neg_cancel_right,
      div_neg,← neg_div,neg_sub,smul_eq_mul,div_eq_inv_mul]
  · rw [min_eq_left (by linarith : t ≤ t+z),abs_of_pos hp,smul_eq_mul,div_eq_inv_mul]

end Polygon.CornerRate.Kernel
