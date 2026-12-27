import Polygon.BridgeEdgePartial
import Polygon.BridgeEdgeFold

/-! # Uniform convergence of squared normal derivatives by a common secant estimate -/

noncomputable section
namespace Polygon
namespace SideKernel.Edge
open Capacity Capacity.Side Capacity.Dirichlet Contact Tangential OrbitMark
open Set Filter Topology Metric Real CornerRate.Kernel
open scoped ContDiff RealInnerProductSpace NNReal

variable {c v : Plane} {a b d L x y : ℝ} {f U : Plane → ℝ}

lemma Panel.secant (H : Panel f U c v a b d L) (hl : 0 ≤ L) (hx : x ∈ Icc a b)
    (hy : y ∈ Ioc 0 d) :
    dist ((f (frame c v (x,y)) / y)^2) ((part U c v (-v) x 0)^2) ≤ L * y * (L+L) := by
  obtain ⟨s,hs,he⟩ := exists_hasDerivAt_eq_slope (pull U c v x) (part U c v (-v) x)
    hy.1 (fun t _ => (partials H.smooth c v x t).2.continuousAt.continuousWithinAt)
    (fun t _ => (partials H.smooth c v x t).2)
  change part U c v (-v) x s = (U (frame c v (x,y)) - U (frame c v (x,0))) / (y-0) at he
  rw [H.zero _ hx,H.value _ hx _ (Ioc_subset_Icc_self hy),sub_zero,sub_zero] at he
  rw [Real.dist_eq,← he]
  have hv : ‖-v‖ = 1 := by rw [norm_neg,H.unit]
  exact ((H.vert hl hv hx).square_diff ⟨hs.1.le,hs.2.le.trans hy.2⟩).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs.2.le hl) (by linarith))

lemma limit_via_secants {ι : Type*} {l : Filter ι}
    {A : ι → ℝ} {B : ℝ → ι → ℝ} {C : ℝ → ℝ} {c : ℝ}
    (hd : 0 < d) (hc : Tendsto C (𝓝[>] (0:ℝ)) (𝓝 c))
    (hb : ∀ t ∈ Ioc (0:ℝ) d, Tendsto (B t) l (𝓝 (C t)))
    (he : ∀ t ∈ Ioc (0:ℝ) d, ∀ᶠ i in l, dist (B t i) (A i) ≤ L*t*(L+L)) :
    Tendsto A l (𝓝 c) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have h₀ : Tendsto (fun t => L*t*(L+L)) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa using (show Continuous (fun t => L*t*(L+L)) by fun_prop).continuousWithinAt
      (x:=(0:ℝ)) (s:=Ioi 0) |>.tendsto
  have hε' : 0 < ε/3 := by positivity
  obtain ⟨t,ht,ht',ht''⟩ := ((show ∀ᶠ t in 𝓝[>] (0:ℝ), t ∈ Ioc 0 d from Ioc_mem_nhdsGT hd).and
    ((Metric.tendsto_nhds.mp hc _ hε').and (h₀.eventually_lt_const hε'))).exists
  filter_upwards [he _ ht,Metric.tendsto_nhds.mp (hb _ ht) _ hε'] with i hi hi'
  linarith [dist_triangle_left (A i) c (B t i),dist_triangle (B t i) (C t) c,
    dist_comm (B t i) (A i),dist_comm c (B t i)]

variable {n : ℕ} [NeZero n] {R A : Body} {K P : ℕ → Body}
  {S : Family A R P K} {M : LimitModes R} {r : ℝ}

lemma continuous_fold (hn : 3 ≤ n) (hR : Regular n R) (ha : 0 < a) (hb : b < 1) :
    ContinuousOn (fun x => groundWeight n R (fold x)) (Icc a b) := by
  refine (actual_weight hn hR).cont.comp (show Continuous fold from by unfold fold;fun_prop).continuousOn ?_
  intro x hx
  refine ⟨le_min (ha.le.trans hx.1) (sub_nonneg.mpr (hx.2.trans hb.le)),?_⟩
  exact (min_choice x (1-x)).elim (fun h => by unfold fold;linarith [min_le_right x (1-x)])
    (fun h => by unfold fold;linarith [min_le_left x (1-x)])

lemma normal_uniform (hn : 3 ≤ n) (hR : Regular n R)
    (F : Frames n R K) (C : Converging S M) (i : Fin n) (ha : 0 < a) (hb : b < 1)
    {U : ℕ → Plane → ℝ} (hl : 0 ≤ L) (hd : 0 < d)
    (hp : ∀ᶠ k in atTop, Panel (C.u k 0) (U k) (F.c i k) (F.v i k) a b d L) :
    TendstoUniformlyOn (fun k x => 1*(part (U k) (F.c i k) (F.v i k) (-F.v i k) x 0)^2)
      (fun x => groundWeight n R (fold x)) atTop (Icc a b) := by
  rw [← tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact isCompact_Icc,
    tendstoLocallyUniformlyOn_iff_filter]
  intro x hx
  let l : Filter (ℕ × ℝ) := atTop ×ˢ 𝓝[Icc a b] x
  have h₁ : Tendsto Prod.fst l atTop := tendsto_fst
  have h₂ : Tendsto Prod.snd l (𝓝[Icc a b] x) := tendsto_snd
  have h₂' : Tendsto Prod.snd l (𝓝 x) := h₂.mono_right nhdsWithin_le_nhds
  let W := fun (t : ℝ) (p : ℕ × ℝ) => frame (F.c i p.1) (F.v i p.1) (p.2,t)
  let w := fun t => frame (anchor i) (normal n i) (x,t)
  have ht (t : ℝ) : Tendsto (W t) l (𝓝 (w t)) :=
    (((F.center i).comp h₁).add ((h₂'.sub_const edge).smul
      ((turn_cont.tendsto _).comp ((F.normal i).comp h₁)))).sub
      (((F.normal i).comp h₁).const_smul t)
  have hc (t : ℝ) : Tendsto (fun p => C.u p.1 0 (W t p)) l (𝓝 (M.rep 0 (w t))) := by
    rw [tendsto_iff_dist_tendsto_zero]
    have h'' := tendsto_iff_dist_tendsto_zero.mp ((C.tends 0 (w t)).comp h₁)
    have h' := (tendsto_iff_dist_tendsto_zero.mp (ht t)).const_mul (C.L 0 : ℝ)
    rw [mul_zero] at h'
    have hh := h'.add h''
    rw [zero_add] at hh
    refine squeeze_zero (fun _ => dist_nonneg) ?_ hh
    intro p
    exact (dist_triangle _ (C.u p.1 0 (w t)) _).trans (add_le_add ((C.lip p.1 0).dist_le_mul _ _) le_rfl)
  have hm : Tendsto (fun p : ℕ × ℝ =>
      (part (U p.1) (F.c i p.1) (F.v i p.1) (-F.v i p.1) p.2 0)^2) l
      (𝓝 (groundWeight n R (fold x))) := by
    refine limit_via_secants (B:=fun t p => (C.u p.1 0 (W t p) / t)^2) (L:=L) hd
      (folded_limit hn hR M i ⟨ha.trans_le hx.1,hx.2.trans_lt hb⟩)
      (fun t _ => ((hc t).div_const _).pow 2) ?_
    intro t ht'
    filter_upwards [h₁.eventually hp,h₂.eventually eventually_mem_nhdsWithin] with p hu hy
    exact hu.secant hl hy ht'
  have hs := ((continuous_fold hn hR ha hb x hx).tendsto.comp h₂).dist hm
  rw [dist_self] at hs
  rw [Metric.tendstoUniformlyOnFilter_iff]
  intro ε hε
  simpa only [one_mul,Function.comp_apply] using hs.eventually_lt_const hε

end SideKernel.Edge
end Polygon
