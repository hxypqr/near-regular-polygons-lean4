import Polygon.HeatSampleFactor
import Polygon.ClusterObserved
import Polygon.StrictMaximum

/-! # Limits of joint experimental errors

Use the order of the joint polygon and cut error to normalize all heat
differences. The limiting direction, if nonzero, normalizes to an actual
limiting secant of the small image. At every observed time the measured
difference between P and K disappears at this scale. -/
noncomputable section
namespace Polygon.HeatSample
open Filter Topology Set OrbitFactor OrbitMark Metric

theorem limit_unit {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set E} {x y : ℕ → E} {B : ℕ → ℝ} {v : E}
    (hx : Tendsto x atTop (𝓝 0)) (hy : Tendsto y atTop (𝓝 0))
    (hs : ∀ᶠ i in atTop, x i ∈ S ∧ y i ∈ S) (hb : ∀ i, 0 < B i)
    (hv : Tendsto (fun i => (B i)⁻¹ • (x i-y i)) atTop (𝓝 v)) (hne : v ≠ 0) :
    LimitDirection S (‖v‖⁻¹ • v) := by
  have hp := hv.eventually_ne hne
  obtain ⟨φ,hφ,hφ'⟩ := extraction_of_frequently_atTop (hs.and hp).frequently
  have hxy (i) : x (φ i) ≠ y (φ i) := by
    intro h
    exact (hφ' i).2 (by rw [h,sub_self,smul_zero])
  refine ⟨x ∘ φ,y ∘ φ,fun i => (hφ' i).1.1,fun i => (hφ' i).1.2,
    hxy,hx.comp hφ.tendsto_atTop,hy.comp hφ.tendsto_atTop,?_⟩
  have ht := (hv.norm.inv₀ (norm_ne_zero_iff.mpr hne)).smul hv
  refine (ht.comp hφ.tendsto_atTop).congr' (Eventually.of_forall fun i => ?_)
  simp only [Function.comp_apply,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (hb _).le),
    mul_inv_rev,inv_inv,smul_smul,mul_assoc,mul_inv_cancel₀ (hb _).ne',mul_one]

variable {n : ℕ} {R : Body} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem sampled_failure (R : Body) (n : ℕ) (u : κ → ℝ) (B : Body → Body → ℝ)
    (h : ¬∃ r C : ℝ, 0 < r ∧ 0 < C ∧ ∀ P K : Body, NGon n P →
      gap P R < r → gap K R < r → B P K ≤ C * heatError u P K) :
    ∃ P K : ℕ → Body, (∀ i, NGon n (P i)) ∧ Approaches P R ∧ Approaches K R ∧
      (∀ i, 0 < B (P i) (K i)) ∧ ∀ t ∈ range u,
      Clusters.Observed P K (fun i => B (P i) (K i)) t 0 := by
  push Not at h
  choose P K hP hp hk hb using fun i : ℕ => h (step i) (i+1) (step_pos i) (by positivity)
  have hB (i) := lt_of_le_of_lt
    (mul_nonneg (by positivity) (show 0 ≤ heatError u (P i) (K i) from norm_nonneg _)) (hb i)
  refine ⟨P,K,hP,approaches_of_lt hp,approaches_of_lt hk,hB,?_⟩
  rintro _ ⟨j,rfl⟩
  have ht : Tendsto (fun i => (heat (P i) (u j) - heat (K i) (u j)) / B (P i) (K i))
      atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun i => ?_) step_lim
    rw [norm_div,Real.norm_of_nonneg (hB i).le,step,
      div_le_div_iff₀ (hB i) (by positivity),one_mul,mul_comm]
    exact (mul_le_mul_of_nonneg_left
      (norm_le_pi_norm (fun j => heat (P i) (u j) - heat (K i) (u j)) j)
      (by positivity)).trans (hb i).le
  simpa only [Clusters.Observed,U,← mul_sub,mul_div_assoc,mul_zero] using
    ht.const_mul (4*Real.pi*u j)

variable [NeZero n]
variable {P K : ℕ → Body} {B : ℕ → ℝ} {v : ι → ℝ}

theorem mark_image (hn : 3 ≤ n) (hR : Regular n R) (A : Invariants n ι)
    (hP : ∀ i, NGon n (P i)) (hp : Approaches P R) :
    Tendsto (fun i => coord hn R A.p (P i)) atTop (𝓝 0) ∧
    ∀ᶠ i in atTop, coord hn R A.p (P i) ∈ imageBall A := by
  have hl := mark_limit hn hR hP hp
  have hc := (coords_continuous A.generates.1).tendsto 0
  rw [coords_zero] at hc
  refine ⟨hc.comp hl,?_⟩
  filter_upwards [hl.eventually (closedBall_mem_nhds _ (by norm_num : (0:ℝ) < 1/2))]
    with i hi
  exact mem_image_of_mem _ hi

theorem sampled_observed (hn : 3 ≤ n) (hR : Regular n R) (A : Invariants n ι)
    (hP : ∀ i, NGon n (P i)) (hp : Approaches P R) (hk : Approaches K R)
    (hB : ∀ i, 0 < B i)
    (hb : ∀ i, ‖coord hn R A.p (Contact.Q hn hR (K i)) - coord hn R A.p (P i)‖ ≤ B i)
    (hv : Tendsto (fun i => (B i)⁻¹ •
      (coord hn R A.p (Contact.Q hn hR (K i)) - coord hn R A.p (P i))) atTop (𝓝 v))
    {t : ℝ} (ht : 0 < t) (hu : Clusters.Observed P K B t 0) :
    Clusters.Observed (Contact.Q hn hR ∘ K) K B t
      ((Tail.marked_estimates hn hR).marked.fullRow A t v) := by
  obtain ⟨F,hF,he⟩ := full_factor hn hR A ht
  have eqn {X : ℕ → Body} (hX : ∀ i, NGon n (X i)) (hx : Approaches X R) :
      ∀ᶠ i in atTop, U (X i) t = F (coord hn R A.p (X i)) := by
    filter_upwards [(mark_limit hn hR hX hx).eventually he,
      (show Tendsto _ _ _ from hx).eventually (gt_mem_nhds (marking hn hR).pos)]
        with i h h'
    refine Eq.trans ?_ h
    rw [U,U,heat,heat,eigen_congr (body_realize hn hR (hX i) h')]
  have hq := Contact.Q_close hn hR hk
  have hQ (i) : NGon n ((Contact.Q hn hR ∘ K) i) := Contact.Q_polygon hn hR _
  have lim := secant hF (mark_image hn hR A hQ hq).1 (mark_image hn hR A hP hp).1
    hB hb hv
  unfold Clusters.Observed at hu ⊢
  have H := lim.add hu
  rw [add_zero] at H
  apply H.congr'
  filter_upwards [eqn hP hp,eqn hQ hq] with i hi hj
  rw [← hi,← hj]
  ring

end Polygon.HeatSample
