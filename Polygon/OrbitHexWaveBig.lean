import Polygon.OrbitHexWaveBarrier
import Polygon.OrbitHexWaveModes

/-! Uniform discs on the semiclassical line from a fixed analytic
neighbourhood with exponentially growing frequency bounds. -/
noncomputable section
namespace Polygon.Hexagon.Packet
open Real Filter Topology Metric OrbitMark OrbitFactor

lemma width_ge (k : ℤ) : 1 ≤ width k := by
  unfold width
  split
  · exact le_rfl
  · rename_i hk
    have hu := abs_pos.mpr hk
    exact_mod_cast (show (1:ℤ) ≤ |k| by omega)

lemma mode_le_zero (K : Body) {h : ℝ} (hh : 0 < h) (k : ℤ) :
    ‖mode K h k‖ ≤ ‖mode K h 0‖ := by
  have hs : Summable (fun j => ‖(compress h (eigen K j))^2 • e k
      (compress h (eigen K j))‖) := by
    simpa only [norm_smul,Real.norm_of_nonneg (sq_nonneg _),e_norm,mul_one] using squares K hh
  refine (norm_tsum_le_tsum_norm hs).trans ?_
  simp only [norm_smul,Real.norm_of_nonneg (sq_nonneg _),e_norm,mul_one]
  have he (v : ℝ) : e 0 v = 1 := by simp [e,phase]
  rw [mode]
  simp only [he,Complex.real_smul,mul_one,← Complex.ofReal_tsum,Complex.norm_real]
  exact le_abs_self _

theorem barrier_scaled {r M m a B : ℝ} {F : ℂ → ℂ}
    (hr : 0 < r) (ha : |a| ≤ r/4) (hm : 1 ≤ m) (hM : 0 ≤ M) (hb : 0 ≤ B)
    (hf : DifferentiableOn ℂ F (ball 0 r))
    (hg : ∀ z ∈ ball (0:ℂ) r, ‖F z‖ ≤ B * Real.exp (M*m))
    (hreal : ∀ s : ℝ, |s| < r → ‖F s‖ ≤ B)
    {z : ℂ} (hz : ‖z - a‖ ≤ (r/4)/m) :
    z ∈ ball (0:ℂ) r ∧ ‖F z‖ ≤ B * Real.exp (3*M) := by
  have hp : 0 < m := by linarith
  let d := r/2
  have hd : 0 < d := by unfold d; positivity
  let u := fun w : ℂ => (a:ℂ) + d*w
  have ht : Set.MapsTo u (closedBall (0:ℂ) 1) (ball (0:ℂ) r) := by
    intro w hw
    rw [mem_closedBall,dist_zero_right] at hw
    rw [mem_ball,dist_zero_right]
    refine (norm_add_le _ _).trans_lt ?_
    rw [norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_of_nonneg hd.le]
    linarith [mul_le_of_le_one_right hd.le hw,show d = r/2 from rfl]
  have hu : DifferentiableOn ℂ (F ∘ u) (closedBall 0 1) :=
    hf.comp (show DifferentiableOn ℂ u _ by unfold u;fun_prop) ht
  have hu' (w : ℂ) (hw : w ∈ closedBall (0:ℂ) 1) (hi : w.im = 0) :
      ‖(F ∘ u) w‖ ≤ B := by
    have he : u w = ↑((u w).re) := by
      apply Complex.ext <;> simp [u,hi]
    have hv := ht hw
    rw [mem_ball,dist_zero_right,he,Complex.norm_real,Real.norm_eq_abs] at hv
    rw [Function.comp_apply,he]
    exact hreal _ hv
  let w := (z - a) / d
  have hw : ‖w‖ ≤ 1 / (2*m) := by
    unfold w
    rw [norm_div,Complex.norm_real,Real.norm_of_nonneg hd.le,
      div_le_iff₀ hd]
    refine hz.trans (le_of_eq ?_)
    unfold d
    ring
  have he : u w = z := by
    unfold u w
    rw [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hd.ne'),add_sub_cancel]
  have hw' : w ∈ closedBall (0:ℂ) 1 := by
    rw [mem_closedBall,dist_zero_right]
    exact hw.trans ((div_le_iff₀ (by positivity)).mpr (by linarith))
  have hv := barrier hm hM hb hu (fun y hy => hg _ (ht hy)) hu' hw
  rw [Function.comp_apply,he] at hv
  exact ⟨he ▸ ht hw',hv⟩

def ModeGrowth (hn : 3 ≤ 6) {R : Body} (hR : Regular 6 R) (x : space 6) : Prop :=
  ∃ r B M : ℝ, 0 < r ∧ 0 ≤ B ∧ 0 ≤ M ∧ ∀ h : ℝ, 0 < h → ∀ k : ℤ,
    ∃ F : ℂ → ℂ, DifferentiableOn ℂ F (ball 0 r) ∧
      (∀ z ∈ ball (0:ℂ) r, ‖F z‖ ≤ (B/h^4)*Real.exp (M*width k)) ∧
      ∀ s : ℝ, |s| < r → F s = mode (body hn hR (s • x)) h k


theorem ModeGrowth.discs {R : Body} {hn : 3 ≤ 6} {hR : Regular 6 R} {x : space 6}
    (H : ModeGrowth hn hR x) : ModeDiscs hn hR x := by
  obtain ⟨r,B,M,hr,hb,hm,hs⟩ := H
  refine ⟨r/4,B * Real.exp M * Real.exp (3*M),by positivity,by positivity,?_⟩
  filter_upwards [self_mem_nhdsWithin,(eventually_lt_nhds
    (show (0:ℝ) < r/8 by positivity)).filter_mono nhdsWithin_le_nhds] with h hh hh'
  change 0 < h at hh
  intro k t ht
  obtain ⟨F,hf,hg,hreal⟩ := hs h hh k
  obtain ⟨G,_,hg0,hr0⟩ := hs h hh 0
  have hp := width_pos k
  have ha : |h*t| ≤ r/4 := by
    rw [abs_mul,abs_of_pos hh]
    have ht' : |t| ≤ 2 := abs_le.mpr ⟨by linarith [ht.1],ht.2.le⟩
    linarith [mul_le_mul_of_nonneg_left ht' hh.le]
  have hx (z : ℂ) (hz : z ∈ closedBall (t:ℂ) (r/4/(h*width k))) :
      (h:ℂ)*z ∈ ball (0:ℂ) r ∧
        ‖F ((h:ℂ)*z)‖ ≤ B/h^4 * Real.exp M * Real.exp (3*M) := by
    apply barrier_scaled hr ha (width_ge k) hm (by positivity) hf
    · intro w hw
      exact (hg w hw).trans (mul_le_mul_of_nonneg_right
        (le_mul_of_one_le_right (by positivity) (Real.one_le_exp hm)) (Real.exp_pos _).le)
    · intro s hs'
      rw [hreal s hs']
      refine (mode_le_zero _ hh _).trans ?_
      rw [← hr0 s hs']
      simpa [width] using hg0 s (by simpa [mem_ball] using hs')
    · rw [mem_closedBall,dist_eq_norm] at hz
      rw [Complex.ofReal_mul,← mul_sub,norm_mul,Complex.norm_real,Real.norm_of_nonneg hh.le]
      refine (mul_le_mul_of_nonneg_left hz hh.le).trans (le_of_eq ?_)
      field_simp
  refine ⟨⟨fun z => F (h*z),?_,?_,?_⟩⟩
  · apply DifferentiableOn.diffContOnCl_ball _ (Set.Subset.refl _)
    exact hf.comp (show DifferentiableOn ℂ (fun z : ℂ => h*z) _ by fun_prop)
      (fun z hz => (hx z hz).1)
  · intro z hz
    refine (hx z (sphere_subset_closedBall hz)).2.trans (le_of_eq ?_)
    ring
  · have ht' : |h*t| < r := ha.trans_lt (by linarith)
    filter_upwards [(show ContinuousAt (fun u : ℝ => |h*u|) t by fun_prop).eventually
      (gt_mem_nhds ht')] with u hu
    rw [spectralMode,← mul_smul,← hreal (h*u) hu,Complex.ofReal_mul]

end Polygon.Hexagon.Packet
