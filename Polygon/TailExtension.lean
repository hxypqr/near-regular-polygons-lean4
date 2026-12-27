import Polygon.TailBall
import Polygon.TailHeight
import Polygon.TailSeries

/-! # From holomorphic spectral tails to the actual marked heat series

Only the full trace and the tails above our separated numerical levels
need extensions. No Taylor coefficients are supplied as data. -/
noncomputable section
namespace Polygon.Tail
open Filter Topology OrbitFactor OrbitMark

variable {n : ℕ} [NeZero n] {R : Body} {hn : 3 ≤ n} {hR : Regular n R}
variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W]

def Level (K : Body) (H : ℝ) : Prop := H = 0 ∨ ∃ i : ℕ, H = gapHeight K i

lemma Level.nonneg {H : ℝ} (h : Level R H) : 0 ≤ H := by
  rcases h with rfl|⟨i,rfl⟩
  · exact le_rfl
  · exact (gapHeight_pos R i).le

structure Disks (hn : 3 ≤ n) (hR : Regular n R) (J : space n →L[ℝ] W) : Prop where
  bounds : ∀ t : ℝ, 0 < t → ∃ c b : ℝ, 0 < c ∧ ∀ H, Level R H →
    Extends J (fun x => above (body hn hR x) t H) (window c H) (majorant t b H)

variable {J : space n →L[ℝ] W}

theorem tail_germ (hn : 3 ≤ n) (hR : Regular n R) (i : ℕ) {t : ℝ} (ht : 0 < t) :
    (fun x => above (body hn hR x) t (gapHeight R i)) =ᶠ[𝓝 0]
      full hn hR t - finiteTrace hn hR i t := by
  filter_upwards [count hn hR i] with x hx
  exact above_eq ht hx

theorem Disks.heat (Z : Disks hn hR J) {t : ℝ} (ht : 0 < t) :
    AnalyticAt ℝ (full hn hR t) 0 := by
  obtain ⟨c,b,hc,F⟩ := Z.bounds t ht
  have h := (F 0 (Or.inl rfl)).real_analytic (by simpa only [window,add_zero,div_one] using hc)
  refine h.congr (Eventually.of_forall fun x => ?_)
  exact above_zero _ _

theorem Disks.estimates (Z : Disks hn hR J) : Estimates hn hR where
  heat _ ht := Z.heat ht
  finite i t ht := by
    obtain ⟨c,b,hc,F⟩ := Z.bounds t ht
    have hH := gapHeight_pos R i
    have ha := (F _ (Or.inr ⟨i,rfl⟩)).real_analytic (by unfold window; positivity)
    refine ((Z.heat ht).sub ha).congr ?_
    filter_upwards [tail_germ hn hR i ht] with x hx
    simp only [Pi.sub_apply] at hx ⊢
    rw [hx,sub_sub_cancel]
  circles t ht x := by
    obtain ⟨c,b,hc,F⟩ := Z.bounds t ht
    refine ⟨lineScale c (J x),b,lineScale_pos hc _,Eventually.of_forall fun i => ?_⟩
    obtain ⟨G,hG,hb,he⟩ := (F _ (Or.inr ⟨i,rfl⟩)).line hc (gapHeight_pos R i).le x
    refine ⟨G,hG,hb,?_⟩
    have hs : Tendsto (fun s : ℝ => s • x) (𝓝 0) (𝓝 0) := by
      simpa only [zero_smul] using (show Continuous (fun s : ℝ => s • x) by fun_prop).tendsto 0
    filter_upwards [he,hs.eventually (tail_germ hn hR i ht)] with s he' hs'
    exact (congrArg Complex.ofReal hs'.symm).trans he'

end Polygon.Tail
