import Polygon.CornerRateKernelCost
import Polygon.CornerRateKernelFormLimit
import Polygon.CornerRateKernelDissipation
import Polygon.CornerRateKernelTranslate
import Polygon.CornerRateKernelMollify

/-! # Positive-time rows belong to the Dirichlet space

Apply nonnegativity of the free heat form to the difference between
the killed row and a smooth test. The uniform diagonal bound controls
the row term. Passing to zero step size gives the distributional
Laplacian estimate used by mollification and weak compactness. -/
noncomputable section
namespace Polygon.CornerRate.Kernel
open Set MeasureTheory Filter Topology Real Capacity.Dirichlet Tail.Physical
attribute [local instance] Construction.realSpace Construction.realBorel pathSpace pathBorel

variable {a h t : ℝ} {A : Body}

lemma polar (K : Body) (x : Plane) (ha : 0 < a) (ht : a ≤ t) (u : functions A)
    (hh : 0 < h) (hh' : h ≤ a/2) :
    2 * form (killed K t x) u.val h ≤ cost a + form u.val u.val h := by
  have hp := ha.trans_le ht
  have hf := row_integrable K hp x
  have hg := test_int u
  have hu := smooth_mem u
  have hm := (measurable_row K t x).sub hu.cd.continuous.measurable
  have hs := cross_sq (row_mul K hp hp x x) (Strict.smooth_mul_integrable hu hu)
    (act_int K hp x hg)
  have he := nonneg_form hh (hf.sub hg) hs.1 hm
  rw [hs.2,cross_mean hh hf hg] at he
  unfold form
  rw [← mul_div_assoc, ← sub_le_iff_le_add, ← sub_div, div_le_iff₀ hh]
  linarith [row_cost K ha ht hh hh' x]

lemma lap_bound (K : Body) (x : Plane) (ha : 0 < a) (ht : a ≤ t) (u : functions A) :
    2 * (-(∫ y, killed K t x y * Strict.lap u.val y)) ≤
      cost a + ‖(Strict.pair (smooth_mem u)).2‖ ^ 2 := by
  have hp := ha.trans_le ht
  have hl := form_limit u (row_integrable K hp x) (act_int K hp x (test_int u))
  refine le_of_tendsto_of_tendsto (hl.const_mul 2) ((form_self u).const_add (cost a)) ?_
  filter_upwards [self_mem_nhdsWithin,Ioc_mem_nhdsGT (half_pos ha)] with h hh hh'
  exact polar K x ha ht u hh hh'.2

theorem row_energy (K : Body) (x : Plane) (ha : 0 < a) (ht : a ≤ t) :
    ∃ w : H K, killed K t x =ᵐ[volume] ⇑(embed K w) ∧ ‖w‖ ≤ √(cost a) := by
  refine energy_of_lap_bound K _ (row_integrable K (ha.trans_le ht) x)
    (outside K t x) (show 0 ≤ cost a by unfold cost;positivity) ?_
  intro u hu z
  obtain ⟨A,v,hv,he⟩ := translate_smooth hu z
  have hl := lap_bound K x ha ht v
  simp_rw [hv,he] at hl
  exact hl

end Polygon.CornerRate.Kernel
