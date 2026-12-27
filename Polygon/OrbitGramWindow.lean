import Polygon.OrbitGramMoving

/-! # A uniform scaled neighbourhood for all interpolations from zero to one -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.CornerPlan
open Real Set Filter Topology Longitudinal
open scoped ContDiff Fin.CommRing
variable {n k : ℕ} [NeZero n] {R : Body} {X : Fin (k+1) → Plane}
    {e : Fin (k+1) → Fin n} {T : Fin (k+1) → ℝ} {G : CornerPlan e T X}
    {b u p : Samples k}


open MeasureTheory Hexagon.Packet
variable {E : Type} [MeasureSpace E] {F : Variables k ≃ᵐ E} {D : Longitudinal.Chart k E}
    {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {U P : Set W} {K : Set (Variables k)}

def slab (δ : ℝ) := Ioo (-δ) δ ×ˢ Ioo (-2:ℝ) 2

theorem along_exists {φ : ℝ → E → ℝ} {v : Variables k}
    (hp : ContDiffAt ℝ ω (fun w : ℝ × Variables k => φ w.1 (F w.2)) (0,v)) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ O : Set (Variables k), IsOpen O ∧ v ∈ O ∧
      Along F (fun w => φ (w.1 * w.2)) (slab δ) O := by
  obtain ⟨ε,hε,ht⟩ := Metric.eventually_nhds_iff.mp (hp.eventually (by simp))
  refine ⟨ε/2,by positivity,Metric.ball v ε,Metric.isOpen_ball,Metric.mem_ball_self hε,?_⟩
  intro w hw y hy t ht'
  have ha : |w.1| < ε/2 := abs_lt.mpr ⟨by linarith [hw.1.1],hw.1.2⟩
  have hb : |w.2| < 2 := abs_lt.mpr hw.2
  have hc : dist ((t*w.1)*w.2,y) ((0:ℝ),v) < ε := by
    rw [Prod.dist_eq,max_lt_iff,Real.dist_eq,sub_zero,abs_mul,abs_mul,abs_of_nonneg ht'.1]
    refine ⟨?_,hy⟩
    calc
      _ ≤ 1 * |w.1| * |w.2| := by gcongr;exact ht'.2
      _ < 1 * (ε/2) * 2 := by gcongr
      _ = ε := by ring
  have hr := (ht hc).of_le (show (∞ : WithTop ℕ∞) ≤ ω by simp)
  exact hr.comp (t*w.1,w.2,y) (f:=fun z : ℝ × ℝ × Variables k => (z.1*z.2.1,z.2.2)) (show ContDiffAt ℝ ∞
    (fun z : ℝ × ℝ × Variables k => (z.1*z.2.1,z.2.2)) (t*w.1,w.2,y) by fun_prop)

theorem slab_small {δ : ℝ} (hδ : 0 < δ) :
    Icc (0:ℝ) (δ/2) ×ˢ Icc (0:ℝ) 1 ⊆ slab δ := by
  rintro ⟨h,s⟩ ⟨⟨hh,h'⟩,⟨hs,hs'⟩⟩
  exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩

end Polygon.Transfer.NormalForm.Sectors.CornerPlan

