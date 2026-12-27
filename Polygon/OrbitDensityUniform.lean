import Polygon.OrbitSeamCoefficient

/-! # Moving stationarity in a fixed box for all directions -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Real Set Filter Topology OrbitMark OrbitFactor Shear Shear.Billiard Shear.Billiard.Angular
open Cone Cone.Slab Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window
open scoped Fin.CommRing ContDiff
variable {n k : ℕ} [NeZero n] {R : Body} {hn : 3 ≤ n} {hR : Regular n R}
    {X : Fin (k+1) → Plane} {e : Fin (k+1) → Fin n} {T : Fin (k+1) → ℝ}
    {G : CornerPlan e T X}
open Longitudinal CornerPlan MeasureTheory Hexagon.Packet CornerRate
namespace CornerPlan

namespace Join
variable (J : G.Join)

theorem all_along (H : G.Located R) (hn : 3 ≤ n) (p : Samples k) :
    let F := frame X G.entering H.unit
    ∃ O : Set (Variables k), IsOpen O ∧ ((0,p),0) ∈ O ∧
      ∀ x : space n, ∃ δ : ℝ, 0 < δ ∧
      Along F (fun q => J.phaseAt (q.1 • q.2 • x)) (slab δ) O := by
  intro F
  let v : Variables k := ((0,p),0)
  have hp : ContDiffAt ℝ ω (fun z : space n × Variables k => J.phaseAt z.1 (F z.2)) (0,v) :=
    J.analytic H hn p
  obtain ⟨ε,hε,ht⟩ := Metric.eventually_nhds_iff.mp (hp.eventually (by simp))
  refine ⟨Metric.ball v ε,Metric.isOpen_ball,Metric.mem_ball_self hε,fun x => ?_⟩
  have hf : Tendsto (fun a : ℝ => a • x) (𝓝 0) (𝓝 0) := by
    simpa only [zero_smul] using ((show Continuous (fun a : ℝ => a • x) by fun_prop).tendsto (0:ℝ))
  obtain ⟨r,hr,hu⟩ := Metric.eventually_nhds_iff.mp (hf.eventually (Metric.ball_mem_nhds _ hε))
  refine ⟨r/2,by positivity,?_⟩
  intro w hw y hy t ht'
  have ha : |w.1| < r/2 := abs_lt.mpr ⟨by linarith [hw.1.1],hw.1.2⟩
  have hb : |w.2| < 2 := abs_lt.mpr hw.2
  have hc : dist ((t*w.1)*w.2) (0:ℝ) < r := by
    rw [Real.dist_eq,sub_zero,abs_mul,abs_mul,abs_of_nonneg ht'.1]
    calc
      _ ≤ 1 * |w.1| * |w.2| := by gcongr;exact ht'.2
      _ < 1 * (r/2) * 2 := by gcongr
      _ = r := by ring
  have hd : dist ((t*w.1) • w.2 • x,y) ((0:space n),v) < ε := by
    rw [Prod.dist_eq,max_lt_iff,←mul_smul]
    exact ⟨hu hc,hy⟩
  have h := (ht hd).of_le (show (∞ : WithTop ℕ∞) ≤ ω by simp)
  exact h.comp (t*w.1,w.2,y) (f:=fun z : ℝ × ℝ × Variables k => (z.1 • z.2.1 • x,z.2.2))
    (show ContDiffAt ℝ ∞ (fun z : ℝ × ℝ × Variables k => (z.1 • z.2.1 • x,z.2.2))
      (t*w.1,w.2,y) by fun_prop)

theorem all_axis_derivatives (H : G.Located R) (hn : 3 ≤ n) (p : Samples k) :
    let F := frame X G.entering H.unit
    ∀ᶠ v in 𝓝 (((0,p),0) : Variables k), ∀ r : ℝ × ℝ, v = axis k r →
      ∀ (x : space n) (s : ℝ), fderiv ℝ (liftPhase F (fun q => J.phaseAt (q.1 • q.2 • x))) (0,s,v) (1,0) =
        s * r.2 * J.variation (fun _ => 1) x := by
  intro F
  let g := fun z : space n × Variables k => J.phaseAt z.1 (F z.2)
  let v₀ : Variables k := ((0,p),0)
  have hg : ContDiffAt ℝ ω g (0,v₀) := J.analytic H hn p
  have ht : Tendsto (fun v => ((0:space n),v)) (𝓝 v₀) (𝓝 (0,v₀)) :=
    (continuousAt_const.prodMk continuousAt_id).tendsto
  have hu : Tendsto (fun v : Variables k => v.1.1) (𝓝 v₀) (𝓝 0) :=
    continuousAt_fst.fst.tendsto
  filter_upwards [ht.eventually (hg.eventually (by simp)),
    hu.eventually (J.on_frame H hn)] with v hg' hs r hr x s
  have h := lift_deriv (g:=g) (v:=v) (hg'.differentiableAt (by simp))
    (L:=r.2 • J.variation (fun _ => 1)) (by
      rw [hr] at hs ⊢
      have hq := hs (fun _ => r.2)
      rw [J.constant_variation] at hq
      exact hq) x s
  rw [mul_assoc]
  exact h

end Join

end CornerPlan
end Polygon.Transfer.NormalForm.Sectors
