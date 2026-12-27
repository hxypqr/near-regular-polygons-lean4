import Polygon.OrbitSeamAnalytic

/-! # The derivative of the phase includes each moving seam exactly once -/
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
theorem shift_variation (H : G.Located R) (hn : 3 ≤ n) (i : Fin (k+1)) :
    ∀ᶠ w : ℝ × ℝ in 𝓝 0, HasFDerivAt (J.shift i w.1 w.2)
      (fderiv ℝ (J.shift i 0 0) 0) 0 := by
  let g := fun w : ℝ × ℝ => ((0:space n), X (previous i) + w.1 • G.entering (previous i),
    X i + w.2 • G.entering i)
  have hg : Tendsto g (𝓝 0) (𝓝 (0,X (previous i),X i)) := by
    have ht : Continuous g := by unfold g; fun_prop
    simpa [g] using ht.continuousAt (x:=0) |>.tendsto
  have hu : ∀ᶠ w : ℝ × ℝ in 𝓝 0,
      DifferentiableAt ℝ (J.shift i w.1 w.2) 0 ∧ J.shift i w.1 w.2 0 = T i + w.2 - w.1 := by
    filter_upwards [hg.eventually ((J.analytic_leg H hn i).eventually (by simp)),J.shift_time H i]
      with w hw he
    exact ⟨(hw.differentiableAt (by simp)).comp (0:space n) (f:=fun z => (z,(g w).2))
      (by fun_prop),he⟩
  have hp : Tendsto (fun w : ℝ × ℝ => (w.1,(0:ℝ))) (𝓝 0) (𝓝 0) :=
    (continuousAt_fst.prodMk continuousAt_const).tendsto
  obtain ⟨h₀,he₀⟩ := hu.self_of_nhds
  filter_upwards [hu,hp.eventually hu] with w hw hw'
  have h₁ := equal_derivative hw.1 hw'.1 (fun z => by
    refine (J.shift_dist H i w.1 w.2 z).1.trans_eq ?_
    rw [hw.2,hw'.2]
    congr 1
    ring)
  have h₂ := equal_derivative hw'.1 h₀ (fun z => by
    refine (J.shift_dist H i w.1 w.2 z).2.trans_eq ?_
    rw [hw'.2,he₀]
    simp)
  have hd := hw.1.hasFDerivAt
  rw [h₁,h₂] at hd
  exact hd

def variation (p : Samples k) : space n →L[ℝ] ℝ :=
  ∑ i, p i • fderiv ℝ (J.shift i 0 0) 0

theorem at_axis (H : G.Located R) (hn : 3 ≤ n) :
    ∀ᶠ u : Samples k in 𝓝 0, ∀ p : Samples k, HasFDerivAt
      (fun z => J.phaseAt z (G.arriveAt u,p)) (J.variation p) 0 := by
  have hf : ∀ᶠ u : Samples k in 𝓝 0, ∀ i, HasFDerivAt
      (J.shift i (u (previous i)) (u i)) (fderiv ℝ (J.shift i 0 0) 0) 0 := by
    refine eventually_all.mpr fun i => ?_
    have hg : Tendsto (fun u : Samples k => (u (previous i),u i)) (𝓝 0) (𝓝 0) :=
      ((continuous_apply _).prodMk (continuous_apply _)).continuousAt.tendsto
    exact hg.eventually (J.shift_variation H hn i)
  filter_upwards [hf] with u hu p
  exact HasFDerivAt.fun_sum (u:=Finset.univ) (fun i _ =>
    ((hu i).sub_const (T i)).const_mul (p i))

theorem constant_variation (r : ℝ) :
    J.variation (fun _ => r) = r • J.variation (fun _ => 1) := by
  simp only [variation,one_smul,Finset.smul_sum]


theorem on_frame (H : G.Located R) (hn : 3 ≤ n) :
    let F := frame X G.entering H.unit
    ∀ᶠ u : Samples k in 𝓝 0, ∀ p : Samples k, HasFDerivAt
      (fun z => J.phaseAt z (F ((u,p),0))) (J.variation p) 0 := by
  intro F
  filter_upwards [J.at_axis H hn] with u hu p
  have hx : F ((u,p),0) = (G.arriveAt u,p) := by
    simp only [F,frame_apply,Pi.zero_apply,zero_smul,add_zero]
    rfl
  rw [hx]
  exact hu p

theorem axis_derivative (H : G.Located R) (hn : 3 ≤ n) (p : Samples k) (x : space n) :
    let F := frame X G.entering H.unit
    let φ := fun q : ℝ × ℝ => J.phaseAt (q.1 • q.2 • x)
    ∀ᶠ v in 𝓝 (((0,p),0) : Variables k), ∀ r : ℝ × ℝ, v = axis k r →
      ∀ s : ℝ, fderiv ℝ (liftPhase F φ) (0,s,v) (1,0) =
        s * r.2 * J.variation (fun _ => 1) x := by
  intro F φ
  let g := fun z : space n × Variables k => J.phaseAt z.1 (F z.2)
  let v₀ : Variables k := ((0,p),0)
  have hg : ContDiffAt ℝ ω g (0,v₀) := J.analytic H hn p
  have ht : Tendsto (fun v => ((0:space n),v)) (𝓝 v₀) (𝓝 (0,v₀)) :=
    (continuousAt_const.prodMk continuousAt_id).tendsto
  have hu : Tendsto (fun v : Variables k => v.1.1) (𝓝 v₀) (𝓝 0) :=
    continuousAt_fst.fst.tendsto
  filter_upwards [ht.eventually (hg.eventually (by simp)),
    hu.eventually (J.on_frame H hn)] with v hg' hs r hr s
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
