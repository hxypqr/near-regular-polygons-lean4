import Polygon.CapacitySections
import Polygon.Contact

/-! Coordinates with the contact at parameter 1/2 and the normal
pointing into the body. Compact subintervals fit eventually even when
the actual endpoints of the moving side have shifted. -/
noncomputable section
namespace Polygon.Capacity.Side
open Metric Filter Set
open scoped Topology RealInnerProductSpace

def turn (v : Plane) : Plane := !₂[-v 1,v 0]

lemma turn_cont : Continuous turn := by
  have hf : Continuous (fun v : Plane => ![-v 1,v 0]) := by
    apply continuous_pi
    intro i
    fin_cases i <;> simp <;> fun_prop
  exact (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp hf

lemma turn_orthogonal (v : Plane) : ⟪v,turn v⟫ = 0 := by
  simp [EuclideanSpace.inner_eq_star_dotProduct,dotProduct,Fin.sum_univ_two,turn]
  ring

def frame (c v : Plane) (p : ℝ × ℝ) : Plane :=
  c + (p.1-edge) • turn v - p.2 • v

lemma frame_cont (c v : Plane) : Continuous (frame c v) := by
  unfold frame
  fun_prop

lemma frame_combo (c v : Plane) (p q : ℝ × ℝ) {a b : ℝ} (hab : a+b = 1) :
    frame c v (a • p + b • q) = a • frame c v p + b • frame c v q := by
  dsimp [frame]
  have h₁ : c = a • c+b • c := by rw [← add_smul,hab,one_smul]
  have h₂ : a * p.1 + b * q.1 - edge = a*(p.1-edge) + b*(q.1-edge) := by
    linear_combination edge * hab
  rw [h₂]
  conv_lhs => lhs; lhs; rw [h₁]
  module

lemma frame_inward {c v : Plane} (hv : ‖v‖ = 1) {p : ℝ × ℝ}
    (hs : ⟪v,frame c v p⟫ ≤ ⟪v,c⟫) : 0 ≤ p.2 := by
  rw [frame,inner_sub_right,inner_add_right,real_inner_smul_right,real_inner_smul_right,
    turn_orthogonal,real_inner_self_eq_norm_sq,hv] at hs
  linarith

lemma inner_eventually {K : ℕ → Body} {R : Body}
    (hd : Tendsto (fun i => hausdorffDist (K i).pts R.pts) atTop (𝓝 0))
    {w : ℕ → Plane} {p : Plane} (hw : Tendsto w atTop (𝓝 p)) (hp : p ∈ interior R.pts) :
    ∀ᶠ i in atTop, w i ∈ (K i).pts := by
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hp)
  have hε := half_pos hr
  filter_upwards [hd.eventually_lt_const hε,Metric.tendsto_nhds.mp hw _ hε] with i hi hwi
  have h : (IsometryEquiv.refl Plane) '' R.pts = R.pts := Set.image_id _
  apply Selection.inner (P := R) (e := IsometryEquiv.refl Plane) hε
  · rw [h,hausdorffDist_comm]
    exact hi
  rw [h]
  intro x hx
  exact hs (mem_ball.mpr ((dist_triangle x (w i) p).trans_lt
    (by linarith [mem_closedBall.mp hx])))

theorem frames {K : ℕ → Body} {R : Body} {c v : ℕ → Plane} {p u : Plane}
    (hd : Tendsto (fun i => hausdorffDist (K i).pts R.pts) atTop (𝓝 0))
    (hc : Tendsto c atTop (𝓝 p)) (hv : Tendsto v atTop (𝓝 u))
    (hs : ∀ᶠ i in atTop, c i ∈ (K i).pts ∧ ‖v i‖ = 1 ∧
      ∀ x ∈ (K i).pts, ⟪v i,x⟫ ≤ ⟪v i,c i⟫)
    (href : ∀ x ∈ Ioo (0:ℝ) 1, ∃ d : ℝ, 0 < d ∧
      ∀ y ∈ Ioo (0:ℝ) d, frame p u (x,y) ∈ interior R.pts) :
    Sections (fun i => frame (c i) (v i) ⁻¹' (K i).pts) where
  convex := by
    filter_upwards with i
    intro x hx y hy a b ha hb hab
    rw [mem_preimage,frame_combo _ _ _ _ hab]
    exact (K i).convex hx hy ha hb hab
  closed := Eventually.of_forall fun i => (K i).compact.isClosed.preimage (frame_cont ..)
  inward := hs.mono fun i hi x hx => frame_inward hi.2.1 (hi.2.2 _ hx)
  meets := by
    refine ⟨fun _ => edge,tendsto_const_nhds,?_⟩
    filter_upwards [hs] with i hi
    simpa [frame] using hi.1
  inside := by
    intro x hx
    obtain ⟨d,hδ,hy⟩ := href _ hx
    refine ⟨d,hδ,fun y h => inner_eventually hd ?_ (hy y h)⟩
    exact (hc.add ((turn_cont.continuousAt.tendsto.comp hv).const_smul (x-edge))).sub
      (hv.const_smul y)

end Polygon.Capacity.Side
