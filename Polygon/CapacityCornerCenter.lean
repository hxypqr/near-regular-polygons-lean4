import Polygon.CapacityCornerGeometry

/-! For every corner the midpoint of a fixed reference arc tends to
a fixed interior point of the limiting regular polygon. -/

noncomputable section
namespace Polygon.Capacity.Corner
open Filter Set Topology Real Tangential Metric Contact Dirichlet OrbitMark

variable {n : ℕ} [NeZero n] {R : Body} {K : ℕ → Body} {ρ : ℝ}

def center (W V : Fin n → Plane) (ρ : ℝ) (i : Fin n) :=
  V i + ρ • Bessel.ray (start W i + π/2 / exponent W i)

lemma Model.center_eq {W V : Fin n → Plane} {B : Fin n → ℝ} {A : Body}
    (m : Model A W B V ρ) (i : Fin n) :
    center W V ρ i = (m.chart i).point 1 (π/2) := by
  simp only [center,chart,Bessel.Chart.point,Bessel.Chart.angle,mul_one]

lemma Model.center_inside {W V : Fin n → Plane} {B : Fin n → ℝ} {A : Body}
    (m : Model A W B V ρ) (i : Fin n) :
    center W V ρ i ∈ interior A.pts := by
  rw [m.center_eq]
  exact (m.fits i).arc _ ⟨half_pos pi_pos,half_lt_self pi_pos⟩

omit [NeZero n] in
lemma base_angle (i : Fin n) : angle (normal n) i = CornerRate.normal i := by
  simp [angle,tilt,base_tangent]

lemma base_gap (i : Fin n) : gap (normal n) i = CornerRate.turn n := by
  simp [gap,tilt,base_tangent]

lemma base_exponent (hn : 3 ≤ n) (i : Fin n) :
    exponent (normal n) i = (n:ℝ)/(n-2:ℝ) :=
  tendsto_nhds_unique (tendsto_const_nhds (x := exponent (normal n) i) (f := atTop (α := ℕ)))
    (exponent_limit hn (w := fun _ => normal n) (fun _ => tendsto_const_nhds) i)

theorem regular_model (hn : 3 ≤ n) (hR : Regular n R)
    (hr : 0 < ρ) (hm : Margin (normal n) (fun _ => apothem n) (vertex n) ρ) :
    Model R (normal n) (fun _ => apothem n) (vertex n) ρ := by
  refine ⟨hn,hr,reference_frame hn,?_,normal_unit,?_,hm,?_,?_⟩
  · rw [(reference_frame hn).hull hn,hR.2]
  · intro i
    rw [base_angle]
    rfl
  · intro i
    rw [base_gap]
    exact CornerRate.turn_mem hn
  intro i
  rw [base_exponent hn]
  have hn' : (3:ℝ) ≤ n := by exact_mod_cast hn
  exact (div_le_iff₀ (by linarith)).mpr (by linarith)

theorem center_limit (hn : 3 ≤ n) (hR : Regular n R) (h : Approaches K R)
    (ρ : ℝ) (i : Fin n) :
    Tendsto (fun k => center (w hn hR (K k)) (v hn hR (K k)) ρ i) atTop
      (𝓝 (center (normal n) (vertex n) ρ i)) := by
  let p := fun k => marked hn hR (K k)
  have hd : Tendsto (fun k => hausdorffDist (place (K k) (align (K k) R)).pts R.pts)
      atTop (𝓝 0) :=
    (show Tendsto _ _ _ from h).congr (fun k => (gap_attained (K k) R).choose_spec.symm)
  obtain ⟨hw,_,hv,_⟩ := convergence hn p hd
  have ha : Tendsto (fun k => angle (p k).w (i-1)) atTop (𝓝 (angle (normal n) (i-1))) := by
    rw [base_angle]
    simpa only [add_zero] using! (tilt_limit (hw (i-1))).const_add (CornerRate.normal (i-1))
  have hδ := gap_limit hw i
  rw [← base_gap i] at hδ
  have hβ := (ha.add hδ).add_const (π/2)
  have he := exponent_limit hn hw i
  rw [← base_exponent hn i] at he
  have hne : 0 < exponent (normal n) i := by
    rw [exponent,base_gap]
    exact div_pos pi_pos (sub_pos.mpr (CornerRate.turn_mem hn).2)
  have ht := hβ.add ((tendsto_const_nhds (x := π/2)).div he hne.ne')
  have hr : Continuous Bessel.ray := by unfold Bessel.ray; fun_prop
  exact (hv i).add (tendsto_const_nhds.smul ((hr.tendsto _).comp ht))

end Polygon.Capacity.Corner
