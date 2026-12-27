import Polygon.OrbitWordParamConeLineInterior

/-! # The tangent vector may move with the reflecting wall -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Cone
open Real Filter Topology MeasureTheory Set CornerRate Hexagon.Packet
open scoped ContDiff

variable {r s h p T w ψ a b : ℝ}


namespace Slab.Slice

abbrev TChart := Foci × Plane

variable {z : Foci} {v : Plane} {d : ℝ}

lemma Good.directions (hg : Good v z) :
    ∀ᶠ a : TChart in 𝓝 (z,v), Good a.2 a.1 := by
  have hm : ContinuousAt imbalance z :=
    ((show Continuous p₁ by unfold p₁;fun_prop).continuousAt.div
      (show Continuous (fun w : Foci => dist w.1 w.2.1) by fun_prop).continuousAt
      (dist_ne_zero.mpr hg.1) |>.smul (by fun_prop)).add
      ((show Continuous p₂ by unfold p₂;fun_prop).continuousAt.div
        (show Continuous (fun w : Foci => dist w.1 w.2.2.1) by fun_prop).continuousAt
        (dist_ne_zero.mpr hg.2.1) |>.smul (by fun_prop))
  have hc : ContinuousAt (fun a : TChart => inner ℝ (imbalance a.1) a.2) (z,v) :=
    (hm.comp (f:=Prod.fst) (x:=(z,v)) continuousAt_fst).inner (𝕜:=ℝ) continuousAt_snd
  filter_upwards [(continuous_fst.tendsto (z,v)).eventually hg.near,
    hc.eventually (eventually_ne_nhds hg.2.2.2.2)] with w hw h
  exact ⟨hw.1,hw.2.1,hw.2.2.1,hw.2.2.2.1,h⟩

theorem Good.moving (hg : Good v z) :
    ∃ d : ℝ, 0 < d ∧ ∀ w ∈ Metric.closedBall z d, ∀ e ∈ Metric.closedBall v d,
      ∀ t ∈ Icc (0:ℝ) 1, Good (d • e) (slide (d • e) w t) := by
  let J := fun p : TChart × ℝ => (((p.1.1.1 + p.2 • p.1.2),p.1.1.2),p.1.2)
  have hc : Continuous J := by unfold J; fun_prop
  have he : Tendsto J (𝓝 ((z,v),0)) (𝓝 (z,v)) := by simpa [J] using hc.tendsto ((z,v),0)
  obtain ⟨d,hd,h⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (he.eventually hg.directions)
  refine ⟨d,hd,fun w hw e he t ht => ?_⟩
  have hh : ((w,e),(t-1/2)*d) ∈ Metric.closedBall (((z,v),0) : TChart × ℝ) d := by
    rw [Metric.mem_closedBall,Prod.dist_eq,Prod.dist_eq,max_le_iff,max_le_iff,Real.dist_eq,
      sub_zero,abs_mul,abs_of_pos hd]
    refine ⟨⟨hw,he⟩,mul_le_of_le_one_left hd.le ?_⟩
    rw [abs_le]
    constructor <;> linarith [ht.1,ht.2]
  have hv : Good e (slide (d • e) w t) := by
    have ha := h hh
    change Good e (w.1 + ((t-1/2)*d) • e,w.2) at ha
    simpa only [slide,translated,mul_smul] using ha
  refine ⟨hv.1,hv.2.1,hv.2.2.1,hv.2.2.2.1,?_⟩
  rw [real_inner_smul_right]
  exact mul_ne_zero hd.ne' hv.2.2.2.2

def directionSet (z : Foci) (v : Plane) (d : ℝ) :=
  Metric.closedBall z d ×ˢ Metric.closedBall v d

lemma moving_bound (hg : ∀ w ∈ Metric.closedBall z d, ∀ e ∈ Metric.closedBall v d,
    ∀ t ∈ Icc (0:ℝ) 1, Good (d • e) (slide (d • e) w t))
    (W V : Slab) {f : Plane → ℂ} (hf : ContDiff ℝ ∞ f) (T : ℝ) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ h ∈ Ioc (0:ℝ) 1, ∀ w ∈ Metric.closedBall z d,
      ∀ e ∈ Metric.closedBall v d, ‖lineTest W V (d • e) (localWeight (d • e) f) T h w‖ ≤ C*h^k := by
  let S := directionSet z v d
  have hs : IsCompact S := (isCompact_closedBall ..).prod (isCompact_closedBall ..)
  let D := fun a : TChart => leftLeg (d • a.2) a.1
  let E := fun a : TChart => rightLeg (d • a.2) a.1
  let F := fun a : TChart => localWeight (d • a.2) f a.1
  have hd : Regular S D := by
    intro a ha
    change ContDiffAt ℝ ∞ (fun y : TChart × ℝ =>
      dist (translated y.1.1.1 (d • y.1.2) y.2) y.1.1.2.1) a
    simp only [dist_eq_norm]
    exact (show ContDiffAt ℝ ∞ (fun y : TChart × ℝ =>
      translated y.1.1.1 (d • y.1.2) y.2 - y.1.1.2.1) a by unfold translated;fun_prop).norm ℝ
      (sub_ne_zero.mpr (hg _ ha.1.1 _ ha.1.2 _ ha.2).1)
  have he : Regular S E := by
    intro a ha
    change ContDiffAt ℝ ∞ (fun y : TChart × ℝ =>
      dist (translated y.1.1.1 (d • y.1.2) y.2) y.1.1.2.2.1) a
    simp only [dist_eq_norm]
    exact (show ContDiffAt ℝ ∞ (fun y : TChart × ℝ =>
      translated y.1.1.1 (d • y.1.2) y.2 - y.1.1.2.2.1) a by unfold translated;fun_prop).norm ℝ
      (sub_ne_zero.mpr (hg _ ha.1.1 _ ha.1.2 _ ha.2).2.1)
  have h₀ : Regular S F := by
    intro a _
    have hh := cut_smooth
    change ContDiffAt ℝ ∞ (fun q : TChart × ℝ =>
      Complex.ofRealCLM (cut q.2) * f (translated q.1.1.1 (d • q.1.2) q.2)) a
    unfold translated
    fun_prop
  have hl (a : TChart) (ha : a ∈ S) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :=
    hg _ ha.1 _ ha.2 t ht
  have hh (a : TChart) (ha : a ∈ S) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      opposite D E (p₁ ∘ Prod.fst) (p₂ ∘ Prod.fst) a t ≠ 0 := by
    have hu := hl a ha t ht
    change opposite (leftLeg (d • a.2)) (rightLeg (d • a.2)) p₁ p₂ a.1 t ≠ 0
    rw [leg_slope _ _ _ hu.1 hu.2.1]
    exact hu.2.2.2.2
  have hF (a : TChart) (_ : a ∈ S) (t : ℝ) (ht : t ∈ ({0,1} : Set ℝ)) :
      F a =ᶠ[𝓝 t] fun _ => 0 := by
    filter_upwards [cut_flat t ht] with s h
    simp only [F,localWeight,h,Complex.ofReal_zero,zero_mul]
  obtain ⟨C,hC,hc⟩ := planar_pass (p:=p₁ ∘ Prod.fst) (q:=p₂ ∘ Prod.fst) W V hs hd he
    (fun a ha t ht => dist_pos.mpr (hl a ha t ht).1)
    (fun a ha t ht => dist_pos.mpr (hl a ha t ht).2.1)
    (fun _ _ => by unfold p₁;fun_prop) (fun _ _ => by unfold p₂;fun_prop)
    (fun a ha => (hl a ha 0 ⟨le_rfl,zero_le_one⟩).2.2.1)
    (fun a ha => (hl a ha 0 ⟨le_rfl,zero_le_one⟩).2.2.2.1)
    h₀ hF hh T k
  exact ⟨C,hC,fun h h' w hw e h₁ => hc h h' (w,e) ⟨hw,h₁⟩⟩

end Slab.Slice


end Polygon.Transfer.NormalForm.Cone
