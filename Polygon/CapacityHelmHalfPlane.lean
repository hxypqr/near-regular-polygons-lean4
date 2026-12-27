import Polygon.CapacityHelmFlat
import Polygon.BridgeGroundMirror

/-! Uniform size of a supporting half disk away from the vertices. -/

noncomputable section
namespace Polygon.Strict.Helm
open Real MeasureTheory Filter Topology Metric Set
open scoped RealInnerProductSpace

structure Wall (K : Body) (x v : Plane) (ρ : ℝ) : Prop where
  unit : ‖v‖ = 1
  supports : ∀ p ∈ K.pts, ⟪v,p⟫ ≤ ⟪v,x⟫
  fills : ∀ p ∈ ball x ρ, ⟪v,p⟫ ≤ ⟪v,x⟫ → p ∈ K.pts

variable {K : Body} {x v z : Plane} {ρ r R A : ℝ}

lemma Wall.inside (W : Wall K x v ρ) {p : Plane} (hp : p ∈ ball x ρ)
    (hl : ⟪v,p⟫ < ⟪v,x⟫) : p ∈ interior K.pts := by
  rw [mem_interior_iff_mem_nhds]
  filter_upwards [isOpen_ball.mem_nhds hp,
    (isOpen_lt (show Continuous (fun q : Plane => ⟪v,q⟫) by fun_prop)
      continuous_const).mem_nhds hl] with q hq hq'
  exact W.fills q hq hq'.le

lemma Wall.fixed (W : Wall K x v ρ) :
    ∀ y ∈ frontier K.pts, y ∈ ball x ρ → wallEquiv x W.unit y = y := by
  intro y hy hy'
  have he : ⟪v,y⟫ = ⟪v,x⟫ := le_antisymm (W.supports y (K.compact.isClosed.frontier_subset hy))
    (not_lt.mp (fun h => hy.2 (W.inside hy' h)))
  change mirror v x y = y
  simp [mirror,offset,he]

lemma support_dist (hv : ‖v‖ = 1) (x p : Plane) : ⟪v,x⟫ - ⟪v,p⟫ ≤ dist p x := by
  rw [← inner_sub_right,dist_comm,dist_eq_norm]
  exact (real_inner_le_norm v _).trans_eq (by rw [hv,one_mul])

lemma wall_aux (hr : 0 < r) (hR : 0 < R) (hρ : ρ < R/2)
    (hr' : 2*(ρ + ρ/R*A) < r) (hx : x ∈ K.pts)
    (hs : ∀ p ∈ K.pts, ⟪v,p⟫ ≤ ⟪v,x⟫) (hv : ‖v‖ = 1)
    (ha : ∀ y ∈ K.pts.extremePoints ℝ, r ≤ dist x y)
    (hz : closedBall z R ⊆ K.pts) (hd : dist z x ≤ A) : Wall K x v ρ := by
  refine ⟨hv,hs,?_⟩
  intro p hp h
  have hz' := hz (mem_closedBall_self hR.le)
  have hu : R ≤ ⟪v,x⟫ - ⟪v,z⟫ := by
    have hl : z + R • v ∈ closedBall z R := by
      rw [mem_closedBall,dist_eq_norm,add_sub_cancel_left,norm_smul,hv,mul_one,
        Real.norm_of_nonneg hR.le]
    have ht := hs _ (hz hl)
    rw [inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq,hv,one_pow,mul_one] at ht
    linarith
  let t := (⟪v,x⟫-⟪v,p⟫)/(⟪v,x⟫-⟪v,z⟫)
  let w := (1-t)⁻¹ • (p-t • z)
  have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr h) (hR.trans_le hu).le
  have ht' : t ≤ ρ/R := div_le_div₀
    (dist_nonneg.trans (mem_ball.mp hp).le) ((support_dist hv x p).trans (mem_ball.mp hp).le) hR hu
  have ht'' : t < 1/2 := ht'.trans_lt ((div_lt_iff₀ hR).mpr (by linarith : ρ < 1/2*R))
  have ht₁ : 0 < 1-t := by linarith
  have he : (1-t) • w + t • z = p := by
    unfold w
    rw [smul_inv_smul₀ ht₁.ne',sub_add_cancel]
  have hf : ⟪v,w⟫ = ⟪v,x⟫ := by
    have hh := congrArg (fun a => ⟪v,a⟫) he
    simp only [inner_add_right,real_inner_smul_right] at hh
    have hτ : t * (⟪v,x⟫-⟪v,z⟫) = ⟪v,x⟫-⟪v,p⟫ := div_mul_cancel₀ _ (hR.trans_le hu).ne'
    apply mul_left_cancel₀ ht₁.ne'
    linarith
  have hw : dist w x < r := by
    have he' : (1-t) • (w-x) = (p-x) - t • (z-x) := by
      rw [← he]
      module
    have hw' := norm_sub_le (p-x) (t • (z-x))
    rw [← he',norm_smul,norm_smul,Real.norm_of_nonneg ht₁.le,Real.norm_of_nonneg ht,
      ← dist_eq_norm,← dist_eq_norm,← dist_eq_norm] at hw'
    have hd' := mul_le_mul ht' hd dist_nonneg (ht.trans ht')
    nlinarith [mem_ball.mp hp,dist_nonneg (x:=w) (y:=x)]
  exact he ▸ K.convex (wall_interval hr hx hv hs ha hw hf) hz' ht₁.le ht (sub_add_cancel _ _)

theorem wall_radius (hr : 0 < r) (hR : 0 < R) (A : ℝ) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ {K : Body} {x z : Plane},
      x ∈ frontier K.pts → (∀ y ∈ K.pts.extremePoints ℝ, r ≤ dist x y) →
      closedBall z R ⊆ K.pts → dist z x ≤ A → ∃ v, Wall K x v ρ := by
  have hh : ContinuousAt (fun t : ℝ => 2*(t + t/R*A)) 0 := by fun_prop
  obtain ⟨ρ,hρ,h₁,h₂⟩ := ((show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from self_mem_nhdsWithin).and
    ((eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (half_pos hR))).and
      (hh.continuousWithinAt.eventually (gt_mem_nhds (by simpa using hr :
        2*((0:ℝ) + 0/R*A) < r))))).exists
  refine ⟨ρ,hρ,?_⟩
  intro K x z hx ha hz hd
  obtain ⟨v,hv,hs⟩ := Contact.supporting hx.2
  exact ⟨v,wall_aux hr hR h₁ h₂ (K.compact.isClosed.frontier_subset hx) hs hv ha hz hd⟩

end Polygon.Strict.Helm
