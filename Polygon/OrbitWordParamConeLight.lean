import Polygon.OrbitWordParamConeDirectDistance

/-! # Exact support and stability of physical two-point wave windows -/

noncomputable section
namespace Polygon.Transfer.NormalForm.Cone
open Real Filter Topology MeasureTheory Set CornerRate Hexagon.Packet
open scoped ContDiff

variable {r s h p T w ψ a b : ℝ}


open CornerRate.Sector CornerRate.Angle.Sommerfeld
namespace Slab
variable {δ : ℝ} {x y : Plane}

lemma outside (hd : δ ∈ Ioo (0:ℝ) π) {t : ℝ} (ht : t ≤ dist x y) :
    retardedPair δ x y t = 0 := by
  by_cases hz : x ∈ Sector.cone δ ∧ y ∈ Sector.cone δ
  · have hs : t ≤ ‖x‖+‖y‖ := ht.trans (dist_le_norm_add_norm _ _)
    have he (e : Bool) : retarded (π-δ) (signedAngle (azimuth x) (azimuth y) e)
        ‖x‖ ‖y‖ t = 0 := by
      rw [retarded,diffractiveWave,launch,indicator_of_notMem
        (show t ∉ Ioi (‖x‖+‖y‖) from not_lt.mpr hs),add_zero]
      unfold primary imageSum
      apply Finset.sum_eq_zero
      intro j _
      rw [imageAngle_eq (sub_pos.mpr hd.2)]
      split
      · next hj =>
          have hh := ht.trans (direct_distance hd hz.1 hz.2 j e hj)
          exact indicator_of_notMem (show t ∉ Ioi (distanceAt (physicalRays δ x y e) j)
            from not_lt.mpr hh) _
      · rfl
    rw [retardedPair,if_pos hz]
    exact sub_eq_zero.mpr ((he false).trans (he true).symm)
  simp [retardedPair,hz]

theorem exact_zero (W : Slab) (hd : δ ∈ Ioo (0:ℝ) π) (ht : W.hi ≤ dist x y)
    (h p T : ℝ) : (W.test h p T).weakKernel δ x y = 0 := by
  unfold Sector.Test.weakKernel
  apply integral_eq_zero_of_ae
  filter_upwards [ae_restrict_mem
    (show MeasurableSet (W.test h p T).span from measurableSet_Ioc)] with t hu
  have he := outside hd (le_trans (show t ≤ W.hi from hu.2) ht)
  simp only [Sector.Test.field,id_eq,he,Complex.ofReal_zero,mul_zero,Pi.zero_apply]

abbrev Pair := ℝ × Plane × Plane

def PhysicalDecay (δ : ℝ) (x y : Plane) (T : ℝ) :=
  ∃ ρ : ℝ, 0 < ρ ∧ ∀ W : Slab, T-ρ < W.lo → W.hi < T+ρ →
    ∃ d : ℝ, 0 < d ∧ ∀ j : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ δ' ∈ Metric.closedBall δ d, δ' ∈ Ioo (0:ℝ) π →
      ∀ x' ∈ Metric.closedBall x d, ∀ y' ∈ Metric.closedBall y d, ∀ h p t : ℝ,
        |p/h|^j * ‖(W.test h p t).weakKernel δ' x' y'‖ ≤ C

theorem before_distance (δ : ℝ) (ht : T < dist x y) : PhysicalDecay δ x y T := by
  let d := (dist x y-T)/4
  have hd : 0 < d := by unfold d; linarith
  refine ⟨d,hd,fun W _ hhi => ⟨d,hd,fun _ => ⟨0,le_rfl,?_⟩⟩⟩
  intro δ' _ hδ x' hx y' hy h p t
  have hm : W.hi ≤ dist x' y' := by
    rw [Metric.mem_closedBall,dist_comm] at hx
    rw [Metric.mem_closedBall] at hy
    have ht : 4*d = dist x y-T := by unfold d;ring
    linarith [dist_triangle x x' y,dist_triangle x' y' y]
  rw [W.exact_zero hδ hm,norm_zero,mul_zero]

lemma rays_cont (e : Bool) (hx : x ≠ 0) (hy : y ≠ 0) (δ : ℝ) :
    ContinuousAt (fun z : Pair => physicalRays z.1 z.2.1 z.2.2 e) (δ,x,y) := by
  have hx' : ContinuousAt (fun z : Pair => azimuth z.2.1) (δ,x,y) := by
    unfold azimuth
    exact continuous_arccos.continuousAt.comp (ContinuousAt.div (by fun_prop) (by fun_prop)
      (norm_ne_zero_iff.mpr hx))
  have hy' : ContinuousAt (fun z : Pair => azimuth z.2.2) (δ,x,y) := by
    unfold azimuth
    exact continuous_arccos.continuousAt.comp (ContinuousAt.div (by fun_prop) (by fun_prop)
      (norm_ne_zero_iff.mpr hy))
  have he : ContinuousAt (fun z : Pair => signedAngle (azimuth z.2.1) (azimuth z.2.2) e)
      (δ,x,y) := by
    cases e
    · exact hx'.sub hy'
    exact hx'.add hy'
  exact ((show ContinuousAt (fun z : Pair => π-z.1) (δ,x,y) by fun_prop).prodMk he).prodMk
    (show ContinuousAt (fun z : Pair => (‖z.2.1‖,‖z.2.2‖)) (δ,x,y) by fun_prop)

theorem polar_away (hx : x ≠ 0) (hy : y ≠ 0)
    (hl : ∀ e, Legal (physicalRays δ x y e).1)
    (ht : ∀ e, Avoids (physicalRays δ x y e) T) : PhysicalDecay δ x y T := by
  obtain ⟨ρ,hρ,he⟩ := off_sheets hl (fun _ => norm_pos_iff.mpr hx)
    (fun _ => norm_pos_iff.mpr hy) ht
  refine ⟨ρ,hρ,fun W h₁ h₂ => ?_⟩
  obtain ⟨U,hU,h⟩ := he W h₁ h₂
  have hi : ∀ᶠ z in 𝓝 ((δ,x,y) : Pair), ∀ e, physicalRays z.1 z.2.1 z.2.2 e ∈ U e :=
    eventually_all.mpr fun e => (rays_cont e hx hy δ).tendsto (hU e)
  obtain ⟨d,hd,hh⟩ := Metric.mem_nhds_iff.mp hi
  refine ⟨d/2,half_pos hd,fun j => ?_⟩
  obtain ⟨C,hC,hc⟩ := h j
  refine ⟨C,hC,fun δ' hd' hδ x' hx' y' hy' => hc _ hδ _ _ ?_⟩
  apply hh (a:=(δ',x',y'))
  rw [Metric.mem_ball,Prod.dist_eq,Prod.dist_eq]
  exact (max_le hd' (max_le hx' hy')).trans_lt (half_lt_self hd)

end Slab


end Polygon.Transfer.NormalForm.Cone
