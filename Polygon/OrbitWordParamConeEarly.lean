import Polygon.OrbitWordParamConeCircles
import Polygon.OrbitWordParamConeMovingOff
import Polygon.OrbitWordParamConeExact

/-! # Physical off-arrival estimates up to the vertex time, including every grazing angle -/

noncomputable section
namespace Polygon.Transfer.NormalForm.Cone
open Real Filter Topology MeasureTheory Set CornerRate Hexagon.Packet
open scoped ContDiff

variable {r s h p T w ψ a b : ℝ}


open CornerRate.Sector OrbitMark OrbitFactor Sectors Tail.Fan
namespace Slab
variable {δ : ℝ} {x y : Plane}

lemma off_sheets_early {x : Bool → Rays}
    (hu : ∀ e, 0 < (x e).1.1) (hr : ∀ e, 0 < (x e).2.1) (hs : ∀ e, 0 < (x e).2.2)
    (ht : ∀ e, Avoids (x e) T) (he : ∀ e, T < (x e).2.1 + (x e).2.2) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ W : Slab, T-ρ < W.lo → W.hi < T+ρ →
      ∃ U : Bool → Set Rays, (∀ e, U e ∈ 𝓝 (x e)) ∧ W.Rapid U := by
  choose d hd hd' using fun e => before_corner (ht e) (hu e) (hr e) (hs e) (he e)
  let ρ := min (d true) (d false)
  have hρ : 0 < ρ := lt_min (hd _) (hd _)
  have he (e : Bool) : ρ ≤ d e := by cases e;exact min_le_right ..;exact min_le_left ..
  refine ⟨ρ,hρ,fun W hl hh => ?_⟩
  choose U hU h using fun e => hd' e W (by linarith [he e]) (by linarith [he e])
  refine ⟨U,hU,fun j => ?_⟩
  obtain ⟨C,hC,hc⟩ := h false j
  obtain ⟨B,hB,hb⟩ := h true j
  refine ⟨C+B,by positivity,fun δ hd x y hv t p u => ?_⟩
  by_cases he : x ∈ Sector.cone δ ∧ y ∈ Sector.cone δ
  · rw [Sector.Test.weak_pair_split _ hd he.1 he.2]
    refine (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by positivity : 0 ≤ |p/t|^j)).trans ?_
    rw [mul_add]
    exact add_le_add (hc _ (hv false) t p u) (hb _ (hv true) t p u)
  simp only [Sector.Test.weakKernel,Sector.Test.field,id_eq,retardedPair,if_neg he,
    Complex.ofReal_zero,mul_zero,integral_zero,norm_zero]
  exact add_nonneg hC hB

theorem polar_early (hx : x ≠ 0) (hy : y ≠ 0)
    (hl : 0 < π-δ) (hT : T < ‖x‖+‖y‖)
    (ht : ∀ e, Avoids (physicalRays δ x y e) T) : PhysicalDecay δ x y T := by
  obtain ⟨ρ,hρ,he⟩ := off_sheets_early (x:=physicalRays δ x y) (fun _ => hl) (fun _ => norm_pos_iff.mpr hx)
    (fun _ => norm_pos_iff.mpr hy) ht (fun _ => hT)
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


theorem early_circles (hd : δ ∈ Ioo 0 π) (hx : x ∈ Sector.cone δ) (hy : y ∈ Sector.cone δ)
    (hT : T < ‖x‖+‖y‖)
    (hc : ∀ (e : Bool) (j : ℤ), visible (physicalRays δ x y e) j →
      dist y (virtualSource δ x e j) ≠ T) : PhysicalDecay δ x y T := by
  refine polar_early (norm_pos_iff.mp (azimuth_data hd hx).1)
    (norm_pos_iff.mp (azimuth_data hd hy).1) (sub_pos.mpr hd.2) hT
    (fun e => ⟨hT.ne',fun j hj => ?_⟩)
  rw [image_circle hd hy]
  exact hc e j hj

theorem early_finite (hd : δ ∈ Ioo 0 π) (hw : π/2 ≤ π-δ)
    (hx : x ∈ Sector.cone δ) (hy : y ∈ Sector.cone δ) (hT : T < ‖x‖+‖y‖)
    (hc : ∀ (e : Bool) (j : ℤ), j ∈ Icc (-1:ℤ) 1 →
      visible (physicalRays δ x y e) j → dist y (virtualSource δ x e j) ≠ T) :
    PhysicalDecay δ x y T := by
  apply early_circles hd hx hy hT
  exact fun e j hj => hc e j (small_index hw (azimuth_data hd hx).2.1
    (azimuth_data hd hy).2.1 e hj.le) hj

variable {n : ℕ} [NeZero n] {R : Body}

theorem generic_off (hn : 3 ≤ n) (hR : Regular n R) (i : Fin n) (T : ℝ)
    (hx : x ∈ interior (Sectors.sector (displaced (0:space n)) i).pts) :
    ∀ᵐ y ∂(volume : Measure Plane),
      y ∈ interior (Sectors.sector (displaced (0:space n)) i).pts → PhysicalOff i x y T := by
  have H := (Tail.Fan.normal_data hn hR).self_of_nhds
  have ha := almost_all (H.gap i) ((in_sector H i x).mp hx) T
  filter_upwards [(center_preserving 0 i).quasiMeasurePreserving.ae ha] with y hy h
  exact hy ((in_sector H i y).mp h)

end Slab


end Polygon.Transfer.NormalForm.Cone
