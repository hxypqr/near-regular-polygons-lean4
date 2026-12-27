import Polygon.OrbitGramTransport

/-! # Smoothness of the integrated longitudinal coefficient and a uniform first-order error -/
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

variable [FiniteDimensional ℝ W]

theorem Patch.axis_smooth (H : G.Patch b u p F D) (ho : IsOpen U) (hK : IsCompact K)
    (hk : K ⊆ D.g '' D.U) (a : W → E → ℂ)
    (ha : ∀ w ∈ U, ∀ v, ContDiffAt ℝ ∞ (fun z : W × Variables k => a z.1 (F z.2)) (w,v))
    (hs : ∀ w ∈ U, tsupport (a w ∘ F) ⊆ K) :
    ContDiffOn ℝ ∞ (fun w => ∫ r, D.density (a w) (axis k r)) U := by
  obtain ⟨L,hL,_,ht⟩ := H.transport ho hK hk a ha hs
  let π₀ := fun v : Variables k => (v.1.1 0,v.1.2 0)
  have hp : IsCompact (π₀ '' L) := hL.image (by unfold π₀; fun_prop)
  let g := fun w r => D.density (a w) (axis k r)
  have he : ContDiffOn ℝ ∞ (fun w => ∫ r in π₀ '' L, g w r) U := by
    refine Fibre.smooth_integral hp ho ?_
    intro z hz
    have hφ : ContDiffAt ℝ ∞ (fun t : W × (ℝ × ℝ) => (t.1,axis k t.2)) z := by
      unfold axis
      fun_prop
    exact ((ht z.1 hz.1).2 (axis k z.2)).comp z hφ
  refine he.congr fun w hw => Eq.symm (setIntegral_eq_integral_of_forall_compl_eq_zero ?_)
  intro r hr
  exact not_ne_iff.mp fun hh => hr ⟨axis k r,(ht w hw).1 (subset_tsupport _ hh),rfl⟩

lemma difference_bound {Q : Set (ℝ × ℝ)} {δ : ℝ} (ho : IsOpen Q)
    {f : ℝ × ℝ → ℂ} (hs : ContDiffOn ℝ ∞ f Q)
    (hq : Icc (0:ℝ) δ ×ˢ Icc (0:ℝ) 1 ⊆ Q) :
    ∃ C : ℝ, ∀ h ∈ Ioc (0:ℝ) δ, ∀ s ∈ Icc (0:ℝ) 1, ‖f (h,s) - f (0,s)‖ ≤ C*h := by
  have hc := (hs.continuousOn_fderiv_of_isOpen ho (by simp)).mono hq
  obtain ⟨C,hC⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hc
  have hn := (convex_Icc (𝕜:=ℝ) 0 δ).prod (convex_Icc (0:ℝ) 1)
  refine ⟨C,fun h hh s h' => ?_⟩
  have hd := hn.norm_image_sub_le_of_norm_fderiv_le
    (fun x hx => (hs.contDiffAt (ho.mem_nhds (hq hx))).differentiableAt (by simp))
    hC (show (0,s) ∈ _ from ⟨⟨le_rfl,hh.1.le.trans hh.2⟩,h'⟩)
      (show (h,s) ∈ _ from ⟨⟨hh.1.le,hh.2⟩,h'⟩)
  simpa [Prod.norm_def,Real.norm_of_nonneg hh.1.le,max_eq_left hh.1.le] using hd

end Polygon.Transfer.NormalForm.Sectors.CornerPlan

