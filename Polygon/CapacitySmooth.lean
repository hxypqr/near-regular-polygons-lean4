import Polygon.CapacityWeakProduct

/-! Smooth test functions on a fixed compact body arise as
restrictions of compactly supported smooth functions on the plane. -/
noncomputable section
namespace Polygon.Capacity.Dirichlet
open MeasureTheory Filter Set Topology Metric
open scoped ContDiff Manifold

theorem plateau (A : Body) :
    ∃ f : Plane → ℝ, Trials.Smooth f ∧ ∀ x ∈ A.pts, f x = 1 := by
  obtain ⟨M,hM⟩ := A.compact.exists_bound_of_continuousOn continuous_id.continuousOn
  let V := ball (0 : Plane) (M+1)
  have ho : IsOpen V := isOpen_ball
  have hs : A.pts ⊆ V := by
    intro x hx
    rw [show V = ball 0 (M+1) from rfl,mem_ball,dist_zero_right]
    exact (hM _ hx).trans_lt (lt_add_one _)
  obtain ⟨f,h₀,h₁,_⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed 𝓘(ℝ,Plane)
    (n := ⊤) ho.isClosed_compl A.compact.isClosed
    (Set.disjoint_left.mpr fun _ hx h => hx (hs h))
  have hf : tsupport (⇑f) ⊆ V := by
    intro x hx
    by_contra hn
    exact (notMem_tsupport_iff_eventuallyEq.mpr
      (h₀.filter_mono (nhds_le_nhdsSet (show x ∈ Vᶜ from hn)))) hx
  refine ⟨f,⟨contMDiff_iff_contDiff.mp f.contMDiff,?_⟩,fun x hx => ?_⟩
  · exact (isCompact_closedBall (0 : Plane) (M+1)).of_isClosed_subset
      (isClosed_tsupport _) (hf.trans ball_subset_closedBall)
  have h : ∀ᶠ p in 𝓝 x, f p = 1 := h₁.filter_mono (nhds_le_nhdsSet hx)
  exact h.self_of_nhds

def smooth (A : Body) : Subalgebra ℝ C(A.pts,ℝ) where
  carrier := {t | ∃ f : Plane → ℝ, Trials.Smooth f ∧ ∀ x : A.pts, t x = f x}
  mul_mem' := by
    rintro t u ⟨f,hf,ht⟩ ⟨g,hg,hu⟩
    exact ⟨_,smooth_mul hf hg,fun x => by rw [ContinuousMap.mul_apply,ht,hu,Pi.mul_apply]⟩
  add_mem' := by
    rintro t u ⟨f,hf,ht⟩ ⟨g,hg,hu⟩
    exact ⟨f+g,⟨hf.cd.add hg.cd,hf.cp.add hg.cp⟩,
      fun x => by rw [ContinuousMap.add_apply,ht,hu,Pi.add_apply]⟩
  algebraMap_mem' := by
    intro r
    obtain ⟨f,hf,he⟩ := plateau A
    refine ⟨r • f,hf.scale r,fun x => ?_⟩
    change r = r * f x
    rw [he x x.property,mul_one]

def restrict (A : Body) {f : Plane → ℝ} (hf : Trials.Smooth f) : smooth A :=
  ⟨⟨fun x => f x,hf.cd.continuous.comp continuous_subtype_val⟩,f,hf,fun _ => rfl⟩

theorem separates (A : Body) : (smooth A).SeparatesPoints := by
  intro x y hxy
  have hx : (x : Plane) ∈ ({y.val} : Set Plane)ᶜ :=
    fun he => hxy (Subtype.ext he)
  obtain ⟨f,hf,hcp,hcd,_,he⟩ := exists_contDiff_tsupport_subset (n := ⊤)
    (isClosed_singleton.isOpen_compl.mem_nhds hx)
  let t := restrict A (f := f) ⟨hcd,hcp⟩
  refine ⟨_,⟨t.val,t.property,rfl⟩,?_⟩
  change f x ≠ f y
  rw [he,image_eq_zero_of_notMem_tsupport (show y.val ∉ tsupport f from fun h => hf h rfl)]
  exact one_ne_zero

end Polygon.Capacity.Dirichlet
