import Polygon.CapacityLipProduct
import Polygon.CapacitySupported
import Polygon.CapacityTrials

/-! Lipschitz functions that vanish off a convex body have
realizations in its actual zero-boundary energy space. The support
may touch the boundary. -/
noncomputable section
namespace Polygon.Capacity.Dirichlet
open MeasureTheory Set Metric Filter
open scoped NNReal

variable {A : Body} {u : Plane → ℝ} {L : ℝ≥0}

lemma larger (A : Body) : ∃ B : Body, A.pts ⊆ interior B.pts := by
  obtain ⟨M,hM⟩ := A.compact.exists_bound_of_continuousOn continuous_id.continuousOn
  have h : A.pts ⊆ interior (closedBall (0 : Plane) (M+1)) := by
    intro x hx
    apply interior_maximal ball_subset_closedBall isOpen_ball
    rw [mem_ball,dist_zero_right]
    exact (hM x hx).trans_lt (lt_add_one _)
  exact ⟨⟨_,isCompact_closedBall _ _,convex_closedBall _ _,A.nonempty.mono h⟩,h⟩

theorem realize_lip (hu : LipschitzWith L u) (hs : ∀ p ∉ A.pts, u p = 0) :
    ∃ w : space A, ∀ᵐ p ∂volume, inclusion A w p = u p := by
  obtain ⟨B,hB⟩ := larger A
  haveI : CompactSpace B.pts := isCompact_iff_compactSpace.mp B.compact
  obtain ⟨η,hη,hc,he⟩ := Strict.SimpleEnergy.cutoff A.compact hB
  let t : C(B.pts,ℝ) := ⟨fun x => u x,hu.continuous.comp continuous_subtype_val⟩
  have ht : LipschitzWith L t := fun x y => hu x.val y.val
  let v : functions B := ⟨η,hη,hc⟩
  obtain ⟨D⟩ := factory B
  obtain ⟨z,hz,_⟩ := lip_product D ht (trial B v)
  have hv : ∀ᵐ p ∂volume, inclusion B z p = u p := by
    filter_upwards [hz,trial_ae v,Strict.vanish (pair_mem (trial B v))] with p hp hp' hh
    rw [hp]
    by_cases h : p ∈ B.pts
    · have h₁ : t (D.e p) = u p := by rw [show D.e p = ⟨p,h⟩ from D.fixed ⟨p,h⟩]; rfl
      rw [h₁,hp']
      by_cases h₂ : p ∈ A.pts
      · rw [show v.val p = 1 from (he p h₂).1,mul_one]
      rw [hs _ h₂,zero_mul]
    rw [show inclusion B (trial B v) p = 0 from hh (fun hi => h (interior_subset hi)),
      mul_zero,hs p (fun ha => h (interior_subset (hB ha)))]
  have hm : (inclusion B z,z.val) ∈ Strict.H0 A := supported (hB.trans interior_subset) z
    (hv.mono (fun p hp h => hp.trans (hs p h)))
  let w : space A := ⟨z.val,_,hm⟩
  exact ⟨w,by rw [inclusion_eq w hm]; exact hv⟩

end Polygon.Capacity.Dirichlet
