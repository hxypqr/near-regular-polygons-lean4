import Polygon.CornerRateComplement
import Polygon.CornerRateSpread

/-! Cut the support at any of its directions, keeping the original
coordinate system for the area measure. -/

noncomputable section
namespace Polygon.CornerRate
open Set Real MeasureTheory Filter Topology Tangential Erosion Metric

structure CircleSupport (P : PlanarLaw) (K : Body) where
  C : ClosedCut
  o : ℝ
  recorded : Recorded (P.measure K.pts (figure_body K)) ((fun t => t+o) '' C.S)
  project : ∀ θ ∈ (P.surface K).ν.support, ∃ t ∈ C.S, face θ = face (t+o)

namespace CircleSupport
variable {P : PlanarLaw} {K : Body} (A : CircleSupport P K)

lemma concentrated : ∀ᵐ θ ∂(P.surface K).ν,
    θ ∈ closure (saturate ((fun t => t+A.o) '' A.C.S)) := by
  filter_upwards [Measure.support_mem_ae] with θ hθ
  obtain ⟨u,hu,he⟩ := A.project θ hθ
  exact subset_closure ⟨_,mem_image_of_mem _ hu,he⟩

lemma sees (x : ℝ) : ∃ t ∈ A.C.S, 0 < sin (t-x) := by
  obtain ⟨θ,hθ,h⟩ := segment_visible P K (x+A.o)
  obtain ⟨t,ht,he⟩ := A.project θ hθ
  have hv := DFunLike.congr_fun he (ray 1 (x+A.o+π/2))
  rw [Tangential.eval,Tangential.eval,show θ-(x+A.o+π/2) = θ-(x+A.o)-π/2 by ring,
    show t+A.o-(x+A.o+π/2) = t-x-π/2 by ring,cos_sub_pi_div_two,cos_sub_pi_div_two,
    one_mul,one_mul] at hv
  exact ⟨t,ht,h.trans_eq hv⟩

theorem exists_support (P : PlanarLaw) (K : Body) : Nonempty (CircleSupport P K) := by
  let ν := (P.surface K).ν
  obtain ⟨o,ho,_⟩ := segment_visible P K 0
  let T := {t | t ∈ Ico (0:ℝ) (2*π) ∧ ∃ z : ℤ, t+o+z • (2*π) ∈ ν.support}
  have hp : 0 < 2*π := by positivity
  have hz : 0 ∈ T := ⟨⟨le_rfl,hp⟩,0,by simpa using ho⟩
  let S := closure T ∩ Ico 0 (2*π)
  have hc : IsClosed (insert (2*π) S) := by
    have h : insert (2*π) S = insert (2*π) (closure T ∩ Icc 0 (2*π)) := by
      ext x
      simp only [S,mem_insert_iff,mem_inter_iff,mem_Ico,mem_Icc]
      by_cases he : x = 2*π
      · simp [he]
      simp [he,le_iff_lt_or_eq]
    rw [h]
    rw [insert_eq]
    exact isClosed_singleton.union (isClosed_closure.inter isClosed_Icc)
  let C : ClosedCut := ⟨S,⟨subset_closure hz,hz.1⟩,inter_subset_right,hc⟩
  have hper : Function.Periodic face (2*π) := Cyclic.face_periodic
  refine ⟨⟨C,o,?_,?_⟩⟩
  · rintro _ ⟨t,ht,rfl⟩ ε hε
    obtain ⟨u,hu,h⟩ := Metric.mem_closure_iff.mp (show t ∈ closure T from ht.1) (ε/2)
      (half_pos hε)
    obtain ⟨z,hz⟩ := hu.2
    have hpos := (Measure.mem_support_iff_forall _).mp hz _
      (ball_mem_nhds _ (half_pos hε))
    apply hpos.trans_le
    apply measure_mono
    intro y hy
    refine ⟨y - z • (2*π),?_,?_⟩
    · rw [mem_ball,Real.dist_eq,abs_lt] at hy ⊢
      rw [Real.dist_eq,abs_lt] at h
      constructor <;> linarith [hy.1,hy.2,h.1,h.2]
    · have h' := hper.zsmul z (y-z • (2*π))
      rw [sub_add_cancel] at h'
      exact h'
  intro θ hθ
  let t := toIcoMod hp 0 (θ-o)
  let z := toIcoDiv hp 0 (θ-o)
  have ht : t ∈ Ico 0 (2*π) := by simpa [t] using toIcoMod_mem_Ico hp 0 (θ-o)
  have he : t+o+z • (2*π) = θ := by
    have h : t+z • (2*π) = θ-o := toIcoMod_add_toIcoDiv_zsmul _ _ _
    linarith
  have hT : t ∈ T := ⟨ht,z,he.symm ▸ hθ⟩
  refine ⟨t,⟨subset_closure hT,ht⟩,?_⟩
  have h := hper.zsmul z (t+o)
  rw [he] at h
  exact h

end CircleSupport
end Polygon.CornerRate
