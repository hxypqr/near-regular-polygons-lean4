import Polygon.BridgeGroundSmooth
import Polygon.CapacityBesselHelmholtz

/-! Bounds for the zero extensions of eigenfunctions. -/

noncomputable section
namespace Polygon.Strict.Helm
open Real Metric Set MeasureTheory Filter Topology
open scoped ContDiff NNReal

structure Mode (K : Body) (f : Plane → ℝ) (L : ℝ≥0) (M : ℝ) : Prop where
  lip : LipschitzWith L f
  data : ∃ (z : Pair) (Λ : ℝ), z ∈ H0 K ∧ Weak K z Λ ∧
    ⇑z.1 =ᵐ[volume] f ∧ 0 ≤ Λ ∧ Λ ≤ M

variable {K : Body} {f : Plane → ℝ} {L : ℝ≥0} {M : ℝ}

lemma Mode.zero (H : Mode K f L M) : ∀ p ∉ interior K.pts, f p = 0 := by
  obtain ⟨_,_,hz,_,he,_⟩ := H.data
  exact continuous_zero hz H.lip.continuous he

lemma Mode.super (H : Mode K f L M) (hn : ∀ p ∈ interior K.pts, 0 < f p) :
    ∀ p ∈ interior K.pts, ContDiffAt ℝ 2 f p ∧ lap f p ≤ 0 := by
  obtain ⟨_,_,hz,hw,he,hΛ,_⟩ := H.data
  intro p hp
  have hd : ContDiffAt ℝ 2 f p :=
    (weak_smooth hz hw H.lip.continuous he hΛ hp).of_le (by decide)
  refine ⟨hd,?_⟩
  rw [local_helmholtz hz (fun w h => hw _ ((tests K).le_topologicalClosure h))
    (he.mono fun _ h _ => h) hp hd]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hΛ) (hn p hp).le

lemma Mode.weaken (H : Mode K f L M) {L' : ℝ≥0} {M' : ℝ} (hL : L ≤ L') (hM : M ≤ M') :
    Mode K f L' M' := by
  obtain ⟨z,Λ,hz,hw,he,hΛ,hh⟩ := H.data
  exact ⟨H.lip.weaken hL,z,Λ,hz,hw,he,hΛ,hh.trans hM⟩

end Polygon.Strict.Helm
