import Polygon.OrbitSpatialRadialTests

/-! # Simultaneous control of the actual radii and the frequency band -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Radial
open Real Set Filter Topology MeasureTheory Metric
open Cone Cone.Slab.Slice
open scoped ContDiff


open Shear.Billiard Angular CornerRate.Sector.Radial
variable {d : ℝ}



lemma tune (c y : Plane) {ε a : ℝ} (hε : 0 < ε) (ha : 0 < a) :
    ∃ b : ℝ, 0 < b ∧ b ≤ ε ∧ b ≤ a ∧ b ≤ 1/2 ∧
      ∀ u ∈ closedBall c b, ∀ v ∈ closedBall y b, ∀ d ∈ Ioc (0:ℝ) b,
        ∀ t ∈ Ioc (0:ℝ) 1, radius d u v t ∈ closedBall (dist y c) a := by
  let F := fun w : Plane × Plane × ℝ => exp w.2.2 * dist w.2.1 w.1
  have hf : Continuous F := by unfold F; fun_prop
  have ht : Tendsto F (𝓝 (c,y,0)) (𝓝 (dist y c)) := by
    simpa only [F,exp_zero,one_mul] using hf.tendsto (c,y,0)
  obtain ⟨R,hR,hs⟩ := nhds_basis_closedBall.mem_iff.mp (ht (closedBall_mem_nhds _ ha))
  let b := min (min ε a) (min R (1/2))
  have hb : 0 < b := by unfold b; positivity
  have h₁ : b ≤ ε ∧ b ≤ a := le_min_iff.mp (min_le_left _ _)
  have h₂ : b ≤ R ∧ b ≤ 1/2 := le_min_iff.mp (min_le_right _ _)
  refine ⟨b,hb,h₁.1,h₁.2,h₂.2,fun u hu v hv d hd t hh => ?_⟩
  apply hs (a:=(u,v,tick d t))
  rw [mem_closedBall,Prod.dist_eq,Prod.dist_eq,max_le_iff,max_le_iff]
  refine ⟨(mem_closedBall.mp hu).trans h₂.1,(mem_closedBall.mp hv).trans h₂.1,?_⟩
  rw [Real.dist_eq,sub_zero]
  exact (abs_le.mpr (tick_mem hd.1.le ⟨hh.1.le,hh.2⟩)).trans (hd.2.trans h₂.1)

lemma band_half {p a : ℝ} (h : a ≤ 1/2) (hp : p ∈ closedBall (1:ℝ) a) :
    |p| ∈ Icc (1/2:ℝ) 2 := by
  rw [mem_closedBall,Real.dist_eq,abs_le] at hp
  rw [abs_of_pos (by linarith : 0 < p)]
  exact ⟨by linarith,by linarith⟩

end Polygon.Transfer.NormalForm.Sectors.Radial

