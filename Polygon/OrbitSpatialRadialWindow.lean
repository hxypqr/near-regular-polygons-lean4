import Polygon.OrbitSpatialRadialSpeed

/-! # Uniform control of the phase slope over all nearby radial data -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Radial
open Real Set Filter Topology MeasureTheory Metric
open Cone Cone.Slab.Slice
open scoped ContDiff


variable {z : Profile} {d : ℝ}

theorem Transverse.near (hz : Transverse z 0) :
    ∀ᶠ w : Profile × ℝ in 𝓝 (z,0), Transverse w.1 w.2 := by
  have h₁ : Continuous (fun w : Profile × ℝ => squareAt w.1.1 w.2) := by
    unfold squareAt; fun_prop
  have h₂ : Continuous (fun w : Profile × ℝ => squareAt w.1.2.1 w.2) := by
    unfold squareAt; fun_prop
  have h₃ : Continuous (fun w : Profile × ℝ => p w.1) := by unfold p; fun_prop
  have h₄ : Continuous (fun w : Profile × ℝ => q w.1) := by unfold q; fun_prop
  have h₅ : ContinuousAt (fun w : Profile × ℝ => speed w.1.1 w.2) (z,0) :=
    (speed_cont hz.1).comp (f:=fun w : Profile × ℝ => (w.1.1,w.2)) (x:=(z,0)) (by fun_prop)
  have h₆ : ContinuousAt (fun w : Profile × ℝ => speed w.1.2.1 w.2) (z,0) :=
    (speed_cont hz.2.1).comp (f:=fun w : Profile × ℝ => (w.1.2.1,w.2)) (x:=(z,0)) (by fun_prop)
  have h₇ := (h₃.continuousAt.mul h₅).add (h₄.continuousAt.mul h₆)
  exact ((h₁.tendsto (z,0)).eventually (lt_mem_nhds hz.1)).and
    (((h₂.tendsto (z,0)).eventually (lt_mem_nhds hz.2.1)).and
      (((h₃.tendsto (z,0)).eventually (eventually_ne_nhds hz.2.2.1)).and
        (((h₄.tendsto (z,0)).eventually (eventually_ne_nhds hz.2.2.2.1)).and
          (h₇.eventually (eventually_ne_nhds hz.2.2.2.2)))))

def tick (d t : ℝ) := 2*d*t-d

lemma tick_mem (hd : 0 ≤ d) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    tick d t ∈ Icc (-d) d := by
  unfold tick
  constructor <;> nlinarith [ht.1,ht.2]

theorem Transverse.window (hz : Transverse z 0) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ d ∈ Ioc (0:ℝ) ε, ∀ w ∈ closedBall z ε,
      ∀ t ∈ Icc (0:ℝ) 1, Transverse w (tick d t) := by
  obtain ⟨ε,hε,he⟩ := nhds_basis_closedBall.mem_iff.mp hz.near
  refine ⟨ε,hε,fun d hd w hw t ht => he (a:=(w,tick d t)) ?_⟩
  rw [mem_closedBall,Prod.dist_eq,max_le_iff]
  exact ⟨hw,by rw [Real.dist_eq,sub_zero];exact (abs_le.mpr (tick_mem hd.1.le ht)).trans hd.2⟩

end Polygon.Transfer.NormalForm.Sectors.Radial

