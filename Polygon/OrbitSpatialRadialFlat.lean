import Polygon.OrbitSpatialRadialAngular
import Polygon.OrbitSpatialRadialTune
import Polygon.OrbitWordParamConeRadialFlat

/-! # Uniform radial cancellation for one full physical cone kernel and one planar pulse -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Radial
open Real Set Filter Topology MeasureTheory Metric
open Cone Cone.Slab.Slice
open scoped ContDiff


open Shear.Billiard Angular CornerRate.Sector.Radial
variable {d : ℝ}



theorem flat_response {c y b : Plane} {s : ℝ} (hr : y ≠ c) (hs : 0 < s) (hb : y ≠ b)
    (hv : 0 < deriv (fun u : ℝ => broken c b (y + u • unitDir (y-c))) 0) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ d : ℝ, ∀ hd : 0 < d, d ≤ ε →
      ∀ W V : Slab, dist y c + s - ε < W.lo → W.hi < dist y c + s + ε →
      ∀ f : Plane → ℂ, ContDiff ℝ ∞ f → HasCompactSupport f →
      ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ h ∈ Ioc (0:ℝ) 1, ∀ c' ∈ closedBall c ε,
        ∀ y' ∈ closedBall y ε, ∀ b' ∈ closedBall b ε, ∀ s' ∈ closedBall s ε,
        ∀ p ∈ closedBall (1:ℝ) ε, ∀ q ∈ closedBall (1:ℝ) ε,
        ∀ δ ∈ Ioc (0:ℝ) (π/2), ∀ α ∈ Ioo (0:ℝ) (π-δ), ∀ β ∈ Ioo (0:ℝ) (π-δ),
        ∀ T T' : ℝ,
          ‖∫ t in (0:ℝ)..1, along hd f c' y' t *
            W.radialPair δ α β (radius d c' y' t) s' h p T *
            V.planar (dist (point c' y' (tick d t)) b') h q T'‖ ≤ C*h^k := by
  obtain ⟨ε,hε,he⟩ := flat_test hr hs hb hv
  obtain ⟨a,ha,hg⟩ := radial_flat (dist_pos.mpr hr) hs hε
  obtain ⟨e,he₀,he₁,he₂,he₃,hx⟩ := tune c y hε ha
  refine ⟨e,he₀,fun d hd hl W V hlo hhi f hf hk k => ?_⟩
  obtain ⟨C,hC,hc⟩ := he d hd (hl.trans he₁) W V f hf k
  obtain ⟨A,hA,hg'⟩ := hg W V (by linarith) (by linarith) (1/2) 2
    (by norm_num) (by norm_num) k
  obtain ⟨M,hM,hm⟩ := along_bound hd hf.continuous hk
  refine ⟨38*C + A*M,by positivity,fun h hh u hu v hv' w hw z hz p hp q hq δ hδ α hα β hβ T T' => ?_⟩
  have sub {E : Type} [PseudoMetricSpace E] {x : E} :
      closedBall x e ⊆ closedBall x ε := closedBall_subset_closedBall he₁
  have ht := hc h hh u (sub hu) v (sub hv') w (sub hw) z (sub hz)
    p (sub hp) q (sub hq) T T'
  have hh' := hh.1
  have h₀ := hg' δ hδ α hα β hβ (along hd f u v) (radius d u v)
    (fun t => dist (point u v (tick d t)) w) (along_continuous hd hf.continuous _ _).measurable
    (by unfold radius tick; fun_prop) (by unfold point tick; fun_prop)
    M hM (hm u v) (hx u hu v hv' d ⟨hd,hl⟩) z (closedBall_subset_closedBall he₂ hz)
    h hh p q (band_half he₃ hp) (band_half he₃ hq) T T' (C*h^k) (by positivity) ht
  exact h₀.trans_eq (by ring)

end Polygon.Transfer.NormalForm.Sectors.Radial

