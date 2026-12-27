import Polygon.OrbitSpatialRadialAngular
import Polygon.OrbitSpatialRadialTune
import Polygon.OrbitWordParamConeRadialPair

/-! # Uniform radial cancellation for two full physical cone kernels -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Radial
open Real Set Filter Topology MeasureTheory Metric
open Cone Cone.Slab.Slice
open scoped ContDiff


open Shear.Billiard Angular CornerRate.Sector.Radial
variable {d : ℝ}



theorem double_response {c y : Plane} {s b : ℝ} (hr : y ≠ c) (hs : 0 < s) (hb : 0 < b) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ d : ℝ, ∀ hd : 0 < d, d ≤ ε →
      ∀ W V : Slab, dist y c + s - ε < W.lo → W.hi < dist y c + s + ε →
      dist y c + b - ε < V.lo → V.hi < dist y c + b + ε →
      ∀ f : Plane → ℂ, ContDiff ℝ ∞ f → HasCompactSupport f →
      ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ h ∈ Ioc (0:ℝ) 1, ∀ c' ∈ closedBall c ε,
        ∀ y' ∈ closedBall y ε, ∀ b' ∈ closedBall b ε, ∀ s' ∈ closedBall s ε,
        ∀ p ∈ closedBall (1:ℝ) ε, ∀ q ∈ closedBall (1:ℝ) ε,
        ∀ δ ∈ Ioc (0:ℝ) (π/2), ∀ α ∈ Ioo (0:ℝ) (π-δ), ∀ β ∈ Ioo (0:ℝ) (π-δ),
        ∀ δ' ∈ Ioc (0:ℝ) (π/2), ∀ α' ∈ Ioo (0:ℝ) (π-δ'), ∀ β' ∈ Ioo (0:ℝ) (π-δ'),
        ∀ T T' : ℝ,
          ‖∫ t in (0:ℝ)..1, along hd f c' y' t *
            W.radialPair δ α β (radius d c' y' t) s' h p T *
            V.radialPair δ' α' β' (radius d c' y' t) b' h q T'‖ ≤ C*h^k := by
  obtain ⟨ε,hε,he⟩ := double_test hr hs hb
  obtain ⟨a,ha,hg⟩ := radial_double (dist_pos.mpr hr) hs hb hε
  obtain ⟨e,he₀,he₁,he₂,he₃,hx⟩ := tune c y hε ha
  refine ⟨e,he₀,fun d hd hl W V hlo hhi hlo' hhi' f hf hk k => ?_⟩
  obtain ⟨C,hC,hc⟩ := he d hd (hl.trans he₁) W V f hf k
  obtain ⟨A,hA,hg'⟩ := hg W V (by linarith) (by linarith) (by linarith) (by linarith) (1/2) 2
    (by norm_num) (by norm_num) k
  obtain ⟨M,hM,hm⟩ := along_bound hd hf.continuous hk
  refine ⟨38*(38*C) + A*M,by positivity,fun h hh u hu v hv' w hw z hz p hp q hq δ hδ α hα β hβ δ' hδ' α' hα' β' hβ' T T' => ?_⟩
  have sub {E : Type} [PseudoMetricSpace E] {x : E} :
      closedBall x e ⊆ closedBall x ε := closedBall_subset_closedBall he₁
  have ht := hc h hh u (sub hu) v (sub hv') w (sub hw) z (sub hz)
    p (sub hp) q (sub hq) T T'
  have hh' := hh.1
  have h₀ := hg' δ hδ α hα β hβ δ' hδ' α' hα' β' hβ' (along hd f u v) (radius d u v)
    (radius d u v) (along_continuous hd hf.continuous _ _).measurable
    (by unfold radius tick; fun_prop) (by unfold radius tick; fun_prop)
    M hM (hm u v) (hx u hu v hv' d ⟨hd,hl⟩) (hx u hu v hv' d ⟨hd,hl⟩)
    z (closedBall_subset_closedBall he₂ hz) w (closedBall_subset_closedBall he₂ hw)
    h hh p q (band_half he₃ hp) (band_half he₃ hq) T T' (C*h^k) (by positivity) (fun a ha b hb => ht a b ha hb)
  exact h₀.trans_eq (by ring)

end Polygon.Transfer.NormalForm.Sectors.Radial

