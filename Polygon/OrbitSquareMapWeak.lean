import Polygon.OrbitSquareMap
import Polygon.OrbitSquareMapJacobian
import Polygon.TailFanGraph

/-! # Substitution and pullback of the Dirichlet graph for the marked square -/

noncomputable section
namespace Polygon
namespace OrbitFactor.Quad.Physical
open OrbitMark Filter Topology Set MeasureTheory
open scoped NNReal
variable {R : Body}

theorem substitution (hn : 3 ≤ 4) (hR : Regular 4 R) :
    ∀ᶠ x in 𝓝 (0:Slice), ∀ g : Plane → ℝ,
      ∫ p in (body hn hR x).pts, g p =
        ∫ p in R.pts, density x p * g (mapSquare x p) := by
  filter_upwards [map_images hn hR,density_positive] with x h hp g
  have he := integral_image_eq_integral_abs_det_fderiv_smul
    (volume : Measure Plane) R.compact.measurableSet
    (fun p _ => (mapSquare_deriv x p).hasFDerivWithinAt (s:=R.pts)) h.1.injOn g
  rw [← h.1.image_eq,he]
  refine setIntegral_congr_fun R.compact.measurableSet ?_
  intro p hpr
  simp only [jacobian,abs_of_pos (hp p (reference_subset hR hpr)),smul_eq_mul]

theorem ae_transfer (hn : 3 ≤ 4) (hR : Regular 4 R) :
    ∀ᶠ x in 𝓝 (0:Slice), ∀ (P : Plane → Prop), (∀ᵐ p ∂volume, P p) →
      ∀ᵐ p ∂volume.restrict R.pts, P (mapSquare x p) := by
  filter_upwards [map_images hn hR,density_positive] with x h hp P hP
  have hm : Measurable (fun p => ENNReal.ofReal |(diffSquare x p).det|) := by
    simp only [jacobian,density]
    have hu := axis₁.continuous_of_finiteDimensional
    have hv := axis₂.continuous_of_finiteDimensional
    apply Measurable.ennreal_ofReal
    exact Continuous.measurable (by fun_prop)
  have hc : Continuous (mapSquare x) := continuous_iff_continuousAt.mpr
    fun p => (mapSquare_deriv x p).continuousAt
  have he := map_withDensity_abs_det_fderiv_eq_addHaar volume
    R.compact.measurableSet.nullMeasurableSet
    (fun p _ => (mapSquare_deriv x p).hasFDerivWithinAt (s:=R.pts)) h.1.injOn
  have hk : ∀ᵐ p ∂volume.restrict (mapSquare x '' R.pts), P p := ae_restrict_of_ae hP
  rw [← he] at hk
  have hv := (ae_withDensity_iff hm).mp (ae_of_ae_map hc.measurable.aemeasurable hk)
  filter_upwards [ae_restrict_mem R.compact.measurableSet,hv] with p hpr h'
  apply h'
  rw [jacobian]
  exact ENNReal.ofReal_ne_zero_iff.mpr (abs_pos.mpr (hp p (reference_subset hR hpr)).ne')

open Tail.Physical
open scoped RealInnerProductSpace

def WeakChain (x : Slice) (K R : Body) (f : H K × H R) : Prop :=
  ∀ᵐ p ∂volume.restrict R.pts,
    embed R f.2 p = embed K f.1 (mapSquare x p) ∧
    ∀ z : Plane, ⟪f.2.val.val p,z⟫ = ⟪f.1.val.val (mapSquare x p),diffSquare x p z⟫

theorem graph_pullback (hn : 3 ≤ 4) (hR : Regular 4 R) :
    ∀ᶠ x in 𝓝 (0:Slice),
      ∃ S : Submodule ℝ (H (body hn hR x) × H R),
        Covers (K:=body hn hR x) (R:=R) {f | f ∈ S} ∧
          ∀ f ∈ S, WeakChain x (body hn hR x) R f := by
  filter_upwards [homeo hn hR,ae_transfer hn hR] with x hx hp
  obtain ⟨T,hT,hS,he,hi⟩ := hx
  obtain ⟨S,hc,hg⟩ := graph (body hn hR x) R T.toEquiv hT hS hi
  refine ⟨S,hc,?_⟩
  intro f hf
  obtain ⟨u,a,b,ha,hb,h₁,h₂⟩ := hg f hf
  have hG := Capacity.Dirichlet.lip_gradient (w:=f.1.val) ha h₁
  have hG' := Capacity.Dirichlet.lip_gradient (w:=f.2.val) hb h₂
  unfold WeakChain
  filter_upwards [ae_restrict_mem R.compact.measurableSet,ae_restrict_of_ae h₂,hp _ h₁,
    ae_restrict_of_ae hG',hp _ hG,hp _ (ha.ae_differentiableAt (μ:=volume))] with p hpr
    h₂p h₁p hg' hg hd
  have hw := reference_subset hR hpr
  constructor
  · exact h₂p.trans ((congrArg u (he hw)).trans h₁p.symm)
  intro z
  have het : u ∘ T.toEquiv =ᶠ[𝓝 p] u ∘ mapSquare x := by
    filter_upwards [wide_open.mem_nhds hw] with q hq
    exact congrArg u (he hq)
  rw [hg',hg,Strict.grad,Strict.grad,InnerProductSpace.toDual_symm_apply,
    InnerProductSpace.toDual_symm_apply,het.fderiv_eq,
    (hd.hasFDerivAt.comp p (mapSquare_deriv x p)).fderiv]
  rfl

end OrbitFactor.Quad.Physical
end Polygon
