import Polygon.TailFanDerivative
import Polygon.TailFanGraph

/-! # The graph of the piecewise linear homeomorphism obeys the weak chain rule -/
noncomputable section
namespace Polygon.Tail.Physical
open MeasureTheory OrbitMark Filter Topology
open scoped NNReal

variable {n : ℕ} [NeZero n] {p : space n} {i : Fin n} {K R : Body} {T : Plane ≃ Plane}

lemma restrict_ae (i : Fin n) (w : M) :
    ∀ᵐ t ∂volume.restrict (cell i), restrict i w t = w t :=
  LpToLpRestrictCLM_coeFn ℝ (cell i) w

lemma sum_ae (x y : OnCell i) (a b : ℝ) :
    ∀ᵐ t ∂volume.restrict (cell i), (a • x + b • y : OnCell i) t = a*x t + b*y t := by
  filter_upwards [Lp.coeFn_add (a • x) (b • y),Lp.coeFn_smul a x,Lp.coeFn_smul b y]
    with t ht hx hy
  rw [ht,Pi.add_apply,hx,hy]
  rfl

lemma LipGraph.chain {f : H K × H R} (hg : LipGraph K R T f)
    (ht : ∀ x ∈ cell i, T x = Fan.forward p i x) (hj : 0 < jac p i) :
    Physical.chain p i f := by
  obtain ⟨u,a,b,ha,hb,h₁,h₂⟩ := hg
  obtain ⟨x,hx⟩ := pulled_scalar hj (diff f.1 0)
  obtain ⟨y,hy⟩ := pulled_scalar hj (diff f.1 1)
  refine ⟨?_,x,y,hx,hy,?_⟩
  · filter_upwards [cell_interior i,restrict_ae i (embed R f.2),ae_restrict_of_ae h₂,
      ae_restrict_of_ae ((valid hj).ae h₁)] with t hti hr ht₂ ht₁
    rw [hr,ht₂,ht _ (interior_subset hti),ht₁]
  have hh (r : Fin 2) :
      derivative R i r f.2 =
        ((if r = 0 then (1:ℝ) else 0) + Fan.component i 0 r p) • x +
        ((if r = 1 then (1:ℝ) else 0) + Fan.component i 1 r p) • y := by
    apply Lp.ext
    change (⇑(restrict i (diff f.2 r))) =ᵐ[volume.restrict (cell i)] _
    filter_upwards [cell_interior i,restrict_ae i (diff f.2 r),ae_restrict_of_ae (d_ae f.2 hb h₂ r),
      ae_restrict_of_ae ((valid hj).ae (ha.ae_differentiableAt (μ:=volume))),
      ae_restrict_of_ae ((valid hj).ae (d_ae f.1 ha h₁ 0)),
      ae_restrict_of_ae ((valid hj).ae (d_ae f.1 ha h₁ 1)),hx,hy,
      sum_ae x y ((if r = 0 then (1:ℝ) else 0) + Fan.component i 0 r p)
        ((if r = 1 then (1:ℝ) else 0) + Fan.component i 1 r p)]
      with t hti hr hD hd h₀ h₁' ht₁ ht₂ hs
    rw [hr,hD,D_comp (T:=T) ht hti hd,hs,ht₁,ht₂,h₀,h₁']
  exact ⟨by simpa using hh 0,by simpa using hh 1⟩

end Polygon.Tail.Physical
