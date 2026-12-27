import Polygon.BridgeGroundLead
import Polygon.CapacityQuotient

/-! # A common quotient limit along all interior rays -/

noncomputable section
namespace Polygon
namespace SideKernel
open Capacity Set Real Filter Topology CornerRate.Kernel

variable {K : Body} {S : Bessel.Chart} {f w : Plane → ℝ} {j : ℕ}

def Rays (K : Body) (S : Bessel.Chart) : Prop :=
  ∀ x ∈ interior K.pts, 0 < dist x S.vertex ∧ ∃ θ ∈ Ioo 0 (π/S.ν),
    x = S.vertex + dist x S.vertex • Bessel.ray (S.β + θ)

lemma Extension.wave (h : Extension K j f) (hs : Corner.Fits K S)
    (h₁ : eigen K j * S.ρ^2 ≤ 1) {r θ : ℝ} (hr : r ∈ Ioo 0 (S.ρ/2))
    (ht : θ ∈ Ioo 0 (π/S.ν)) :
    f (S.vertex + r • Bessel.ray (S.β + θ)) =
      ((h.classical hs).sector (eigen_pos K j).le h₁).expansion.wave S.ρ r θ := by
  rw [← (h.classical hs).solution (eigen_pos K j).le h₁ _ _ (Ioo_subset_Icc_self ht)]
  exact BesselSector.solution_eq _ S.radius_pos hr ht

theorem Extension.ratio (h : Extension K j f) (h₀ : Extension K 0 w)
    (hs : Corner.Fits K S) (hr : Rays K S)
    (h₁ : eigen K j * S.ρ^2 ≤ 1) (h₂ : eigen K 0 * S.ρ^2 ≤ 1) :
    Tendsto (fun x => pointMode K j x / pointMode K 0 x)
      (𝓝[interior K.pts] S.vertex) (𝓝 (S.amplitude f (eigen K j) / S.amplitude w (eigen K 0))) := by
  let A := (h.classical hs).sector (eigen_pos K j).le h₁
  let B := (h₀.classical hs).sector (eigen_pos K 0).le h₂
  obtain ⟨M,hM⟩ := A.uniform_bound
  obtain ⟨N,hN⟩ := B.uniform_bound
  have ha : A.expansion.coeff 1 = S.amplitude f (eigen K j) :=
    (Dirichlet.leading_eq A).symm.trans ((h.classical hs).leading_eq _ _)
  have hb : B.expansion.coeff 1 = S.amplitude w (eigen K 0) :=
    (Dirichlet.leading_eq B).symm.trans ((h₀.classical hs).leading_eq _ _)
  have hd : B.expansion.coeff 1 ≠ 0 := hb.symm ▸ h₀.amplitude_ne hs h₂
  have ht : Tendsto (fun x => dist x S.vertex) (𝓝[interior K.pts] S.vertex) (𝓝 0) := by
    simpa using (continuous_id.dist (continuous_const (y:=S.vertex))).continuousWithinAt
      (x:=S.vertex) (s:=interior K.pts) |>.tendsto
  have hp : ∀ᶠ x in 𝓝[interior K.pts] S.vertex, 0 < dist x S.vertex :=
    eventually_mem_nhdsWithin.mono fun x hx => (hr x hx).1
  choose! θ hθ he using fun x hx => (hr x hx).2
  rw [← ha,← hb]
  refine ((A.expansion.value_limit hM S.radius_pos ht hp θ).div
    (B.expansion.value_limit hN S.radius_pos ht hp θ) hd).congr' ?_
  filter_upwards [eventually_mem_nhdsWithin,hp,ht.eventually (gt_mem_nhds (half_pos S.radius_pos))]
    with x hx hx' hs'
  have hR : dist x S.vertex ∈ Ioo 0 (S.ρ/2) := ⟨hx',hs'⟩
  rw [Pi.div_apply,← h.equal hx,← h₀.equal hx,← A.expansion.wave_quotient B.expansion rfl hx'
    (hθ x hx).1 (hθ x hx).2]
  conv_rhs => rw [he x hx,h.wave hs h₁ hR (hθ x hx),h₀.wave hs h₂ hR (hθ x hx)]

end SideKernel
end Polygon
