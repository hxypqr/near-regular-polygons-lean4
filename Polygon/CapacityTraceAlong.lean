import Polygon.CapacityQuotient

/-! A single approach through the interior identifies the boundary
value of a continuous quotient. Open sides use normal derivatives.
At a vertex one interior ray of the two Fourier series suffices. -/
noncomputable section
namespace Polygon.Capacity.Dirichlet
open Filter Set Real
open scoped Topology

variable {R : Body} {p : Plane} {u v : Plane → ℝ} {b : ℝ}

def Along (R : Body) (p : Plane) (u v : Plane → ℝ) (b : ℝ) : Prop :=
  ∃ z : ℝ → Plane, Tendsto z (𝓝[>] 0) (𝓝 p) ∧
    (∀ᶠ t in 𝓝[>] (0:ℝ), z t ∈ interior R.pts) ∧
    Tendsto (fun t => u (z t) / v (z t)) (𝓝[>] 0) (𝓝 b)

lemma one_sided_ratio {f g : ℝ → ℝ} {a b : ℝ}
    (hf : HasDerivWithinAt f a (Ioi 0) 0) (hg : HasDerivWithinAt g b (Ioi 0) 0)
    (h₁ : f 0 = 0) (h₂ : g 0 = 0) (hb : b ≠ 0) :
    Tendsto (fun t => f t / g t) (𝓝[>] 0) (𝓝 (a/b)) := by
  have he : Ioi (0:ℝ) \ {0} = Ioi 0 := by ext x; simp
  rw [hasDerivWithinAt_iff_tendsto_slope,he] at hf hg
  apply (hf.div hg hb).congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : 0 < t := ht
  simp only [Pi.div_apply,slope_def_field,h₁,h₂,sub_zero]
  field_simp

theorem Along.side {z : ℝ → Plane} {a c : ℝ}
    (hz : Tendsto z (𝓝[>] 0) (𝓝 p)) (hi : ∀ᶠ t in 𝓝[>] (0:ℝ), z t ∈ interior R.pts)
    (hu : HasDerivWithinAt (u ∘ z) a (Ioi 0) 0)
    (hv : HasDerivWithinAt (v ∘ z) c (Ioi 0) 0)
    (h₁ : u (z 0) = 0) (h₂ : v (z 0) = 0) (hc : c ≠ 0) :
    Along R p u v (a/c) :=
  ⟨z,hz,hi,one_sided_ratio hu hv h₁ h₂ hc⟩

theorem Along.corner {z : ℝ → Plane} {S T : Expansion} {ρ C θ : ℝ}
    (hz : Tendsto z (𝓝[>] 0) (𝓝 p)) (hi : ∀ᶠ t in 𝓝[>] (0:ℝ), z t ∈ interior R.pts)
    (hu : ∀ᶠ t in 𝓝[>] (0:ℝ), u (z t) = S.wave ρ t θ)
    (hv : ∀ᶠ t in 𝓝[>] (0:ℝ), v (z t) = T.wave ρ t θ)
    (hν : S.ν = T.ν) (hθ : 0 < θ) (hθ' : θ < π/T.ν)
    (hS : ∀ j, |S.coeff j| ≤ C) (hT : ∀ j, |T.coeff j| ≤ C)
    (hρ : 0 < ρ) (ht : 0 < T.coeff 1) :
    Along R p u v (S.coeff 1 / T.coeff 1) := by
  have hp : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t := self_mem_nhdsWithin
  have hx : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  refine ⟨z,hz,hi,(S.quotient_limit T hS hT hρ ht hx hp (fun _ => θ)).congr' ?_⟩
  filter_upwards [hu,hv,hp] with t h₁ h₂ h₃
  rw [h₁,h₂,S.wave_quotient T hν h₃ hθ hθ']

end Polygon.Capacity.Dirichlet
