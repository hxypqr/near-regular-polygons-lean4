import Polygon.OrbitWordParamDuhamel

/-! # Factorization of the second-order residual at a positive input frequency -/

noncomputable section
namespace Polygon.Transfer.NormalForm
open Real Filter Topology MeasureTheory Finset Hexagon.Packet OrbitMark

variable {m : ℕ}


open Hexagon.Packet.Spectral

section Wave
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Factor the scalar wave operator on the incident eigenmode. The derivative
at time zero may already have a small mismatch with the forward branch. -/
theorem wave_factor {u v b : ℝ → E} {T w δ η : ℝ}
    (h0 : ‖v 0 + ((w:ℂ)*Complex.I) • u 0‖ ≤ δ)
    (hu : ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt u (v t) (Set.Icc 0 T) t)
    (hv : ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt v (b t) (Set.Icc 0 T) t)
    (hb : ∀ t ∈ Set.Icc 0 T, ‖b t + ((w:ℂ)^2) • u t‖ ≤ η) :
    ∀ t ∈ Set.Icc 0 T, ‖v t + ((w:ℂ)*Complex.I) • u t‖ ≤ δ + t*η := by
  let z := (w:ℂ)*Complex.I
  let f := v + z • u
  let g := b + z • v
  have he (s : ℝ) : g s + (↑(-w)*Complex.I) • f s = b s + ((w:ℂ)^2) • u s := by
    simp only [g,f,Pi.add_apply,Pi.smul_apply,Complex.ofReal_neg,neg_mul,neg_smul,
      smul_add,smul_smul,z,show (w:ℂ) * Complex.I * ((w:ℂ) * Complex.I) = -(w:ℂ)^2 by
        rw [mul_mul_mul_comm,Complex.I_mul_I]
        ring]
    abel
  intro t ht
  have hs : Set.Icc 0 t ⊆ Set.Icc 0 T := Set.Icc_subset_Icc le_rfl ht.2
  have hd (s) (h : s ∈ Set.Icc 0 t) : HasDerivWithinAt f (g s) (Set.Icc 0 t) s :=
    ((hv s (hs h)).add ((hu s (hs h)).const_smul z)).mono hs
  have hh := mode_duhamel (w := -w) (ε:=η) ht.1 hd (fun s h => (he s) ▸ hb s (hs h))
  have hl := norm_le_norm_sub_add (f t) (phase (-t * -w) • f 0)
  rw [norm_sub_rev,norm_smul,norm_phase,one_mul,add_comm] at hl
  exact hl.trans (add_le_add h0 hh)

end Wave

namespace LocalStep
variable {K : Body} {A : LocalStep K} {a : Step} {j : ℕ} {ε : ℝ}

/-- A test of the two time derivatives and the initial velocity.
All estimates are in the physical Dirichlet mass space. -/
def Wave (A : LocalStep K) (j : ℕ) (a : Step) (ε : ℝ) : Prop :=
  ∃ (u v b : ℝ → Mass K) (δ η : ℝ), 0 ≤ η ∧ δ + a.dt * η ≤ ε ∧
    u 0 = basis K j ∧ u a.dt = recombine A a (basis K j) ∧
    ‖v 0 + ((speed K j:ℂ)*Complex.I) • u 0‖ ≤ δ ∧
    (∀ t ∈ Set.Icc 0 a.dt, HasDerivWithinAt u (v t) (Set.Icc 0 a.dt) t) ∧
    (∀ t ∈ Set.Icc 0 a.dt, HasDerivWithinAt v (b t) (Set.Icc 0 a.dt) t) ∧
    ∀ t ∈ Set.Icc 0 a.dt, ‖b t + (eigen K j:ℂ) • u t‖ ≤ η

theorem Wave.equation (H : Wave A j a ε) : Equation A j a ε := by
  obtain ⟨u,v,b,δ,η,hη,hε,h0,h1,hv,hd,hd',hb⟩ := H
  refine ⟨u,v,h0,h1,hd,?_⟩
  have he (t) (ht : t ∈ Set.Icc 0 a.dt) : ‖b t + ((speed K j:ℂ)^2) • u t‖ ≤ η := by
    rw [← Complex.ofReal_pow,speed,sq_sqrt (eigen_nonneg K j)]
    exact hb t ht
  intro t ht
  exact (wave_factor hv hd hd' he t ht).trans
    ((add_le_add_right (mul_le_mul_of_nonneg_right ht.2 hη) δ).trans hε)

end LocalStep


end Polygon.Transfer.NormalForm
