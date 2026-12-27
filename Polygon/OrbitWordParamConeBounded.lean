import Polygon.OrbitWordParamConePairGate

/-! # Localized physical angle windows with uniform two-sheet bounds -/

noncomputable section
namespace Polygon.Transfer.NormalForm.Cone
open Real Filter Topology MeasureTheory Set CornerRate Hexagon.Packet
open scoped ContDiff

variable {r s h p T w ψ a b : ℝ}


namespace Slab

variable {W : Slab} {g : Gate} {U : Set Rays}

lemma Fits.mono (H : W.Fits g U) {V : Set Rays} (hv : V ⊆ U) : W.Fits g V where
  compare j := by
    obtain ⟨C,hC,h⟩ := H.compare j
    exact ⟨C,hC,fun z hz => h z (hv hz)⟩
  leading_order ε he := by
    obtain ⟨C,hC,h⟩ := H.leading_order ε he
    exact ⟨C,hC,fun z hz => h z (hv hz)⟩

structure Bounded (W : Slab) (g : Gate) (U : Set Rays) : Prop extends W.Fits g U where
  small : ∀ ε : ℝ, 0 < ε → ∃ M : ℝ, 0 ≤ M ∧ ∀ z ∈ U, ∀ h p T : ℝ,
    0 < h → h ≤ 1 → ε ≤ p → ‖profile g z h p T‖ ≤ M

lemma Fits.shrink {u : Angle} (hu : Legal u) (hr : 0 < r) (hs : 0 < s)
    (hU : U ∈ 𝓝 ((u,(r,s)) : Rays)) (H : W.Fits g U) :
    ∃ V ∈ 𝓝 ((u,(r,s)) : Rays), W.Bounded g V := by
  let x : Rays := (u,(r,s))
  let A := fun z : Rays => (√(z.2.1*z.2.2))⁻¹
  let B := fun z : Rays => ‖leading z.1‖
  have hA : ContinuousAt A x := by
    unfold A
    exact ContinuousAt.inv₀ (by fun_prop) (by dsimp [x];positivity)
  have hB : ContinuousAt B x := (hu.smooth.continuousAt.comp (f:=Prod.fst)
    (x:=x) continuousAt_fst).norm
  let V := {z : Rays | z ∈ U ∧ A z < A x+1 ∧ B z < B x+1}
  have hV : V ∈ 𝓝 x := by
    change ∀ᶠ z in 𝓝 x, z ∈ V
    filter_upwards [hU,hA.eventually (eventually_lt_nhds (lt_add_one (A x))),
      hB.eventually (eventually_lt_nhds (lt_add_one (B x)))] with z hz h₁ h₂
    exact ⟨hz,h₁,h₂⟩
  refine ⟨V,hV,H.mono (fun _ hz => hz.1),fun ε he => ?_⟩
  obtain ⟨C,hC,h⟩ := H.leading_order ε he
  have h₁ : 0 ≤ A x := by unfold A;positivity
  have h₂ : 0 ≤ B x := norm_nonneg _
  refine ⟨(A x+1)*(C+(B x+1)),by positivity,fun z hz u p T hu hu' hp => ?_⟩
  have hg : ‖g.moving z.1 z.2.1 z.2.2 u p‖ ≤ C+(B x+1) := by
    refine (norm_le_norm_sub_add _ (↑(leading z.1) : ℂ)).trans (add_le_add ?_ ?_)
    · exact (h z hz.1 _ _ hu hp).trans (mul_le_of_le_one_right hC hu')
    rw [Complex.norm_real]
    exact hz.2.2.le
  rw [profile,norm_mul,norm_phase,one_mul,norm_smul,
    Real.norm_of_nonneg (by positivity : 0 ≤ (√(z.2.1*z.2.2))⁻¹)]
  exact mul_le_mul hz.2.1.le hg (norm_nonneg _) (by positivity)

structure Local where
  W : Slab
  g : Bool → Gate
  U : Bool → Set Rays
  supported : W.Supported
  bounded : ∀ e, W.Bounded (g e) (U e)

def Land (D : Local) (δ : ℝ) (x y : Plane) :=
  δ ∈ Ioo (0:ℝ) π ∧ x ∈ Sector.cone δ ∧ y ∈ Sector.cone δ ∧
  ∀ e, physicalRays δ x y e ∈ D.U e

lemma localized {u : Bool → Angle} (hu : ∀ e, Legal (u e)) (hr : 0 < r) (hs : 0 < s)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ D : Local, r+s-ε < D.W.lo ∧ D.W.hi < r+s+ε ∧
      ∀ e, D.U e ∈ 𝓝 ((u e,(r,s)) : Rays) := by
  obtain ⟨W,g,U,hw,hl,hh,hf⟩ := fixed_pair hu hr hs hε
  choose V hv hb using fun e => (hf e).2.shrink (hu e) hr hs (hf e).1
  exact ⟨⟨W,g,V,hw,hb⟩,hl,hh,hv⟩

end Slab


end Polygon.Transfer.NormalForm.Cone
