import Polygon.OrbitHexWaveSommerfeldMovingWeight

/-! At physical scale h, differentiating the carrier costs only its physical momentum. -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Coherent.Moving
open Real Filter Topology Set Metric MeasureTheory FourierTransform
open Transfer.Ray Hexagon.Packet Hexagon.Packet.Spectral
open scoped ContDiff InnerProductSpace ComplexConjugate SchwartzMap
variable {v u ξ η : Plane} {r R s t h : ℝ}


def fixedPhase (ξ : Plane) (u : Plane) := phase ⟪ξ,u⟫_ℝ

lemma fixedPhase_smooth (ξ : Plane) : ContDiff ℝ ∞ (fixedPhase ξ) :=
  phase_smooth.comp (innerSL ℝ ξ).contDiff

lemma fixedPhase_jets (ξ : Plane) (k : ℕ) :
    ‖iteratedFDeriv ℝ k (fixedPhase ξ) 0‖ ≤ ‖ξ‖^k := by
  let L := innerSL ℝ ξ
  change ‖iteratedFDeriv ℝ k (phase ∘ L) 0‖ ≤ _
  rw [L.iteratedFDeriv_comp_right phase_smooth _ (WithTop.coe_le_coe.mpr le_top)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [phase_norm,one_mul,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  exact pow_le_pow_left₀ (norm_nonneg _) (le_of_eq (by simp [L])) _

def blown (g : 𝓢(Plane, ℂ)) (h : ℝ) (ξ η u : Plane) :=
  fixedPhase ξ u * g (η + √h • u)

lemma blown_smooth (g : 𝓢(Plane, ℂ)) (h : ℝ) (ξ η : Plane) :
    ContDiff ℝ ∞ (blown g h ξ η) :=
  (fixedPhase_smooth ξ).mul ((g.smooth ⊤).comp (by fun_prop :
    ContDiff ℝ ∞ (fun u : Plane => η + √h • u)))

lemma state_zoom (g : 𝓢(Plane, ℂ)) (hh : 0 < h) (x ξ z : Plane) :
    (fun u : Plane => state g h x ξ (z+h • u)) =
    (phase (2*π*⟪z,carrier h ξ⟫_ℝ) * ↑((√h)⁻¹)) •
      blown g h ξ ((√h)⁻¹ • (z-x)) := by
  have hs := Real.sqrt_pos.mpr hh
  ext1 u
  have he : 2*π*⟪z+h • u,carrier h ξ⟫_ℝ =
      2*π*⟪z,carrier h ξ⟫_ℝ + ⟪ξ,u⟫_ℝ := by
    rw [carrier,inner_add_left,real_inner_smul_left,
      real_inner_smul_right u,real_inner_comm u ξ]
    field_simp
  have hz : (√h)⁻¹ • (z+h • u-x) = (√h)⁻¹ • (z-x) + √h • u := by
    rw [add_sub_right_comm,smul_add,smul_smul,
      show (√h)⁻¹ * h = √h by
        exact (congrArg ((√h)⁻¹ * ·) (Real.mul_self_sqrt hh.le).symm).trans
          (inv_mul_cancel_left₀ hs.ne' _)]
  rw [state,he,hz,phase_add,Pi.smul_apply,smul_eq_mul,blown,fixedPhase]
  ring

end Polygon.Transfer.NormalForm.Sectors.Coherent.Moving

