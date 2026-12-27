import Polygon.OrbitHexWavePatchMode
import Polygon.OrbitHexWaveSeparation
import Polygon.OrbitHexWaveDensity

/-! Passage from the weak mode identity to the spectral coefficients
of the genuine complex wave. -/
noncomputable section
namespace Polygon.Hexagon.Packet.Energy.Patch
open Real Filter Topology MeasureTheory Capacity.Dirichlet Tail.Physical Spectral Set
open scoped InnerProductSpace

variable {K Q : Body} {χ φ : Plane → ℝ} {d T : ℝ}
    {B : Multiplier χ} {v : Mass K} {y : Mass Q}

def Within (χ : Plane → ℝ) (v : Mass K) :=
  ∀ᵐ x ∂volume, v.val x ≠ 0 → χ x = 1

lemma lift (S : Shared K Q χ) (hv : Within χ v) :
    ∃ y : Mass Q, y.val = v.val := by
  refine ⟨⟨v.val,mass_iff.mpr ?_⟩,rfl⟩
  filter_upwards [hv,mass_iff.mp v.property] with x hx hy hh
  by_contra hn
  have hk : x ∈ interior K.pts := by
    by_contra h
    exact hn (hy h)
  have hs : χ x ≠ 0 := (hx hn).trans_ne one_ne_zero
  exact hh ((S.ambient x (subset_tsupport χ hs)).mp hk)

lemma value_eq (B : Multiplier χ) (hv : Within χ v) (r : ℂ →L[ℝ] ℝ) :
    B.scalar (part K r v) = part K r v := by
  apply Lp.ext
  filter_upwards [hv,B.scalar_eq (part K r v),part_ae K r v] with x hx he hr
  rw [he,hr]
  by_cases ht : v.val x = 0
  · rw [ht,map_zero,mul_zero]
  rw [hx ht,one_mul]

lemma coefficient (B : Multiplier χ) (hv : Within χ v)
    (hy : y.val = v.val) (r : ℂ →L[ℝ] ℝ) (i : ℕ) :
    r ⟪basis Q i,y⟫_ℂ = speed Q i * form B (part K r v) i Q := by
  rw [form,scalar_comm,value_eq B hv,← real_inner_smul_right]
  change r ⟪(basis Q i).val,y.val⟫_ℂ = ⟪part K r v,Tail.Physical.e Q i⟫_ℝ
  rw [hy,L2.inner_def,L2.inner_def,← r.integral_comp_comm
    (L2.integrable_inner (𝕜:=ℂ) (basis Q i).val v.val)]
  apply integral_congr_ae
  filter_upwards [part_ae K r v,basis_mass Q i] with x hx hi
  change (basis Q i).val x = _ at hi
  rw [hi,hx,RCLike.inner_apply,Complex.conj_ofReal,mul_comm,← Complex.real_smul,
    map_smul,smul_eq_mul,Real.inner_apply,mul_comm]

end Polygon.Hexagon.Packet.Energy.Patch
