import Polygon.OrbitHexWaveSommerfeldSpatialTrace
import Polygon.OrbitHexWaveSommerfeldModes

/-! # Time reversal for the physical wave windows on the full plane

The zero extension and the projection onto the moving mass subspace are
both included. The mode vectors are real, but the multipliers need not be. -/
noncomputable section
namespace Polygon.Hexagon.Packet.Spectral.Evolution
open MeasureTheory Tail ContinuousLinearMap
open scoped InnerProductSpace ComplexConjugate

def mirrorWave (v : Ambient) : Ambient := Complex.conjCLE.toContinuousLinearMap.compLp v

lemma mirror_ae (v : Ambient) :
    ∀ᵐ x ∂(volume : Measure Plane), mirrorWave v x = conj (v x) :=
  Complex.conjCLE.toContinuousLinearMap.coeFn_compLp v

lemma mirror_twice (v : Ambient) : mirrorWave (mirrorWave v) = v := by
  apply Lp.ext
  filter_upwards [mirror_ae (mirrorWave v), mirror_ae v] with x hx hy
  rw [hx,hy,starRingEnd_self_apply]

lemma mirror_sub (v w : Ambient) :
    mirrorWave (v - w) = mirrorWave v - mirrorWave w := by
  apply Lp.ext
  filter_upwards [mirror_ae (v - w),mirror_ae v,mirror_ae w,
    Lp.coeFn_sub v w,Lp.coeFn_sub (mirrorWave v) (mirrorWave w)] with x h h₁ h₂ h₃ h₄
  rw [h,h₃,h₄,Pi.sub_apply,Pi.sub_apply,h₁,h₂,map_sub]

lemma mirror_inner (v w : Ambient) : ⟪mirrorWave v,w⟫_ℂ = ⟪mirrorWave w,v⟫_ℂ := by
  rw [L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [mirror_ae v,mirror_ae w] with x h₁ h₂
  rw [h₁,h₂]
  simp [RCLike.inner_apply,mul_comm]

lemma mirror_norm (v : Ambient) : ‖mirrorWave v‖ = ‖v‖ := by
  have h := mirror_inner v (mirrorWave v)
  rw [mirror_twice, inner_self_eq_norm_sq_to_K,inner_self_eq_norm_sq_to_K] at h
  have e : ‖mirrorWave v‖ ^ 2 = ‖v‖ ^ 2 := by exact_mod_cast h
  nlinarith [norm_nonneg v,norm_nonneg (mirrorWave v)]

lemma mirror_mode (K : Body) (i : ℕ) : mirrorWave (mode K i) = mode K i := by
  apply Lp.ext
  filter_upwards [mirror_ae (mode K i),mode_ae K i] with x hx hy
  rw [hx,hy,Complex.conj_ofReal]

end Polygon.Hexagon.Packet.Spectral.Evolution
