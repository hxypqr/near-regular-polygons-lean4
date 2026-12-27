import Polygon.CapacityBesselChain
import Polygon.CapacityBesselPolarSector

/-! From a classical planar Dirichlet eigenfunction on a circular
sector to the normalized Bessel data. The sides may be treated using
any C² extension away from the vertex, for instance odd reflection. -/

noncomputable section
namespace Polygon.Capacity.Bessel.Chart
open Real Set Strict

variable (S : Chart)

def closedSector := (Function.uncurry S.point) '' (Icc 0 1 ×ˢ Icc 0 π)

structure Classical (f : Plane → ℝ) (Λ : ℝ) : Prop where
  continuous : ContinuousOn f S.closedSector
  regular : ∀ r ∈ Ioo (0:ℝ) 1, ∀ t ∈ Icc 0 π, ContDiffAt ℝ 2 f (S.point r t)
  left : ∀ r ∈ Icc (0:ℝ) 1, f (S.point r 0) = 0
  right : ∀ r ∈ Icc (0:ℝ) 1, f (S.point r π) = 0
  equation : ∀ r ∈ Ioo (0:ℝ) 1, ∀ t ∈ Ioo 0 π,
    lap f (S.point r t) = -Λ * f (S.point r t)

variable {S} {f : Plane → ℝ} {Λ : ℝ}

theorem Classical.polar (h : S.Classical f Λ) :
    Polar S.ν (Λ * S.ρ^2) (S.pull f) := by
  refine ⟨?_,fun r hr t ht => S.regular (h.regular r hr t ht),?_,?_,?_,?_⟩
  · have hs : Continuous (Function.uncurry S.point) :=
      continuous_iff_continuousAt.mpr fun p => (S.smooth p.1 p.2).continuousAt
    exact (h.continuous.comp hs.continuousOn (mapsTo_image _ _)).div_const _
  · intro t _
    have hv : f S.vertex = 0 := by
      simpa only [point,mul_zero,zero_smul,add_zero] using h.left 0 (left_mem_Icc.mpr zero_le_one)
    simp [pull,point,hv]
  · intro r hr
    rw [pull,h.left r (Ioo_subset_Icc_self hr),zero_div]
  · intro r hr
    rw [pull,h.right r (Ioo_subset_Icc_self hr),zero_div]
  · intro r hr t ht
    rw [S.lap_polar (h.regular r hr t (Ioo_subset_Icc_self ht)),h.equation r hr t ht,pull]
    ring

theorem Classical.radial (h : S.Classical f Λ) (n : ℕ) :
    Radial (((n:ℝ)+1)*S.ν) (Λ * S.ρ^2) (fun r => Arc.coeff (S.pull f r) n) :=
  h.polar.radial n

def Classical.sector (h : S.Classical f Λ) (h₀ : 0 ≤ Λ) (h₁ : Λ * S.ρ^2 ≤ 1) :
    BesselSector :=
  h.polar.sector S.low S.high (mul_nonneg h₀ (sq_nonneg _)) h₁

theorem Classical.solution (h : S.Classical f Λ) (h₀ : 0 ≤ Λ) (h₁ : Λ * S.ρ^2 ≤ 1)
    (r θ : ℝ) (ht : θ ∈ Icc 0 (π / S.ν)) :
    (h.sector h₀ h₁).solution S.ρ r θ =
      f (S.vertex + r • ray (S.β + θ)) := by
  have hν := zero_lt_one.trans_le S.low
  have ht' : S.ν * θ ∈ Icc 0 π :=
    ⟨mul_nonneg hν.le ht.1,by rw [mul_comm]; exact (le_div_iff₀ hν).mp ht.2⟩
  rw [sector,Polar.solution _ _ _ _ _ ht',pull,point,angle,
    mul_div_cancel₀ _ S.radius_pos.ne',mul_div_cancel_left₀ _ hν.ne',
    mul_div_cancel₀ _ (rpow_pos_of_pos S.radius_pos S.ν).ne']

theorem Classical.trace (h : S.Classical f Λ) (h₀ : 0 ≤ Λ) (h₁ : Λ * S.ρ^2 ≤ 1)
    (t : ℝ) (ht : t ∈ Icc 0 π) :
    (h.sector h₀ h₁).trace t = f (S.point 1 t) / S.ρ^S.ν :=
  congrArg (S.pull f 1) (Arc.clip_eq ht)

end Polygon.Capacity.Bessel.Chart
