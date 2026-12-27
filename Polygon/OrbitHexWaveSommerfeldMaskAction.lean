import Polygon.OrbitHexWaveSommerfeldMaskPairs
import Polygon.OrbitHexWaveSommerfeldDirectionsScale

/-! The actual compact multipliers acting on packets, including the adjoint action. -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Real Filter Topology Set MeasureTheory Tail Tail.Fan OrbitMark OrbitFactor CornerRate
open Cone Hexagon.Packet Hexagon.Packet.Spectral
open Annulus Shear.Billiard.Angular CutOrder
open scoped ContDiff InnerProductSpace ComplexConjugate
variable {N : ℕ} [NeZero N] {A : Layout N} {z : space N} {e : Fin N}
    {B a : ℝ} {D : ℕ → ℝ} {u : FilterMask} {K : Body}

open ContinuousLinearMap

def outsideWeight (f u : FilterMask) (x : Plane) : ℂ := f.f x * (1-u.f x)

theorem reject_ae (f u : FilterMask) (v : Ambient) :
    ∀ᵐ x ∂volume, reject f u v x = outsideWeight f u x * v x := by
  change ∀ᵐ x ∂volume, f.clip (v-u.clip v) x = _
  filter_upwards [f.clip_ae (v-u.clip v),Lp.coeFn_sub v (u.clip v),u.clip_ae v] with x hf hx hu
  rw [hf,hx,Pi.sub_apply,hu,outsideWeight,mul_assoc,sub_mul,one_mul]

lemma outsideWeight_away (H : Shear.Billiard.Angular.Screen z e B a D u) (j : Fin A.count)
    {x : Plane} (hx : outsideWeight (A.m j) u x ≠ 0) :
    x ∈ A.supports j ∧ Outside z e B a x := by
  refine ⟨subset_closure (show (A.m j).f x ≠ 0 from ?_),H.away x ?_⟩
  · intro hh
    exact hx (by rw [outsideWeight,hh,zero_mul])
  intro hh
  exact hx (by rw [outsideWeight,hh,sub_self,mul_zero])

lemma Layout.Smooth.outsideWeight_real (hs : A.Smooth) (H : Shear.Billiard.Angular.Screen z e B a D u)
    (j : Fin A.count) (x : Plane) :
    ∃ y ∈ Icc (0:ℝ) 1, outsideWeight (A.m j) u x = ↑y := by
  obtain ⟨w,hw,he⟩ := H.profile
  obtain ⟨y,hy,hf⟩ := hs.values j x
  have hw' := hw.small (bearing z e x)
  refine ⟨y*(1-w.f (bearing z e x)),⟨mul_nonneg hy.1 (sub_nonneg.mpr hw'.2),
    (mul_le_of_le_one_right hy.1 (sub_le_self _ hw'.1)).trans hy.2⟩,?_⟩
  simp only [outsideWeight,hf,he,Complex.ofReal_mul,Complex.ofReal_sub,Complex.ofReal_one]

theorem Layout.Smooth.reject_adjoint (hs : A.Smooth) (H : Shear.Billiard.Angular.Screen z e B a D u)
    (j : Fin A.count) :
    adjoint (reject (A.m j) u) = reject (A.m j) u := by
  ext1 v
  apply ext_inner_right ℂ
  intro w
  rw [adjoint_inner_left,L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [reject_ae (A.m j) u v,reject_ae (A.m j) u w] with x hv hw
  obtain ⟨y,_,hy⟩ := hs.outsideWeight_real H j x
  rw [hv,hw,hy,RCLike.inner_apply,RCLike.inner_apply,map_mul,Complex.conj_ofReal]
  ring

theorem Layout.Smooth.reject_le (hs : A.Smooth) (H : Shear.Billiard.Angular.Screen z e B a D u)
    (j : Fin A.count) : ‖reject (A.m j) u‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun v => ?_)
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [reject_ae (A.m j) u v] with x hv
  obtain ⟨y,hy,he⟩ := hs.outsideWeight_real H j x
  rw [hv,he,norm_mul,Complex.norm_real,Real.norm_of_nonneg hy.1]
  exact mul_le_mul_of_nonneg_right hy.2 (norm_nonneg _)

end Polygon.Transfer.NormalForm.Sectors

