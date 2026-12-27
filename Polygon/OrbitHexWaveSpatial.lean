import Polygon.OrbitHexWaveMass

/-! Spatial partitions of unity as contractions on the mass space.
Compressing by the orthogonal projection avoids any extension condition
on the cutoff across the boundary of the body. -/
noncomputable section
namespace Polygon.Hexagon.Packet.Spectral
open Tail MeasureTheory Finset

structure FilterMask where
  f : Plane → ℂ
  measurable : AEStronglyMeasurable f volume
  bounded : ∀ᵐ x ∂volume, ‖f x‖ ≤ 1

namespace FilterMask
variable (m : FilterMask)

lemma memLp (x : Ambient) : MemLp (fun p => m.f p * x p) 2 volume := by
  apply MemLp.of_le_mul (c:=1) (Lp.memLp x)
    (m.measurable.mul (Lp.aestronglyMeasurable x))
  filter_upwards [m.bounded] with p hp
  simp only [Pi.mul_apply,norm_mul]
  exact mul_le_mul_of_nonneg_right hp (norm_nonneg _)

def clip (x : Ambient) : Ambient := (m.memLp x).toLp _

lemma clip_ae (x : Ambient) :
    ∀ᵐ p ∂volume, m.clip x p = m.f p * x p := (m.memLp x).coeFn_toLp

def linear : Ambient →ₗ[ℂ] Ambient where
  toFun := m.clip
  map_add' x y := by
    apply Lp.ext
    filter_upwards [m.clip_ae (x+y),m.clip_ae x,m.clip_ae y,Lp.coeFn_add x y,
      Lp.coeFn_add (m.clip x) (m.clip y)] with p h hx hy ha hb
    simp only [h,hb,Pi.add_apply,ha,hx,hy,mul_add]
  map_smul' c x := by
    apply Lp.ext
    filter_upwards [m.clip_ae (c • x),m.clip_ae x,Lp.coeFn_smul c x,
      Lp.coeFn_smul c (m.clip x)] with p h hx ha hb
    simp only [RingHom.id_apply,h,hb,Pi.smul_apply,ha,hx,smul_eq_mul]
    ring

lemma clip_le (x : Ambient) : ‖m.linear x‖ ≤ 1 * ‖x‖ := by
  change ‖m.clip x‖ ≤ _
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [m.bounded,m.clip_ae x] with p hp he
  rw [he,norm_mul]
  exact mul_le_mul_of_nonneg_right hp (norm_nonneg _)

def multiplier : Operators Ambient := m.linear.mkContinuous 1 m.clip_le

def op (K : Body) : Operators (Mass K) :=
  (closed K).orthogonalProjectionOnto.comp (m.multiplier.comp (closed K).subtypeL)

lemma op_bound (K : Body) : ‖m.op K‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  let P := (closed K).orthogonalProjectionOnto
  change ‖P (m.linear x.val)‖ ≤ _
  refine (P.le_opNorm _).trans ?_
  refine (mul_le_mul (closed K).orthogonalProjectionOnto_norm_le (m.clip_le _) (norm_nonneg _)
    zero_le_one).trans ?_
  rw [one_mul]
  exact le_rfl

end FilterMask

structure Cover (n : ℕ) where
  mask : Fin n → FilterMask
  total : ∀ᵐ p ∂volume, ∑ i, (mask i).f p = 1

variable {n : ℕ}

lemma Cover.sum (W : Cover n) (K : Body) :
    (∑ i, (W.mask i).op K) = 1 := by
  ext1 x
  rw [_root_.sum_apply]
  let P := (closed K).orthogonalProjectionOnto
  change (∑ i, P ((W.mask i).clip x.val)) = x
  rw [← map_sum]
  suffices he : ∑ i, (W.mask i).clip x.val = x.val by
    rw [he]
    exact Submodule.orthogonalProjectionOnto_mem_subspace_eq_self _
  apply Lp.ext
  filter_upwards [Lp.coeFn_fun_finsetSum univ (fun i => (W.mask i).clip x.val),
    ae_all_iff.mpr (fun i => (W.mask i).clip_ae x.val),W.total] with p hp hq ht
  simp only [hp,hq,← sum_mul,ht,one_mul]

end Polygon.Hexagon.Packet.Spectral
