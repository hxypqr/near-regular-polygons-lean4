import Polygon.OrbitFinite

/-! # Fourier components of the rotation subgroup -/

noncomputable section
namespace Polygon
namespace Dihedral
open Module Finset DihedralGroup

variable {n : ℕ} [NeZero n]
    {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (ρ : DihedralGroup n →* (V →ₗ[ℝ] V))

abbrev Form (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] := V →ₗ[ℝ] ℂ

def Cyclic (w : ZMod n) (L : Form V) : Prop :=
  ∀ a x, L (ρ (r a) x) = ZMod.stdAddChar (w * a) * L x

def Fixed : Prop :=
  ∀ x, (∀ a, ρ (r a) x = x) → ρ (sr 0) x = x

def mirror (L : Form V) : Form V := L.comp (ρ (sr 0))

omit [NeZero n] in
theorem mirror_twice (L : Form V) : mirror ρ (mirror ρ L) = L := by
  ext x : 1
  change L (ρ (sr 0) (ρ (sr 0) x)) = _
  rw [← Module.End.mul_apply,← map_mul,sr_mul_sr,sub_self,r_zero,map_one,Module.End.one_apply]

omit [NeZero n] in
theorem commute (a : ZMod n) (x : V) :
    ρ (sr 0) (ρ (r a) x) = ρ (r (-a)) (ρ (sr 0) x) := by
  rw [← Module.End.mul_apply,← Module.End.mul_apply,← map_mul,← map_mul,
    sr_mul_r,r_mul_sr,zero_sub,neg_neg,zero_add]

theorem mirror_cyclic {w : ZMod n} {L : Form V} (h : Cyclic ρ w L) :
    Cyclic ρ (-w) (mirror ρ L) := by
  intro a x
  change L (ρ (sr 0) (ρ (r a) x)) = _ * L (ρ (sr 0) x)
  rw [commute,h,mul_neg,neg_mul]

theorem fixed_form (hf : Fixed ρ) {L : Form V} (h : Cyclic ρ 0 L) :
    mirror ρ L = L := by
  have hc (a : ZMod n) (x : V) : L (ρ (r a) x) = L x := by
    rw [h,zero_mul,AddChar.map_zero_eq_one,one_mul]
  ext x : 1
  let z := ∑ a : ZMod n, ρ (r a) x
  have hz (a : ZMod n) : ρ (r a) z = z := by
    unfold z
    rw [map_sum]
    simp only [← Module.End.mul_apply,← map_mul,r_mul_r]
    exact Equiv.sum_comp (Equiv.addLeft a) (fun b => ρ (r b) x)
  have he := congrArg L (hf z hz)
  unfold z at he
  simp only [map_sum,commute,hc,sum_const,card_univ,ZMod.card,nsmul_eq_mul] at he
  exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne n) : (n:ℂ) ≠ 0) he

def component (L : Dual ℝ V) (w : ZMod n) : Form V :=
  ((n:ℂ)⁻¹) • ∑ a : ZMod n,
    ZMod.stdAddChar (w * (-a)) • (Complex.ofRealCLM.toLinearMap.comp (L.comp (ρ (r a))))

theorem component_apply (L : Dual ℝ V) (w : ZMod n) (x : V) :
    component ρ L w x = (n:ℂ)⁻¹ * ∑ a : ZMod n, ZMod.stdAddChar (w * (-a)) * L (ρ (r a) x) := by
  simp only [component,LinearMap.smul_apply,smul_eq_mul,LinearMap.sum_apply,LinearMap.comp_apply]
  rfl

theorem component_cyclic (L : Dual ℝ V) (w : ZMod n) : Cyclic ρ w (component ρ L w) := by
  intro b x
  rw [component_apply,component_apply,mul_left_comm (ZMod.stdAddChar _)]
  apply congrArg ((n:ℂ)⁻¹ * ·)
  rw [mul_sum]
  refine Fintype.sum_equiv (Equiv.addRight b) _ _ (fun a => ?_)
  change _ = ZMod.stdAddChar (w*b) * (ZMod.stdAddChar (w * (-(a+b))) *
    L (ρ (r (a+b)) x))
  rw [← Module.End.mul_apply,← map_mul,r_mul_r,← mul_assoc,← AddChar.map_add_eq_mul,
    ← mul_add,show b + -(a+b) = -a by abel]

theorem component_sum (L : Dual ℝ V) (x : V) :
    ∑ w : ZMod n, component ρ L w x = (L x : ℂ) := by
  simp only [component_apply]
  rw [← mul_sum,sum_comm]
  simp only [← sum_mul,AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar n),
    neg_eq_zero,Nat.cast_ite,Nat.cast_zero,ZMod.card,ite_mul,zero_mul,sum_ite_eq',
    mem_univ,if_true,r_zero,map_one,Module.End.one_apply]
  exact inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr (NeZero.ne n)) _

end Dihedral
end Polygon
