import Polygon.OrbitHexWaveCosineStrong
import Polygon.CapacityWeakProduct

/-! The weighted energy flux inequality on the actual Dirichlet space.
The weight is 1+f where f has compact support. No regularity of the
boundary is needed for the weak product rule. -/
noncomputable section
namespace Polygon.Hexagon.Packet.Energy
open Real Filter Topology MeasureTheory Capacity.Dirichlet Tail.Physical
open scoped RealInnerProductSpace

abbrev Vec := Polygon.Strict.Vector
abbrev Sca := Polygon.Strict.Scalar

def grad (K : Body) : H K →L[ℝ] Vec :=
  (space K).subtypeL.comp (domain K K).subtypeL

variable {f : Plane → ℝ} (B : Multiplier f) {K : Body}

def value : Sca →L[ℝ] Sca := 1 + B.scalar
def field : Vec →L[ℝ] Vec := 1 + B.vector

lemma value_ae (v : Sca) : ∀ᵐ x ∂volume, value B v x = (1 + f x)*v x := by
  change ∀ᵐ x ∂volume, (v+B.scalar v) x = _
  filter_upwards [Lp.coeFn_add v (B.scalar v),B.scalar_eq v] with x hx he
  simp only [hx,Pi.add_apply,he,add_mul,one_mul]

lemma field_ae (u : Vec) : ∀ᵐ x ∂volume, field B u x = (1 + f x) • u x := by
  change ∀ᵐ x ∂volume, (u+B.vector u) x = _
  filter_upwards [Lp.coeFn_add u (B.vector u),B.vector_eq u] with x hx he
  simp only [hx,Pi.add_apply,he,add_smul,one_smul]

lemma test (hf : Trials.Smooth f) (v : H K) :
    ∃ z : H K, embed K z = value B (embed K v) ∧
      grad K z = field B (grad K v) + B.deriv (embed K v) := by
  let z : H K := ⟨B.mult hf K v.val,B.mult_domain hf v.property⟩
  have hz := B.mult_pair hf v.val
  refine ⟨v+z,?_,?_⟩
  · rw [map_add]
    exact congrArg (embed K v + ·) (congrArg Prod.fst hz)
  · rw [map_add,field,_root_.add_apply,add_assoc]
    exact congrArg (grad K v + ·) (congrArg Prod.snd hz)

lemma value_symm (v w : Sca) : ⟪v,value B w⟫ = ⟪w,value B v⟫ := by
  rw [L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [value_ae B v,value_ae B w] with x hv hw
  rw [hv,hw,Real.inner_apply,Real.inner_apply]
  ring

lemma field_symm (u w : Vec) : ⟪u,field B w⟫ = ⟪w,field B u⟫ := by
  rw [L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [field_ae B u,field_ae B w] with x hu hw
  rw [hu,hw,real_inner_smul_right,real_inner_smul_right,real_inner_comm]

def mass (v : Sca) : ℝ := ⟪v,value B v⟫
def potential (u : Vec) : ℝ := ⟪u,field B u⟫

lemma potential_nonneg (hw : ∀ x, 0 ≤ 1+f x) (u : Vec) : 0 ≤ potential B u := by
  rw [potential,L2.inner_def]
  apply integral_nonneg_of_ae
  filter_upwards [field_ae B u] with x hu
  rw [hu,real_inner_smul_right,real_inner_self_eq_norm_sq]
  exact mul_nonneg (hw x) (sq_nonneg _)

theorem flux {a : ℝ} (ha : 0 ≤ a) (hw : ∀ x, 0 ≤ 1+f x)
    (hd : ∀ x, ‖fderiv ℝ f x‖ ≤ a * (1+f x)) (v : Sca) (u : Vec) :
    -2 * ⟪u,B.deriv v⟫ ≤ a * (mass B v + potential B u) := by
  have hi := L2.integrable_inner (𝕜:=ℝ) v (value B v)
  have hj := L2.integrable_inner (𝕜:=ℝ) u (field B u)
  have hk := L2.integrable_inner (𝕜:=ℝ) u (B.deriv v)
  rw [mass,potential,L2.inner_def,L2.inner_def,L2.inner_def,← integral_add hi hj,
    ← integral_const_mul,← integral_const_mul]
  refine integral_mono_ae (hk.const_mul _) ((hi.add hj).const_mul _) ?_
  filter_upwards [value_ae B v,field_ae B u,B.deriv_eq v] with x hv hu he
  simp only [hv,hu,he,real_inner_smul_right,real_inner_self_eq_norm_sq,Real.inner_apply]
  have hm := (abs_real_inner_le_norm (u x) (Polygon.Strict.grad f x)).trans
    (mul_le_mul_of_nonneg_left ((Polygon.Strict.grad_norm f x).le.trans (hd x)) (norm_nonneg _))
  calc
    _ ≤ |(-2:ℝ) * (v x * ⟪u x,Polygon.Strict.grad f x⟫)| := le_abs_self _
    _ ≤ 2 * (|v x| * (‖u x‖ * (a * (1+f x)))) := by
      rw [abs_mul,abs_mul,abs_neg,abs_of_pos (by norm_num : (0:ℝ)<2)]
      gcongr
    _ ≤ _ := by
      have h := mul_nonneg (mul_nonneg ha (hw x)) (sq_nonneg (|v x| - ‖u x‖))
      rw [sub_sq,sq_abs] at h
      linarith

end Polygon.Hexagon.Packet.Energy
