import Polygon.OrbitWordParamLocalMode

/-! # The positive Laplace graph of smooth spatial filters in the actual mass space -/

noncomputable section
namespace Polygon.Transfer.NormalForm
open Real Filter Topology MeasureTheory Finset Hexagon.Packet OrbitMark

variable {m : ℕ}

open Hexagon.Packet.Spectral CornerRate.Kernel Capacity.Dirichlet
open scoped InnerProductSpace ContDiff

namespace DirichletMode

variable {K : Body}

/-- Spectral graph of the unbounded positive Dirichlet Laplacian. -/
def Graph (u v : Mass K) : Prop :=
  ∀ i, ⟪basis K i,v⟫_ℂ = (eigen K i : ℂ) * ⟪basis K i,u⟫_ℂ

lemma ext_modes {x y : Mass K}
    (h : ∀ i, ⟪basis K i,x⟫_ℂ = ⟪basis K i,y⟫_ℂ) : x = y := by
  apply (basis K).repr.injective
  ext i
  rw [HilbertBasis.repr_apply_apply,HilbertBasis.repr_apply_apply,h]

lemma Graph.unique {u v w : Mass K} (hv : Graph u v) (hw : Graph u w) : v = w :=
  ext_modes (fun i => (hv i).trans (hw i).symm)

lemma graph_mode (K : Body) (j : ℕ) : Graph (basis K j) ((eigen K j:ℂ) • basis K j) := by
  intro i
  have hi := inner_smul_right (basis K i) (basis K j) (eigen K j:ℂ)
  rw [hi,orthonormal_iff_ite.mp (basis K).orthonormal]
  split
  · subst i; rfl
  simp

lemma project_le (g : Strict.Scalar) : ‖project K g‖ ≤ ‖g‖ := by
  let v : Ambient := Complex.ofRealCLM.compLp g
  have hv : ‖v‖ ≤ 1 * ‖g‖ := by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [Complex.ofRealCLM.coeFn_compLp g] with x hx
    change ‖Complex.ofRealCLM.compLp g x‖ ≤ _
    rw [hx,one_mul]
    simp
  rw [one_mul] at hv
  exact ((closed K).orthogonalProjectionOnto.le_opNorm v).trans
    ((mul_le_of_le_one_left (norm_nonneg _) (closed K).orthogonalProjectionOnto_norm_le).trans hv)

namespace Cut
variable {χ : Plane → ℝ} (W : Cut χ) (K : Body) (j : ℕ)

def mode : Mass K := project K (W.mul.scalar (modePair K j).1)

def error : Mass K := project K (W.source (modePair K j))

/-- A mask need agree with the compact cutoff only on the physical domain. -/
def Matches (_W : Cut χ) (K : Body) (m : FilterMask) : Prop :=
  ∀ᵐ x ∂volume, x ∈ interior K.pts → m.f x = ↑(χ x)

lemma apply_mask {m : FilterMask} (h : W.Matches K m) :
    m.op K (basis K j) = W.mode K j := by
  change (closed K).orthogonalProjectionOnto (m.clip (includeMass K (basis K j))) = _
  unfold mode project
  congr 1
  apply Lp.ext
  filter_upwards [m.clip_ae (includeMass K (basis K j)),basis_ae K j,
      Complex.ofRealCLM.coeFn_compLp (W.mul.scalar (modePair K j).1),
      W.mul.scalar_eq (modePair K j).1,modePair_ae K j,h] with x he hb hr hs hp hm
  rw [he,hb,hr,hs,hp]
  by_cases hx : x ∈ interior K.pts
  · simp [hm hx]
  simp [pointMode_outside K j hx]

theorem gap (i : ℕ) :
    ⟪basis K i,W.error K j⟫_ℂ =
      ((eigen K i:ℂ) - (eigen K j:ℂ)) * ⟪basis K i,W.mode K j⟫_ℂ := by
  rw [error,mode,projection,projection]
  have ha := (W.calibrated_local K j).2 _ (modePair_H0 K i)
  rw [modePair_all K i _ (W.calibrated_local K j).1,(calibrated K j).1,W.mul.act_eq] at ha
  simp only at ha
  have hh : ⟪(modePair K i).1,W.source (modePair K j)⟫_ℝ =
      (eigen K i - eigen K j) * ⟪(modePair K i).1,W.mul.scalar (modePair K j).1⟫_ℝ := by
    linarith only [ha]
  rw [hh,Complex.ofReal_mul,Complex.ofReal_sub]

theorem graph : Graph (W.mode K j) ((eigen K j:ℂ) • W.mode K j + W.error K j) := by
  intro i
  have hi := inner_smul_right (basis K i) (W.mode K j) (eigen K j:ℂ)
  rw [inner_add_right,hi,W.gap]
  ring

theorem error_bound :
    ‖W.error K j‖ ≤ 2 * ‖W.mul.deriv‖ * speed K j + ‖W.lap.scalar‖ := by
  refine (project_le _).trans ((norm_sub_le _ _).trans ?_)
  rw [norm_smul,Real.norm_eq_abs,abs_neg,abs_of_pos (by norm_num : (0:ℝ)<2),mul_assoc]
  apply add_le_add
  · apply mul_le_mul_of_nonneg_left _ (by norm_num)
    exact (ContinuousLinearMap.adjoint W.mul.deriv).le_opNorm (modePair K j).2 |>.trans
      (le_of_eq (by rw [ContinuousLinearMap.adjoint.norm_map,(calibrated K j).2.2]))
  exact (W.lap.scalar.le_opNorm _).trans
    (le_of_eq (by rw [(calibrated K j).2.1,mul_one]))

end Cut

end DirichletMode

end Polygon.Transfer.NormalForm
