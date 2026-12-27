import Polygon.OrbitSquareMapForms

/-! # Uniform distortion of the square differential

Compactness in the position and the unit gradient gives a common
neighborhood for the two energy comparisons. The inequalities are
extended to all gradients by homogeneity.
-/

noncomputable section
namespace Polygon
namespace OrbitFactor.Quad.Physical
open OrbitMark Filter Topology Set
open scoped RealInnerProductSpace

def measured (a b z : Plane) : ℝ := ⟪z,a⟫^2 + ⟪z,b⟫^2

lemma measured_frame (z : Plane) : measured (frame 1 0) (frame 0 1) z = ‖z‖^2 := by
  have he : z = frame (Square.Domain.X z - 1/2) (Square.Domain.Y z - 1/2) :=
    (Square.Domain.frame_coords z).symm
  rw [measured,← real_inner_self_eq_norm_sq]
  conv => lhs; rw [he]
  conv => rhs; rw [he]
  rw [frame_inner,frame_inner,frame_inner]
  ring

lemma measured_smul (a b z : Plane) (r : ℝ) :
    measured a b (r • z) = r^2 * measured a b z := by
  rw [measured,measured,real_inner_smul_left,real_inner_smul_left]
  ring

private def col₁ (x : Slice) (p : Plane) := colA x + (2*axis₂ p) • cross x
private def col₂ (x : Slice) (p : Plane) := colB x + (2*axis₁ p) • cross x

private lemma coord_cont {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] (T : V →ₗ[ℝ] Params) (i : Fin 5) :
    Continuous (fun x => T x i) :=
  ((LinearMap.proj i).comp T).continuous_of_finiteDimensional

private lemma columns_cont :
    Continuous (fun p : Slice × Plane × Plane => col₁ p.1 p.2.1) ∧
    Continuous (fun p : Slice × Plane × Plane => col₂ p.1 p.2.1) := by
  have h (i : Fin 5) : Continuous (coord i) :=
    coord_cont (V:=↥(space 4)) chart.symm.toLinearMap i
  have hA : Continuous colA := by
    unfold colA
    apply continuous_frame <;> simp only [l,a,b,z] <;> fun_prop
  have hB : Continuous colB := by
    unfold colB
    apply continuous_frame <;> simp only [l,a,b,z] <;> fun_prop
  have hC : Continuous cross := by
    unfold cross
    apply continuous_frame
    · unfold u; fun_prop
    · unfold v; fun_prop
  have hs := axis₁.continuous_of_finiteDimensional
  have ht := axis₂.continuous_of_finiteDimensional
  unfold col₁ col₂
  constructor <;> fun_prop

private lemma unit_estimate (R : Body) :
    ∀ᶠ x in 𝓝 (0:Slice), ∀ p ∈ R.pts, ∀ z : Plane, ‖z‖ = 1 →
      measured (col₁ x p) (col₂ x p) z < 4 * Selection.wedge (col₁ x p) (col₂ x p) ∧
      Selection.wedge (col₁ x p) (col₂ x p) < 4 * measured (col₁ x p) (col₂ x p) z := by
  let q := fun x (v : Plane × Plane) => measured (col₁ x v.1) (col₂ x v.1) v.2
  let j := fun x (v : Plane × Plane) => Selection.wedge (col₁ x v.1) (col₂ x v.1)
  obtain ⟨ha,hb⟩ := columns_cont
  have hq : Continuous (fun y : Slice × Plane × Plane => q y.1 y.2) := by
    unfold q measured
    fun_prop
  have hj : Continuous (fun y : Slice × Plane × Plane => j y.1 y.2) := by
    unfold j Selection.wedge
    fun_prop
  have he : ∀ᶠ x in 𝓝 (0:Slice), ∀ v ∈ R.pts ×ˢ Metric.sphere (0:Plane) 1,
      q x v < 4 * j x v ∧ j x v < 4 * q x v := by
    apply (R.compact.prod (isCompact_sphere _ _)).eventually_forall_of_forall_eventually
    intro v hv
    have hn : ‖v.2‖ = 1 := by simpa [Metric.mem_sphere] using hv.2
    have hc : cross 0 = 0 := by ext i; fin_cases i <;> simp [cross,u,Physical.v,coord,frame]
    have h₁ : col₁ 0 v.1 = frame 1 0 := by simp [col₁,hc,colA,l,a,b,z,coord]
    have h₂ : col₂ 0 v.1 = frame 0 1 := by simp [col₂,hc,colB,l,a,b,z,coord]
    have h₃ : q 0 v = 1 := by simp only [q,h₁,h₂,measured_frame,hn,one_pow]
    have h₄ : j 0 v = 1 := by simp [j,h₁,h₂,frame_wedge]
    refine (isOpen_lt hq ((continuous_const (y:=(4:ℝ))).mul hj)).inter
      (isOpen_lt hj ((continuous_const (y:=(4:ℝ))).mul hq)) |>.mem_nhds ?_
    change q 0 v < 4 * j 0 v ∧ j 0 v < 4 * q 0 v
    norm_num [h₃,h₄]
  filter_upwards [he] with x hx p hp z hz
  exact hx (p,z) ⟨hp,by simpa [Metric.mem_sphere] using hz⟩

theorem distortion (R : Body) :
    ∀ᶠ x in 𝓝 (0:Slice), ∀ p ∈ R.pts, ∀ z : Plane,
      measured (column₁ x p) (column₂ x p) z ≤ 4 * (density x p * ‖z‖^2) ∧
      density x p * ‖z‖^2 ≤ 4 * measured (column₁ x p) (column₂ x p) z := by
  filter_upwards [unit_estimate R,positive] with x hx hd p hp z
  have h₁ : col₁ x p = column₁ x p := by
    simp [col₁,column₁,diffSquare_apply,cross_eq hd.ne',axis₁_frame,axis₂_frame]
  have h₂ : col₂ x p = column₂ x p := by
    simp [col₂,column₂,diffSquare_apply,cross_eq hd.ne',axis₁_frame,axis₂_frame]
  by_cases hz : z = 0
  · simp [hz,measured]
  have hn : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hh := hx p hp (‖z‖⁻¹ • z) (by rw [norm_smul,Real.norm_eq_abs,abs_of_pos
    (inv_pos.mpr hn),inv_mul_cancel₀ hn.ne'])
  rw [h₁,h₂,column_wedge,measured_smul,inv_pow] at hh
  obtain ⟨hl,hu⟩ := hh
  field_simp at hl hu
  constructor <;> linarith

end OrbitFactor.Quad.Physical
end Polygon
