import Polygon.OrbitRouteMaskedGaps

/-! # Gradients of the initial and final radial pairings -/
noncomputable section
namespace Polygon.Transfer.Shear.Billiard.Angular
open Set Real OrbitMark Transfer.Ray Hexagon.Packet.Spectral
variable {n : ℕ} [NeZero n] {z : space n} {K : Body} {i : Fin n} {u : FilterMask}
    {x ξ p q : Plane} {a r t κ : ℝ}

lemma distance_derivative (hp : p ≠ q) :
    HasFDerivAt (fun y => dist y q) (innerSL ℝ (unitDir (p-q))) p := by
  have hf := (hasFDerivAt_id (𝕜:=ℝ) p).sub_const q
  have hn := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hp)
  have h := hf.norm_sq.sqrt (pow_ne_zero 2 hn)
  simp only [Real.sqrt_sq (norm_nonneg _),id_eq] at h
  simp only [dist_eq_norm]
  convert! h using 1
  apply ContinuousLinearMap.ext
  intro y
  simp only [unitDir,innerSL_apply_apply,real_inner_smul_left,ContinuousLinearMap.comp_apply,
    _root_.smul_apply,two_smul,_root_.add_apply,smul_eq_mul,ContinuousLinearMap.id_apply]
  ring

def phase (x ξ q : Plane) (κ : ℝ) (y : Plane) := inner ℝ ξ (y-x) + κ * dist y q

lemma phase_norm (hp : p ≠ q) (x ξ : Plane) (κ : ℝ) :
    ‖fderiv ℝ (phase x ξ q κ) p‖ = ‖ξ + κ • unitDir (p-q)‖ := by
  have hf : HasFDerivAt (fun y => inner ℝ ξ (y-x)) (innerSL ℝ ξ) p := by
    simpa only [inner_sub_right,innerSL_apply_apply] using
      ((innerSL ℝ ξ).hasFDerivAt (x:=p)).sub_const (inner ℝ ξ x)
  have he : HasFDerivAt (phase x ξ q κ) (innerSL ℝ (ξ + κ • unitDir (p-q))) p := by
    convert! hf.add ((distance_derivative hp).const_mul κ) using 1
    apply ContinuousLinearMap.ext
    intro y
    simp only [innerSL_apply_apply,inner_add_left,real_inner_smul_left,
      _root_.smul_apply,_root_.add_apply,smul_eq_mul]
  rw [he.fderiv,innerSL_apply_norm]

theorem Transmits.terminal_phase (h : Transmits z K r a t x ξ) :
    ∃ (w : List (Fin n)) (y v : Plane), PhysicalSweep z K x (unitDir ξ) t w y v ∧
      (∀ s ∈ Icc 0 t, ∃ (f l : List (Fin n)) (p d : Plane), w = f ++ l ∧
        PhysicalSweep z K x (unitDir ξ) s f p d ∧ ∀ j, (r/2+s)*a/16 ≤ dist p (point j z)) ∧
      ∀ p : Plane, dist y p ≤ r*a/64 → ∀ j : Fin n, ∀ η : ℝ, 0 ≤ η →
        ‖ξ‖*a/32 < ‖fderiv ℝ (phase y (‖ξ‖ • v) (point j z) η) p‖ := by
  obtain ⟨w,y,v,hw,_,hs,he⟩ := h
  refine ⟨w,y,v,hw,hs,?_⟩
  intro p hp j η hη
  obtain ⟨hn,hh⟩ := he p hp j
  rw [phase_norm hn]
  exact hh η hη

theorem Alternative.phases {U : Set Plane}
    (h : Shear.Billiard.Angular.Alternative z K i r a t u U)
    (hp : p ∈ U) (hp' : p ≠ point (i+1) z) (hu : u.f p ≠ 1)
    (hx : dist p x ≤ r*a/512) (hd : Departure z K x (unitDir ξ)) (hκ : 0 < κ) :
    (κ*a/128 < ‖fderiv ℝ (phase x ξ (point (i+1) z) (-κ)) p‖ ∧
      ‖ξ‖ - κ ≤ ‖fderiv ℝ (phase x ξ (point (i+1) z) (-κ)) p‖) ∨
    (κ/2 < ‖ξ‖ ∧ Transmits z K r a t x ξ) := by
  rw [phase_norm hp',neg_smul,← sub_eq_add_neg]
  exact h p hp hu x hx ξ hd κ hκ

end Polygon.Transfer.Shear.Billiard.Angular
