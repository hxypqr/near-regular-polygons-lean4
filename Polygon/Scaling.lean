import Polygon.Bump

/-! Variational scaling under affine similarities of the plane.
Transport the trial subspace by inverse composition. Area scales by a²,
while the derivative bound contributes a⁻² to the Dirichlet integral. -/

noncomputable section
namespace Polygon
namespace Scaling
open MeasureTheory Real Set Module
open scoped ContDiff Topology

variable (e : Plane ≃ᵢ Plane) (c : Plane) {a : ℝ}

def similarity (e : Plane ≃ᵢ Plane) (c : Plane) (ha : 0 < a) : Plane ≃ₜ Plane where
  toFun x := c + a • (e x - c)
  invFun y := e.symm (c + a⁻¹ • (y - c))
  left_inv x := by simp [inv_smul_smul₀ ha.ne']
  right_inv y := by simp [smul_inv_smul₀ ha.ne']
  continuous_toFun := by
    have he := e.continuous
    fun_prop
  continuous_invFun := by
    have he := e.symm.continuous
    fun_prop

lemma similarity_apply (ha : 0 < a) (x : Plane) :
    similarity e c ha x = c + a • (e x - c) := rfl

lemma inverse_apply (ha : 0 < a) (y : Plane) :
    (similarity e c ha).symm y = e.symm (c + a⁻¹ • (y - c)) := rfl

lemma inverse_contDiff (ha : 0 < a) : ContDiff ℝ ∞ (similarity e c ha).symm := by
  have he : ContDiff ℝ ∞ e.symm :=
    e.symm.toRealAffineIsometryEquiv.toContinuousAffineEquiv.toContinuousAffineMap.contDiff
  exact he.comp (show ContDiff ℝ ∞ (fun y : Plane => c + a⁻¹ • (y-c)) by fun_prop)

lemma inverse_deriv_bound (ha : 0 < a) (y : Plane) :
    ‖fderiv ℝ (similarity e c ha).symm y‖ ≤ a⁻¹ := by
  have hlip : LipschitzWith (a⁻¹).toNNReal (similarity e c ha).symm := by
    rw [lipschitzWith_iff_dist_le_mul]
    intro x z
    rw [inverse_apply,inverse_apply,e.symm.dist_eq,dist_add_left,dist_smul₀,dist_sub_right,
      Real.norm_eq_abs,abs_of_pos (inv_pos.mpr ha),Real.coe_toNNReal _ (by positivity)]
  simpa only [Real.coe_toNNReal _ (by positivity : 0 ≤ a⁻¹)] using
    (norm_fderiv_le_of_lipschitz ℝ (x₀:=y) hlip)

lemma isometry_integral (f : Plane → ℝ) : (∫ x, f (e x)) = ∫ y, f y := by
  let L := e.toRealLinearIsometryEquiv
  have hv := L.measurePreserving.integral_comp L.toHomeomorph.measurableEmbedding
    (fun y => f (y + e 0))
  simp only [L,IsometryEquiv.toRealLinearIsometryEquiv_apply,sub_add_cancel] at hv
  exact hv.trans (integral_add_right_eq_self f (e 0))

lemma inverse_integral (ha : 0 < a) (f : Plane → ℝ) :
    (∫ y, f ((similarity e c ha).symm y)) = a^2 * ∫ x, f x := by
  calc
    _ = ∫ y, f (e.symm (c + a⁻¹ • y)) :=
      integral_sub_right_eq_self (fun y => f (e.symm (c + a⁻¹ • y))) c
    _ = a^2 * (∫ y, f (e.symm (c + y))) := by
      have hh := Measure.integral_comp_inv_smul_of_nonneg (volume : Measure Plane)
        (fun y => f (e.symm (c+y))) ha.le
      simpa only [Plane,finrank_euclideanSpace,Fintype.card_fin,smul_eq_mul] using hh
    _ = a^2 * (∫ y, f (e.symm y)) := congrArg (a^2 * ·)
      (integral_add_left_eq_self (fun y => f (e.symm y)) c)
    _ = _ := congrArg (a^2 * ·) (isometry_integral e.symm f)

variable {u : Plane → ℝ}

lemma smooth_transport (ha : 0 < a) (hu : Trials.Smooth u) :
    Trials.Smooth (u ∘ (similarity e c ha).symm) :=
  ⟨hu.cd.comp (inverse_contDiff e c ha), hu.cp.comp_homeomorph _⟩

lemma mass_transport (ha : 0 < a) (u : Plane → ℝ) :
    Trials.mass (u ∘ (similarity e c ha).symm) = a^2 * Trials.mass u :=
  inverse_integral e c ha (fun x => u x ^ 2)

lemma deriv_transport (ha : 0 < a) (hu : Trials.Smooth u) (y : Plane) :
    ‖fderiv ℝ (u ∘ (similarity e c ha).symm) y‖ ≤
      ‖fderiv ℝ u ((similarity e c ha).symm y)‖ * a⁻¹ := by
  rw [fderiv_comp y (hu.cd.differentiable (by simp) _)
    ((inverse_contDiff e c ha).differentiable (by simp) _)]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul_of_nonneg_left (inverse_deriv_bound e c ha y) (norm_nonneg _))

lemma energy_transport (ha : 0 < a) (hu : Trials.Smooth u) :
    Trials.energy (u ∘ (similarity e c ha).symm) ≤ Trials.energy u := by
  let F := fun x => ‖fderiv ℝ u x‖^2
  let ψ := (similarity e c ha).symm
  have hF : Continuous F := (hu.cd.continuous_fderiv (by simp)).norm.pow 2
  have hs : HasCompactSupport F := by
    simpa only [F, Function.comp_def] using
      (hu.cp.fderiv ℝ).norm.comp_left (g:=fun x : ℝ => x^2) (by simp)
  have hi : Integrable (fun y => F (ψ y)) :=
    (hF.comp ψ.continuous).integrable_of_hasCompactSupport (hs.comp_homeomorph ψ)
  calc
    _ ≤ ∫ y, F (ψ y) * (a⁻¹)^2 := by
      apply integral_mono (smooth_transport e c ha hu).energy_int (hi.mul_const _)
      intro y
      have h := pow_le_pow_left₀ (norm_nonneg _) (deriv_transport e c ha hu y) 2
      rw [mul_pow] at h
      exact h
    _ = (a^2 * Trials.energy u) * (a⁻¹)^2 := by
      rw [integral_mul_const, inverse_integral e c ha F]
      rfl
    _ = _ := by field_simp

lemma transport_support {P K : Body} (ha : 0 < a)
    (h : ∀ x ∈ P.pts, c + a • (e x - c) ∈ K.pts)
    (hs : tsupport u ⊆ interior P.pts) :
    tsupport (u ∘ (similarity e c ha).symm) ⊆ interior K.pts := by
  let φ := similarity e c ha
  have hsub : φ '' P.pts ⊆ K.pts := by
    rintro _ ⟨x,hx,rfl⟩
    exact h x hx
  intro y hy
  have h₁ : φ.symm y ∈ tsupport u := tsupport_comp_subset_preimage u φ.symm.continuous hy
  have h₂ : y ∈ φ '' interior P.pts := ⟨φ.symm y,hs h₁,φ.apply_symm_apply y⟩
  rw [φ.image_interior] at h₂
  exact interior_mono hsub h₂

def transport (ha : 0 < a) : (Plane → ℝ) →ₗ[ℝ] (Plane → ℝ) where
  toFun v := v ∘ (similarity e c ha).symm
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma transport_injective (ha : 0 < a) : Function.Injective (transport e c ha) := by
  intro u v h
  funext x
  have he := congrFun (show u ∘ (similarity e c ha).symm =
    v ∘ (similarity e c ha).symm from h) (similarity e c ha x)
  simpa using he

lemma admissible_transport {P K : Body} (ha : 0 < a)
    (h : ∀ x ∈ P.pts, c + a • (e x - c) ∈ K.pts)
    {j : ℕ} {b : ℝ} (hb : admissible P j b) :
    admissible K j (b / a^2) := by
  obtain ⟨V,hfin,hd,hV⟩ := hb
  let T := transport e c ha
  let L := V.equivMapOfInjective T (transport_injective e c ha)
  refine ⟨V.map T, L.finiteDimensional, L.finrank_eq.symm.trans hd, ?_⟩
  intro v hv
  obtain ⟨u,hu,rfl⟩ := hv
  obtain ⟨hcd,hcp,hs,he⟩ := hV u hu
  have hu' : Trials.Smooth u := ⟨hcd,hcp⟩
  have hv' := smooth_transport e c ha hu'
  refine ⟨hv'.cd,hv'.cp,transport_support e c ha h hs,?_⟩
  change Trials.energy (u ∘ (similarity e c ha).symm) ≤
    b/a^2 * Trials.mass (u ∘ (similarity e c ha).symm)
  rw [mass_transport e c ha,← mul_assoc,div_mul_cancel₀ _ (by positivity)]
  exact (energy_transport e c ha hu').trans he

end Scaling

/-- Monotonicity with scale for a contained isometric copy of a planar body. -/
theorem scaled_inclusion (P K : Body) (e : Plane ≃ᵢ Plane) (c : Plane) (a : ℝ)
    (ha : 0 < a) (h : ∀ x ∈ P.pts, c + a • (e x - c) ∈ K.pts) (j : ℕ) :
    a^2 * eigen K j ≤ eigen P j := by
  have hlower : BddBelow {b | admissible K j b} := ⟨0, fun _ hb => admissible_nonneg hb⟩
  apply le_csInf (show {b | admissible P j b}.Nonempty from Trials.exists_admissible P j)
  intro b hb
  rw [mul_comm, ← le_div_iff₀ (by positivity : 0 < a^2)]
  exact csInf_le hlower (Scaling.admissible_transport e c ha h hb)

end Polygon
