import Polygon.CapacityTrials
import Polygon.Scaling

/-! Contraction on the dense test space. The Dirichlet energy
does not increase in the plane. -/
noncomputable section
namespace Polygon.Capacity.Dirichlet
open MeasureTheory Filter Set Topology Scaling

variable {A : Body} {a : ℝ} {c : Plane}

def squeeze (c : Plane) (ha : 0 < a) := similarity (IsometryEquiv.refl Plane) c ha

lemma squeeze_inside (hc : c ∈ interior A.pts) (ha : 0 < a) (ha' : a < 1) :
    squeeze c ha '' A.pts ⊆ interior A.pts := by
  rintro _ ⟨x,hx,rfl⟩
  change c + a • (x-c) ∈ _
  rw [show c + a • (x-c) = (1-a) • c + a • x by module]
  exact A.convex.combo_interior_self_mem_interior hc hx (sub_pos.mpr ha') ha.le (by ring)

def press (hc : c ∈ interior A.pts) (ha : 0 < a) (ha' : a < 1) :
    functions A →ₗ[ℝ] functions A where
  toFun u := ⟨u.val ∘ (squeeze c ha).symm,smooth_transport _ _ _ (smooth_mem u),
    transport_support _ _ _ (fun _ hx => interior_subset
      (squeeze_inside hc ha ha' (mem_image_of_mem _ hx))) u.property.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma press_bound (hc : c ∈ interior A.pts) (ha : 0 < a) (ha' : a < 1) (u : functions A) :
    ‖trial A (press hc ha ha' u)‖ ≤ ‖trial A u‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [trial_energy,trial_energy]
  exact energy_transport (IsometryEquiv.refl Plane) c ha (smooth_mem u)

lemma press_dist (hc : c ∈ interior A.pts) (ha : 0 < a) (ha' : a < 1) (u v : functions A) :
    dist (trial A (press hc ha ha' u)) (trial A (press hc ha ha' v)) ≤
      dist (trial A u) (trial A v) := by
  simpa only [dist_eq_norm,map_sub] using press_bound hc ha ha' (u-v)

lemma squeeze_ae (c : Plane) (ha : 0 < a) {p : Plane → Prop}
    (h : ∀ᵐ x ∂volume, p x) : ∀ᵐ x ∂volume, p ((squeeze c ha).symm x) := by
  rw [ae_iff] at h ⊢
  have hd : Differentiable ℝ (squeeze c ha) := by
    change Differentiable ℝ (fun x : Plane => c + a • (x-c))
    fun_prop
  apply measure_mono_null _ (addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero
    volume hd.differentiableOn h)
  exact fun x hx => ⟨_,hx,(squeeze c ha).apply_symm_apply x⟩

lemma trial_ae (u : functions A) : ∀ᵐ x ∂volume, inclusion A (trial A u) x = u.val x := by
  rw [inclusion_eq (trial A u) (trial_pair u)]
  exact (Strict.scalar_mem (smooth_mem u)).coeFn_toLp

end Polygon.Capacity.Dirichlet
