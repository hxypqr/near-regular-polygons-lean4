import Polygon.CapacityGreen
import Polygon.CapacityScalars
import Polygon.CapacityL2Energy

/-! Gradient fields on a compact ambient body, with their physical
energy measure. -/
noncomputable section
namespace Polygon.Capacity.Dirichlet
open MeasureTheory Filter Set Side
open scoped Topology ENNReal

variable {A : Body} {e : Plane → A.pts}

theorem retract (A : Body) : ∃ e : Plane → A.pts, Measurable e ∧ ∀ x : A.pts, e x = x := by
  classical
  obtain ⟨p,hp⟩ := A.nonempty
  let e : Plane → A.pts := fun x => if hx : x ∈ A.pts then ⟨x,hx⟩ else ⟨p,hp⟩
  refine ⟨e,?_,fun x => by simp [e,x.property]⟩
  have h : Subtype.val ∘ e = A.pts.piecewise id (fun _ => p) := by
    funext x
    by_cases hx : x ∈ A.pts <;> simp [e,hx]
  have hm : Measurable (Subtype.val ∘ e) := by
    rw [h]
    exact Measurable.piecewise A.compact.measurableSet measurable_id measurable_const
  exact hm.subtype_mk (h := fun x => (e x).property)

lemma mass (he : Measurable e) (w : Strict.Vector) :
    ((planeEnergy w).map e) univ = ENNReal.ofReal (‖w‖^2) := by
  have hw : MemLp w (↑(2:ℕ)) volume := by simpa using Lp.memLp w
  have hi := hw.integrable_norm_pow (by decide)
  rw [Measure.map_apply he MeasurableSet.univ,preimage_univ,planeEnergy,
    withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun _ => sq_nonneg _),
    ← real_inner_self_eq_norm_sq,L2.inner_def]
  apply congrArg ENNReal.ofReal
  exact integral_congr_ae (Eventually.of_forall fun _ => (real_inner_self_eq_norm_sq _).symm)

lemma vector_agrees {f : Plane → ℝ} (M : Multiplier f) (he : ∀ x : A.pts, e x = x)
    {t : C(A.pts,ℝ)} (ht : ∀ x : A.pts, t x = f x)
    {w : space A} {z : Strict.Vector} (hz : ∀ᵐ x ∂volume, z x = t (e x) • w.val x) :
    M.vector w.val = z := by
  apply Lp.ext
  filter_upwards [M.vector_eq w.val,hz,Strict.vanish_grad (pair_mem w)] with x hx hz' hw
  rw [hx,hz']
  by_cases h : x ∈ A.pts
  · have ht' : t (e x) = f x := by
      rw [he ⟨x,h⟩,ht]
    rw [ht']
  have hw' : w.val x = 0 := hw (fun hi => h (interior_subset hi))
  rw [hw',smul_zero,smul_zero]

lemma extension_support {f g : Plane → ℝ} {Q K : Body}
    (hQ : Q.pts ⊆ A.pts) (he : ∀ x : A.pts, f x = g x)
    (h : tsupport f ∩ interior Q.pts ⊆ interior K.pts) :
    tsupport g ∩ interior Q.pts ⊆ interior K.pts := by
  rintro x ⟨hx,hx'⟩
  apply h
  refine ⟨?_,hx'⟩
  by_contra ht
  have hg : g =ᶠ[𝓝 x] f := by
    filter_upwards [mem_interior_iff_mem_nhds.mp hx'] with p hp
    exact (he ⟨p,hQ hp⟩).symm
  exact (notMem_tsupport_iff_eventuallyEq.mpr
    (hg.trans (notMem_tsupport_iff_eventuallyEq.mp ht))) hx

end Polygon.Capacity.Dirichlet
