import Polygon.TailFanActual
import Polygon.CapacityLipGradient

/-! # The cellwise weak chain rule
All statements use ordinary representatives within the interior of a
triangle. Quasi-measure preservation permits evaluation of L² classes
at the image point. -/
noncomputable section
namespace Polygon.Tail.Physical
open MeasureTheory OrbitMark Filter Set Topology
open scoped NNReal

variable {n : ℕ} [NeZero n] {p : space n} {i : Fin n} {K R : Body}

lemma cell_interior (i : Fin n) :
    ∀ᵐ x ∂volume.restrict (cell i), x ∈ interior (cell i) := by
  have hc : Convex ℝ (cell i) := convex_convexHull ℝ _
  have hm : MeasurableSet (cell i) :=
    ((show ({0,vertex n i,vertex n (i+1)} : Set Plane).Finite by simp).isCompact_convexHull ℝ).measurableSet
  have ha : ∀ᵐ x ∂volume, x ∉ frontier (cell i) := by
    simpa only [ae_iff,not_not,setOf_mem_eq] using hc.addHaar_frontier volume
  rw [ae_restrict_iff' hm]
  filter_upwards [ha] with x hx h
  exact by_contra fun hn => hx ⟨subset_closure h,hn⟩

lemma d_ae {a : ℝ≥0} {u : Plane → ℝ} (v : H K) (hu : LipschitzWith a u)
    (hv : ∀ᵐ x ∂volume, embed K v x = u x) (r : Fin 2) :
    ∀ᵐ x ∂volume, diff v r x = Strict.D r u x := by
  filter_upwards [coord_ae v r,Capacity.Dirichlet.lip_gradient (w:=v.val) hu hv] with x hx hg
  rw [hx,hg,Strict.grad_component]

lemma axis_eq (p : space n) (i : Fin n) (r : Fin 2) :
    Fan.forward p i (Strict.axis r) =
      ((if r = 0 then 1 else 0) + Fan.component i 0 r p) • Strict.axis 0 +
      ((if r = 1 then 1 else 0) + Fan.component i 1 r p) • Strict.axis 1 := by
  ext d
  fin_cases d <;> fin_cases r <;> simp [Strict.axis,Fan.forward]

lemma valid (h : 0 < jac p i) :
    Measure.QuasiMeasurePreserving (Fan.forward p i) volume volume := by
  refine ⟨(Fan.forward p i).continuous_of_finiteDimensional.measurable,?_⟩
  rw [Measure.map_linearMap_addHaar_eq_smul_addHaar volume
    (show (Fan.forward p i).det ≠ 0 by rw [Fan.determinant];exact h.ne')]
  exact Measure.smul_absolutelyContinuous

lemma pulled_scalar (h : 0 < jac p i) (w : M) :
    ∃ x : OnCell i, ∀ᵐ t ∂volume.restrict (cell i), x t = w (Fan.forward p i t) := by
  have hm : MemLp (⇑w) 2 (Measure.map (Fan.forward p i) volume) := by
    rw [Measure.map_linearMap_addHaar_eq_smul_addHaar volume
      (show (Fan.forward p i).det ≠ 0 by rw [Fan.determinant];exact h.ne')]
    exact (Lp.memLp w).smul_measure ENNReal.ofReal_ne_top
  have hl := (hm.comp_of_map (valid h).measurable.aemeasurable).restrict (cell i)
  exact ⟨hl.toLp _,hl.coeFn_toLp⟩

lemma D_comp {T : Plane → Plane} (ht : ∀ x ∈ cell i, T x = Fan.forward p i x)
    {u : Plane → ℝ} {x : Plane} (hx : x ∈ interior (cell i))
    (hu : DifferentiableAt ℝ u (Fan.forward p i x)) (r : Fin 2) :
    Strict.D r (u ∘ T) x =
      ((if r = 0 then 1 else 0) + Fan.component i 0 r p) * Strict.D 0 u (Fan.forward p i x) +
      ((if r = 1 then 1 else 0) + Fan.component i 1 r p) * Strict.D 1 u (Fan.forward p i x) := by
  let A := (Fan.forward p i).toContinuousLinearMap
  have he : u ∘ T =ᶠ[𝓝 x] u ∘ A := by
    filter_upwards [mem_interior_iff_mem_nhds.mp hx] with y hy
    exact congrArg u (ht _ hy)
  have hd : DifferentiableAt ℝ u (A x) := hu
  unfold Strict.D
  rw [he.fderiv_eq,(hd.hasFDerivAt.comp x A.hasFDerivAt).fderiv,
    ContinuousLinearMap.comp_apply]
  change fderiv ℝ u (Fan.forward p i x) (Fan.forward p i (Strict.axis r)) = _
  rw [axis_eq,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]

end Polygon.Tail.Physical
