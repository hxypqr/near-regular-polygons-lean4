import Polygon.CapacitySmooth
import Polygon.CapacityPlaneDisk

/-! Actual Hilbert-space calculus for a compact ambient body. The
operators are constructed from the weak product rule and the smooth
Green identity. -/
noncomputable section
namespace Polygon.Capacity.Dirichlet
open Set Filter MeasureTheory Side
open scoped RealInnerProductSpace

variable (A : Body) [CompactSpace A.pts]

structure Factory where
  e : Plane → A.pts
  meas : Measurable e
  fixed : ∀ x : A.pts, e x = x
  T : C(A.pts,ℝ) →ₗ[ℝ] (Strict.Vector →L[ℝ] Strict.Vector)
  bounded : ∀ f, ‖T f‖ ≤ ‖f‖
  symmetric : ∀ f u v, ⟪T f u,v⟫ = ⟪u,T f v⟫
  pointwise : ∀ f u, ∀ᵐ x ∂volume, T f u x = f (e x) • u x
  ext : smooth A → Plane → ℝ
  sm : ∀ t, Trials.Smooth (ext t)
  agrees : ∀ t, ∀ x : A.pts, t.val x = ext t x
  M : ∀ t, Multiplier (ext t)
  N : ∀ t, Multiplier (Strict.lap (ext t))

theorem factory : Nonempty (Factory A) := by
  obtain ⟨e,hm,hid⟩ := retract A
  obtain ⟨T,hb,hs,ht⟩ := scalar_action hm
  have h (t : smooth A) : ∃ f : Plane → ℝ, Trials.Smooth f ∧ ∀ x : A.pts, t.val x = f x :=
    t.property
  choose f hf he using h
  exact ⟨⟨e,hm,hid,T,hb,hs,ht,f,hf,he,fun t => Classical.choice (multiplier (hf t)),
    fun t => Classical.choice (multiplier (Strict.lap_smooth (hf t)))⟩⟩

namespace Factory
variable {A} (F : Factory A)

theorem derivative (t : smooth A) (v : space A) :
    ((F.M t).mult (F.sm t) A v).val =
      F.T t.val v.val + (F.M t).deriv (inclusion A v) := by
  change (F.M t).vector v.val + (F.M t).deriv (inclusion A v) = _
  rw [vector_agrees (F.M t) F.fixed (F.agrees t) (w := v) (F.pointwise t.val v.val)]

def calculus : Calculus (inclusion A) A.pts Strict.Vector where
  smooth := smooth A
  separates := separates A
  grad := (space A).subtypeₗᵢ
  scalar := F.T
  bounded := F.bounded
  symmetric := F.symmetric
  mult := fun t => (F.M t).mult (F.sm t) A
  deriv := fun t => (F.M t).deriv
  lap := fun t => (F.N t).scalar
  leibniz := F.derivative
  green := fun t u v => green_pairs (F.M t) (F.N t) (F.sm t) (pair_mem u) (pair_mem v)
  density := fun v => (planeEnergy v.val).map F.e
  mass := fun v => Dirichlet.mass F.meas v.val
  integrate := by
    intro t v
    rw [plane_weight v.val t.val F.meas]
    exact (plane_scalar v.val _ (fun x => t.val (F.e x)) (F.pointwise t.val v.val)).symm

theorem acts : ActsPointwise F.calculus F.e :=
  fun t w => F.pointwise t.val w.val

theorem stable (t : F.calculus.smooth) {K : Body} {v : space A} (hv : v ∈ domain A K) :
    F.calculus.mult t v ∈ domain A K := (F.M t).mult_domain (F.sm t) hv

theorem localize {f : Plane → ℝ} (hf : Trials.Smooth f) :
    ∃ t : F.calculus.smooth, (∀ x : A.pts, t.val x = f x) ∧
      ∀ Q K : Body, Q.pts ⊆ A.pts → tsupport f ∩ interior Q.pts ⊆ interior K.pts →
      ∀ v ∈ domain A Q, F.calculus.mult t v ∈ domain A K := by
  let t := Dirichlet.restrict A hf
  refine ⟨t,fun _ => rfl,?_⟩
  intro Q K hQ hs v hv
  change realize A ((F.M t).mult (F.sm t) A v) ∈ Strict.H0 K
  rw [(F.M t).mult_pair]
  exact (F.M t).maps (F.sm t) (extension_support hQ (F.agrees t) hs) hv

end Factory
end Polygon.Capacity.Dirichlet
