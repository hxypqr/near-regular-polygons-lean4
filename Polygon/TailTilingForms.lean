import Polygon.TailTiling
import Polygon.TailPiecewise
import Polygon.CapacityZero
import Polygon.StrictRayleigh

/-! Energy and mass split on any finite convex tiling. -/
noncomputable section
namespace Polygon.Tail.Physical
open Filter MeasureTheory Capacity.Dirichlet Set
open scoped RealInnerProductSpace

variable {n : ℕ} {K : Body} {s : Fin n → Set Plane}

lemma coord_ae (u : H K) (i : Fin 2) :
    ∀ᵐ x ∂volume, diff u i x = u.val.val x i :=
  (EuclideanSpace.proj i : Plane →L[ℝ] ℝ).coeFn_compLpL u.val.val

lemma vanish_d (u : H K) (i : Fin 2) :
    ∀ᵐ x ∂volume, x ∉ K.pts → diff u i x = 0 := by
  have h : realize K u.val ∈ Strict.H0 K := u.property
  filter_upwards [Strict.vanish_grad h,coord_ae u i] with x hv hx hK
  have he : u.val.val x = 0 := hv (fun h => hK (interior_subset h))
  rw [hx,he]
  rfl

lemma int_mul (v u : M) : Integrable (fun x => v x * u x) (volume : Measure Plane) := by
  simpa only [Real.inner_apply] using L2.integrable_inner (𝕜:=ℝ) v u

lemma gradient_integral (v u : H K) :
    ⟪v,u⟫ = (∫ x, diff v 0 x * diff u 0 x) + ∫ x, diff v 1 x * diff u 1 x := by
  change ⟪v.val.val,u.val.val⟫ = _
  rw [L2.inner_def,← integral_add (int_mul _ _) (int_mul _ _)]
  apply integral_congr_ae
  filter_upwards [coord_ae u 0,coord_ae v 0,coord_ae u 1,coord_ae v 1] with x a b c d
  simp only [a,b,c,d,PiLp.inner_apply,Fin.sum_univ_two,Real.inner_apply]

theorem Tiling.forms (h : Tiling K s) : Partitions K s := by
  intro u v
  have e (i : Fin 2) : (∫ x, diff v i x * diff u i x) =
      ∑ j, ∫ x in s j, diff v i x * diff u i x := by
    apply h.integral (int_mul _ _)
    filter_upwards [vanish_d u i] with x hx hK
    rw [hx hK,mul_zero]
  constructor
  · rw [gradient_integral,e 0,e 1,← Finset.sum_add_distrib]
    rfl
  · have hz : realize K u.val ∈ Strict.H0 K := u.property
    rw [L2.inner_def]
    simp only [Real.inner_apply]
    unfold splitMass
    apply h.integral (int_mul (embed K v) (embed K u))
    filter_upwards [Strict.vanish hz] with x hx hK
    have he : embed K u x = 0 := hx (fun hm => hK (interior_subset hm))
    rw [he,mul_zero]

end Polygon.Tail.Physical
