import Polygon.CapacityLipProduct
import Polygon.CapacityBoundedFactor
import Polygon.CapacitySupported

/-! Construct multiplication by any real Lipschitz function as an
operator on the energy space. The Leibniz remainder extends to a
bounded linear operator on all scalar L² fields. -/
noncomputable section
namespace Polygon.Capacity.Dirichlet
open Filter MeasureTheory Set Topology Metric
open scoped NNReal

variable {A : Body} [CompactSpace A.pts] (D : Factory A) {t : C(A.pts,ℝ)} {L : ℝ≥0}

lemma linear_if_lifted {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup H] [NormedSpace ℝ H] (i : V →L[ℝ] H) (hi : Function.Injective i)
    (S : H →L[ℝ] H) (v : V → V) (hs : ∀ w, i (v w) = S (i w)) :
    ∃ T : V →ₗ[ℝ] V, ∀ x, T x = v x := by
  refine ⟨{toFun := v, map_add' := ?_, map_smul' := ?_},fun _ => rfl⟩
  · intro w z
    apply hi
    rw [hs,map_add,map_add,map_add,hs,hs]
  intro r w
  change v (r • w) = r • v w
  apply hi
  rw [hs,map_smul,map_smul,map_smul,hs]

lemma lift_product (v : space A → space A)
    (hv : ∀ w, ∀ᵐ x ∂volume, inclusion A (v w) x = t (D.e x) * inclusion A w x) :
    ∃ T : space A →ₗ[ℝ] space A, ∀ w, T w = v w := by
  obtain ⟨S,_,hS⟩ := scalar_mul ℝ (t.continuous.measurable.comp D.meas)
    (norm_nonneg t) (fun x => t.norm_coe_le_norm (D.e x))
  have hs (w) : inclusion A (v w) = S (inclusion A w) := by
    apply Lp.ext
    filter_upwards [hv w,hS (inclusion A w)] with x hx hy
    exact hx.trans hy.symm
  exact linear_if_lifted (inclusion A) (inclusion_injective A) S v hs

lemma bounded_remainder (T : space A →ₗ[ℝ] space A)
    (hb : ∀ w, ‖(T w).val - D.T t w.val‖ ≤ L * ‖inclusion A w‖) :
    ∃ B : Strict.Scalar →L[ℝ] Strict.Vector, ‖B‖ ≤ L ∧
      ∀ w, (T w).val = D.T t w.val + B (inclusion A w) := by
  let G := (space A).subtype
  let R := (G.comp T) - ((D.T t).toLinearMap.comp G)
  obtain ⟨B,hB,h⟩ := factor_bounded (inclusion A).toLinearMap R L.coe_nonneg hb
  refine ⟨B,hB,?_⟩
  intro w
  have he : B (inclusion A w) = (T w).val - D.T t w.val := h w
  rw [he,add_comm,sub_add_cancel]

lemma preserves_supported {K : Body} (hK : K.pts ⊆ A.pts) {w z : space A}
    (hw : w ∈ domain A K)
    (hv : ∀ᵐ x ∂volume, inclusion A z x = t (D.e x) * inclusion A w x) :
    z ∈ domain A K := by
  apply supported hK
  have hz : (inclusion A w,w.val) ∈ Strict.H0 K := hw
  filter_upwards [hv,Strict.vanish hz] with x hx hx' hi
  rw [hx,show inclusion A w x = 0 from hx' (fun h => hi (interior_subset h)),mul_zero]

lemma lift_estimate (ht : LipschitzWith L t) :
    ∃ T : space A →ₗ[ℝ] space A,
      (∀ w, ∀ᵐ x ∂volume, inclusion A (T w) x = t (D.e x) * inclusion A w x) ∧
      ∀ w, ‖(T w).val - D.T t w.val‖ ≤ L * ‖inclusion A w‖ := by
  obtain ⟨v,hv⟩ := Classical.axiomOfChoice (lip_product D ht)
  obtain ⟨T,hT⟩ := lift_product D (t := t) v (fun w => (hv w).1)
  exact ⟨T,fun w => (hT w).symm ▸ (hv w).1,fun w => (hT w).symm ▸ (hv w).2⟩

theorem lip_operator (ht : LipschitzWith L t) :
    ∃ (T : space A →ₗ[ℝ] space A) (B : Strict.Scalar →L[ℝ] Strict.Vector),
      ‖B‖ ≤ L ∧
      (∀ w : space A, ∀ᵐ x ∂volume, inclusion A (T w) x = t (D.e x) * inclusion A w x) ∧
      (∀ K : Body, K.pts ⊆ A.pts → ∀ w ∈ domain A K, T w ∈ domain A K) ∧
      ∀ w, (T w).val = D.T t w.val + B (inclusion A w) := by
  obtain ⟨T,hv,hb⟩ := lift_estimate D ht
  obtain ⟨B,hB,he⟩ := bounded_remainder D (L := L) (t := t) T hb
  exact ⟨T,B,hB,hv,fun _ hK w hw =>
    preserves_supported D (t := t) (w := w) (z := T w) hK hw (hv w),he⟩

end Polygon.Capacity.Dirichlet
