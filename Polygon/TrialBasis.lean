import Polygon.StrictAverage
import Polygon.Index

/-! An orthonormal basis of a variational trial space and the integrated
Bessel estimate for its disk averages. -/
noncomputable section
namespace Polygon.Strict
open MeasureTheory Real Metric Set Filter Module Topology
open scoped ENNReal

variable {K : Body} {c : ℝ} {j : ℕ}

theorem trial_basis (h : admissible K j c) :
    ∃ (u : Fin (j+1) → Plane → ℝ) (hu : ∀ i, Trials.Smooth (u i)),
      Orthonormal ℝ (fun i => (pair (hu i)).1) ∧
      ∀ i, tsupport (u i) ⊆ interior K.pts ∧ Trials.mass (u i) = 1 ∧
        Trials.energy (u i) ≤ c := by
  obtain ⟨V,hV,hd,h⟩ := h
  have hs (v : V) : Trials.Smooth v.val :=
    ⟨(h v v.property).1,(h v v.property).2.1⟩
  let T : V →ₗ[ℝ] Scalar :=
    { toFun := fun v => (pair (hs v)).1
      map_add' := fun u v => congrArg Prod.fst (pair_add (hs u) (hs v) (hs (u+v)))
      map_smul' := fun a v => congrArg Prod.fst (pair_smul (hs v) a) }
  have hinj : Function.Injective T := by
    apply LinearMap.ker_eq_bot.mp
    rw [LinearMap.ker_eq_bot']
    intro v hv
    apply Subtype.ext
    by_contra hn
    obtain ⟨x,hx⟩ := Function.ne_iff.mp hn
    have hp : 0 < Trials.mass v.val :=
      integral_pos_of_integrable_nonneg_nonzero ((hs v).cd.continuous.pow 2)
        (hs v).mass_int (fun _ => sq_nonneg _) (x:=x) (pow_ne_zero _ hx)
    rw [← pair_mass (hs v)] at hp
    change 0 < ‖T v‖^2 at hp
    simp [hv] at hp
  have he : finrank ℝ (LinearMap.range T) = j + 1 :=
    (LinearMap.finrank_range_of_inj hinj).trans hd
  let B := stdOrthonormalBasis ℝ (LinearMap.range T)
  let e := (finCongr he).symm
  choose v hv using fun i : Fin (j+1) => (B (e i)).property
  have ho : Orthonormal ℝ (fun i => T (v i)) := by
    rw [orthonormal_iff_ite]
    intro i k
    rw [hv i,hv k]
    exact orthonormal_iff_ite.mp (B.orthonormal.comp e e.injective) i k
  refine ⟨fun i => (v i).val, fun i => hs (v i),ho,fun i => ?_⟩
  have hm : Trials.mass (v i).val = 1 := by
    rw [← pair_mass (hs (v i))]
    change ‖T (v i)‖^2 = 1
    rw [ho.1 i,one_pow]
  obtain ⟨_,_,hh,hc⟩ := h _ (v i).property
  change Trials.energy (v i).val ≤ c * Trials.mass (v i).val at hc
  rw [hm,mul_one] at hc
  exact ⟨hh,hm,hc⟩

lemma size_scale (r : ℝ) (hr : 0 < r) : size r = r^2 * size 1 := by
  unfold size disk
  rw [Measure.real_def,Measure.real_def,Measure.addHaar_closedBall _ _ hr.le,
    Measure.addHaar_closedBall _ _ zero_le_one,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity)]
  simp

lemma probe_sq (r : ℝ) (x : Plane) : ‖probe r x‖^2 = size r := by
  rw [probe,norm_indicatorConstLp (by norm_num) (by norm_num)]
  simp only [norm_one,one_mul,ENNReal.toReal_ofNat,← Real.sqrt_eq_rpow,
    Real.sq_sqrt measureReal_nonneg]
  simp only [size,disk,Measure.real_def,EuclideanSpace.volume_closedBall]

theorem bessel {ι : Type} [Fintype ι] {u : ι → Plane → ℝ}
    (hu : ∀ i, Trials.Smooth (u i)) (ho : Orthonormal ℝ (fun i => (pair (hu i)).1))
    (K : Body) (r : ℝ) :
    (∑ i, ∫ x in K.pts, (window r (u i) x)^2) ≤ volume.real K.pts * size r := by
  have hw (i) := window_square_integrable (hu i) K r
  have hi : ∀ i ∈ Finset.univ, Integrable (fun x => (window r (u i) x)^2)
      (volume.restrict K.pts) := fun i _ => hw i
  rw [← integral_finsetSum _ hi]
  have hc : IntegrableOn (fun _ => size r) K.pts := integrableOn_const K.compact.measure_ne_top
  rw [← smul_eq_mul,← setIntegral_const]
  apply integral_mono (integrable_finsetSum _ hi) hc
  intro x
  have hb := ho.sum_inner_products_le (probe r x) (s := Finset.univ)
  have eq (i : ι) : inner ℝ (pair (hu i)).1 (probe r x) = window r (u i) x :=
    (real_inner_comm _ _).trans (window_inner (hu i) r x).symm
  simpa only [probe_sq,Real.norm_eq_abs,sq_abs,eq] using hb

end Polygon.Strict
