import Polygon.SimpleBase
import Polygon.StrictRellich

/-! # A zero-mean test from every two-dimensional trial space -/

noncomputable section
namespace Polygon
namespace Strict
open MeasureTheory Set Filter Topology Module
open scoped ENNReal

/-- Integrating over the interior is a continuous linear functional on L². -/
def bodyIndicator (K : Body) : Scalar :=
  indicatorConstLp 2 (isOpen_interior (s:=K.pts)).measurableSet
    (measure_lt_top_of_subset interior_subset K.compact.measure_ne_top).ne 1

theorem bodyIndicator_inner (K : Body) (z : Scalar) :
    inner ℝ (bodyIndicator K) z = ∫ x in interior K.pts, z x := by
  unfold bodyIndicator
  rw [L2.inner_indicatorConstLp_eq_setIntegral_inner]
  simp

variable {K : Body}

theorem zero_mean_test {b : ℝ} (hb : admissible K 1 b) :
    ∃ z ∈ tests K, ‖z.1‖ = 1 ∧ ‖z.2‖^2 ≤ b ∧ inner ℝ (bodyIndicator K) z.1 = 0 := by
  obtain ⟨V,hfin,hd,hV⟩ := hb
  have hs (u : V) : Trials.Smooth u.val :=
    ⟨(hV u u.property).1,(hV u u.property).2.1⟩
  let F : V →ₗ[ℝ] ℝ := {
    toFun := fun u => inner ℝ (bodyIndicator K) (pair (hs u)).1
    map_add' := fun u v => by
      rw [pair_add (hs u) (hs v) (hs (u+v)),Prod.fst_add,inner_add_right]
    map_smul' := fun c u => by
      change inner ℝ (bodyIndicator K) (pair ((hs u).scale c)).1 = _
      rw [pair_smul,Prod.smul_fst,inner_smul_right]
      rfl }
  have hp : 0 < finrank ℝ (LinearMap.ker F) := by
    have h₁ := F.finrank_range_add_finrank_ker
    have h₂ : finrank ℝ (LinearMap.range F) ≤ 1 := by
      simpa using (LinearMap.range F).finrank_le
    omega
  haveI : Nontrivial (LinearMap.ker F) := Module.finrank_pos_iff.mp hp
  obtain ⟨w,hw⟩ := exists_ne (0 : LinearMap.ker F)
  let u := w.val
  have hu : u.val ≠ 0 := fun h => hw (Subtype.ext (Subtype.ext h))
  obtain ⟨y,hy⟩ := Function.ne_iff.mp hu
  have hm : 0 < Trials.mass u.val := integral_pos_of_integrable_nonneg_nonzero
    ((hs u).cd.continuous.pow 2) (hs u).mass_int (fun _ => sq_nonneg _) (x:=y) (pow_ne_zero _ hy)
  let v := pair (hs u)
  have hv : v ∈ tests K := ⟨_,hs u,(hV u u.property).2.2.1,rfl⟩
  have hz : inner ℝ (bodyIndicator K) v.1 = 0 := w.property
  have hn : 0 < ‖v.1‖ := by
    rw [← pair_mass (hs u)] at hm
    change 0 < ‖v.1‖^2 at hm
    exact lt_of_le_of_ne (norm_nonneg _) (fun heq => by rw [← heq] at hm; norm_num at hm)
  refine ⟨‖v.1‖⁻¹ • v,(tests K).smul_mem _ hv,?_,?_,?_⟩
  · change ‖‖v.1‖⁻¹ • v.1‖ = 1
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hn),inv_mul_cancel₀ hn.ne']
  · change ‖‖v.1‖⁻¹ • v.2‖^2 ≤ b
    rw [norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,inv_pow,inv_mul_le_iff₀ (by positivity)]
    unfold v
    rw [pair_mass,pair_energy,mul_comm]
    exact (hV u u.property).2.2.2
  · change inner ℝ (bodyIndicator K) (‖v.1‖⁻¹ • v.1) = 0
    rw [inner_smul_right,hz,mul_zero]

theorem zero_mean_seq (he : eigen K 0 = eigen K 1) :
    ∃ w : ℕ → Pair, (∀ i, w i ∈ tests K) ∧ (∀ i, ‖(w i).1‖ = 1) ∧
      (∀ i, ‖(w i).2‖^2 ≤ eigen K 0 + (step i)^2) ∧
      (∀ i, inner ℝ (bodyIndicator K) (w i).1 = 0) := by
  have h (i : ℕ) : ∃ w ∈ tests K, ‖w.1‖ = 1 ∧
      ‖w.2‖^2 ≤ eigen K 0 + (step i)^2 ∧ inner ℝ (bodyIndicator K) w.1 = 0 := by
    obtain ⟨b,hb,hl⟩ := exists_lt_of_csInf_lt
      (show {b | admissible K 1 b}.Nonempty from Trials.exists_admissible K 1)
      (show eigen K 1 < eigen K 0 + (step i)^2 by
        rw [he]; exact lt_add_of_pos_right _ (sq_pos_of_pos (step_pos i)))
    obtain ⟨w,hw,hn,he',hz⟩ := zero_mean_test hb
    exact ⟨w,hw,hn,he'.trans hl.le,hz⟩
  choose w hw hn he' hz using h
  exact ⟨w,hw,hn,he',hz⟩

end Strict
end Polygon
