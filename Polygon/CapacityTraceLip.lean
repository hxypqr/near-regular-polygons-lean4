import Polygon.CapacitySections
import Polygon.CapacityReflected

/-! Lipschitz extension of the physical trace. The bounds are allowed
to depend on the individual body at this step. -/
noncomputable section
namespace Polygon.Capacity.Side
open Set Metric Filter
open scoped Topology NNReal

lemma Sections.local_control {K : ℕ → Set (ℝ × ℝ)} (h : Sections K)
    {r d : ℝ} (hr : 0 < r) (hre : r < edge) (hd : 0 < d) :
    ∀ᶠ i in atTop, (∀ x ∈ ball edge r, height (K i) x ∈ Icc 0 d) ∧
      ∃ M : ℝ, 0 ≤ M ∧ Controlled (height (K i)) r M := by
  obtain ⟨R,hrR,hR⟩ := exists_between hre
  have hR' := hr.trans hrR
  have ha : 0 < edge-R := sub_pos.mpr hR
  have hb : edge+R < 1 := by unfold edge at hR ⊢; linarith
  have hs : ball edge R ⊆ Icc (edge-R) (edge+R) := by
    rw [Real.ball_eq_Ioo]
    exact Ioo_subset_Icc_self
  filter_upwards [h.across ha (by linarith) hb hd,h.contact.interior R hR' hR] with i hi hc
  have hj (x : ℝ) (hx : x ∈ ball edge R) : height (K i) x ∈ Icc 0 d :=
    ⟨(hi _ (hs hx)).2.1,(hi _ (hs hx)).2.2.le⟩
  have hm (x : ℝ) (hx : x ∈ ball edge R) : |height (K i) x| ≤ d := by
    rw [abs_of_nonneg (hj _ hx).1]
    exact (hj _ hx).2
  let M := (2*d/(R-r)).toNNReal
  have hL : LipschitzOnWith M (height (K i)) (ball edge r) := by
    have hl := (hc.1.subset hs (convex_ball _ _)).lipschitzOnWith_of_abs_le
      (sub_pos.mpr hrR) hm
    rwa [sub_sub_cancel] at hl
  have hsub := ball_subset_ball hrR.le (x := edge)
  refine ⟨fun x hx => hj x (hsub hx),max d (M:ℝ),hd.le.trans (le_max_left ..),
    fun x hx => (hm x (hsub hx)).trans (le_max_left ..),?_⟩
  intro x hx y hy
  rw [← Real.dist_eq]
  exact (hL.dist_le_mul x hx y hy).trans (mul_le_mul_of_nonneg_right (le_max_right ..) dist_nonneg)

lemma Sections.extend_trace {K : ℕ → Set (ℝ × ℝ)} (h : Sections K)
    {r d L : ℝ} (hr : 0 < r) (hre : r < edge) (hd : 0 < d) (hL : d ≤ L) :
    ∀ᶠ i in atTop, ∀ U : ℝ → ℝ → ℝ, Reflected U r d L →
      ∃ (z : ℝ → ℝ) (D : ℝ≥0), LipschitzWith D z ∧
        EqOn z (Side.trace U (height (K i))) (ball edge r) := by
  filter_upwards [h.local_control hr hre hd] with i hi
  intro U hU
  obtain ⟨hh,M,hM,hf⟩ := hi
  have ht := hU.control (hd.le.trans hL) hM hf hh
  have hl : LipschitzOnWith (2*L*M).toNNReal (Side.trace U (height (K i))) (ball edge r) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    rw [Real.dist_eq]
    exact (ht.2 _ hx _ hy).trans (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal _) dist_nonneg)
  obtain ⟨z,hz,he⟩ := hl.extend_real
  exact ⟨z,_,hz,he.symm⟩

end Polygon.Capacity.Side
