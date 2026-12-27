import Polygon.SharpTruncateEndpoint
import Polygon.SharpTruncateHeat
import Polygon.SharpTruncateNear
import Polygon.SharpTruncateUniform

/-! # Simultaneous sharpness for finite heat and spectral data
The same pair of nested bodies can defeat both estimates, even if their
measurements are pooled and both bodies must be near the reference. -/
noncomputable section
namespace Polygon
open Capacity Capacity.Dirichlet Sharp.Truncate Filter Topology

variable {n : ℕ} {R : Body} {ι : Type} [Fintype ι]

theorem joint_corner_counterexample (hn : 3 ≤ n) (hR : Regular n R)
    {t : ι → ℝ} (ht : ∀ i, 0 < t i) (J : ℕ) {α ε δ C : ℝ}
    (hα : ((n:ℝ)-2)/(2*n) ≤ α) (hε : 0 < ε) (hδ : 0 < δ) (_hC : 0 < C) :
    ∃ (P K : Body) (d : ℝ), NGon n P ∧ gap P R < ε ∧ gap K R < ε ∧ K.pts ⊆ P.pts ∧
      0 < d ∧ d < δ ∧ Matches P K J d ∧ heatError t P K ≤ d ∧ C * d^α < gap P K := by
  letI : NeZero n := ⟨by omega⟩
  obtain ⟨P,W,V,B,r,i,hP,hp,M,hν⟩ := Corner.sharp_model hn hR hε
  obtain ⟨D⟩ := basis (show P.pts ⊆ P.pts from Set.Subset.refl _)
  obtain ⟨b,hb,hg⟩ := linear_cuts M i
  have hc : V i ∈ P.pts.extremePoints ℝ := by
    rw [M.region_eq]
    exact M.frame.extreme i
  let ν := Corner.exponent W i
  have hn' : 0 < ν := zero_lt_one.trans_le (M.low i)
  have hα' : 1/(2*ν) < α := (corner_critical hn hν).trans_le hα
  have ha : 0 < 2*ν*α - 1 := by
    rw [sub_pos,mul_comm]
    exact (div_lt_iff₀ (by positivity : (0:ℝ) < 2*ν)).mp hα'
  obtain ⟨F,hF,hf⟩ := finite_bound D (sector_decay M D i) hn' J
  obtain ⟨H,hH,hh⟩ := heat_bound D (uniform_decay M D i) t ht
  let A := F+H
  have hA : 0 < A := add_pos hF hH
  have hgood : ∀ᶠ s : ℝ in 𝓝[>] 0,
      ∃ K : Body, gap K R < ε ∧ K.pts ⊆ P.pts ∧ 0 < A*s^(2*ν) ∧ A*s^(2*ν) < δ ∧
        Matches P K J (A*s^(2*ν)) ∧ heatError t P K ≤ A*s^(2*ν) ∧
          C * (A*s^(2*ν))^α < gap P K := by
    filter_upwards [hg,cuts_near hc hp,hf,hh,self_mem_nhdsWithin,
      (decay_limit A (by positivity : 0 < 2*ν)).eventually (eventually_lt_nhds hδ),
      (decay_limit (C * A^α) ha).eventually (eventually_lt_nhds hb)]
      with s hs hnear hfin hheat hpos hsmall hpow
    change 0 < s at hpos
    obtain ⟨K,hK,hgap⟩ := hs
    refine ⟨K,hnear K hK,hK.1,by positivity,hsmall,?_,?_,lt_of_lt_of_le ?_ hgap⟩
    · intro j hj
      exact (hfin K hK j hj).trans (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_right hH.le) (by positivity))
    · exact (hheat K hK).trans (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_left hF.le) (by positivity))
    rw [Real.mul_rpow hA.le (Real.rpow_nonneg hpos.le _), ← Real.rpow_mul hpos.le, ← mul_assoc]
    have h := mul_lt_mul_of_pos_right hpow hpos
    rw [Real.rpow_sub hpos,Real.rpow_one,mul_assoc,div_mul_cancel₀ _ hpos.ne'] at h
    exact h
  obtain ⟨s,K,hK⟩ := hgood.exists
  exact ⟨P,K,A*s^(2*ν),hP,hp,hK⟩

theorem heat_corner_counterexample (hn : 3 ≤ n) (hR : Regular n R)
    {t : ι → ℝ} (ht : ∀ i, 0 < t i) {α ε δ C : ℝ}
    (hα : ((n:ℝ)-2)/(2*n) ≤ α) (hε : 0 < ε) (hδ : 0 < δ) (hC : 0 < C) :
    ∃ P K : Body, NGon n P ∧ gap P R < ε ∧ gap K R < ε ∧ K.pts ⊆ P.pts ∧
      heatError t P K < δ ∧ C * (heatError t P K)^α < gap P K := by
  obtain ⟨P,K,d,hP,hp,hk,hi,_,hd,_,he,hg⟩ :=
    joint_corner_counterexample hn hR ht 0 hα hε hδ hC
  have hn' : (3:ℝ) ≤ n := by exact_mod_cast hn
  have hα' : 0 ≤ α := (div_nonneg (by linarith) (by positivity)).trans hα
  exact ⟨P,K,hP,hp,hk,hi,he.trans_lt hd,(mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (norm_nonneg _) he hα') hC.le).trans_lt hg⟩

theorem heat_corner_obstruction (hn : 3 ≤ n) (hR : Regular n R)
    {t : ι → ℝ} (ht : ∀ i, 0 < t i) {α : ℝ}
    (hα : ((n:ℝ)-2)/(2*n) ≤ α) : ¬ LocalConvexHeat n R t α := by
  rintro ⟨r,C,hr,hC,hs⟩
  obtain ⟨P,K,hP,hp,hk,_,hd,hg⟩ := heat_corner_counterexample hn hR ht hα hr hr hC
  exact hg.not_ge (hs P K hP hp hk _ (norm_nonneg _) hd.le le_rfl)

theorem heat_corner_endpoint (hn : 3 ≤ n) (hR : Regular n R)
    {t : ι → ℝ} (ht : ∀ i, 0 < t i) :
    ¬ LocalConvexHeat n R t (((n:ℝ)-2)/(2*n)) :=
  heat_corner_obstruction hn hR ht le_rfl

end Polygon
