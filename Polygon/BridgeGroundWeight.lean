import Polygon.BridgeGroundHopf
import Polygon.BridgeGroundActual
import Polygon.BridgeDensity

/-! # The actual ground-state weight on a regular open side -/

noncomputable section
namespace Polygon
namespace SideKernel
open Capacity Set Real Filter Topology Contact

variable {n : ℕ} [NeZero n] {K : Body} {f : Plane → ℝ}

lemma Extension.inward_continuous (h : Extension K 0 f) (hn : 3 ≤ n) (hK : Regular n K)
    (i : Fin n) {s : ℝ} (hs : s ∈ Ioo (0:ℝ) 1) :
    ContinuousAt (inward i f) s := by
  obtain ⟨hp,hp'⟩ := foot_smooth_point hn hK i hs
  have hc := (h.smooth _ hp hp').continuousAt_fderiv (by norm_num)
  have ht : Continuous (foot i) := by unfold foot; fun_prop
  exact (hc.comp ht.continuousAt).clm_apply continuousAt_const

lemma Extension.inward_limit (h : Extension K 0 f) (hn : 3 ≤ n) (hK : Regular n K)
    (i : Fin n) : Tendsto (inward i f) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  obtain ⟨d,_,hd⟩ := h.ground_order hn hK i
  have hp : 0 < (n:ℝ)/(n-2:ℝ)-1 := sub_pos.mpr (corner_order hn)
  have ht := (Real.continuousAt_rpow_const 0 _ (Or.inr hp.le)).continuousWithinAt
    (s:=Ioi (0:ℝ)) |>.tendsto
  rw [Real.zero_rpow hp.ne'] at ht
  have he := hd.mul ht
  rw [mul_zero] at he
  apply he.congr'
  filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
  rw [div_mul_cancel₀ _ (Real.rpow_pos_of_pos hx _).ne']

def groundWeight (n : ℕ) [NeZero n] (K : Body) (s : ℝ) : ℝ :=
  if s = 0 then 0 else (inward (0:Fin n) (extended K 0) s)^2

theorem actual_ground (hn : 3 ≤ n) (hK : Regular n K) :
    Ground n K (groundWeight n K) := by
  intro s hs ht
  rw [groundWeight,if_neg hs.ne']
  exact (extension K 0).ground hn hK s hs ht

theorem actual_weight (hn : 3 ≤ n) (hK : Regular n K) :
    Hinge.Weight (groundWeight n K) := by
  let i : Fin n := 0
  have H := extension K 0
  constructor
  · intro s hs
    by_cases h : s = 0
    · subst s
      have hc : ContinuousWithinAt (groundWeight n K) (Ioi (0:ℝ)) 0 := by
        rw [ContinuousWithinAt,show groundWeight n K 0 = 0 by simp [groundWeight]]
        have ht := (H.inward_limit hn hK i).pow 2
        rw [zero_pow (by decide : 2 ≠ 0)] at ht
        apply ht.congr'
        filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
        rw [groundWeight,if_neg hx.ne']
      apply hc.insert.mono
      intro x hx
      exact hx.1.eq_or_lt.elim (fun he => Or.inl he.symm) (fun hp => Or.inr hp)
    have hp := lt_of_le_of_ne hs.1 (Ne.symm h)
    have ht := (H.inward_continuous hn hK i ⟨hp,by linarith [hs.2]⟩).pow 2
    apply ContinuousAt.continuousWithinAt
    apply ht.congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds hp] with x hx
    rw [groundWeight,if_neg (ne_of_gt hx)]
    rfl
  intro s hs ht
  rw [groundWeight,if_neg hs.ne']
  exact sq_pos_of_ne_zero (H.hopf hn hK 0 ⟨hs,by linarith⟩)

end SideKernel
end Polygon
