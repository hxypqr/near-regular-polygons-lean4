import Polygon.BridgeGroundHalfDisk
import Polygon.BridgeGroundLead
import Polygon.CapacityQuotient

/-! # Normal derivatives on open sides from the order-one Bessel expansion -/

noncomputable section
namespace Polygon
namespace SideKernel
open Capacity Set Real Filter Topology Contact Tangential CornerRate.Kernel

variable {n : ℕ} [NeZero n] {K : Body} {f : Plane → ℝ} {s ρ : ℝ} {j : ℕ} {i : Fin n}

lemma Extension.normal_derivative (h : Extension K j f) (hn : 3 ≤ n) (hK : Regular n K)
    (i : Fin n) (hs : s ∈ Ioo (0:ℝ) 1) :
    Tendsto (fun y => f (foot i s - y • normal n i) / y) (𝓝[>] (0:ℝ))
      (𝓝 (inward i f s)) := by
  obtain ⟨hp,hp'⟩ := foot_smooth_point hn hK i hs
  have hd := (h.smooth _ hp hp').differentiableAt (by norm_num)
  have hz : f (foot i s) = 0 := h.zero _ ((foot_eq hn hK i (Ioo_subset_Icc_self hs)) ▸
    (Side.point hn hK i s).property)
  have he : HasDerivAt (fun y : ℝ => foot i s - y • normal n i) (-normal n i) 0 := by
    simpa using! ((hasDerivAt_id' (0:ℝ)).smul_const (normal n i)).const_sub (foot i s)
  have hd' : DifferentiableAt ℝ f ((fun y : ℝ => foot i s - y • normal n i) 0) := by simpa using hd
  have hd'' := hd'.hasFDerivAt.comp_hasDerivAt 0 he
  simp only [zero_smul,sub_zero] at hd''
  simpa only [Function.comp_apply,zero_add,zero_smul,sub_zero,hz,smul_eq_mul,div_eq_inv_mul]
    using! hd''.tendsto_slope_zero_right

omit [NeZero n] in
lemma inward_direction (i : Fin n) :
    Bessel.ray (CornerRate.normal i+π/2+π/2) = -normal n i := by
  rw [Corner.Model.ray_identity,show CornerRate.normal i + π/2 + π/2 =
    CornerRate.normal i + π by ring]
  change ray 1 (CornerRate.normal i + π) = -ray 1 (CornerRate.normal i)
  ext k
  fin_cases k <;> simp [ray,cos_add_pi,sin_add_pi]

theorem Extension.hopf (h : Extension K 0 f) (hn : 3 ≤ n) (hK : Regular n K)
    (i : Fin n) (hs : s ∈ Ioo (0:ℝ) 1) : inward i f s ≠ 0 := by
  obtain ⟨ρ,D,h₁⟩ := half_disk hn i hs (eigen K 0)
  let S := D.chart
  have H := h.classical (D.fits hn hK)
  let T := H.sector (eigen_pos K 0).le h₁
  have ha : T.expansion.coeff 1 ≠ 0 := by
    rw [← Dirichlet.leading_eq T,H.leading_eq]
    exact h.amplitude_ne (D.fits hn hK) h₁
  have ht : π/2 ∈ Ioo 0 (π/S.ν) := by
    rw [show S.ν = 1 from rfl,div_one]
    exact ⟨half_pos pi_pos,half_lt_self pi_pos⟩
  obtain ⟨M,hM⟩ := T.uniform_bound
  have hI : Tendsto (fun y => y) (𝓝[>] (0:ℝ)) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hv := T.expansion.value_limit hM D.radius hI
    (show ∀ᶠ y in 𝓝[>] (0:ℝ), 0 < y from self_mem_nhdsWithin) (fun _ => π/2)
  suffices hh : inward i f s = T.expansion.coeff 1 from hh ▸ ha
  apply tendsto_nhds_unique (h.normal_derivative hn hK i hs)
  apply hv.congr'
  filter_upwards [Ioo_mem_nhdsGT (half_pos D.radius)] with y hy
  have he : T.expansion.wave ρ y (π/2) = f (foot i s - y • normal n i) := by
    rw [← T.solution_eq D.radius hy ht]
    refine (H.solution (eigen_pos K 0).le h₁ y _ (Ioo_subset_Icc_self ht)).trans ?_
    change f (foot i s + y • Bessel.ray (CornerRate.normal i+π/2+π/2)) = _
    rw [inward_direction,smul_neg,sub_eq_add_neg]
  rw [← he,Expansion.wave,show T.expansion.ν = 1 from rfl,rpow_one,one_mul,sin_pi_div_two,
    mul_one,mul_div_cancel_left₀ _ hy.1.ne']

lemma Extension.ground (h : Extension K 0 f) (hn : 3 ≤ n) (hK : Regular n K) :
    Ground n K (fun s => (inward (0:Fin n) f s)^2) := by
  intro s hs hs'
  have hi := (side_normal hn hK hs hs').eventually eventually_mem_nhdsWithin
  apply Tendsto.pow _ 2
  apply (h.normal_derivative hn hK (0:Fin n) ⟨hs,hs'⟩).congr'
  filter_upwards [hi] with y hy
  rw [← h.equal hy,Chord.point,foot,zero_add,Chord.forward_eq hn]

end SideKernel
end Polygon
