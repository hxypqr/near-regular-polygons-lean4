import Polygon.BridgeGroundOrientation
import Polygon.BridgeGroundSector

/-! # Exact leading order at the vertices of the regular reference polygon -/

noncomputable section
namespace Polygon
namespace SideKernel
open Capacity Set Real Filter Topology Contact CornerRate.Kernel

variable {n : ℕ} [NeZero n] {K : Body} {f : Plane → ℝ} {q : ℝ → ℝ} {ρ : ℝ} {j : ℕ}

lemma Extension.order (h : Extension K j f) (M : RegularModel n K ρ)
    (h₁ : eigen K j * ρ^2 ≤ 1) (i : Fin n) :
    Tendsto (fun s => inward i f s / s^((n:ℝ)/(n-2:ℝ)-1)) (𝓝[>] (0:ℝ))
      (𝓝 ((M.chart i).ν * (M.chart i).amplitude f (eigen K j))) := by
  have ht := (h.classical (M.fits i)).side_limit (eigen_pos K j).le h₁
  rw [chart_derivative] at ht
  simpa only [chart_order] using ht

theorem Extension.ground_order (h : Extension K 0 f) (hn : 3 ≤ n) (hK : Regular n K) :
    ∀ i : Fin n, ∃ d : ℝ, d ≠ 0 ∧
      Tendsto (fun s => inward i f s / s^((n:ℝ)/(n-2:ℝ)-1)) (𝓝[>] (0:ℝ)) (𝓝 d) := by
  obtain ⟨ρ,M,h₁⟩ := regular_sector hn hK 0
  intro i
  exact ⟨_,mul_ne_zero (zero_lt_one.trans_le (M.chart i).low).ne'
    (h.amplitude_ne (M.fits i) h₁),h.order M h₁ i⟩

lemma Extension.normal_limit (h : Extension K j f) (M : RegularModel n K ρ)
    (hK : Regular n K) {s : ℝ} (hs : 0 < s) (hr : s < ρ) (hs' : s < 1) :
    Tendsto (fun y => pointMode K j (Chord.point n s y) / y) (𝓝[>] (0:ℝ))
      (𝓝 (inward (0:Fin n) f s)) := by
  let S := M.chart 0
  let p := S.vertex + s • Bessel.ray S.β
  let v := Bessel.tangent S.β
  have hc := h.classical (M.fits 0)
  have hd : DifferentiableAt ℝ f p := (hc.side_smooth ⟨hs,hr⟩).differentiableAt (by norm_num)
  have he : HasDerivAt (fun y : ℝ => p + y • v) v 0 := by
    simpa using! ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add p
  have hx : HasDerivAt (fun y : ℝ => f (p+y • v)) (inward (0:Fin n) f s) 0 := by
    have hd' : DifferentiableAt ℝ f ((fun y : ℝ => p+y • v) 0) := by simpa using hd
    rw [← chart_derivative M]
    simpa only [zero_smul,add_zero] using! hd'.hasFDerivAt.comp_hasDerivAt 0 he
  have hz : f p = 0 := hc.side_zero ⟨hs,hr⟩
  have hi := (side_normal M.three hK hs hs').eventually (eventually_mem_nhdsWithin)
  refine hx.tendsto_slope_zero_right.congr' ?_
  filter_upwards [hi] with y hy
  rw [← h.equal hy,chart_chord M]
  simp only [zero_add,zero_smul,add_zero,hz,sub_zero,smul_eq_mul,div_eq_inv_mul]
  rfl

theorem Extension.square (h : Extension K 0 f) (hn : 3 ≤ n) (hK : Regular n K)
    (ground : Ground n K q) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), q s = (inward (0:Fin n) f s)^2 := by
  obtain ⟨ρ,M,_⟩ := regular_sector hn hK 0
  filter_upwards [Ioo_mem_nhdsGT M.radius,Ioo_mem_nhdsGT zero_lt_one] with s hr hs
  exact tendsto_nhds_unique (ground s hs.1 hs.2)
    ((h.normal_limit M hK hs.1 hr.2 hs.2).pow 2)

theorem Extension.lead (h : Extension K 0 f) (hn : 3 ≤ n) (hK : Regular n K)
    (ground : Ground n K q) :
    ∃ (σ : ℝ → ℝ) (d : ℝ), d ≠ 0 ∧
      (∀ᶠ s in 𝓝[>] (0:ℝ), q s = (σ s)^2) ∧
      Tendsto (fun s => σ s / s^((n:ℝ)/(n-2:ℝ)-1)) (𝓝[>] (0:ℝ)) (𝓝 d) := by
  obtain ⟨d,hd,ht⟩ := h.ground_order hn hK 0
  exact ⟨_,d,hd,h.square hn hK ground,ht⟩

end SideKernel
end Polygon
