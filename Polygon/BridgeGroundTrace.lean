import Polygon.BridgeGroundActual
import Polygon.BridgeGroundHalfDisk
import Polygon.BridgeGroundRays

/-! # All canonical mode quotients have full limits from the interior -/

noncomputable section
namespace Polygon
namespace SideKernel
open Capacity Clusters Set Real Filter Topology Contact CornerRate.Kernel

variable {n : ℕ} [NeZero n] {K : Body} {f w : Plane → ℝ} {j : ℕ}

lemma boundary_sector (hn : 3 ≤ n) (hK : Regular n K) (p : Boundary K) (j : ℕ) :
    ∃ S : Bessel.Chart, S.vertex = p.val ∧ Corner.Fits K S ∧ Rays K S ∧
      eigen K j * S.ρ^2 ≤ 1 := by
  have hv (i : Fin n) (he : p.val = vertex n i) :
      ∃ S : Bessel.Chart, S.vertex = p.val ∧ Corner.Fits K S ∧ Rays K S ∧
        eigen K j * S.ρ^2 ≤ 1 := by
    obtain ⟨ρ,M,hρ⟩ := regular_sector hn hK j
    exact ⟨M.chart i,he.symm,M.fits i,fun _ hx => M.polar hx i,hρ⟩
  obtain ⟨i,s,hs,hp⟩ := Side.point_cover hn hK p
  have he : p.val = foot i s := (congrArg Subtype.val hp.symm).trans (foot_eq hn hK i hs)
  rcases hs.1.eq_or_lt with hs₀|hs₀
  · exact hv i (by simpa [← hs₀,foot] using he)
  rcases hs.2.eq_or_lt with hs₁|hs₁
  · exact hv (i+1) (by rw [he,hs₁,foot,one_smul,add_sub_cancel])
  obtain ⟨ρ,D,hρ⟩ := half_disk hn i ⟨hs₀,hs₁⟩ (eigen K j)
  exact ⟨D.chart,he.symm,D.fits hn hK,fun _ hx => D.polar hn hK hx,hρ⟩

lemma ratio_exists (hn : 3 ≤ n) (hK : Regular n K) (j : ℕ) (p : Boundary K) :
    ∃ a : ℝ, Tendsto (fun x => pointMode K j x / pointMode K 0 x)
      (𝓝[interior K.pts] p.val) (𝓝 a) := by
  obtain ⟨S,he,hs,hr,h₁⟩ := boundary_sector hn hK p j
  have h₂ : eigen K 0 * S.ρ^2 ≤ 1 :=
    (mul_le_mul_of_nonneg_right (eigen_ordered K (Nat.zero_le _)) (sq_nonneg _)).trans h₁
  rw [← he]
  exact ⟨_,(extension K j).ratio (extension K 0) hs hr h₁ h₂⟩

def canonical (hn : 3 ≤ n) (hK : Regular n K) (j : ℕ) (p : Boundary K) : ℝ :=
  (ratio_exists hn hK j p).choose

theorem canonical_traces (hn : 3 ≤ n) (hK : Regular n K) : Traces K (canonical hn hK) :=
  fun j p => (ratio_exists hn hK j p).choose_spec

end SideKernel
end Polygon
