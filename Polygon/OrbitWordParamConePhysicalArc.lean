import Polygon.OrbitWordParamConeIntegrated

/-! # Critical physical comparison along an actual moving family of polygons -/

noncomputable section
namespace Polygon.Transfer.NormalForm.Cone
open Real Filter Topology MeasureTheory Set CornerRate Hexagon.Packet
open scoped ContDiff

variable {r s h p T w ψ a b : ℝ}


open OrbitMark OrbitFactor Sectors Tail.Fan
namespace Slab
variable {n m : ℕ} [NeZero n] (D : Circuit n (m+1)) {R : Body} {s : Arms m}

/-- The positive widths can be arbitrarily small. Neither the physical slabs
nor the spatial cutoff, nor the delay gates, depend on the requested order.
The support is fixed in the local coordinates of the marked polygon. -/
theorem arc (hn : 5 ≤ n) (hR : Regular n R) (hd : inward D) (hs : D.Cuts s)
    {ρ ε : ℝ} (hρ : 0 < ρ) (hε : 0 < ε) :
    ∃ (W : Fin (m+1) → Local) (b : V m → ℂ),
      (∀ i, duration D s i - ρ < (W i).W.lo ∧ (W i).W.hi < duration D s i + ρ) ∧
      ContDiff ℝ ∞ b ∧ HasCompactSupport b ∧ (∀ᶠ u in 𝓝 0, b u = 1) ∧
      ∀ j : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ x : space n,
      ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ t ∈ Icc (0:ℝ) 1, ∀ p : ℝ, ε ≤ p →
        ∀ Y : Anchored D (h • t • x) s p, ∀ a : V m → ℂ,
        IntegrableOn a (Y.g '' Y.U) → (∀ u, a u ≠ 0 → b u ≠ 0) →
        ‖actualIntegral D W (h • t • x) Y a h -
           siteIntegral D (h • t • x) (fun i => (W i).g) Y a h‖ ≤
          (∫ u in Y.g '' Y.U, ‖a u‖) * (C*h^j) := by
  obtain ⟨W,b,hW,hb,hk,he,hv⟩ := spatial D hn hR hd hs hρ hε
  refine ⟨W,b,hW,hb,hk,he,fun j => ?_⟩
  obtain ⟨C,hC,hc⟩ := integral_bound D W (half_pos hε) j
  refine ⟨C,hC,fun x => ?_⟩
  have h₃ : 3 ≤ n := by omega
  filter_upwards [along_arc x hv,along_arc x (normal_data h₃ hR),self_mem_nhdsWithin,
    (eventually_lt_nhds (zero_lt_one : (0:ℝ) < 1)).filter_mono nhdsWithin_le_nhds]
    with h hu hh hp hl t ht p hεp Y a ha hm
  refine hc (hh t ht) Y a ha (fun u hu' => ?_) h hp hl.le
  have he := hu t ht u (hm _ hu')
  exact ⟨he.1,he.2 p hεp⟩

end Slab


end Polygon.Transfer.NormalForm.Cone
