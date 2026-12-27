import Polygon.OrbitTransferLength

/-! A derivative loss on the spectral test itself suffices for
the interpolation step after the stationary profile is subtracted. -/
noncomputable section
namespace Polygon
namespace Transfer
open Real Filter Topology Finset Module Wave Metric
open scoped ContDiff

lemma subtract_smooth {f : ℝ → ℝ → ℝ} {g : ℝ → ℝ} {p : ℝ}
    (hp : 0 ≤ p) (hf : Loss p f) (hg : ContDiff ℝ ∞ g) :
    Loss p (fun h => f h - g) := by
  intro j
  obtain ⟨A,hA⟩ := hf j
  have hc := hg.continuous_iteratedDeriv (j+1) (WithTop.coe_le_coe.mpr le_top)
  obtain ⟨B,hB⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_bound_of_continuousOn
    hc.continuousOn
  have hg' : ContDiff ℝ ((j:WithTop ℕ∞)+1) g := by
    simpa only [Nat.cast_succ] using contDiff_infty.mp hg (j+1)
  refine ⟨A+|B|,?_⟩
  filter_upwards [hA,self_mem_nhdsWithin,
    (show ∀ᶠ h in 𝓝[>] (0:ℝ), h < 1 from
      (eventually_lt_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds)] with h ha hh hu
  change 0 < h at hh
  have hk : 1 ≤ h^(-p) := by
    simpa using Real.rpow_le_rpow_of_exponent_ge hh hu.le (neg_nonpos.mpr hp)
  refine ⟨ha.1.sub hg'.contDiffOn,fun s hs => ?_⟩
  have h₁ : ContDiffWithinAt ℝ ((j+1:ℕ) : WithTop ℕ∞) (f h) (Set.Icc 0 1) s := by
    simpa only [Nat.cast_succ] using ha.1 s hs
  have h₂ := (contDiff_infty.mp hg (j+1)).contDiffAt (x := s)
  rw [iteratedDerivWithin_sub hs (uniqueDiffOn_Icc zero_lt_one)
      h₁ h₂.contDiffWithinAt,
    iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc zero_lt_one) h₂ hs,add_mul]
  exact (norm_sub_le _ _).trans (add_le_add (ha.2 s hs)
    ((hB s hs).trans ((le_abs_self B).trans
      (le_mul_of_one_le_right (abs_nonneg B) hk))))

end Transfer
end Polygon
