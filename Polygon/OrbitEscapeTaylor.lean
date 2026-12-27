import Polygon.OrbitActualImages

noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Real Filter Topology MeasureTheory Set Tail Tail.Fan OrbitMark OrbitFactor
open Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window Cone
open Cone.Slab.Slice Metric
open scoped ContDiff Classical

variable {N : ℕ} [NeZero N] {R : Body} {hn : 3 ≤ N} {hR : Regular N R}
    {L r d : ℝ} {P : Subdivision hn hR L}
    {C D : Cutoff} {Y : Mesh P} {S : Window.Schedule (P.n+1)} {w : Y.SlotWord S}
    {i : Fin (S.degree+1)} {Z : Slab}
    {X : Fin (S.degree+1) → Plane} {l : Fin (S.degree+1) → Beam.Image}
    {J : Finset (Fin (S.degree+1))}

/-! Uniform scalar Taylor jets for moving gates. Their support stays inside
the original spatial support, and the approximation is uniform in space. -/
namespace Escape

def derivative (f : ℝ × Plane → ℂ) (n : ℕ) (y : ℝ × Plane) :=
  iteratedDeriv n (fun t => f (t,y.2)) y.1

theorem smooth {f : ℝ × Plane → ℂ} (hf : ContDiff ℝ ∞ f) (n : ℕ) :
    ContDiff ℝ ∞ (derivative f n) := by
  induction n with
  | zero =>
    have he : derivative f 0 = f := by funext y; simp [derivative]
    rwa [he]
  | succ n ih =>
    let g := fun y : ℝ × Plane => fun t : ℝ => derivative f n (t,y.2)
    have hg : ContDiff ℝ ∞ (Function.uncurry g) :=
      ih.comp (f:=fun y : (ℝ × Plane) × ℝ => (y.2,y.1.2)) (by fun_prop)
    have he : derivative f (n+1) = fun y => fderiv ℝ (g y) y.1 1 := by
      funext y
      unfold derivative
      rw [iteratedDeriv_succ]
      rfl
    rw [he]
    exact hg.fderiv_apply contDiff_fst contDiff_const (by simp)

theorem expand {f : ℝ × Plane → ℂ} (hf : ContDiff ℝ ∞ f)
    {K : Set Plane} (hK : IsCompact K)
    (hu : ∀ᶠ t in 𝓝 (0:ℝ), Function.support (fun v => f (t,v)) ⊆ K)
    (n : ℕ) :
    ∃ (a : ℕ → Plane → ℂ) (M : ℝ), 0 ≤ M ∧
      (∀ j, ContDiff ℝ ∞ (a j) ∧ Function.support (a j) ⊆ K) ∧
      ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ s ∈ Icc (0:ℝ) 1, ∀ v,
        ‖f (h*s,v) - ∑ j ∈ Finset.range (n+1), ((h*s:ℝ):ℂ)^j * a j v‖ ≤ M*h^(n+1) := by
  let g := fun v : Plane => fun t : ℝ => f (t,v)
  have hg (v) : ContDiff ℝ ∞ (g v) :=
    hf.comp (f:=fun t => (t,v)) (by fun_prop)
  let a := fun j : ℕ => fun v : Plane => ((j.factorial:ℝ):ℂ)⁻¹ * derivative f j (0,v)
  have ha (j) : ContDiff ℝ ∞ (a j) ∧ Function.support (a j) ⊆ K := by
    refine ⟨contDiff_const.mul ((smooth hf j).comp (f:=fun v => (0,v)) (by fun_prop)),?_⟩
    intro v hv
    by_contra hn
    have hz : g v =ᶠ[𝓝 0] fun _ => 0 := by
      filter_upwards [hu] with t ht using by_contra fun h => hn (ht h)
    have he : derivative f j (0,v) = 0 := (hz.iteratedDeriv_eq j).trans (by simp)
    exact hv (by simp [a,he])
  obtain ⟨B,hB⟩ := (isCompact_Icc.prod hK).exists_bound_of_continuousOn
    ((smooth hf (n+1)).continuous.continuousOn (s:=Icc (0:ℝ) 1 ×ˢ K))
  refine ⟨a,|B| / n.factorial,by positivity,ha,?_⟩
  obtain ⟨δ,hδ,hv⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hu
  filter_upwards [self_mem_nhdsWithin,
    (eventually_le_nhds (lt_min hδ zero_lt_one)).filter_mono nhdsWithin_le_nhds]
    with h (hh : 0 < h) h₁ s hs v
  have ht : 0 ≤ h*s := mul_nonneg hh.le hs.1
  have ht' : h*s ≤ h := mul_le_of_le_one_right hh.le hs.2
  by_cases hmem : v ∈ K
  · have he (j : ℕ) (t : ℝ) (h : t ∈ Icc (0:ℝ) 1) :
        iteratedDerivWithin j (g v) (Icc 0 1) t = derivative f j (t,v) :=
      iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc zero_lt_one)
        (((hg v).of_le (by exact WithTop.coe_le_coe.mpr le_top : (j:WithTop ℕ∞) ≤ ∞)).contDiffAt) h
    have hp := taylor_mean_remainder_bound (n:=n) (C:=|B|) zero_le_one
      ((hg v).of_le (by exact WithTop.coe_le_coe.mpr le_top)).contDiffOn ⟨ht,ht'.trans (le_min_iff.mp h₁).2⟩
      (fun t h => by rw [he (n+1) t h]; exact (hB (t,v) ⟨h,hmem⟩).trans (le_abs_self _))
    rw [taylor_within_apply,sub_zero] at hp
    have hsum : (∑ j ∈ Finset.range (n+1), ((h*s:ℝ):ℂ)^j * a j v) =
        ∑ j ∈ Finset.range (n+1), ((j.factorial:ℝ)⁻¹ * (h*s)^j) •
          iteratedDerivWithin j (g v) (Icc 0 1) 0 := by
      apply Finset.sum_congr rfl
      intro j _
      rw [he j _ (left_mem_Icc.mpr zero_le_one),Complex.real_smul]
      simp only [a,Complex.ofReal_mul,Complex.ofReal_inv,Complex.ofReal_pow]
      ring
    rw [hsum]
    refine hp.trans ?_
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ ht ht' _) (abs_nonneg _)) (by positivity)
  · have hs₀ := hv (show h*s ∈ closedBall (0:ℝ) δ by
      rw [mem_closedBall,dist_zero_right,Real.norm_of_nonneg ht]
      exact ht'.trans (le_min_iff.mp h₁).1)
    have hz : f (h*s,v) = 0 := by_contra fun h => hmem (hs₀ h)
    have hz' (j) : a j v = 0 := by_contra fun h => hmem ((ha j).2 h)
    simp only [hz,hz',mul_zero,Finset.sum_const_zero,sub_zero,norm_zero]
    positivity

end Escape
end Polygon.Transfer.NormalForm.Sectors
