import Polygon.CapacityVertex
import Polygon.Capacity

/-! Passing from the local energy lower bound on a removed sector to
the Hausdorff estimate with the first eigenvalue cost. -/
noncomputable section
namespace Polygon.Capacity
open Filter Metric Real
open scoped Topology

variable {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem ground_energy_zero {x y : ℕ → ℕ → ℝ} {z : ℕ → ℝ}
    (P : ∀ i, Pair H V (x i) (y i)) (S : Spectra x y z)
    (h : ∀ i, x i 0 < y i 0) (hs : z 0 < z 1)
    (hD : Tendsto (fun i => ‖(P i).D‖) atTop (𝓝 0)) :
    Tendsto (fun i => (P i).energy 0) atTop (𝓝 0) := by
  have ht := ((S.ylim 0).sub (S.xlim 0)).div (ground_ratio P S h hs hD) one_ne_zero
  rw [sub_self,zero_div] at ht
  apply ht.congr'
  filter_upwards with i
  have hb := sub_pos.mpr (h i)
  have he := ground_pos P S h i
  change (y i 0-x i 0) / ((y i 0-x i 0)/(P i).energy 0) = (P i).energy 0
  field_simp

/-- The local PDE input is a lower bound on the Dirichlet energy in any
removed vertex sector. Here ν is π divided by the interior angle. -/
def Sectors (Q K : ℕ → Body) (E : ℕ → ℝ) (p : ℝ) : Prop :=
  ∃ c ρ : ℝ, 0 < c ∧ 0 < ρ ∧ ρ ≤ 1 ∧
    ∀ᶠ i in atTop, ∀ v ∈ (Q i).pts.extremePoints ℝ, ∃ ν : ℝ, 0 < ν ∧ 2*ν ≤ p ∧
      ∀ r : ℝ, 0 < r → r ≤ ρ → Disjoint (ball v r) (K i).pts →
        c * (∫ s in (0:ℝ)..r, s ^ (2*ν-1)) ≤ E i

theorem Sectors.estimate {n : ℕ} {Q K : ℕ → Body} {E b : ℕ → ℝ} {p : ℝ}
    (H : Sectors Q K E p) (hp : 0 < p)
    (hq : ∀ i, NGon n (Q i)) (hn : ∀ i, (K i).pts ⊆ (Q i).pts)
    (he : ∀ i, 0 < E i) (hb : ∀ i, 0 < b i)
    (hb0 : Tendsto b atTop (𝓝 0)) (hbe : Tendsto (fun i => b i/E i) atTop (𝓝 1)) :
    ∃ M : ℝ, 0 < M ∧ ∀ᶠ i in atTop,
      hausdorffDist (K i).pts (Q i).pts ≤ M * b i ^ (1/p) := by
  obtain ⟨c,ρ,hc,hρ,hρ',hd⟩ := H
  let C := 2*p/c
  have hC : 0 < C := by unfold C; positivity
  have ht := hb0.const_mul C
  rw [mul_zero] at ht
  refine ⟨C^(1/p),by positivity,?_⟩
  filter_upwards [hd,hbe.eventually (lt_mem_nhds (by norm_num : (1:ℝ)/2 < 1)),
    ht.eventually (gt_mem_nhds (rpow_pos_of_pos hρ p))] with i hi hj hk
  let d := hausdorffDist (K i).pts (Q i).pts
  obtain ⟨v,hv,_,hr⟩ := removed_ball (hq i) (hn i)
  obtain ⟨ν,hν,hν',hr'⟩ := hi v hv
  have hbi := hb i
  by_cases hpos : 0 < d
  · have hmin := lt_min hpos hρ
    have he' := hr' _ hmin (min_le_right _ _)
      (hr.mono_left (ball_subset_ball (min_le_left _ _)))
    have h₁ := sector_integral hmin ((min_le_right _ _).trans hρ') hν hν'
    have h₂ : E i ≤ 2*b i := by
      have := (lt_div_iff₀ (he i)).mp hj
      linarith
    have hd' : (min d ρ)^p ≤ C*b i := by
      refine h₁.trans ((mul_le_mul_of_nonneg_left
        ((le_div_iff₀' hc).mpr (he'.trans h₂)) hp.le).trans_eq ?_)
      unfold C
      ring
    have hlt : d < ρ := by
      by_contra! hn'
      rw [min_eq_right hn'] at hd'
      exact hk.not_ge hd'
    rw [min_eq_left hlt.le] at hd'
    have hpow := Real.rpow_le_rpow (by positivity) hd' (by positivity : 0 ≤ p⁻¹)
    rw [Real.rpow_rpow_inv hpos.le hp.ne',Real.mul_rpow hC.le hbi.le,← one_div] at hpow
    exact hpow
  · exact (not_lt.mp hpos).trans (by positivity)

variable {n : ℕ} {R : Body} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : ℕ → Body} {p : ℝ}

theorem vertex_gap (D : Atlas n R E) (hK : Approaches K R)
    (hcont : ∀ {P : ℕ → Body} {K}, Approaches P K →
      ∀ j, Tendsto (fun i => eigen (P i) j) atTop (𝓝 (eigen K j)))
    (h : ∀ i, 0 < loss D.Q (K i)) (hs : eigen R 0 < eigen R 1)
    (P : ∀ i, Pair H V (eigen (D.Q (K i))) (eigen (K i))) (C : CompactInput P)
    (hp : 0 < p) (hc : Sectors (D.Q ∘ K) K (fun i => (P i).energy 0) p) :
    ∃ M : ℝ, 0 < M ∧ ∀ᶠ i in atTop,
      hausdorffDist (K i).pts (D.Q (K i)).pts ≤ M * loss D.Q (K i) ^ (1/p) := by
  have S := spectra D hK hcont
  have hb (i : ℕ) : eigen (D.Q (K i)) 0 < eigen (K i) 0 := sub_pos.mp (h i)
  have ht := (S.ylim 0).sub (S.xlim 0)
  rw [sub_self] at ht
  exact hc.estimate hp (fun i => D.polygon (K i)) (fun i => D.encloses (K i))
    (ground_pos P S hb) h ht (ground_ratio P S hb hs C.op_zero)

end Polygon.Capacity
