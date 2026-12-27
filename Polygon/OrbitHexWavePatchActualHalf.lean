import Polygon.OrbitHexWavePatchHalf

/-! Comparison of the true moving hexagon wave trace with powers of
actual band-limited half-waves on fixed-label corner models. The error
is taken before the final global trace and costs O(h³) in norm. -/
noncomputable section
namespace Polygon.Hexagon.Packet.Spectral.Charts
open Real Filter Topology MeasureTheory Set Tail Tail.Fan Transfer OrbitMark OrbitFactor

theorem half_reduction {B : Body} (hn : 3 ≤ 6) (hR : Regular 6 B)
    {C : Cutoff} (hc : Away C) (L : ℝ) :
    ∃ (D : Cutoff) (_H : Surrounds D C) (ρ t : ℝ) (n : ℕ) (A : Layout),
      0 < ρ ∧ |t| < ρ ∧ 0 < n ∧ (n:ℝ)*t = L ∧
      ∀ x : space 6, ∃ Q : ℝ → ℝ → Fin A.count → Body,
        (∀ᶠ h in 𝓝[>] (0:ℝ), ∀ s ∈ Set.Icc (0:ℝ) 1, ∀ i,
          (Q h s i).pts = corner (displaced (h • s • x)) (A.edge i) (A.c i) (3*ρ)) ∧
        Residual hn hR C x (fun h s => raw hn hR C L h (s • x) -
          bandTrace (moving hn hR x h s) C h
            (restrictTo (moving hn hR x h s) (A.half (Q h s) D h t) ^ n)) := by
  classical
  obtain ⟨D,H⟩ := surrounds hc
  obtain ⟨ρ,hρ,A,hP⟩ := moving_layout hn hR
  obtain ⟨n,hn'⟩ := exists_nat_gt (|L|/ρ)
  have h₀ : 0 < (n:ℝ) := (div_nonneg (abs_nonneg _) hρ.le).trans_lt hn'
  let t := L / n
  have ht : |t| < ρ := by
    rw [show t = L / (n:ℝ) from rfl,abs_div,abs_of_pos h₀,div_lt_iff₀ h₀,mul_comm]
    exact (div_lt_iff₀ hρ).mp hn'
  have he : (n:ℝ)*t = L := mul_div_cancel₀ _ h₀.ne'
  refine ⟨D,H,ρ,t,n,A,hρ,ht,by exact_mod_cast h₀,he,fun x => ?_⟩
  obtain ⟨M,hM,hb⟩ := A.rapid H.away hρ 3
  let K := moving hn hR x
  let v := fun h s : ℝ => displaced (h • s • x)
  let Q := fun h s => if hv : A.Valid (K h s) (v h s) ρ then (hb _ _ hv).choose
    else fun _ => K h s
  refine ⟨Q,?_,M*3^n,?_⟩
  · filter_upwards [hP x] with h hp s hs
    have hv : A.Valid (K h s) (v h s) ρ := hp s hs
    unfold Q
    rw [dif_pos hv]
    exact (hb _ _ hv).choose_spec.1
  have hz : Tendsto (fun h : ℝ => M*h^3) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous (fun h : ℝ => M * h ^ 3) := by fun_prop
    simpa using (hc.continuousWithinAt (x:=0) (s:=Set.Ioi 0)).tendsto
  filter_upwards [hP x,self_mem_nhdsWithin,hz.eventually (eventually_lt_nhds zero_lt_one)]
    with h hp hh hu s hs
  change 0 < h at hh
  let F := nested (K h s) D h t
  let G := restrictTo (K h s) (A.half (Q h s) D h t)
  have hg : ‖F-G‖ ≤ M*h^3 := by
    have hv : A.Valid (K h s) (v h s) ρ := hp s hs
    unfold G Q
    rw [dif_pos hv]
    exact (restrictTo_difference _ _ _).trans ((hb _ _ hv).choose_spec.2 h t hh ht)
  refine ⟨F^n-G^n,?_,?_⟩
  · rw [mul_right_comm M]
    exact power_estimate (by positivity) hu.le (H.nested_bound _ _ _) hg n
  have h₁ := H.resolve (K h s) h (List.replicate n (singleStep t))
  rw [repeat_roll,repeat_time,he] at h₁
  rw [bandTrace_sub (K h s) C hh,physical_trace]
  have h₂ : bandTrace (K h s) C h (F ^ n) =
      bandTrace (K h s) C h (Spectral.U (K h s) L) := by
    unfold F bandTrace
    rw [h₁]
  rw [h₂]
  rfl

end Polygon.Hexagon.Packet.Spectral.Charts
