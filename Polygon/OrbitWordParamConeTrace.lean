import Polygon.OrbitWordParamConeLayout

/-! # Reduction of any positive-order marked trace to fixed capped sector half waves -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Real Filter Topology MeasureTheory Set Tail Tail.Fan OrbitMark OrbitFactor
open Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Charts

variable {N k r : ℕ} [NeZero N] [NeZero r] {R : Body} {C : Cutoff}

def localTrace (hn : 3 ≤ N) (hR : Regular N R) (C : Cutoff)
    (A : Layout N) (D : Cutoff) (t : ℝ) (n : ℕ) (x : space N)
    (Q : ℝ → ℝ → Fin A.count → Body) (h s : ℝ) :=
  bandTrace (domain hn hR x h s) C h
    (restrictTo (domain hn hR x h s) (A.half (Q h s) D h t) ^ n)

theorem physical (hn : 3 ≤ N) (hR : Regular N R) (hc : Away C)
    (B : CircuitFamily N r k) (h s : ℝ) (x : space N) :
    B.unscaled C hn hR h (s • x) =
      bandTrace (domain hn hR x h s) (adjusted B hc) h
        (Hexagon.Packet.Spectral.U (domain hn hR x h s) B.L) := by
  rw [bandTrace_U]
  unfold CircuitFamily.unscaled
  apply tsum_congr
  intro j
  rw [Hexagon.Packet.kernel,adjusted_chi]
  rfl

/-- The geometry, the masks, the step size, the number of steps and
the extended frequency cutoff are all fixed independently of the arc. -/
theorem half_reduction (hN : 5 ≤ N) (hn : 3 ≤ N) (hR : Regular N R)
    (hc : Away C) (B : CircuitFamily N r k) :
    ∃ (D : Cutoff) (_H : Surrounds D (adjusted B hc)) (ρ t : ℝ) (n : ℕ) (A : Layout N),
      0 < ρ ∧ |t| < ρ ∧ 0 < n ∧ (n:ℝ)*t = B.L ∧
      ∀ x : space N, ∃ Q : ℝ → ℝ → Fin A.count → Body,
        (∀ᶠ h in 𝓝[>] (0:ℝ), ∀ s ∈ Set.Icc (0:ℝ) 1, ∀ i,
          (Q h s i).pts = corner (displaced (h • s • x)) (A.edge i) (A.c i) (3*ρ)) ∧
        OperatorError hn hR (adjusted B hc) x (target r)
          (fun h s => B.unscaled C hn hR h (s • x) -
            localTrace hn hR (adjusted B hc) A D t n x Q h s) := by
  classical
  obtain ⟨D,H⟩ := surrounds (adjusted_away B hc)
  obtain ⟨ρ,hρ,A,hP⟩ := moving_layout hN hn hR
  obtain ⟨n,hn'⟩ := exists_nat_gt (|B.L|/ρ)
  have h₀ : 0 < (n:ℝ) := (div_nonneg (abs_nonneg _) hρ.le).trans_lt hn'
  let t := B.L / n
  have ht : |t| < ρ := by
    rw [show t = B.L / (n:ℝ) from rfl,abs_div,abs_of_pos h₀,div_lt_iff₀ h₀,mul_comm]
    exact (div_lt_iff₀ hρ).mp hn'
  have he : (n:ℝ)*t = B.L := mul_div_cancel₀ _ h₀.ne'
  refine ⟨D,H,ρ,t,n,A,hρ,ht,by exact_mod_cast h₀,he,fun x => ?_⟩
  obtain ⟨M,hM,hb⟩ := A.rapid H.away hρ (r+2)
  let K := domain hn hR x
  let v := fun h s : ℝ => displaced (h • s • x)
  let Q := fun h s => if hv : A.Valid (K h s) (v h s) ρ then (hb _ _ hv).choose
    else fun _ => K h s
  refine ⟨Q,?_,M*3^n,?_⟩
  · filter_upwards [hP x] with h hp s hs
    have hv : A.Valid (K h s) (v h s) ρ := hp s hs
    unfold Q
    rw [dif_pos hv]
    exact (hb _ _ hv).choose_spec.1
  have hz : Tendsto (fun h : ℝ => M*h^(r+2)) (𝓝[>] 0) (𝓝 0) := by
    have hm : Continuous (fun h : ℝ => M * h ^ (r+2)) := by fun_prop
    simpa using (hm.continuousWithinAt (x:=0) (s:=Set.Ioi 0)).tendsto
  filter_upwards [hP x,self_mem_nhdsWithin,hz.eventually (eventually_lt_nhds zero_lt_one),
      (eventually_lt_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds]
    with h hp hh hu hsmall s hs
  change 0 < h at hh
  let F := nested (K h s) D h t
  let G := restrictTo (K h s) (A.half (Q h s) D h t)
  have hg : ‖F-G‖ ≤ M*h^(r+2) := by
    have hv : A.Valid (K h s) (v h s) ρ := hp s hs
    unfold G Q
    rw [dif_pos hv]
    exact (restrictTo_difference _ _ _).trans ((hb _ _ hv).choose_spec.2 h t hh ht)
  refine ⟨F^n-G^n,?_,?_⟩
  · rw [mul_right_comm M]
    have he' : h ^ (r + 2) ≤ h ^ (target r + 2) := by
      rw [← Real.rpow_natCast h (r+2)]
      apply Real.rpow_le_rpow_of_exponent_ge hh hsmall.le
      unfold target
      push_cast
      linarith [Nat.cast_nonneg (α:=ℝ) r]
    refine (power_estimate (by positivity) hu.le (H.nested_bound _ _ _) hg n).trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he' hM) (by positivity)
  have h₁ := H.resolve (K h s) h (List.replicate n (singleStep t))
  rw [repeat_roll,repeat_time,he] at h₁
  rw [bandTrace_sub (K h s) (adjusted B hc) hh,physical hn hR hc B]
  have h₂ : bandTrace (K h s) (adjusted B hc) h (F ^ n) =
      bandTrace (K h s) (adjusted B hc) h (Hexagon.Packet.Spectral.U (K h s) B.L) := by
    unfold F bandTrace
    rw [h₁]
  rw [h₂]
  rfl

end Polygon.Transfer.NormalForm.Sectors
