import Polygon.OrbitHexWaveSommerfeldWord

/-! An all-orders finite decomposition into individual spatial words.
Each trace is absolutely convergent, independent of the spatial basis
and bounded by a uniform multiple of h⁻². -/
noncomputable section
namespace Polygon.Hexagon.Packet.Spectral.Charts
open Real Filter Topology MeasureTheory Set Tail Tail.Fan Transfer OrbitMark OrbitFactor Window
open scoped InnerProductSpace ContDiff

variable {B : Body} {C : Cutoff}

/-- A single partition and time mesh work for every marked direction,
every error exponent, and every orthonormal basis of the ambient plane. -/
theorem word_reduction (hn : 3 ≤ 6) (hR : Regular 6 B)
    (hc : Away C) (L : ℝ) :
    ∃ (D : Cutoff) (H : Surrounds D C) (ρ t : ℝ) (n : ℕ) (A : Layout),
      0 < ρ ∧ |t| < ρ ∧ 4 ≤ n ∧ (n:ℝ)*t = L ∧ (∀ i, (A.m i).InBall (A.c i) ρ) ∧
      (∀ i, ContDiff ℝ ∞ (A.m i).f ∧ HasCompactSupport (A.m i).f) ∧
      (∀ i x, ∃ y ∈ Set.Icc (0:ℝ) 1, (A.m i).f x = ↑y) ∧
      ∀ x : space 6, ∃ P : ℝ, 0 ≤ P ∧ ∀ k : ℕ, ∃ M : ℝ,
        ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ s ∈ Set.Icc (0:ℝ) 1,
          (∀ w, TraceBound (A.word (h • s • x) hc H.away h ρ t n w) (P/h^2)) ∧
          ∀ (ι : Type) (b : HilbertBasis ι ℂ Ambient),
            ‖raw hn hR C L h (s • x) -
              ∑ w, spatialTrace b (A.word (h • s • x) hc H.away h ρ t n w)‖ ≤ M*h^k := by
  obtain ⟨D,H⟩ := surrounds hc
  obtain ⟨ρ,hρ,A,hsm,hv,hP⟩ := NormalForm.Sectors.smooth_hexagon hn hR
  obtain ⟨n,hn'⟩ := exists_nat_gt (max (|L|/ρ) 4)
  obtain ⟨hl,hu⟩ := max_lt_iff.mp hn'
  have h₀ : 0 < (n:ℝ) := (div_nonneg (abs_nonneg _) hρ.le).trans_lt hl
  have hn₄ : 4 ≤ n := by exact_mod_cast hu.le
  let t := L / n
  have ht : |t| < ρ := by
    rw [show t = L / (n:ℝ) from rfl,abs_div,abs_of_pos h₀,div_lt_iff₀ h₀,mul_comm]
    exact (div_lt_iff₀ hρ).mp hl
  have he : (n:ℝ)*t = L := mul_div_cancel₀ _ h₀.ne'
  refine ⟨D,H,ρ,t,n,A,hρ,ht,hn₄,he,hP.self_of_nhds.1,hsm,hv,fun x => ?_⟩
  obtain ⟨σ,hσ,hK⟩ := uniform_slope hn hR x
  obtain ⟨P,hP₀,hb⟩ := fourth_bound H.away hσ
  let W := (Window.mass H.away ^ (n-4) * Window.mass hc)^2
  refine ⟨(P+W*P)/2,by unfold W; positivity,fun k => ?_⟩
  obtain ⟨M,hM⟩ := Window.rapid hn hR hc H hρ x L t hn₄ he k
  refine ⟨M,?_⟩
  filter_upwards [NormalForm.Cone.along_arc x hP,
    NormalForm.Cone.along_arc x (normal_data hn hR),hM,self_mem_nhdsWithin,hK]
    with h hp hN hm hh hK' s hs
  change 0 < h at hh
  have hd := hb _ (hK' s hs) h ρ t hh hρ
  have hw := (hp s hs).word_bound (hN s hs) hρ ht hc H.away hn₄ hd
  refine ⟨hw,fun ι b => ?_⟩
  have hu := (hp s hs).circuit_sum (hN s hs) hρ hh ht hc H.away hn₄ b
  have heq := trace_sum (T:=A.patch (h • s • x) H.away h ρ t)
    (Z:=A.patch (h • s • x) hc h ρ 0) b n hw
  have ht' : (∑ w, spatialTrace b (A.word (h • s • x) hc H.away h ρ t n w)) =
      Strict.trace (basis (moving hn hR x h s))
      (travel (moving hn hR x h s) H.away h ρ t ^ n *
        travel (moving hn hR x h s) hc h ρ 0) := heq.symm.trans hu.tsum_eq
  rw [ht']
  simpa only [Real.rpow_natCast] using hm s hs

end Polygon.Hexagon.Packet.Spectral.Charts

