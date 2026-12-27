import Polygon.OrbitHexWaveSommerfeldSupport

/-! An all-orders finite decomposition over reachable closed paths.
Each trace is absolutely convergent, independent of the spatial basis
and bounded by a uniform multiple of h⁻². -/
noncomputable section
namespace Polygon.Hexagon.Packet.Spectral.Charts
open Real Filter Topology MeasureTheory Set Tail Tail.Fan Transfer OrbitMark OrbitFactor Window
open scoped InnerProductSpace ContDiff

variable {B : Body} {C : Cutoff}

/-- A single partition and time mesh work for every marked direction,
every error exponent, and every orthonormal basis of the ambient plane. -/
theorem path_reduction (hn : 3 ≤ 6) (hR : Regular 6 B)
    (hc : Away C) (L : ℝ) :
    ∃ (D : Cutoff) (H : Surrounds D C) (ρ δ t : ℝ) (n : ℕ) (A : Layout),
      0 < ρ ∧ 0 < δ ∧ δ ≤ ρ ∧ |t| < ρ ∧ 4 ≤ n ∧ (n:ℝ)*t = L ∧ (∀ i, (A.m i).InBall (A.c i) ρ) ∧
      (∀ i, ContDiff ℝ ∞ (A.m i).f ∧ HasCompactSupport (A.m i).f) ∧
      (∀ i x, ∃ y ∈ Set.Icc (0:ℝ) 1, (A.m i).f x = ↑y) ∧
      ∀ x : space 6, ∃ P : ℝ, 0 ≤ P ∧ ∀ k : ℕ, ∃ M : ℝ,
        ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ s ∈ Set.Icc (0:ℝ) 1,
          (∀ w, TraceBound (A.word (h • s • x) hc H.away h δ t n w) (P/h^2)) ∧
          ∀ (ι : Type) (b : HilbertBasis ι ℂ Ambient),
            ‖raw hn hR C L h (s • x) -
              ∑ w ∈ A.live t n, spatialTrace b (A.word (h • s • x) hc H.away h δ t n w)‖ ≤ M*h^k := by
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
  obtain ⟨δ,hδ,hle,hlink,hzero⟩ := A.tolerance (fun i => (hsm i).2) hρ t
  refine ⟨D,H,ρ,δ,t,n,A,hρ,hδ,hle,ht,hn₄,he,hP.self_of_nhds.1,hsm,hv,fun x => ?_⟩
  obtain ⟨σ,hσ,hK⟩ := uniform_slope hn hR x
  obtain ⟨P,hP₀,hb⟩ := fourth_bound H.away hσ
  let W := (Window.mass H.away ^ (n-4) * Window.mass hc)^2
  refine ⟨(P+W*P)/2,by unfold W; positivity,fun k => ?_⟩
  obtain ⟨M,hM⟩ := Window.rapid hn hR hc H hδ x L t hn₄ he k
  refine ⟨M,?_⟩
  filter_upwards [NormalForm.Cone.along_arc x hP,
    NormalForm.Cone.along_arc x (normal_data hn hR),hM,self_mem_nhdsWithin,hK]
    with h hp hN hm hh hK' s hs
  change 0 < h at hh
  have hd := hb _ (hK' s hs) h δ t hh hδ
  have hA := (hp s hs).realizes (hN s hs) hρ ht hδ hle
  refine ⟨hA.word_bound hc H.away hn₄ hd,fun ι b => ?_⟩
  rw [hA.live_trace hlink hzero (hp s hs).2.1 hh hδ hc H.away hn₄ hd b]
  have hr := hm s hs
  rw [Real.rpow_natCast] at hr
  exact hr

end Polygon.Hexagon.Packet.Spectral.Charts

