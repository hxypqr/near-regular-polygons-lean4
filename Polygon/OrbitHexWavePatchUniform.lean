import Polygon.OrbitHexWavePatchFixed
import Polygon.OrbitHexWavePatchRaw
import Polygon.OrbitHexWavePatchRapid
import Polygon.OrbitHexWavePatchBlocks

/-! Reduction of the physical hexagon trace to finite sums of capped
two-side waves. The original body's final band is retained. -/
noncomputable section
namespace Polygon.Hexagon.Packet.Spectral.Charts
open Real Filter Topology MeasureTheory Set Tail Tail.Fan Transfer OrbitMark OrbitFactor

theorem uniform_reduction {B : Body} (hn : 3 ≤ 6) (hR : Regular 6 B)
    {C : Cutoff} (hc : Away C) (L : ℝ) :
    ∃ (D : Cutoff) (H : Surrounds D C) (ρ t : ℝ) (n : ℕ) (A : Layout),
      0 < ρ ∧ |t| < ρ ∧ 0 < n ∧ (n:ℝ)*t = L ∧
      ∀ x : space 6, ∃ F : ℝ → ℝ → ℂ,
        Residual hn hR C x (fun h s => raw hn hR C L h (s • x) - F h s) ∧
        (∀ᶠ h in 𝓝[>] (0:ℝ), ∀ s ∈ Set.Icc (0:ℝ) 1,
          ∃ Q : Fin A.count → Body,
            (∀ i, (Q i).pts = corner (displaced (h • s • x)) (A.edge i) (A.c i) (3*ρ)) ∧
            F h s = bandTrace (moving hn hR x h s) C h
              (restrictTo (moving hn hR x h s) (A.slice Q H.away h ρ t ^ n))) := by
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
  let F := fun h s => bandTrace (moving hn hR x h s) C h
    (travel (moving hn hR x h s) H.away h ρ t ^ n)
  refine ⟨F,power_residual hn hR H hρ x L t n he,?_⟩
  filter_upwards [hP x] with h hp s hs
  obtain ⟨Q,hQ,hq⟩ := (hp s hs).power hρ
  refine ⟨Q,hQ,?_⟩
  rw [hq H.away h t n ht]

end Polygon.Hexagon.Packet.Spectral.Charts
