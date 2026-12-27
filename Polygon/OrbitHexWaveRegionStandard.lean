import Polygon.OrbitHexWaveRegionCone
import Polygon.OrbitWordParamConeSmooth
import Polygon.OrbitWordParamConeGeometry

/-! Time-sliced trace approximation using only smooth spatial masks
and the canonical one-parameter family of standard infinite sectors.
The reduction holds uniformly in the marked displacement along rays. -/
noncomputable section
namespace Polygon.Hexagon.Packet.Spectral.Charts
open Real Filter Topology MeasureTheory Set Tail Tail.Fan Transfer OrbitMark OrbitFactor
open scoped ContDiff

def Layout.standard (A : Layout) (p : space 6) {D : Cutoff}
    (hd : Away D) (h ρ t : ℝ) : Operators Ambient :=
  ∑ i, Region.coneWindow p (A.edge i) (A.m i) hd h ρ t

theorem Layout.Valid.standard {A : Layout} {K : Body} {p : space 6} {ρ : ℝ}
    (H : A.Valid K (displaced p) ρ) (N : Tail.Fan.NormalData K p)
    (hρ : 0 < ρ) {D : Cutoff} (hd : Away D) (h t : ℝ) (ht : |t| < ρ) :
    A.standard p hd h ρ t = padded K (travel K hd h ρ t) := by
  rw [← H.window hρ hd h t ht,Layout.standard,Layout.sectors]
  exact Finset.sum_congr rfl fun i _ => (Region.window_cone N (A.edge i)
    (H.1 i) hρ hρ hd h t).symm

theorem standard_reduction {B : Body} (hn : 3 ≤ 6) (hR : Regular 6 B)
    {C : Cutoff} (hc : Away C) (L : ℝ) :
    ∃ (D : Cutoff) (H : Surrounds D C) (ρ t : ℝ) (n : ℕ) (A : Layout),
      0 < ρ ∧ |t| < ρ ∧ 0 < n ∧ (n:ℝ)*t = L ∧ (∀ i, (A.m i).InBall (A.c i) ρ) ∧
      (∀ i, ContDiff ℝ ∞ (A.m i).f ∧ HasCompactSupport (A.m i).f) ∧
      (∀ i x, ∃ y ∈ Set.Icc (0:ℝ) 1, (A.m i).f x = ↑y) ∧
      ∀ x : space 6, Residual hn hR C x (fun h s =>
        raw hn hR C L h (s • x) - bandTrace (moving hn hR x h s) C h
          (restrictTo (moving hn hR x h s)
            (A.standard (h • s • x) H.away h ρ t ^ n))) := by
  obtain ⟨D,H⟩ := surrounds hc
  obtain ⟨ρ,hρ,A,hsm,hv,hP⟩ := NormalForm.Sectors.smooth_hexagon hn hR
  obtain ⟨n,hn'⟩ := exists_nat_gt (|L|/ρ)
  have h₀ : 0 < (n:ℝ) := (div_nonneg (abs_nonneg _) hρ.le).trans_lt hn'
  let t := L / n
  have ht : |t| < ρ := by
    rw [show t = L / (n:ℝ) from rfl,abs_div,abs_of_pos h₀,div_lt_iff₀ h₀,mul_comm]
    exact (div_lt_iff₀ hρ).mp hn'
  have he : (n:ℝ)*t = L := mul_div_cancel₀ _ h₀.ne'
  refine ⟨D,H,ρ,t,n,A,hρ,ht,by exact_mod_cast h₀,he,hP.self_of_nhds.1,hsm,hv,fun x => ?_⟩
  obtain ⟨M,hM⟩ := power_residual hn hR H hρ x L t n he
  refine ⟨M,?_⟩
  filter_upwards [NormalForm.Cone.along_arc x hP,
    NormalForm.Cone.along_arc x (normal_data hn hR),hM] with h hp hN hm s hs
  unfold moving
  rw [(hp s hs).standard (hN s hs) hρ H.away h t ht,restrict_power]
  exact hm s hs

end Polygon.Hexagon.Packet.Spectral.Charts
