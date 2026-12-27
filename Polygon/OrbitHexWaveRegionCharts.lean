import Polygon.OrbitHexWaveRegionWave

/-! The artificial circular boundary disappears completely from the
fixed-layout formula. Each term uses a true unbounded intersection of
two supporting half-planes and the free or one-wall cases are allowed. -/
noncomputable section
namespace Polygon.Hexagon.Packet.Spectral
open Real Filter Topology MeasureTheory Metric Set Tail Tail.Fan Transfer OrbitMark OrbitFactor

namespace Region

def sides (L M : Plane →ₗ[ℝ] ℝ) : Region where
  pts := {y | L y ≤ 1} ∩ {y | M y ≤ 1}
  closed := (isClosed_le L.continuous_of_finiteDimensional continuous_const).inter
    (isClosed_le M.continuous_of_finiteDimensional continuous_const)
  convex := (convex_halfSpace_le L.isLinear 1).inter (convex_halfSpace_le M.isLinear 1)
  inside := by
    refine ⟨0,mem_interior_iff_mem_nhds.mpr ?_⟩
    have hL : L 0 < 1 := by simp
    have hM : M 0 < 1 := by simp
    filter_upwards [L.continuous_of_finiteDimensional.continuousAt.eventually (gt_mem_nhds hL),
      M.continuous_of_finiteDimensional.continuousAt.eventually (gt_mem_nhds hM)]
      with y h₁ h₂ using ⟨h₁.le,h₂.le⟩

def sector (v : Fin 6 → Plane) (i : Fin 6) : Region :=
  sides (OrientedHull.line v i) (OrientedHull.line v (i+1))

lemma sector_near {K : Body} {v : Fin 6 → Plane} {i : Fin 6} {c : Plane} {R : ℝ}
    (he : K.pts = Charts.corner v i c R) : (sector v i).Near K c R := by
  intro x hx
  rw [he]
  exact ⟨fun h => h.2,fun h => ⟨mem_closedBall.mpr hx.le,h⟩⟩

end Region

namespace Charts

def Layout.sectors (A : Layout) (v : Fin 6 → Plane) {D : Cutoff} (hd : Away D)
    (h δ t : ℝ) : Operators Ambient :=
  ∑ i, (Region.sector v (A.edge i)).window (A.m i) hd h δ t

theorem Layout.Valid.window {A : Layout} {K : Body} {v : Fin 6 → Plane} {ρ : ℝ}
    (H : A.Valid K v ρ) (hρ : 0 < ρ) {D : Cutoff} (hd : Away D)
    (h t : ℝ) (ht : |t| < ρ) :
    A.sectors v hd h ρ t = padded K (travel K hd h ρ t) := by
  obtain ⟨hm,hs,he⟩ := H
  rw [padded_resolve A.m hs,Layout.sectors]
  refine Finset.sum_congr rfl fun i _ => ?_
  obtain ⟨Q,hQ,hg⟩ := he i
  have hu : ρ + (|t|+ρ) ≤ 3*ρ := by linarith
  rw [(Region.sector_near hQ).window (hm i) hρ hρ hu hd h]
  exact (hg.padded_local (hm i) hρ hρ hu hd h).symm

theorem sector_reduction {B : Body} (hn : 3 ≤ 6) (hR : Regular 6 B)
    {C : Cutoff} (hc : Away C) (L : ℝ) :
    ∃ (D : Cutoff) (H : Surrounds D C) (ρ t : ℝ) (n : ℕ) (A : Layout),
      0 < ρ ∧ |t| < ρ ∧ 0 < n ∧ (n:ℝ)*t = L ∧ (∀ i, (A.m i).InBall (A.c i) ρ) ∧
      ∀ x : space 6, Residual hn hR C x (fun h s =>
        raw hn hR C L h (s • x) - bandTrace (moving hn hR x h s) C h
          (restrictTo (moving hn hR x h s)
            (A.sectors (displaced (h • s • x)) H.away h ρ t ^ n))) := by
  obtain ⟨D,H⟩ := surrounds hc
  obtain ⟨ρ,hρ,A,hP⟩ := moving_layout hn hR
  obtain ⟨n,hn'⟩ := exists_nat_gt (|L|/ρ)
  have h₀ : 0 < (n:ℝ) := (div_nonneg (abs_nonneg _) hρ.le).trans_lt hn'
  let t := L / n
  have ht : |t| < ρ := by
    rw [show t = L / (n:ℝ) from rfl,abs_div,abs_of_pos h₀,div_lt_iff₀ h₀,mul_comm]
    exact (div_lt_iff₀ hρ).mp hn'
  have he : (n:ℝ)*t = L := mul_div_cancel₀ _ h₀.ne'
  obtain ⟨_,hp⟩ := (hP 0).exists
  refine ⟨D,H,ρ,t,n,A,hρ,ht,by exact_mod_cast h₀,he,
    (hp 0 ⟨le_rfl,zero_le_one⟩).1,fun x => ?_⟩
  obtain ⟨M,hM⟩ := power_residual hn hR H hρ x L t n he
  refine ⟨M,?_⟩
  filter_upwards [hP x,hM] with h hp hm s hs
  rw [(hp s hs).window hρ H.away h t ht,restrict_power]
  exact hm s hs

end Charts
end Polygon.Hexagon.Packet.Spectral
