import Polygon.OrbitSpatialExactPhase

/-! # Uniform size and first-order error of every normalized factor -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Real Set Filter Topology MeasureTheory Tail.Fan OrbitMark OrbitFactor CornerRate
open Cone Cone.Slab Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window
open scoped ContDiff
variable {N : ℕ} [NeZero N] {R K : Body} {hn : 3 ≤ N} {hR : Regular N R}
    {L : ℝ} {P : Subdivision hn hR L} {Y : Mesh P} {S : Window.Schedule (P.n+1)}
    {w : Y.SlotWord S} {Z : Slab} {C D : Cutoff} {h : ℝ}

namespace Mesh
open CornerPlan
open scoped Classical
variable {X : Fin (S.degree+1) → Plane} {l : Fin (S.degree+1) → Beam.Image}
    {J : Finset (Fin (S.degree+1))} {u x : space N} {t s : ℝ}

variable {i : Fin (S.degree+1)} {b d : ℝ}

theorem Shielded.vertex_bound (H : Y.Shielded Z S w i) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ z in 𝓝 (0:space N), ∀ {K : Body}, Tail.Fan.NormalData K z →
      ∀ x ∈ Y.A.supports (w (previous i)), x ∈ interior K.pts →
      ∀ y ∈ Y.A.supports (w i), y ∈ interior K.pts →
        ‖vertexLead (Y.slotApertures Z S i) (Y.A.edge (w i)) (z,x,y)‖ ≤ M := by
  obtain ⟨a,A,ha,hA,h₀,_⟩ := H.spatial_expansion
  obtain ⟨M,hM,hm⟩ := (hA 0).bound 0
  refine ⟨M,hM,?_⟩
  filter_upwards [Metric.closedBall_mem_nhds (0:space N) ha] with z hz
  intro K G x hx hx' y hy hy'
  have hu : (z,x,y) ∈ supportBox (Y.A.edge (w i))
      (Y.A.supports (w (previous i))) (Y.A.supports (w i)) a :=
    ⟨⟨hz,hx,hy⟩,siteScene_inside G hx' hy'⟩
  simpa only [norm_iteratedFDeriv_zero,h₀ _ hu] using hm 0 (z,x,y) (subset_closure hu)

theorem normalized_factor (H : i ∉ J → Y.Shielded Z S w i)
    (X : Fin (S.degree+1) → Plane) (l : Fin (S.degree+1) → Beam.Image)
    (hd : 0 < d) (U : ℝ) (hb : 0 < b) (B : ℝ) :
    let A := beams (Y.A.edge ∘ w) (elapsed P S) X
    let W := Y.slotApertures Z S
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ z in 𝓝 (0:space N), ∀ {K : Body}, Tail.Fan.NormalData K z →
      ∀ x ∈ Y.A.supports (w (previous i)), x ∈ interior K.pts →
      ∀ y ∈ Y.A.supports (w i), y ∈ interior K.pts →
      (i ∈ J → Beam.pathLength A J z l i x y ∈ Icc d U) →
      ∀ h ∈ Ioc (0:ℝ) 1, ∀ p ∈ Icc b B,
        ‖Beam.leadingFactor A J W z h l i x y p‖ ≤ M ∧
        ‖Beam.residualFactor A J W z h (elapsed P S) i x y p‖ ≤ M*h := by
  intro A W
  by_cases hi : i ∈ J
  · obtain ⟨M,hM,hm⟩ := (W i).semi_symbol hd U hb B 0 0
    refine ⟨M,hM,Eventually.of_forall ?_⟩
    intro z K G x _ _ y _ _ hD h hh p hp
    specialize hD hi
    rw [Beam.pathLength,if_pos hi] at hD
    have he := hm h hh _ hD p (hp.1.trans (le_abs_self _))
      (by rw [abs_of_pos (hb.trans_le hp.1)];exact hp.2)
    have hs : ‖Beam.sign (l i)‖ = 1 := by unfold Beam.sign; split <;> simp
    simp only [Beam.leadingFactor,Beam.residualFactor,if_pos hi,norm_mul,hs,one_mul,norm_zero]
    exact ⟨by simpa only [iteratedDeriv_zero] using he,mul_nonneg hM hh.1.le⟩
  obtain ⟨M,hM,hm⟩ := (H hi).vertex_bound
  obtain ⟨E,hE,he⟩ := (H hi).principal
  refine ⟨M+E/b,by positivity,?_⟩
  filter_upwards [hm,he] with z hz he'
  intro K G x hx hx' y hy hy' _ h hh p hp
  have hq := he' G x hx hx' y hy hy' h p (elapsed P S i)
  have hu : b ≤ |p| := hp.1.trans (le_abs_self _)
  have hf := Beam.scale_rapid hb hh.1 hu (norm_nonneg _) 1 (by simpa only [pow_one] using hq)
  rw [pow_one,pow_one] at hf
  simp only [Beam.leadingFactor,Beam.residualFactor,if_neg hi,tipResidual,norm_mul,norm_inv,
    norm_phase,inv_one,one_mul]
  exact ⟨(hz G x hx hx' y hy hy').trans (le_add_of_nonneg_right (by positivity)),
    hf.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hM) hh.1.le)⟩

end Mesh
end Polygon.Transfer.NormalForm.Sectors
