import Polygon.OrbitPacketBridge

/-! # A nonzero initial rejection forces the entire packet inside

The two operators are the ones used in the physical pair test. Only
inclusion of the moving supports in the original supports is required.
No uniform estimate of the moving mask derivatives occurs in this step. -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Mesh
open Real Filter Topology Set MeasureTheory Tail Tail.Fan OrbitMark OrbitFactor CornerRate
open Cone Cone.Slab Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window
open CutOrder Coherent Shear.Billiard Shear.Billiard.Angular ContinuousLinearMap
open scoped ComplexConjugate ContDiff
variable {N m : ℕ} [NeZero N] {R : Body} {hn : 3 ≤ N} {hR : Regular N R}
    {L : ℝ} {P : Subdivision hn hR L} {Y : Mesh P} {S : Window.Schedule (P.n+1)}
    {w : Y.SlotWord S} {Z : Slab} {C D : Cutoff} {i : Fin (S.degree+1)}

private theorem reject_zero_near_wall {A : Layout N} {K : Body} {h : ℝ}
    {z : space N} {e : Fin N} {B a : ℝ} {J : ℕ → ℝ} {u : FilterMask}
    (hs : Shear.Billiard.Angular.Screen z e B a J u)
    (j : Fin A.count) (hh : 0 < h) (G : Coherent.Profile)
    (hg : Function.support G.g ⊆ Metric.ball 0 1) (x ξ : Plane)
    (hx : ¬InteriorPacket K h x)
    (hi : ∀ p ∈ A.supports j, p ∈ interior K.pts → Outside z e B a p →
      Metric.ball p (3*√h) ⊆ interior K.pts) (f : Plane → ℂ) :
    (∫ p in interior K.pts, f p * reject (A.m j) u ((G.dilate hh).scaled h x ξ) p) = 0 := by
  apply integral_eq_zero_of_ae
  filter_upwards [ae_restrict_mem isOpen_interior.measurableSet,
    ae_restrict_of_ae (μ:=volume) (reject_ae (A.m j) u ((G.dilate hh).scaled h x ξ)),
    ae_restrict_of_ae (μ:=volume)
      ((G.dilate hh).wave_mem x ((2*π*h)⁻¹ • ξ)).coeFn_toLp] with p hp hu hw
  rw [hu,Coherent.Profile.scaled,Coherent.Profile.packet,hw]
  by_contra hn
  have hu' := right_ne_zero_of_mul hn
  obtain ⟨hs',ho⟩ := outsideWeight_away hs j (left_ne_zero_of_mul hu')
  have hl := G.wave_local _ _ hh hg (right_ne_zero_of_mul hu')
  apply hx
  intro y hy
  apply hi p hs' hp ho
  have hd : dist (x+√h • y) x ≤ √h := by
    rw [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg (sqrt_nonneg _)]
    exact mul_le_of_le_one_right (sqrt_nonneg _) (by simpa [disk] using hy)
  rw [Metric.mem_ball]
  linarith [dist_triangle (x+√h • y) x p,dist_comm p x,Real.sqrt_pos.mpr hh]

def InteriorFactors (Y : Mesh P) (S : Window.Schedule (P.n+1)) (w : Y.SlotWord S)
    (i : Fin (S.degree+1)) (Z : Slab) (hc : Away C) (hd : Away D)
    (K : Body) (h : ℝ) (G : Coherent.Profile) (u : FilterMask) : Prop :=
  let F := Y.gates S w
  let T := Y.passes Z hc hd K h S
  ∀ x ξ : Plane, ¬InteriorPacket K h x →
    (Y.barriers S w (previous i) * T i * reject (F i) u) (G.scaled h x ξ) = 0 ∧
    adjoint (reject (F (previous i)) u * CutOrder.front F T i) (G.scaled h x ξ) = 0

set_option maxHeartbeats 1200000 in
theorem Shielded.interior_factors (H : Y.Shielded Z S w i)
    (hz : Confined Y.A P.radius (P.t+P.t) Z) (m : ℕ) (hc : Away C) (hd : Away D) :
    ∀ᶠ v in 𝓝 (0:space N) ×ˢ 𝓝[>] (0:ℝ),
    let z := v.1
    let h := v.2
    ∀ hh : 0 < h, ∀ {K : Body}, Tail.Fan.NormalData K z → NearTable z K →
    Y.A.Valid K (displaced z) P.radius →
    ∀ {Y' : Mesh P} (w' : Y'.SlotWord S), Confined Y'.A P.radius (P.t+P.t) Z →
    Y'.A.Valid K (displaced z) P.radius →
    (∀ j, Y'.A.supports (w' j) ⊆ Y.A.supports (w j)) →
    ∀ {B : ℝ} {J : ℕ → ℝ} {u : FilterMask}, 0 ≤ B →
    Shear.Billiard.Angular.Screen z (Y.A.edge (w i)) B (h^angleExponent m) J u →
    ∀ G : Coherent.Profile, Function.support G.g ⊆ Metric.ball 0 1 →
    Y'.InteriorFactors S w' i Z hc hd K h (G.dilate hh) u := by
  obtain ⟨t,ht,he⟩ := H.clearance hz
  have hu : ∀ᶠ h in 𝓝[>] (0:ℝ), h ≤ 1 :=
    eventually_nhdsWithin_of_eventually_nhds (ge_mem_nhds zero_lt_one)
  filter_upwards [he.prod_mk ((Coherent.clearance m ht).and hu)] with v hv
  rcases v with ⟨z,h⟩
  obtain ⟨he',hs,hu'⟩ := hv
  dsimp only
  intro hh K hK hT hA Y' w' hz' hA' hw B J u hB hU G hg x ξ hx
  have hα : 0 ≤ angleExponent m := by
    unfold angleExponent
    rw [sub_nonneg,div_le_div_iff₀ (by positivity) (by positivity)]
    linarith [Nat.cast_nonneg (α:=ℝ) m]
  have ha : h^angleExponent m ∈ Ioc (0:ℝ) 1 :=
    ⟨Real.rpow_pos_of_pos hh _,Real.rpow_le_one hh.le hu' hα⟩
  have hb : 3*√h ≤ t*h^angleExponent m/8 := by
    linarith [Real.sqrt_nonneg h]
  obtain ⟨b,_,hb'⟩ := Y'.pinned_bounds Z hz' hc hd
  obtain ⟨h₁,h₂⟩ := hb' hA' hK hh S w' i (screen_real hU)
    ((G.dilate hh).scaled h x ξ) (le_refl (0:ℝ))
  rw [mul_zero] at h₁ h₂
  constructor
  · apply norm_le_zero_iff.mp
    apply h₁
    intro y hy p _
    unfold gates
    rw [reject_zero_near_wall hU (w' i) hh G hg x ξ hx,norm_zero]
    · intro a h₁' h₂' ho
      exact (Metric.ball_subset_ball hb).trans (he' hK hT hA y (hw _ hy.1) hy.2
        a (hw _ h₁') h₂' a (by simp) B _ hB ha ho)
  apply norm_le_zero_iff.mp
  apply h₂
  intro y hy p _
  unfold gates
  rw [reject_zero_near_wall hU (w' (previous i)) hh G hg x ξ hx,norm_zero]
  intro a h₁' h₂' ho
  exact (Metric.ball_subset_ball hb).trans (he' hK hT hA a (hw _ h₁') h₂'
    y (hw _ hy.1) hy.2 a (by simp) B _ hB ha ho)

end Polygon.Transfer.NormalForm.Sectors.Mesh
