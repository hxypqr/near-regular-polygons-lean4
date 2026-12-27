import Polygon.OrbitWordParamConeJetPacketTransport
import Polygon.OrbitRouteMovingUnique

/-! # A common developed trajectory with actual endpoint charts and uniform terminal tests -/

noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Mesh
open Real Filter Topology Set Metric OrbitMark OrbitFactor Tail.Fan CornerRate MeasureTheory
open Cone Cone.Slab Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window
open scoped ContDiff
variable {N : ℕ} [NeZero N] {R : Body} {hn : 3 ≤ N} {hR : Regular N R}
    {L : ℝ} {P : Subdivision hn hR L} {Y : Mesh P} {S : Window.Schedule (P.n+1)}
    {w : Y.SlotWord S} {Z : Slab} {i : Fin (S.degree+1)}


open Coherent Coherent.Moving Wall Tail SchwartzMap Shear.Billiard
variable {B : Set 𝓢(Plane,ℂ)} {b : ℝ}

open Transfer.Ray Shear.Billiard.Angular

set_option maxHeartbeats 900000 in
theorem Shielded.chart_pair (H : Y.Shielded Z S w i)
    (hz : Confined Y.A P.radius (P.t+P.t) Z) (G : EvenFamily hn hR Y.A)
    (hs : Bornology.IsVonNBounded ℂ B) (hb : 0 < b) {D : ℝ} (hd : b ≤ D)
    {ρ : ℝ} (hρ : 0 < ρ) (m : ℕ) (q : ℝ) :
    ∃ T : ℝ, 0 ≤ T ∧ ∃ U ∈ 𝓝[>] (0:ℝ), ∀ᶠ z in 𝓝 (0:space N), ∀ h ∈ U,
    ∀ {K : Body} {V : Region},
    Tail.Fan.NormalData K z → Arena z K → Y.A.Valid K (displaced z) P.radius →
    V.pts = K.pts → ∀ hh : 0 < h, ∀ {t : ℝ} {x ξ : Plane},
    b/2 < ‖ξ‖ → ‖ξ‖ ≤ 2*D → Transport z K ρ (h^angleExponent m) t x ξ →
    ∃ (c : List (Fin N)) (p u : Plane), Lift z K x ξ c p u ∧
    ∃ (w' : List (Fin N)) (y v : Plane), PhysicalSweep z K p u t w' y v ∧
    (w'.length:ℝ) ≤ 2+(8/3)*t ∧
    (∀ s ∈ Icc 0 t, ∃ (f a : List (Fin N)) (p' v' : Plane) (l : Option (Fin N)),
      w' = f ++ a ∧ PhysicalSweep z K p u s f p' v' ∧
      diskChart z K p' (min ρ 1*h^angleExponent m/64) l ∧
      ∀ j, (ρ+s)*h^angleExponent m/16 ≤ dist p' (point j z)) ∧
    (∃ l, diskChart z K y (min ρ 1*h^angleExponent m/64) l) ∧
    ∀ l, diskChart z K y (min ρ 1*h^angleExponent m/64) l →
    ∀ κ ∈ Icc b D, ∀ t' : ℝ, ∀ g ∈ B,
      Y.GatePair G Z S w i z K h κ t'
        (fold V z l (Moving.packet g hh y (‖ξ‖ • v))) (T*h^q) := by
  let δ := min ρ 1/64
  have hδ : 0 < δ := by unfold δ; positivity
  let c₀ := b/(64*(1+2*D))
  have hD := hb.trans_le hd
  have hc : 0 < c₀ := by unfold c₀; positivity
  obtain ⟨T,α,hT,hα,U,hU,he⟩ := H.physical_pair hz G hs hb hc m D q
  have hu : ∀ᶠ h in 𝓝[>] (0:ℝ), δ*h^angleExponent m < min α (G.radius/4) := by
    filter_upwards [narrow_chart m δ hα, narrow_chart m (2*δ) G.pos] with h h₁ h₂
    exact lt_min (by linarith) (by linarith [G.pos])
  refine ⟨T,hT,_,inter_mem hU (inter_mem hu (trim_scale m hδ)),?_⟩
  filter_upwards [he] with z hz
  intro h hh' K V Hn Hk hA hV hh t x ξ hlo hhi HF
  obtain ⟨hU',hh₁,hh₂⟩ := hh'
  change δ*h^angleExponent m < min α (G.radius/4) at hh₁
  change 3*(h^reserve m*h^angleExponent m) < δ*h^angleExponent m at hh₂
  have ha := lt_min_iff.mp hh₁
  obtain ⟨c,p,u,hc',w',y,v,hw,hlen,hsweep,ht⟩ := HF
  refine ⟨c,p,u,hc',w',y,v,hw,hlen,?_,?_,?_⟩
  · intro s hs'
    obtain ⟨f,a,p',v',he',hf,hf',hd'⟩ := hsweep s hs'
    obtain ⟨l,hl⟩ := chart_of_flat hf'
    exact ⟨f,a,p',v',l,he',hf,hl,hd'⟩
  · obtain ⟨f,a,p',v',_,hf,hf',_⟩ := hsweep t ⟨hw.sweep.nonnegative,le_rfl⟩
    rw [(PhysicalSweep.unique_position Hk hw hf).1]
    exact chart_of_flat hf'
  intro l hl κ hk t' g hg
  rw [show min ρ 1*h^angleExponent m/64 = δ*h^angleExponent m by unfold δ;ring] at hl
  have hκ : 0 ≤ κ := hb.le.trans hk.1
  refine hz h hU' Hn Hk hA hV hh κ t' (by rwa [abs_of_nonneg hκ])
    _ hh₂ (by linarith [ha.2]) ha.1 y (‖ξ‖ • v) l hl ?_ g hg
  intro hn'
  have hv : ‖v‖ = 1 := by
    have hv := congrArg norm (hc'.velocity hw.sweep)
    rw [LinearIsometryEquiv.norm_map,unit_norm (norm_pos_iff.mp ((half_pos hb).trans hlo))] at hv
    exact hv
  have hξ : ‖‖ξ‖ • v‖ = ‖ξ‖ := by rw [norm_smul,hv,mul_one,Real.norm_eq_abs,abs_norm]
  have h₁ := ht [] (by simp) y (by rw [dist_self]; positivity) (Y.A.edge (w i)+1) κ hκ
  rw [show Shear.Path.iso z [] (point (Y.A.edge (w i)+1) z) = point (Y.A.edge (w i)+1) z from rfl,
    Shear.Billiard.Angular.phase_norm hn'] at h₁
  have h₂ : c₀*(1+‖ξ‖) ≤ ‖ξ‖/32 := by
    have h₃ := mul_le_mul_of_nonneg_left (add_le_add_right hhi 1) hc.le
    have h₄ : c₀*(1+2*D) = b/64 := by unfold c₀; field_simp
    linarith
  rw [hξ]
  refine le_trans ?_ h₁.le
  linarith [mul_le_mul_of_nonneg_right h₂ (by positivity : 0 ≤ h^angleExponent m)]

end Polygon.Transfer.NormalForm.Sectors.Mesh
