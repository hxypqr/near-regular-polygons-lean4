import Polygon.OrbitPacketBeforeWall
import Polygon.OrbitPacketWindows

/-! Angular windows on small interior and wall charts of an actual ray. -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Mesh
open Real Filter Topology Set MeasureTheory Tail Tail.Fan OrbitMark OrbitFactor CornerRate
open Cone Cone.Slab Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window
open Evolution Coherent Coherent.Moving Shear.Billiard Shear.Billiard.Angular
open CutOrder ContinuousLinearMap Metric
open scoped SchwartzMap ContDiff Fin.CommRing ComplexConjugate
variable {N m : ℕ} [NeZero N] {R : Body} {hn : 3 ≤ N} {hR : Regular N R}
    {L : ℝ} {P : Subdivision hn hR L} {Y : Mesh P} {S : Window.Schedule (P.n+1)}
    {Z : Slab} {C D : Cutoff} {w : Y.SlotWord S} {i : Fin (S.degree+1)}
    {A : Finset (Fin (S.degree+1))}
    {z : space N} {K : Body} {U : Set 𝓢(Plane,ℂ)} {r b a : ℝ}

set_option maxHeartbeats 1400000 in
theorem Shielded.screen_family (H : Y.Shielded Z S w i)
    (F : Mobile Y Z) (hz : Confined Y.A P.radius (P.t+P.t) Z)
    (hL : 0 ≤ L) (m : ℕ) (q : ℝ) :
    ∃ s : ℝ, 0 < s ∧ ∀ ρ : ℝ, 0 < ρ → ρ ≤ s →
    ∀ U : Set 𝓢(Plane,ℂ), Bornology.IsVonNBounded ℂ U →
    ∃ (V : Set 𝓢(Plane,ℂ)) (M : ℝ), Bornology.IsVonNBounded ℂ V ∧ 0 ≤ M ∧
    ∀ᶠ z in 𝓝 (0:space N),
      let K := body hn hR z
      ∀ hF : F.Ready z, Tail.Fan.NormalData K z → NearTable z K →
      (Y.A.supports (w (previous i)) ∩ interior K.pts).Nonempty →
      ∀ h ∈ Ioc (0:ℝ) 1, ∀ hh : 0 < h,
      let γ := h^angleExponent m
      let D := (F.place z hF).gates S w i
      let W := angleScreen z (Y.A.edge (w i)) L γ
      ∀ (x ξ : Plane) (l : Option (Fin N)), diskChart z K x (min (ρ/2) 1*γ/64) l →
      let v := fun g => fold (room K) z l (Coherent.Moving.packet g hh x ξ)
      ∀ g ∈ U, ∃ f ∈ V, ‖W.multiplier (D.multiplier (v g)) - D.multiplier (v f)‖ ≤ M*h^q := by
  obtain ⟨s,hs,hcl⟩ := H.clearance hz
  obtain ⟨r,R,hr,han⟩ := H.annular
  refine ⟨s,hs,?_⟩
  intro ρ hρ hle U hU
  obtain ⟨V,hV,hv⟩ := lifted_family (N:=N) hU hr R L m
  have hb : 0 < s/16 := by positivity
  obtain ⟨M,hM,ht⟩ := wall_screen_tail hU m hb q
  refine ⟨U ∪ V,M,hU.union hV,hM,?_⟩
  filter_upwards [hcl,han,Y.fine.valid] with z hc ha hA K hF hn' hK he h hh hh' γ D W x ξ l hl v g hg
  obtain ⟨p,hp,hp'⟩ := he
  have hsup (u : Plane) (hu : D.f u ≠ 0) : u ∈ Y.A.supports (w i) :=
    hF.support _ (subset_tsupport D.f hu)
  cases l with
  | none =>
    obtain ⟨f,hf,he'⟩ := hv z K hn' (Y.A.edge (w i)) h hh x ξ g hg
    refine ⟨f,Or.inr hf,?_⟩
    have h₀ : W.multiplier (D.multiplier (v g)) = D.multiplier (v f) := by
      apply interior_screen_exact
      filter_upwards [he'] with u hu hu' hd
      exact hu hu' (ha p hp u (hsup u hd) u (by simp))
    rw [h₀,sub_self,norm_zero]
    positivity
  | some j =>
    refine ⟨g,Or.inl hg,ht g hg h hh hh' x ξ K (Shear.Path.mirrorIso z j) D W ?_⟩
    intro u hu hd hw
    obtain ⟨y,hy,hy',_⟩ := hl
    have hγ : γ ∈ Ioc (0:ℝ) 1 := window_width hh m
    have hW := angleScreen_spec z (Y.A.edge (w i)) L hγ.1
    have h₁ := hc hn' hK hA p hp hp' u (hsup u hd) hu u (by simp) L γ hL hγ (hW.away u hw)
    have h₂ : s*γ/8 ≤ dist y u := le_of_not_gt fun h => (hK.edge_mem hy).2 (h₁ h)
    have h₃ := mul_le_mul_of_nonneg_right (show min (ρ/2) 1 ≤ s by
      linarith [min_le_left (ρ/2) (1:ℝ)]) hγ.1.le
    have h₄ := mem_ball.mp hy'
    have h₅ := dist_triangle u x y
    have h₆ := dist_triangle (reflectSide j z u) x y
    rw [arena_mirror_dist hy] at h₆
    change s/16*γ ≤ dist u x ∧ s/16*γ ≤ dist (reflectSide j z u) x
    constructor <;> linarith [dist_comm x y,dist_comm y u,mul_pos hs hγ.1]

end Polygon.Transfer.NormalForm.Sectors.Mesh
