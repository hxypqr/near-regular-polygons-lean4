import Polygon.OrbitHexWaveSommerfeldMixedKernel
import Polygon.OrbitHexWaveSommerfeldRadialTick
import Polygon.OrbitHexWaveSommerfeldAdjacent

/-! A uniform logarithmic-ray test at one sample removes the entire
mixed image. The two incident terms can be exact physical kernels. -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Real Filter Topology MeasureTheory Set Tail Tail.Fan OrbitMark OrbitFactor
open Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window Cone
open Cone.Slab.Slice Metric
open scoped ContDiff

variable {N : ℕ} [NeZero N] {R : Body} {hn : 3 ≤ N} {hR : Regular N R}
    {L r d : ℝ} {P : Subdivision hn hR L}
    {C D : Cutoff} {Y : Mesh P} {S : Window.Schedule (P.n+1)} {w : Y.SlotWord S}
    {i : Fin (S.degree+1)} {Z : Slab}
    {X : Fin (S.degree+1) → Plane} {l : Fin (S.degree+1) → Beam.Image}
    {J : Finset (Fin (S.degree+1))}

variable {j : Fin N} {ε δ : ℝ}

namespace Beam

def TickDecay (hn : 3 ≤ N) (hR : Regular N R) (j : Fin N)
    (a b c : Plane) (d ε : ℝ) (hδ : 0 < δ)
    (f : Plane → ℂ) (U V : SiteKernel N) : Prop :=
  ∀ k : ℕ, ∃ B : ℝ, 0 ≤ B ∧ ∀ h ∈ Ioc (0:ℝ) 1, ∀ z ∈ closedBall (0:space N) d,
    Tail.Fan.NormalData (body hn hR z) z →
    ∀ x ∈ closedBall a d, x ∈ interior (body hn hR z).pts →
    ∀ y ∈ closedBall b ε, y ∈ interior (body hn hR z).pts →
    ∀ w ∈ closedBall c d, w ∈ interior (body hn hR z).pts →
    ∀ p ∈ closedBall (1:ℝ) d, ∀ q ∈ closedBall (1:ℝ) d,
      ‖∫ t in (0:ℝ)..1, Radial.tickWeight hδ t *
        (let v := Radial.point (point (j+1) z) y (Radial.tick δ t)
         f v * U z h x v p * V z h v w q)‖ ≤ B*h^k

end Beam

namespace Mesh

theorem mixed_tick_rate (H : Surrounds D C) (hc : Y.Centered S w X d)
    (hw : w ∈ Y.surviving r Z S) (hd : 0 < d) (hb : InBand C D d)
    {σ : ℝ} (hp : RadialPatch hn hR j (X i) ε σ) (hs : d ≤ σ)
    (hδ : 0 < δ) (hδ' : δ ≤ σ)
    (he : Beam.TickDecay hn hR j (X (previous i)) (X i) (X (i+1)) d ε hδ
      (Y.A.m (w i)).f (Y.siteKernel Z S w X J l i) (Y.siteKernel Z S w X J l (i+1)))
    (x : space N) (q : ℝ) :
    Rate q (Y.mixedValue Z C D x S w X J l) := by
  refine mixed_site_rate (i:=i) H hc hw hd hb ?_ x q
  intro k
  obtain ⟨B,hB,ht⟩ := he k
  let M := volume.real (closedBall (X i) ε)
  have hM : 0 ≤ M := measureReal_nonneg
  refine ⟨B*M,mul_nonneg hB hM,?_⟩
  intro h hh z hz hg a ha ha' c hc' hc'' p hp' q hq
  have hF := Y.site_integrable Z S w X J l hg i h p q a c
  rw [mul_right_comm B M]
  refine hp.tick_bound (closedBall_subset_closedBall hs hz) hδ hδ' hF.integrableOn ?_
    (mul_nonneg hB (pow_nonneg hh.1.le k)) ?_
  · intro y hy
    apply closedBall_subset_closedBall hs (hc.mask hw i ?_)
    intro h₀
    apply hy
    simp only [h₀,zero_mul]
  exact fun y hy hy' => ht h hh z hz hg a ha ha' y hy hy' c hc' hc'' p hp' q hq

end Mesh
end Polygon.Transfer.NormalForm.Sectors

