import Polygon.OrbitSpatialNarrow
import Polygon.OrbitSpatialWalk

/-! # A trace over closed, reachable words of physical retarded kernels -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Real Filter Topology MeasureTheory Set Tail Tail.Fan OrbitMark OrbitFactor
open Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window
open Cone
variable {N : ℕ} [NeZero N] {R : Body} {C D : Cutoff}
    {A : Layout N} {ρ ε : ℝ} {W : Slab}

variable {n r k : ℕ} [NeZero r] {t L : ℝ}
    {hn : 3 ≤ N} {hR : Regular N R}

def Layout.product (A : Layout N) (C D : Cutoff) (p : space N)
    (W : Slab) (h t : ℝ) (n : ℕ) (w : Fin (n+1) → Fin A.count) :=
  Window.chain (A.window p W D h t) (A.window p W C h t) n w

theorem Confined.trace (G : Confined A ρ t W) (F : Fine hn hR A ρ ε)
    (hc : Away C) (H : Surrounds D C) (x : space N)
    (hn' : 4 ≤ n) (ht : (n:ℝ)*t+t = L) :
    ∃ P : ℝ, 0 ≤ P ∧ ∀ k : ℕ, ∃ M : ℝ,
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ s ∈ Set.Icc (0:ℝ) 1,
      (∀ w, TraceBound (A.product C D (h • s • x) W h t n w) (P/h^2)) ∧
      ∀ (ι : Type) (b : HilbertBasis ι ℂ Ambient),
      ‖bandTrace (domain hn hR x h s) C h (Spectral.U (domain hn hR x h s) L) -
        ∑ w ∈ paths A.m t n, spatialTrace b (A.product C D (h • s • x) W h t n w)‖ ≤ M*h^k := by
  obtain ⟨σ,hσ,hK⟩ := lower_slope hn hR x
  obtain ⟨P,hP,hb⟩ := smooth_fourth W H.away hσ
  obtain ⟨δ,hδ,hreach⟩ := G.reaches
  let q := (Window.cap W H.away ^ (n-4) * Window.cap W hc)^2
  refine ⟨(P+q*P)/2,by unfold q; positivity,fun k => ?_⟩
  obtain ⟨M,hM⟩ := slab_rapid hn hR hc H G.captures x L hn' ht k
  refine ⟨M,?_⟩
  filter_upwards [Cone.along_arc x F.valid,Cone.along_arc x (normal_data hn hR),
    hK,hM,self_mem_nhdsWithin,(eventually_lt_nhds (zero_lt_one : (0:ℝ) < 1)).filter_mono
      nhdsWithin_le_nhds] with h hv ho hs hm hh hu s hs'
  change 0 < h at hh
  have hA := (hv s hs').family (ho s hs') G hh
  have hd := hb _ (hs s hs') h t hh hu.le
  refine ⟨hA.slab_bound hc H.away hn' hd,fun ι b => ?_⟩
  unfold Layout.product
  rw [hA.slab_trace hreach hδ hc H.away hn' hd b]
  have he := hm s hs'
  rw [Real.rpow_natCast] at he
  exact he

theorem observed (B : CircuitFamily N r k) (hn : 3 ≤ N) (hR : Regular N R)
    (hc : Away C) (x : space N) (h s : ℝ) :
    B.unscaled C hn hR h (s • x) =
    bandTrace (domain hn hR x h s) (adjusted B hc) h (Spectral.U (domain hn hR x h s) B.L) := by
  rw [bandTrace_U]
  unfold CircuitFamily.unscaled
  apply tsum_congr
  intro i
  rw [Hexagon.Packet.kernel,adjusted_chi]
  rfl

end Polygon.Transfer.NormalForm.Sectors
