import Polygon.OrbitActualImages
import Polygon.OrbitHexWaveSommerfeldMixedSite
import Polygon.OrbitEscapeUpgrade

noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Real Filter Topology MeasureTheory Set Tail Tail.Fan OrbitMark OrbitFactor
open Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window Cone
open Cone.Slab.Slice Metric
open scoped ContDiff Classical

variable {N : ℕ} [NeZero N] {R : Body} {hn : 3 ≤ N} {hR : Regular N R}
    {L r d : ℝ} {P : Subdivision hn hR L}
    {C D : Cutoff} {Y : Mesh P} {S : Window.Schedule (P.n+1)} {w : Y.SlotWord S}
    {i : Fin (S.degree+1)} {Z : Slab}
    {X : Fin (S.degree+1) → Plane} {l : Fin (S.degree+1) → Beam.Image}
    {J : Finset (Fin (S.degree+1))}

/-! Uniform image estimate for all moving gates at a single cut. -/
open Mesh
variable {G : ℝ → ℝ → Mesh.Pulse S} {x : space N}

namespace Mesh

lemma image_uniform (i : Fin (S.degree+1)) (H : Surrounds D C) (hb : BoundedPulses G) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ s ∈ Icc (0:ℝ) 1,
      ∀ (Y : Mesh P) (w : Y.SlotWord S) (K : Body) (X : Fin S.degree → Plane) (Q : Fin (S.degree+1) → ℝ),
      ‖Y.imageOuter C D K h S w i (G h s) X Q‖ ≤
        Y.siteMass S X * ‖slotFrequency S C D Q‖ * (B/h^(2*(S.degree+1))) := by
  obtain ⟨a,b,ha,hab,hf⟩ := bandpass_interval H
  obtain ⟨B,hB,hu⟩ := residue_bound i hb (ha.trans_le hab)
  refine ⟨B,hB,?_⟩
  filter_upwards [hu,self_mem_nhdsWithin] with h hR hh s hs Y w K X Q
  change 0 < h at hh
  have hn := Y.siteMass_nonneg S X
  by_cases ho : Y.imageOuter C D K h S w i (G h s) X Q = 0
  · rw [ho,norm_zero]
    positivity
  have hQ (j) : |Q j| ≤ b := by
    have hp := hf _ _ ((Y.image_support ho).2 j)
    rw [abs_of_pos (ha.trans_le hp.1)]
    exact hp.2
  have he : ‖((↑(2*π*h):ℂ)⁻¹)^(S.degree+1)‖ ≤ 1 / h^(S.degree+1) := by
    rw [norm_pow,norm_inv,Complex.norm_real,Real.norm_of_nonneg (by positivity),inv_pow,← one_div]
    exact one_div_le_one_div_of_le (pow_pos hh _) (pow_le_pow_left₀ hh.le
      (le_mul_of_one_le_left hh.le (by linarith [pi_gt_three])) _)
  rw [imageOuter,norm_mul,norm_mul,norm_mul,mul_assoc _ ‖((↑(2*π*h):ℂ)⁻¹)^(S.degree+1)‖]
  refine mul_le_mul (mul_le_mul_of_nonneg_right (Y.outer_masks_le S w i X K) (norm_nonneg _))
    ?_ (by positivity) (by positivity)
  refine (mul_le_mul he (hR s hs X Q hQ) (norm_nonneg _) (by positivity)).trans ?_
  rw [div_mul_div_comm,one_mul,two_mul,← pow_add]


end Mesh
namespace Mobile

variable (F : Mobile Y Z)

lemma envelope (S : Window.Schedule (P.n+1)) :
    ∃ J : (Fin S.degree → Plane) → ℝ, Integrable J ∧
      ∀ z (hz : F.Ready z) X, (F.place z hz).siteMass S X ≤ J X := by
  obtain ⟨g,hg,hn,hm⟩ := F.majorant
  let u := fun x => ∑ _i : Fin Y.A.count, g x
  have hu : Integrable u := integrable_finsetSum _ (fun _ _ => hg)
  refine ⟨fun X => ∏ j, u (X j), Integrable.fintype_prod (f:=fun _ : Fin S.degree => u)
    (μ:=fun _ => volume) (fun _ => hu),?_⟩
  intro z hz X
  apply Finset.prod_le_prod (fun j _ => (F.place z hz).A.nonneg (X j))
  exact fun j _ => Finset.sum_le_sum (fun k _ => hm z hz k (X j))

def Test (C D : Cutoff) (x : space N) (S : Window.Schedule (P.n+1))
    (w : Y.SlotWord S) (i : Fin (S.degree+1)) (G : ℝ → ℝ → Mesh.Pulse S)
    (h s : ℝ) : Set ((Fin S.degree → Plane) × (Fin (S.degree+1) → ℝ)) :=
  {p | ∃ hz : F.Ready (h • s • x), (F.place _ hz).imageOuter C D
    (domain hn hR x h s) h S w i (G h s) p.1 p.2 ≠ 0}

def left (i : Fin (S.degree+1)) (G : ℝ → ℝ → Mesh.Pulse S) (h s : ℝ)
    (p : (Fin S.degree → Plane) × (Fin (S.degree+1) → ℝ)) (v : Plane) :=
  G h s i (splice i p.1 0 (previous i)) v (p.2 i)
def right (i : Fin (S.degree+1)) (G : ℝ → ℝ → Mesh.Pulse S) (h s : ℝ)
    (p : (Fin S.degree → Plane) × (Fin (S.degree+1) → ℝ)) (v : Plane) :=
  G h s (i+1) v (splice i p.1 0 (i+1)) (p.2 (i+1))

abbrev TestRapid (C D : Cutoff) (x : space N) (S : Window.Schedule (P.n+1))
    (w : Y.SlotWord S) (i : Fin (S.degree+1)) (G : ℝ → ℝ → Mesh.Pulse S) :=
  Escape.PairRapid (F.Test C D x S w i G)
    (fun h s => interior (domain hn hR x h s).pts) (left (S:=S) i G) (right (S:=S) i G)

end Mobile
end Polygon.Transfer.NormalForm.Sectors
