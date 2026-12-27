import Polygon.OrbitStageExtended
import Polygon.OrbitUnfoldWord

/-! # Recovering the exact zero at a discarded word -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Unfold
open Real Filter Topology MeasureTheory Set Tail Tail.Fan OrbitMark OrbitFactor CornerRate
open Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window Cone Cone.Slab
open Shear Shear.Billiard Wall
open scoped Classical ContDiff
variable {n : ℕ} [NeZero n] {K : Body} {z : space n} {L : Beam n} {i : Fin n}
    {x y : Plane} {e f : Bool} {a : Beam.Image}

open Coherent.Moving Metric
variable {R : Body} {hn : 3 ≤ n} {hR : Regular n R}
    {L₀ : ℝ} {P : Subdivision hn hR L₀} {Y : Mesh P} {Z : Slab}
    {S : Window.Schedule (P.n+1)} {w : Y.SlotWord S}
    {X : Fin (S.degree+1) → Plane} {m : Fin (S.degree+1) → Option (Fin n)}
    {J : Finset (Fin (S.degree+1))} {l : Fin (S.degree+1) → Beam.Image}
    {C D : Cutoff} {h d : ℝ}

open Mesh CornerPlan Stage
open scoped Fin.CommRing
set_option maxHeartbeats 650000
variable {ℓ η : ℝ} {ρ : Accuracy P} {r : ℕ} {A : Stage.Spot Y Z ℓ η ρ S w}

variable (A : Stage.Spot Y Z ℓ η ρ S w) (F : Mobile Y Z)
    {ι : Type}

private theorem rate_zero {f : ℝ → ℂ}
    (hf : Rate ((r:ℝ)/2-3/4) (fun h s => h^((r:ℝ)/2-1) • f s)) :
    ∀ s ∈ Icc (0:ℝ) 1, f s = 0 := by
  intro s hs
  obtain ⟨A,hA⟩ := hf
  have ht : Tendsto (fun h : ℝ => A*h^((1:ℝ)/4)) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous (fun h : ℝ => A*h^((1:ℝ)/4)) := by fun_prop (disch := norm_num)
    simpa [Real.zero_rpow (by norm_num : (1:ℝ)/4 ≠ 0)] using
      (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s:=Ioi 0))
  apply norm_le_zero_iff.mp
  apply ge_of_tendsto ht
  filter_upwards [hA,self_mem_nhdsWithin] with h ha (hh : 0 < h)
  have hx := ha s hs
  rw [norm_smul,Real.norm_of_nonneg (by positivity),
      show (r:ℝ)/2-3/4 = ((r:ℝ)/2-1)+(1/4) by ring, Real.rpow_add hh, mul_left_comm] at hx
  exact le_of_mul_le_mul_left hx (by positivity)

variable {A} (hr : 0 < r) (hd : Extended ℓ ρ)
    (hz : Confined Y.A P.radius (P.t+P.t) Z) (hc : Away C) (H : Surrounds D C)
    (hb : Mesh.InBand C D A.d) (hm : Sheet A m)
include hr hd hz hc H hb hm

theorem supported_label_rate (hf : A.Fixed r) (hl : l ∈ A.sheet) (x : space n) (k : ℕ) :
    Rate ((r:ℝ)/2-3/4) (fun h s =>
      mass F S w A.center A.free m (openBundle hf.strict) l C D x (truncationOrder S k) h s -
        h^((r:ℝ)/2-1) • entry A F m C D l x s) := by
  have ht := hm.2.self_of_nhds
  rw [regular_zero hn hR] at ht
  have he := hd.atlas hf hr hl F w rfl A.support m hm.1 ht
    (openBundle hf.strict) (openBundle_open hf.strict) hc H.away hb
  by_cases I : Mesh.Seed P S (Y.A.edge ∘ w) A.center l
  · rw [dif_pos I] at he
    have he' := he.rate hz x k
    have hcard : (directSet (Y.A.edge ∘ w) (elapsed P S) A.center)ᶜ.card = r := hf.2.2.1
    simpa only [entry,dif_pos I,Stage.Spot.free,hcard] using he'
  rw [dif_neg I] at he
  simpa only [entry,dif_neg I,smul_zero,sub_zero,Stage.Spot.free] using! he x (truncationOrder S k) ((r:ℝ)/2-3/4)

theorem supported_word_rate (hf : A.Fixed r) (b : HilbertBasis ι ℂ Ambient) (x : space n) :
    Rate ((r:ℝ)/2-3/4) (fun h s => spatialTrace b (F.product (h • s • x) hc H.away h S w) -
      h^((r:ℝ)/2-1) • value A F m C D x s) := by
  have hu := expansion F hf (sheet_of A hd.1).1 hm b hc H (openBundle hf.strict)
    x ((r:ℝ)/2-3/4) (k:=r) (by linarith [show (0:ℝ) ≤ r by positivity])
  have hp := Rate.sum A.sheet _ (fun _ hl => supported_label_rate F hr hd hz hc H hb hm hf hl x r)
  simpa only [value,if_neg hf.1,Finset.sum_sub_distrib,← Finset.smul_sum,sub_add_sub_cancel]
    using hu.add hp



theorem missed_value (hf : A.Fixed r) (hmiss : Y.slotMiss Z S w) (x : space n) :
    ∀ s ∈ Icc (0:ℝ) 1, value A F m C D x s = 0 := by
  obtain ⟨_,b,_⟩ := exists_hilbertBasis ℂ Ambient
  have hu := F.slot_rapid b hc H.away x ((r:ℝ)/2-3/4) w hmiss
  have h := supported_word_rate F hr hd hz hc H hb hm hf b x
  apply rate_zero (r:=r)
  simpa only [neg_one_mul,← sub_eq_add_neg,sub_sub_cancel] using
    hu.add (constant_rate h (-1))

end Polygon.Transfer.NormalForm.Sectors.Unfold
