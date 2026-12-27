import Polygon.OrbitUnfoldRecord
import Polygon.OrbitUnfoldSimultaneous

/-! # A formula for each physical word in terms of its aligned axes -/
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

def entry (m : Fin (S.degree+1) → Option (Fin n)) (C D : Cutoff)
    (l : Fin (S.degree+1) → Beam.Image) (x : space n) (s : ℝ) :=
  if I : Mesh.Seed P S (Y.A.edge ∘ w) A.center l then I.amount F rfl m C D x s else 0

def value (m : Fin (S.degree+1) → Option (Fin n)) (C D : Cutoff)
    (x : space n) (s : ℝ) : ℂ :=
  if A.Varying then 0 else ∑ l ∈ A.sheet, entry A F m C D l x s

variable {A} (hr : 0 < r) (hd : Resolves ℓ ρ) (hw : w ∈ Y.surviving ℓ Z S)
    (hz : Confined Y.A P.radius (P.t+P.t) Z) (hc : Away C) (H : Surrounds D C)
    (hb : Mesh.InBand C D A.d) (hm : Sheet A m)
include hr hd hw hz hc H hb hm

theorem label_rate (hf : A.Fixed r) (hl : l ∈ A.sheet) (x : space n) (k : ℕ) :
    Rate ((r:ℝ)/2-3/4) (fun h s =>
      mass F S w A.center A.free m (openBundle hf.strict) l C D x (truncationOrder S k) h s -
        h^((r:ℝ)/2-1) • entry A F m C D l x s) := by
  have ht := hm.2.self_of_nhds
  rw [regular_zero hn hR] at ht
  have he := atlas hf hr hd hl F w rfl hw A.centered m hm.1 ht
    (openBundle hf.strict) (openBundle_open hf.strict) hc H.away hb
  by_cases I : Mesh.Seed P S (Y.A.edge ∘ w) A.center l
  · rw [dif_pos I] at he
    have he' := he.rate hz x k
    have hcard : (directSet (Y.A.edge ∘ w) (elapsed P S) A.center)ᶜ.card = r := hf.2.2.1
    simpa only [entry,dif_pos I,Stage.Spot.free,hcard] using he'
  rw [dif_neg I] at he
  simpa only [entry,dif_neg I,smul_zero,sub_zero,Stage.Spot.free] using! he x (truncationOrder S k) ((r:ℝ)/2-3/4)

theorem word_rate (hc' : A.Varying ∨ A.Fixed r) (b : HilbertBasis ι ℂ Ambient) (x : space n) :
    Rate ((r:ℝ)/2-3/4) (fun h s => spatialTrace b (F.product (h • s • x) hc H.away h S w) -
      h^((r:ℝ)/2-1) • value A F m C D x s) := by
  rcases hc' with hv|hf
  · simpa only [value,if_pos hv,smul_zero,sub_zero] using
      A.varying_rate hd.disperses hw F hc H hb b hv x ((r:ℝ)/2-3/4)
  have hu := expansion F hf (sheet_of A hd).1 hm b hc H (openBundle hf.strict)
    x ((r:ℝ)/2-3/4) (k:=r) (by linarith [show (0:ℝ) ≤ r by positivity])
  have hp := Rate.sum A.sheet _ (fun _ hl => label_rate F hr hd hw hz hc H hb hm hf hl x r)
  simpa only [value,if_neg hf.1,Finset.sum_sub_distrib,← Finset.smul_sum,sub_add_sub_cancel]
    using hu.add hp


end Polygon.Transfer.NormalForm.Sectors.Unfold
