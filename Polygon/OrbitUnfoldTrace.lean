import Polygon.OrbitUnfoldAmounts
import Polygon.OrbitEscapeCharts

/-! # Actual moving wave trace in a uniform family of full disks -/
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

def disks (P : Subdivision hn hR L₀) : Stage.Test P :=
  fun S _ X d => d ≤ P.t/8 ∧ ∃ m : Fin (S.degree+1) → Option (Fin n),
    (∀ j i, m j = some i → X j ∈ edge 0 i) ∧
    ∀ᶠ z in 𝓝 (0:space n), ∀ j, diskChart z (body hn hR z) (X j) (4*d) (m j)

theorem disks_small (h₅ : 5 ≤ n) (hℓ : 0 < ℓ) {e : Fin (S.degree+1) → Fin n}
    (hx : Reference P ℓ S e X) : ∀ᶠ d in 𝓝[>] (0:ℝ), disks P S e X d := by
  have ha (i) : X i ∈ R.pts := by rw [← regular_zero hn hR]; exact (hx.1 i).1
  have hb (i) (j : Fin n) : X i ≠ point j 0 := dist_pos.mp ((half_pos hℓ).trans_le ((hx.1 i).2 j))
  have ht : Tendsto (fun a : ℝ => 2*a) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · have h : Continuous (fun a : ℝ => (2:ℝ)*a) := by fun_prop
      simpa using (h.tendsto 0).mono_left (nhdsWithin_le_nhds (s:=Ioi 0))
    filter_upwards [self_mem_nhdsWithin] with a (ha : 0 < a) using mul_pos two_pos ha
  filter_upwards [(eventually_le_nhds (show 0 < P.t/8 from by linarith [P.pos])).filter_mono
    nhdsWithin_le_nhds,ht.eventually (charts h₅ hR ha hb)] with d hd hh
  exact ⟨hd,by simpa only [show 4*d = 2*(2*d) by ring] using hh⟩

variable (F : Mobile Y Z)
theorem comparison (hf : A.Fixed r) (hd : A.d ≤ P.t/8) (hm : Sheet A m)
    (V : Y.SeriesBundle Z S w A.free) (H : Surrounds D C) (x : space n) (k : ℕ) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ s ∈ Icc (0:ℝ) 1,
      (∑ l ∈ A.sheet, mass F S w A.center A.free m V l C D x (truncationOrder S k) h s) =
      ∑ l ∈ A.sheet, F.cyclicValue S w A.center A.free V l C D x (truncationOrder S k) h s := by
  have ha : ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ l ∈ A.sheet, ∀ s ∈ Icc (0:ℝ) 1,
      Integrable (F.cyclicField S w A.center A.free V l C D (domain hn hR x h s)
        (truncationOrder S k) (h • s • x) h) := by
    rw [eventually_all_finset]
    intro l _
    filter_upwards [(F.cyclic_estimate S w A.center A.free V l A.high H x k).choose_spec.2]
      with h hh s hs
    exact (hh s hs).1
  have hu : ∀ᶠ z in 𝓝 (0:space n), ∀ l ∈ A.sheet, ∀ {K : Body}, Tail.Fan.NormalData K z →
      ∀ (C D : Cutoff) (k : ℕ) (h : ℝ), 0 < h →
        F.filled S w A.free V l C D K k z h = F.symbol S w A.free V l C D K k z h :=
    (eventually_all_finset A.sheet).mpr fun _ hl =>
      F.filled_eq A.high A.pos A.reference hl hd A.centered V
  have hp := (Y.positive.trans A.short.1).trans A.margin
  have hg := gate_support F (show 0 < 4*A.d by linarith) A.support (by linarith) hm.1
  filter_upwards [ha,Cone.along_arc x hu,Cone.along_arc x (normal_data hn hR),
    Cone.along_arc x hg,Cone.along_arc x hm.2,Cone.along_arc x (Billiard.nearby hn hR),
    self_mem_nhdsWithin] with h hi he hG hs hc hH (hh : 0 < h) s ht
  have ht' := total F (walls hf hm.1) (hH s ht) (hc s ht) V C D (truncationOrder S k) h
    (hs s ht) (fun l hl => he s ht l hl (hG s ht) C D _ h hh) (fun l hl => hi l hl s ht)
  change (∑ l ∈ A.sheet, _) = (↑(Seam.seams m).powerset.card : ℂ) * ∑ l ∈ A.sheet, _ at ht'
  simp only [scaled,Mobile.cyclicValue,← Finset.mul_sum]
  rw [ht',weight,Complex.ofReal_inv,Complex.ofReal_natCast,inv_mul_cancel_left₀]
  · rfl
  have hp' : (Seam.seams m).powerset.card ≠ 0 := by rw [Finset.card_powerset]; positivity
  exact_mod_cast hp'

theorem expansion {ι : Type} (hf : A.Fixed r) (hd : A.d ≤ P.t/8) (hm : Sheet A m)
    (b : HilbertBasis ι ℂ Ambient) (hc : Away C) (H : Surrounds D C)
    (V : Y.SeriesBundle Z S w A.free) (x : space n) (q : ℝ) {k : ℕ} (hk : q ≤ k) :
    Rate q (fun h s => spatialTrace b (F.product (h • s • x) hc H.away h S w) -
      ∑ l ∈ A.sheet, mass F S w A.center A.free m V l C D x (truncationOrder S k) h s) := by
  obtain ⟨B,hB⟩ := F.cyclic_expansion A.high b hc H hf.window.near
    (Mobile.width_exists A.high A.pos A.reference).choose_spec.2.1.1
    (hf.window.short.narrow le_rfl S w A.center) V x q hk
  refine ⟨B,?_⟩
  filter_upwards [hB,comparison F hf hd hm V H x k] with h hh he s hs
  rw [he s hs]
  exact hh s hs


end Polygon.Transfer.NormalForm.Sectors.Unfold
