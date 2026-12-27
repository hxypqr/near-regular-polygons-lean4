import Polygon.OrbitActualImages

/-! Finite strict symbols and signed direct images on a moving mesh.
The physical domain indicator and the moving partition both remain inside the integral. -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Mobile
open Real Filter Topology MeasureTheory Set Tail Tail.Fan OrbitMark OrbitFactor CornerRate
open Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window Cone Cone.Slab
open Mesh
open scoped Classical ContDiff
variable {N : ℕ} [NeZero N] {R : Body} {hn : 3 ≤ N} {hR : Regular N R}
    {L : ℝ} {P : Subdivision hn hR L} {Y : Mesh P} {Z : Slab} {C D : Cutoff}
    {ι : Type} {z : space N} {h ρ d : ℝ} {K : Body}
    {S : Window.Schedule (P.n+1)} {w : Y.SlotWord S}
    {X : Fin (S.degree+1) → Plane} {l : Fin (S.degree+1) → Beam.Image}
    {J : Finset (Fin (S.degree+1))}
variable (F : Mobile Y Z)

variable (S : Window.Schedule (P.n+1)) (w : Y.SlotWord S)
    (X : Fin (S.degree+1) → Plane) (J : Finset (Fin (S.degree+1)))
    (V : Y.SeriesBundle Z S w J) (l : Fin (S.degree+1) → Beam.Image)

def symbol (C D : Cutoff) (K : Body) (k : ℕ) (z : space N) (h : ℝ)
    (v : CycleSpace S.degree) :=
  F.amplitude C D S w K z v *
    ∏ i, Y.classicalFactor Z S w J V l k z h i (v.1 (previous i)) (v.1 i) (v.2 i)

def cyclicField (C D : Cutoff) (K : Body) (k : ℕ) (z : space N) (h : ℝ)
    (v : CycleSpace S.degree) :=
  Hexagon.Packet.phase (Y.slotPhase S w X J l z v / h) * F.symbol S w J V l C D K k z h v

def cyclicValue (C D : Cutoff) (x : space N) (k : ℕ) (h s : ℝ) :=
  slotScale S J h * ∫ v,
    F.cyclicField S w X J V l C D (domain hn hR x h s) k (h • s • x) h v

lemma field_phase (C D : Cutoff) (K : Body) (k : ℕ) (z : space N) (hh : 0 < h)
    (v : CycleSpace S.degree) :
    F.pulseDensity C D S w K z h (Y.truncatedPath Z S w X J V l k z h) v =
      slotScale S J h * F.cyclicField S w X J V l C D K k z h v := by
  simp only [pulseDensity,truncated_phase Y Z S w X J V l k z hh,Finset.prod_mul_distrib,
    phase_product]
  rw [← Finset.prod_filter,show Finset.univ.filter (fun i => i ∈ J) = J by ext; simp,
    Finset.prod_const]
  simp only [cyclicField,slotPhase,Beam.action,Finset.sum_div,div_mul_eq_mul_div,
    symbol,slotScale]
  ring

set_option maxHeartbeats 1300000 in
theorem cyclic_estimate (h₅ : 5 ≤ N) (H : Surrounds D C) (x : space N) (k : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ s ∈ Icc (0:ℝ) 1,
      Integrable (F.cyclicField S w X J V l C D (domain hn hR x h s) (truncationOrder S k)
        (h • s • x) h) ∧
      ‖F.signedValue C D S w X J l x h s -
        F.cyclicValue S w X J V l C D x (truncationOrder S k) h s‖ ≤ M*h^k := by
  let A := beams (Y.A.edge ∘ w) (elapsed P S) X
  let W := Y.slotApertures Z S
  obtain ⟨a,b,ha,hab,hb⟩ := bandpass_interval H
  have hb' := ha.le.trans hab
  choose E hE he using Y.truncated_error Z S w X J V l (truncationOrder S k) ha
  choose B hB hc using Beam.mixed_cost A J W
  obtain ⟨M,hM,hm⟩ := Beam.product_transfer (fun i => B i * (1+b)) E
    (fun i => mul_nonneg (hB i) (by positivity)) hE (k+(S.degree+1))
  obtain ⟨R,hR',hr⟩ := F.amplitude_cost C D S w
  have hj : ∀ᶠ z in 𝓝 (0:space N), ∀ i, Tail.Fan.delta z (A i).edge < π/2 :=
    eventually_all.mpr (fun i => (delta_continuous hn (A i).edge).tendsto.eventually
      (eventually_lt_nhds (obtuse_zero h₅ (A i).edge)))
  refine ⟨R*M,by positivity,?_⟩
  filter_upwards [Cone.along_arc x (eventually_all.mpr he),Cone.along_arc x hj,
    Cone.along_arc x (normal_data hn hR), Cone.along_arc x F.ready,self_mem_nhdsWithin,
    (eventually_le_nhds (zero_lt_one : (0:ℝ) < 1)).filter_mono nhdsWithin_le_nhds]
    with h he' hj' hG hF (hh : 0 < h) hu s hs
  let z := h • s • x
  let K := domain hn hR x h s
  have G : Tail.Fan.NormalData K z := hG s hs
  have hh' : h ∈ Ioc (0:ℝ) 1 := ⟨hh,hu⟩
  let t := truncationOrder S k
  let f := F.pulseDensity C D S w K z h (Y.partialPath Z S A J z h l)
  let g := F.pulseDensity C D S w K z h (Y.truncatedPath Z S w X J V l t z h)
  have hf : Integrable f := F.mixed_integrable C D S w X J (hF s hs) G h l
  have hg : Measurable g := (F.place z (hF s hs)).image_measurable C D K h S w _
    (Y.truncated_measurable Z S w X J V l t z h)
  obtain ⟨hu',hbound⟩ := hr z (hF s hs) K
  have hw (v : CycleSpace S.degree) :
      ‖f v - g v‖ ≤ ‖F.amplitude C D S w K z v‖ * (M*h^k) := by
    unfold f g pulseDensity
    apply Beam.weight_bound hM hh
    intro hv
    have hv' := F.active_support (hF s hs) (C:=C) (D:=D) (S:=S) (w:=w) (K:=K) (v:=v) hv
    have hq (i) : |v.2 i| ∈ Icc a b := by
      have hi := hb _ _ (hv' i).2.2
      rw [abs_of_pos (ha.trans_le hi.1)]
      exact hi
    apply hm h hh'
    · intro i
      exact Beam.scale_cost (hB i) hh' (hq i).2
        (hc i G (hj' s hs i).le h (elapsed P S) l (v.1 (previous i)) (v.1 i) (v.2 i))
    · intro i
      exact he' s hs i G _ (hv' (previous i)).2.1 (hv' (previous i)).1 _ (hv' i).2.1
        (hv' i).1 h hh _ (hq i).1
  have hi : Integrable g := by
    refine ((hu'.norm.mul_const (M*h^k)).add hf.norm).mono' hg.aestronglyMeasurable ?_
    filter_upwards with v
    refine (norm_le_norm_sub_add _ (f v)).trans ?_
    rw [norm_sub_rev]
    exact add_le_add (hw v) le_rfl
  have hs₀ : slotScale S J h ≠ 0 := by
    have hp : (↑(2*π*h):ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
    have hr₀ : (√h:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (sqrt_pos.mpr hh).ne'
    exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero hp)) (pow_ne_zero _ (inv_ne_zero hr₀))
  have heq : g = fun v => slotScale S J h * F.cyclicField S w X J V l C D K t z h v :=
    funext (F.field_phase S w X J V l C D K t z hh)
  constructor
  · apply (hi.const_mul (slotScale S J h)⁻¹).congr
    filter_upwards with v
    rw [heq,inv_mul_cancel_left₀ hs₀]
  have herr := Beam.weighted_integral hu' hbound hf hi hM hh k hw
  rw [heq,integral_const_mul] at herr
  exact herr

end Polygon.Transfer.NormalForm.Sectors.Mobile
