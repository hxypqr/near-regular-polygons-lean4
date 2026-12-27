import Polygon.OrbitEscapeRate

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

namespace Mobile
open Mesh CornerPlan
variable (F : Mobile Y Z)

set_option maxHeartbeats 800000 in
lemma test_cost {G : ℝ → ℝ → Pulse S} (H : Surrounds D C) (x : space N)
    (hm : MeasurablePulses G) (hb : BoundedPulses G) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ s ∈ Icc (0:ℝ) 1,
      ∀ p ∈ F.Test C D x S w i G h s,
        Measurable (left (S:=S) i G h s p) ∧ Measurable (right (S:=S) i G h s p) ∧
        ∀ v, ‖left (S:=S) i G h s p v‖ ≤ M/h ∧ ‖right (S:=S) i G h s p v‖ ≤ M/h := by
  obtain ⟨a,b,ha,hab,hf'⟩ := bandpass_interval H
  obtain ⟨A,hA,ha'⟩ := hb i
  obtain ⟨B,hB,hb'⟩ := hb (i+1)
  have hb₀ := ha.trans_le hab
  refine ⟨(A+B)*(1+b),by positivity,?_⟩
  filter_upwards [hm,ha',hb',self_mem_nhdsWithin,
    (eventually_le_nhds (zero_lt_one : (0:ℝ) < 1)).filter_mono nhdsWithin_le_nhds]
    with h h₁ h₂ h₃ (hh : 0 < h) hl s hs' p hp
  obtain ⟨hz,ho⟩ := hp
  have hQ (j) : |p.2 j| ≤ b := by
    have hq := hf' _ _ ((developed_support ho).2 j)
    rw [abs_of_pos (ha.trans_le hq.1)]
    exact hq.2
  have hx := (h₁ s hs' i).comp (show Measurable
    (fun v : Plane => ((splice i p.1 0 (previous i),v),p.2 i)) by fun_prop)
  have hy := (h₁ s hs' (i+1)).comp (show Measurable
    (fun v : Plane => ((v,splice i p.1 0 (i+1)),p.2 (i+1))) by fun_prop)
  refine ⟨hx,hy,?_⟩
  have hcost (j) : 1+|p.2 j/h| ≤ (1+b)/h := by
    rw [abs_div,abs_of_pos hh,show 1+|p.2 j|/h = (h+|p.2 j|)/h by
      rw [add_div,div_self hh.ne']]
    exact div_le_div_of_nonneg_right (add_le_add hl (hQ j)) hh.le
  intro v
  rw [mul_div_assoc]
  exact ⟨(h₂ s hs' (splice i p.1 0 (previous i)) v (p.2 i)).trans (mul_le_mul (le_add_of_nonneg_right hB)
    (hcost i) (by positivity) (by positivity)),
    (h₃ s hs' v (splice i p.1 0 (i+1)) (p.2 (i+1))).trans (mul_le_mul (le_add_of_nonneg_left hA)
    (hcost (i+1)) (by positivity) (by positivity))⟩

set_option maxHeartbeats 1200000 in
theorem gate_rate (H : Surrounds D C) (x : space N) (q : ℝ)
    (he : ∀ g : Plane → ℂ, ContDiff ℝ ∞ g → Function.support g ⊆ Y.A.supports (w i) →
      F.TestRapid C D x S w i (pulses Y Z S w X J l x) (fun _ => g)) :
    Rate q (F.signedValue C D S w X J l x) := by
  apply F.signed_rate (i:=i) (X:=X) (J:=J) (l:=l) H x q
  let f := fun p : ℝ × Plane => (F.G.m (p.1 • x) (w i)).f p.2
  have hf : ContDiff ℝ ∞ f := (F.G.smooth _).comp
    (f:=fun p : ℝ × Plane => (p.1 • x,p.2)) (by fun_prop)
  have hs : ∀ᶠ t in 𝓝 (0:ℝ), Function.support (fun v => f (t,v)) ⊆ Y.A.supports (w i) := by
    have hl : Tendsto (fun t : ℝ => t • x) (𝓝 0) (𝓝 0) := by
      simpa using (show Continuous (fun t : ℝ => t • x) by fun_prop).tendsto 0
    filter_upwards [hl.eventually F.ready] with t ht
    exact (subset_tsupport _).trans (ht.support _)
  refine Escape.upgrade hf (Y.fine.smooth.support _) hs ?_ he
  obtain ⟨hm,hb⟩ := Y.mixed_control S w Z X J l x
  exact F.test_cost (w:=w) (i:=i) (G:=pulses Y Z S w X J l x) H x hm hb

end Mobile
end Polygon.Transfer.NormalForm.Sectors
