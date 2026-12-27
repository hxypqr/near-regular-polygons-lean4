import Polygon.OrbitHexWaveSpaceTime
import Polygon.OrbitHexWaveLocalCharts

/-! A spatial itinerary that moves farther than its allotted time
plus the window width makes no contribution, without a remainder. -/
noncomputable section
namespace Polygon.Hexagon.Packet.Spectral
open Real Tail Transfer Finset
attribute [local instance] pathFinite

variable {C : Cutoff} {δ : ℝ}

def Blocked (δ : ℝ) : (l : List Step) → Paths l → Prop
  | [],_ => False
  | [_],_ => False
  | a :: b :: l,(i,j,p) =>
    Gap (a.cuts.mask i) (b.cuts.mask j) (|b.dt| + δ) ∨ Blocked δ (b::l) (j,p)

theorem blocked_zero (K : Body) (hc : Away C) (h : ℝ) (l : List Step)
    (p : Paths l) (hp : Blocked δ l p) :
    sliced K (travel K hc h δ) l p = 0 := by
  induction l with
  | nil => exact False.elim hp
  | cons a l ih =>
    cases l with
    | nil => exact False.elim hp
    | cons b l =>
      change Fin a.count × Fin b.count × Paths l at p
      obtain ⟨i,j,p⟩ := p
      change Gap (a.cuts.mask i) (b.cuts.mask j) (|b.dt| + δ) ∨
        Blocked δ (b::l) (j,p) at hp
      change travel K hc h δ a.dt * ((a.cuts.mask i).op K *
        sliced K (travel K hc h δ) (b::l) (j,p)) = 0
      rcases hp with hp|hp
      · change travel K hc h δ a.dt * ((a.cuts.mask i).op K *
          (travel K hc h δ b.dt * ((b.cuts.mask j).op K *
            sliced K (travel K hc h δ) l p))) = 0
        rw [← mul_assoc ((a.cuts.mask i).op K),← mul_assoc
          ((a.cuts.mask i).op K * _)]
        unfold travel
        rw [hp.localCos_zero K hc h le_rfl,zero_mul,mul_zero]
      · rw [ih (j,p) hp,mul_zero,mul_zero]

lemma blocked_trace (K : Body) (C : Cutoff) {D : Cutoff} (hd : Away D) (h : ℝ)
    (l : List Step) (p : Paths l) (hp : Blocked δ l p) :
    localWord K C hd h δ l p = 0 := by
  rw [localWord,blocked_zero K hd h l p hp]
  simp [bandTrace,Strict.trace]

end Polygon.Hexagon.Packet.Spectral

namespace Polygon.Hexagon.Packet.Itineraries
open Real Filter Topology Transfer OrbitMark Physical Spectral
attribute [local instance] Spectral.pathFinite

variable {j : Fin 12} {U : Routes j} {R : Body} {hn : 3 ≤ 6} {hR : Regular 6 R}
    {C D : Cutoff} {x : space 6} {b d : ℕ} {δ : ℝ} {H : Surrounds D C}
    {T : Itineraries U b d}

theorem blocked_discrepancy (i : Class U b d)
    (hi : ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ s ∈ Set.Icc (0:ℝ) 1, ∀ p : Paths (T.stops h s),
      T.classify h s p = i → Blocked δ (T.stops h s) p) :
    Discrepancy hn hR C x (T.localBlock hn hR H x δ i) := by
  classical
  apply Discrepancy.zero
  filter_upwards [hi] with h hh s hs
  unfold localBlock
  apply Finset.sum_eq_zero
  intro p hp
  exact blocked_trace _ _ _ _ _ p (hh s hs p (Finset.mem_filter.mp hp).2)

end Polygon.Hexagon.Packet.Itineraries
