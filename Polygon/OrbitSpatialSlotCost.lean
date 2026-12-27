import Polygon.OrbitHexWaveSommerfeldSlotLoop
import Polygon.OrbitSpatialTimedCover

/-! # Polynomial mass bounds for mixed time grids -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Real Filter Topology MeasureTheory Set Tail Tail.Fan OrbitMark OrbitFactor
open Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window
open Cone
variable {N n : ℕ} [NeZero N] {K : Body} {C D : Cutoff}
    {A : Layout N} {W : Slab} {p : space N} {h t a : ℝ}

variable {R : Body} {r L : ℝ} {hn : 3 ≤ N} {hR : Regular N R} {P : Subdivision hn hR L}
    {ι : Type}

namespace Mesh
variable (Y : Mesh P)


variable {S : Window.Schedule (P.n+1)} {Z : Slab}

lemma self_step {α : Type} (F : α → SpatialKernel) (w : Fin (n+1) → α) (i : Fin (n+1)) :
    atStep F F w i = F (w i) := by
  refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [atStep]

lemma prior_tag (w : Y.SlotWord S) (i : Fin (S.degree+1)) :
    predecessor (Y.A.supports (w (Fin.last S.degree))) (fun a : Y.Tag => Y.A.supports a.2)
      (labeled S.label w) i = Y.A.prior w i := by
  refine Fin.cases ?_ (fun j => ?_) i <;>
    simp only [Layout.prior,predecessor,labeled,Fin.cases_succ,Fin.cases_zero]

theorem slot_cost (S : Window.Schedule (P.n+1)) (Z : Slab)
    (hc : Away C) (hd : Away D) (ha : 0 < a) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (K : Body) (p : space N), Y.A.safe p a → ∀ h : ℝ, 0 < h → h ≤ 1 →
      ∀ (w : Y.SlotWord S) i,
      Link Y.A.mass (Y.A.prior w i) (Y.A.supports (w i))
        (Y.slotKernel K p Z C D h (S.label i,w i)) (M/h^2) := by
  choose m hm he using fun i => Y.A.cost (n:=S.degree) ((S.label i).aperture Y.W Z)
    ((S.label i).bandpass_away hc hd) ((S.label i).bandpass_away hc hd) ha
  refine ⟨∑ i, m i,Finset.sum_nonneg fun i _ => hm i,fun K p hp h hh hu w i => ?_⟩
  have hx := he i K p hp h ((S.label i).instant P.t) hh hu w i
  rw [self_step] at hx
  have hl := div_le_div_of_nonneg_right (Finset.single_le_sum
    (f:=m) (fun i _ => hm i) (Finset.mem_univ i)) (sq_nonneg h)
  exact ⟨hx.nonneg.trans hl,hx.vanishes,fun x hy y => (hx.bound x hy y).trans
    (mul_le_mul_of_nonneg_right hl (Y.A.nonneg _))⟩

end Mesh
end Polygon.Transfer.NormalForm.Sectors
