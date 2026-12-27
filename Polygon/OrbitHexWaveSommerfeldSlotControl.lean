import Polygon.OrbitHexWaveSommerfeldSlotOuter

/-! Uniform bounds for the untested factors of a cycle. After a single
site is removed, the spatial majorant is a product in independent
variables. -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Real Filter Topology MeasureTheory Set Tail Tail.Fan OrbitMark OrbitFactor
open Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window Cone

variable {N : ℕ} [NeZero N] {R : Body} {hn : 3 ≤ N} {hR : Regular N R}
    {L : ℝ} {P : Subdivision hn hR L} {C D : Cutoff} {a b : ℝ}

namespace Mesh
variable (Y : Mesh P) (S : Window.Schedule (P.n+1)) (w : Y.SlotWord S)
    (i : Fin (S.degree+1))

def siteMass (X : Fin S.degree → Plane) := ∏ j, Y.A.mass (X j)

lemma siteMass_nonneg (X : Fin S.degree → Plane) : 0 ≤ Y.siteMass S X :=
  Finset.prod_nonneg (fun _ _ => Y.A.nonneg _)

lemma siteMass_integrable : Integrable (Y.siteMass S) :=
  Integrable.fintype_prod (f:=fun _ : Fin S.degree => Y.A.mass) (μ:=fun _ => volume)
    (fun _ => Layout.integrable Y.fine.smooth)

lemma outer_masks_le (X : Fin S.degree → Plane) (K : Body) :
    ‖Y.outerMasks S w i X K‖ ≤ Y.siteMass S X := by
  by_cases hs : X ∈ {U : Fin S.degree → Plane | ∀ j, j ≠ i → splice i U 0 j ∈ interior K.pts}
  · rw [outerMasks,indicator_of_mem hs,Fin.univ_succAbove S.degree i,
      Finset.erase_cons,Finset.prod_map,Fin.coe_succAboveEmb,norm_prod]
    refine Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun j _ => ?_)
    rw [splice,Fin.insertNth_apply_succAbove]
    exact Y.A.le_mass _ _
  rw [outerMasks,indicator_of_notMem hs,norm_zero]
  exact Y.siteMass_nonneg S X

lemma leg_cap (Z : Slab) (ha : 0 < a) (hb : 0 < b) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ p : space N, Y.A.safe p a → ∀ h ∈ Ioc (0:ℝ) 1,
      ∀ (x y : Plane) (q : ℝ), |q| ≤ b → ‖Y.leg Z p h S w i x y q‖ ≤ M/h := by
  obtain ⟨M,hM,hm⟩ := (Y.slotApertures Z S i).universal ha
  refine ⟨M*(1+b),by positivity,fun p hp h hh x y q hq => ?_⟩
  rw [leg,Temporal.bare_eq]
  refine (hm _ (hp (w i)).1 (hp (w i)).2 _ _ _ _ _).trans ?_
  rw [mul_div_assoc,abs_div,abs_of_pos hh.1]
  refine mul_le_mul_of_nonneg_left ?_ hM
  exact (show 1+|q|/h = (h+|q|)/h from by rw [add_div,div_self hh.1.ne']).le.trans
    (div_le_div_of_nonneg_right (add_le_add hh.2 hq) hh.1.le)

lemma remnant_cap (Z : Slab) (ha : 0 < a) (hb : 0 < b) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ p : space N, Y.A.safe p a → ∀ h ∈ Ioc (0:ℝ) 1,
      ∀ (X : Fin S.degree → Plane) (Q : Fin (S.degree+1) → ℝ),
      (∀ j, |Q j| ≤ b) → ‖Y.remnant Z p h S w i X Q‖ ≤ M/h^(S.degree+1) := by
  choose m hm he using fun j => Y.leg_cap S w j Z ha hb
  let J := (Finset.univ.erase i).erase (i+1)
  have hn := Finset.prod_nonneg (s:=J) (f:=m) (fun j _ => hm j)
  refine ⟨∏ j ∈ J, m j,hn,fun p hp h hh X Q hQ => ?_⟩
  rw [remnant,norm_prod]
  refine (Finset.prod_le_prod (s:=J) (fun j _ => norm_nonneg _)
    (fun j _ => he j p hp h hh (splice i X 0 (previous j)) (splice i X 0 j) (Q j)
      (hQ j))).trans ?_
  have hj : J.card ≤ S.degree+1 := by simpa using Finset.card_le_univ J
  rw [Finset.prod_div_distrib,Finset.prod_const]
  exact div_le_div_of_nonneg_left hn (pow_pos hh.1 _) (pow_le_pow_of_le_one hh.1.le hh.2 hj)

end Mesh
end Polygon.Transfer.NormalForm.Sectors

