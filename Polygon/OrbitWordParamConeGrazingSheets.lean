import Polygon.OrbitWordParamConeGrazingAfter
import Polygon.OrbitWordParamConeOffSheets

/-! # Uniform decay off both arrival sheets including both angular transition loci -/

noncomputable section
namespace Polygon.Transfer.NormalForm.Cone
open Real Filter Topology MeasureTheory Set CornerRate Hexagon.Packet
open scoped ContDiff

variable {r s h p T w ψ a b : ℝ}


open Sector
namespace Slab

theorem grazing_away {x : Rays} (hw : 0 < x.1.1) (hπ : x.1.1 < π)
    (hr : 0 < x.2.1) (hs : 0 < x.2.2) (h : Avoids x T) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ U ∈ 𝓝 x, ∀ W : Slab, T-ρ < W.lo → W.hi < T+ρ →
      ∀ j : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ U, ∀ h p t : ℝ,
        |p/h|^j * ‖W.lagged z h p t‖ ≤ C := by
  rcases lt_or_gt_of_ne h.1 with ht|ht
  · exact uniform_after hw hπ hr hs ht
  obtain ⟨S,ρ,hρ,hg⟩ := h.gap hw hr hs
  have hc : Continuous (fun z : Rays => z.2.1+z.2.2) := by fun_prop
  let U := {z : Rays | T < z.2.1+z.2.2 ∧ 0 < z.1.1 ∧ 0 < z.2.1 ∧
    0 < z.2.2 ∧ ρ < |z.2.1+z.2.2-T| ∧ ∀ i, visible z i → i ∈ S ∧ ρ < |distanceAt z i-T|}
  have hU : U ∈ 𝓝 x := ((hc.tendsto x).eventually (eventually_gt_nhds ht)).and hg
  refine ⟨ρ,hρ,U,hU,fun W hl hh j => ?_⟩
  obtain ⟨C,hC,hc⟩ := separated_rapid S hl j
  refine ⟨C,hC,fun z hz u p t => ?_⟩
  obtain ⟨he,hw,hr,hs,ht,hg⟩ := hz
  rw [abs_of_pos (sub_pos.mpr he)] at ht
  rw [lagged,Test.action_retarded _ hw hr hs,CornerRate.Angle.Sommerfeld.diffractiveWave,
    action_later (W.test u p t) (D:=z.2.1+z.2.2) (show W.hi ≤ _ by linarith),add_zero]
  refine hc z ⟨hw,fun i hi => ?_⟩ u p t
  obtain ⟨hi,hd⟩ := hg i hi
  refine ⟨hi,?_⟩
  rcases lt_abs.mp hd with hh' | hh'
  · right;linarith
  left;linarith

theorem grazing_sheets {x : Bool → Rays}
    (hw : ∀ e, 0 < (x e).1.1) (hπ : ∀ e, (x e).1.1 < π)
    (hr : ∀ e, 0 < (x e).2.1) (hs : ∀ e, 0 < (x e).2.2)
    (ht : ∀ e, Avoids (x e) T) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ U : Bool → Set Rays, (∀ e, U e ∈ 𝓝 (x e)) ∧
      ∀ W : Slab, T-ρ < W.lo → W.hi < T+ρ → W.Rapid U := by
  choose d hd U hU h using fun e => grazing_away (hw e) (hπ e) (hr e) (hs e) (ht e)
  let ρ := min (d true) (d false)
  have hρ : 0 < ρ := lt_min (hd _) (hd _)
  have he (e : Bool) : ρ ≤ d e := by cases e;exact min_le_right ..;exact min_le_left ..
  refine ⟨ρ,hρ,U,hU,fun W hl hh j => ?_⟩
  have h e := h e W (by linarith [he e]) (by linarith [he e])
  obtain ⟨C,hC,hc⟩ := h false j
  obtain ⟨B,hB,hb⟩ := h true j
  refine ⟨C+B,by positivity,fun δ hd x y hv t p u => ?_⟩
  by_cases he : x ∈ Sector.cone δ ∧ y ∈ Sector.cone δ
  · rw [Sector.Test.weak_pair_split _ hd he.1 he.2]
    refine (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by positivity : 0 ≤ |p/t|^j)).trans ?_
    rw [mul_add]
    exact add_le_add (hc _ (hv false) t p u) (hb _ (hv true) t p u)
  simp only [Sector.Test.weakKernel,Sector.Test.field,id_eq,retardedPair,if_neg he,
    Complex.ofReal_zero,mul_zero,integral_zero,norm_zero]
  exact add_nonneg hC hB

end Slab


end Polygon.Transfer.NormalForm.Cone
